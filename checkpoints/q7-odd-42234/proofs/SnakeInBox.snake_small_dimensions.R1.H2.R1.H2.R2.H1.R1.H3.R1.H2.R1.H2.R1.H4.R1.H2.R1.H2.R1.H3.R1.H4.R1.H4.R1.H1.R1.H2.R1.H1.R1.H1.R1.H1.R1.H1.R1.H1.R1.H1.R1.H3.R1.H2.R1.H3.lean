import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 8523341855) (lf 17114587343)) (node (node (lf 1695879) (lf 3375445) (lf 1695879) (lf 1695879)) (lf 1053944579064422562) (lf 1026937276964839556) (lf 196819158614054)) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550840499) (lf 6375989319) (lf 8523735119)) (node (node (lf 2214846491) (lf 14630838362) (lf 2214846491) (lf 2214846491)) (lf 1116998273120764056) (lf 136354006204568) (lf 139104060407996))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 14228652116) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 999920078052524192)) (node (node (lf 1812111379) (lf 3277149) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 1477224663142137864) (lf 13355938164705535475754)) (node (node (lf 7969714099905612644488) (lf 1187845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608667668) (lf 1712333) (lf 16040730801)) (node (node (lf 14966841503) (lf 12080783412) (lf 14966841503) (lf 14966841503)) (lf 105015911276715) (lf 122610245066955) (lf 140204243271870))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 128657088397396) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 15369789635)) (node (node (lf 29139004465171) (lf 3506535) (lf 29139004465171) (lf 29139004465171)) (lf 11879702699) (lf 129207314800843) (lf 68726792478821)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 4228276263) (lf 1744981) (lf 2023603)) (node (node (lf 3422855203) (lf 16644186232) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 68725718556701) (lf 3416479))) (node (node (node (lf 1417373) (lf 3227973) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 138555109113976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 130307497681093)) (node (node (lf 117110136316053) (lf 3424627) (lf 117110136316053) (lf 117110136316053)) (lf 12953460911) (lf 14832738507) (lf 139104127639757)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 990910679573217428) (lf 136904835801273)) (node (node (lf 29139809902627) (lf 139648178307096) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 16980353181) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 1144036915530023070)) (node (node (lf 927837191354318982) (lf 3490133) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234859) (lf 5302198343) (lf 15638241449)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 14027448523) (lf 16040943823)) (node (node (lf 4228112407) (lf 15704580202) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 51133398278171) (lf 70927023726655))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 16644571256) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 120960776274080)) (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 58829979607107) (lf 131407546245291)) (node (node (lf 7969822190145161560200) (lf 10201636888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 5704933443) (lf 15638077617)) (node (node (lf 10805829789) (lf 1573009) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 999920078253867210) (lf 70927023841401))) (node (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 125358956118106) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 1053967672365564066)) (node (node (lf 46732801155093) (lf 3441003) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 1053962173398212802) (lf 68726792478765)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103820838) (lf 51132995510293) (lf 135255098540210)) (node (node (lf 3422904355) (lf 17046839422) (lf 3422904355) (lf 3422904355)) (lf 106115557187757) (lf 14832853197) (lf 3547567))) (node (node (node (lf 253969) (lf 3457353) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 55531042054213) (lf 128108474179749)) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460905) (lf 15906513101) (lf 15906676909)) (node (node (lf 10805813403) (lf 11275395112) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 6376022087) (lf 136904768684216)) (node (node (lf 55528357437477) (lf 11274879016) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 1826911) (lf 3326223)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 116560715481146) (lf 1368103) (lf 1368103)) (lf 864796144299262110) (lf 14967054545)) (node (node (lf 401425) (lf 3424599) (lf 401425) (lf 401425)) (lf 7315234853) (lf 647239) (lf 1925227)) (node (node (lf 10330428900450345598984) (lf 3473791) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661834789) (lf 16040714443) (lf 140203773485263)) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 1720445434923434046))) (node (node (node (lf 73735) (lf 3375413) (lf 73735) (lf 73735)) (node (lf 31338833158153) (lf 14630469704) (lf 31338833158153) (lf 31338833158153)) (lf 869299194305118384) (lf 6778806339)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 113813212455107) (lf 131407411765419)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 679955) (lf 130857454665904)) (node (node (lf 106113677893785) (lf 14228267092) (lf 106113677893785) (lf 106113677893785)) (lf 855786745484361882) (lf 999919527894007962) (lf 3187075))) (node (node (node (lf 368657) (lf 3522875) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 139652607492186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 55531981545509)) (node (node (lf 83418980840616371454885892) (lf 3309933) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452263) (lf 5436448837) (lf 13429788191944845393964)) (node (node (lf 981871590655615122) (lf 16644087928) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149972701069334) (lf 12544200348022960848916) (lf 25233981561)) (node (node (lf 11476967587) (lf 12886147096) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 139103053766869) (lf 3227913))) (node (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 117111747289283) (lf 1062975421309026468)) (node (node (lf 1677910035) (lf 3449251) (lf 1677910035) (lf 1677910035)) (lf 3959857203) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 188022797254678) (lf 68726792364093)) (node (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 69825364451407) (lf 3178773)))) (node (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 136351925076026) (lf 3154452519) (lf 3154452519)) (lf 1144019321196232862) (lf 14832836769)) (node (node (lf 1450129) (lf 3359067) (lf 1450129) (lf 1450129)) (lf 12684992683) (lf 1477224663142154308) (lf 59930565173291)) (node (node (lf 119307817394325) (lf 1105925) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608782372) (lf 1712209) (lf 16040960209)) (node (node (lf 12819095707) (lf 10201735192) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 122610379350219) (lf 140204310388927))) (node (node (node (lf 1122439) (lf 3506485) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218145800) (lf 16912449608) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 869298094524989600) (lf 811043)) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 10404368998033204142098) (lf 1572997) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825623063) (lf 14295916739) (lf 679987)) (node (node (lf 7084274890716363292816) (lf 15302008932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860085) (lf 51133398294557) (lf 3260675))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 1400875) (lf 139653278580836) (lf 1400875) (lf 1400875)) (lf 8338874188302428700867) (lf 1603336999258325028)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 1369121227842879504) (lf 7315497029) (lf 15906726061)) (node (node (lf 4093878299) (lf 17046741118) (lf 4093878299) (lf 4093878299)) (lf 8120639541) (lf 119311307415701) (lf 206716776947768)) (node (node (lf 15235080355) (lf 125354526933016) (lf 15235080355) (lf 15235080355)) (lf 106115557138605) (lf 14832804045) (lf 3260685))) (node (node (node (lf 1433745) (lf 3359055) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 954875284410613892) (lf 7449665575)) (node (node (lf 204823) (lf 3187075) (lf 204823) (lf 204823)) (lf 417827) (lf 7449747535) (lf 7449960527)) (node (node (lf 14832345237) (lf 1105992) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 16711885013) (lf 1711436585126035516)) (node (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 8523341883) (lf 12913288357382577569822) (lf 3408153))))) (node (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 125356405981236) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405487) (lf 17114587295)) (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 1630279) (lf 196819963920422)) (node (node (lf 83573018345606) (lf 3441021) (lf 83573018345606) (lf 83573018345606)) (lf 12148170915) (lf 7449731143) (lf 8523735087)) (node (node (lf 2080595991) (lf 15301640199) (lf 2080595991) (lf 2080595991)) (lf 1116994424494424216) (lf 1794139) (lf 139104060407996))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 92370185240710) (lf 14631305306) (lf 92370185240710) (lf 92370185240710)) (lf 106115691389089) (lf 122060556402848)) (node (node (lf 3422724115) (lf 3342685) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 7969822190145161576596) (lf 1089553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740197) (lf 1728595) (lf 15906709713)) (node (node (lf 8191210140627843104918) (lf 12482723857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 122610245066907) (lf 140204243140798))) (node (node (node (lf 40134926082057) (lf 3473719) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 136353669906516) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 15369789603)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 129207314768067) (lf 59930565189709)) (node (node (lf 120407060603027) (lf 14630469637) (lf 120407060603027) (lf 120407060603027)) (lf 4228276247) (lf 51132995625029) (lf 1859795)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 11658617006051033448476) (lf 12839352759550854397980) (lf 3449251))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 139654620758136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042021443) (lf 125909316706469)) (node (node (lf 117110136348821) (lf 3473779) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766697) (lf 15906480331) (lf 139104127639725)) (node (node (lf 4093878293) (lf 10200743943) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 972894631594852500) (lf 136905708339416)) (node (node (lf 55528088969251) (lf 98967321215016) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 139103053717709) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3359011) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 139650057355316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117023) (lf 14967087321)) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 5302198343) (lf 136904835899561)) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (lf 837768498751226002) (lf 14966989007) (lf 16040943791)) (node (node (lf 6375596055) (lf 16643981319) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 52232909905947) (lf 70927023595583))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 16913006716) (lf 31338833174565) (lf 31338833174565)) (lf 106115557105825) (lf 1859683)) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 12175256455500821782594) (lf 130307900334251)) (node (node (lf 1269787) (lf 11274616837) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 5704933395) (lf 130857723298000)) (node (node (lf 106113677910169) (lf 589841) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844221082) (lf 999920078253867162) (lf 211114890608764))) (node (node (node (lf 684626317392527492) (lf 3391803) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160329) (lf 128657491050586) (lf 128105521160329) (lf 128105521160329)) (lf 97322144410151951708749891) (lf 1876069)) (node (node (lf 46732801187861) (lf 3457387) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 1679437) (lf 68726792429645)) (node (node (lf 120409073901723) (lf 15704342533) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973103820822) (lf 1531274456545771588) (lf 17114800375)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 16980353243) (lf 3383707))) (node (node (node (lf 385041) (lf 3490121) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 7084346957107568115856) (lf 14832738501) (lf 16980484301)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 6376022039) (lf 2072701)) (node (node (lf 55528894308389) (lf 116559507521576) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 6376087631) (lf 3391763)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 119859250413626) (lf 2751782947) (lf 2751782947)) (lf 1144019871287689390) (lf 14967054497)) (node (node (lf 663569) (lf 3473751) (lf 663569) (lf 663569)) (lf 7315365933) (lf 13356253318) (lf 61030211084363)) (node (node (lf 10330428900450345582600) (lf 3178881) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834773) (lf 16040714439) (lf 140203773485231)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 11584825526706189451290) (lf 12765561280206010400794) (lf 1720445434923302974))) (node (node (node (lf 188423) (lf 3391797) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 15301640264) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 869299194305118368) (lf 6778806307)) (node (node (lf 14161191059) (lf 3457381) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 50031738740763) (lf 12482723845) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 6107586627) (lf 129757943038128)) (node (node (lf 10805813401) (lf 14630469649) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 1810525) (lf 3195139))) (node (node (node (lf 630801) (lf 3178813) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 128658162139236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 59930162274341)) (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 6241787981) (lf 15906726117)) (node (node (lf 981886983952621714) (lf 16912449541) (lf 981886983952621714) (lf 981886983952621714)) (lf 1515577) (lf 1531274456545656852) (lf 206716776947768)) (node (node (lf 15235063971) (lf 10201137176) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 121510733455517) (lf 3178765))) (node (node (node (lf 647199) (lf 3244363) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 125907840311491) (lf 1062977070777794724)) (node (node (lf 1677910035) (lf 3473785) (lf 1677910035) (lf 1677910035)) (lf 3557187619) (lf 1695823) (lf 9298226494919463764140)) (node (node (lf 12684894365) (lf 1572871) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 188021991850006) (lf 1711438235534458972)) (node (node (lf 95119098552483) (lf 136350717116456) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 69825364451359) (lf 3227925)))) (node (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 335911) (lf 138550948364346) (lf 335911) (lf 335911)) (lf 106115691421881) (lf 14832771233)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (lf 15906218155) (lf 12101424440460528091144) (lf 61030076801067)) (node (node (lf 101715094446217) (lf 1089543) (lf 101715094446217) (lf 101715094446217)) (lf 11363464596172608782356) (lf 1513254010252525584) (lf 16040960177)) (node (node (lf 14966579355) (lf 11274616849) (lf 14966579355) (lf 14966579355)) (lf 103916399648939) (lf 122610379350171) (lf 140204310257855))) (node (node (node (lf 1237127) (lf 3522869) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218129416) (lf 17046683720) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1597507) (lf 7181459523)) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 10404369013426501156891) (lf 589829) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228325415) (lf 14295916691) (lf 203416228479026)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 68725718605901) (lf 3293443))) (node (node (node (lf 1679505) (lf 3359043) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 136355146301546) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 7315628109) (lf 139104127639781)) (node (node (lf 6241361947) (lf 139271) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 121510330671253) (lf 136905775456473)) (node (node (lf 15235113123) (lf 128653061865496) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 16980353237) (lf 3293453))) (node (node (node (lf 1695889) (lf 3178833) (lf 1695889) (lf 1695889)) (lf 837765199746654370) (lf 1026932878448541828) (lf 196819964149830)) (node (node (lf 2080563219) (lf 3219847) (lf 2080563219) (lf 2080563219)) (lf 417811) (lf 5302214727) (lf 7449960495)) (node (node (lf 14832607389) (lf 14227767303) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 14564368537) (lf 16980476124)) (node (node (lf 125905692565667) (lf 12886376500) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 14967070927) (lf 3490073))))) (node (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 140202699612367)) (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 4899528771) (lf 1612349146315407398)) (node (node (lf 86871620378758) (lf 3473789) (lf 86871620378758) (lf 86871620378758)) (lf 12148170899) (lf 7449862223) (lf 13503584176538449985582)) (node (node (lf 4228112411) (lf 15301927012) (lf 4228112411) (lf 4228112411)) (lf 1116998273120665752) (lf 52233044189267) (lf 2089087))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 95668787273862) (lf 15302393956) (lf 95668787273862) (lf 95668787273862)) (lf 106115691323553) (lf 122060556337312)) (node (node (lf 5570207763) (lf 3244383) (lf 5570207763) (lf 5570207763)) (lf 15906218149) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 7969822186296669536392) (lf 1187973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995733) (lf 696403) (lf 15906709681)) (node (node (lf 1318945) (lf 12483436602) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 122610245001371) (lf 140203706269886))) (node (node (node (lf 79790579942186610048679940) (lf 3506487) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 138552693194836) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 15772442819)) (node (node (lf 29139004497941) (lf 3359083) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 981897982156300482) (lf 59930565189677)) (node (node (lf 120409073885339) (lf 14630821978) (lf 120409073885339) (lf 120409073885339)) (lf 3422871575) (lf 51132995624981) (lf 1859763)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 11658900734477227884572) (lf 12839492372788972978204) (lf 3482023))) (node (node (node (lf 1679533) (lf 3375433) (lf 1679533) (lf 1679533)) (node (lf 10994736881380318609451) (lf 139654889193596) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 46734412161093) (lf 130307766132933)) (node (node (lf 6641530511650192507012) (lf 3506547) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 14027432133) (lf 16980484325)) (node (node (lf 6241361941) (lf 10201653272) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 990909030104334484) (lf 136905708339384)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 139103053717661) (lf 3260687)))) (node (node (node (node (lf 1597573) (lf 3391779) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 12886425658) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551866543) (lf 14967087313)) (node (node (lf 139273) (lf 3359063) (lf 139273) (lf 139273)) (lf 7315267629) (lf 598087) (lf 16712016041)) (node (node (lf 10330428900450345598996) (lf 3408255) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 16040730831) (lf 17114718415)) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 69826438225983))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 17047224446) (lf 22542605918217) (lf 22542605918217)) (lf 106115288670369) (lf 827491)) (node (node (lf 82814444134824463330082835) (lf 3375461) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719403) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 32437673631771) (lf 11275378728) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 745555) (lf 130857723297968)) (node (node (lf 10805829785) (lf 1187912) (lf 10805829785) (lf 10805829785)) (lf 855787295844155546) (lf 999920078253801626) (lf 211114890608760))) (node (node (node (lf 756683911430455428) (lf 3440955) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6789194545579406164104) (lf 136354072559706) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 59930162520133)) (node (node (lf 83417800140907063963435012) (lf 3178861) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 5167996997) (lf 68726792429613)) (node (node (lf 120409073868947) (lf 15704563818) (lf 120409073868947) (lf 120409073868947)) (lf 1396146674166186006) (lf 1531274456545771540) (lf 17047683319)) (node (node (lf 87650737709102135901454371) (lf 98966247473176) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472891) (lf 14832853149) (lf 3178761))) (node (node (node (lf 647185) (lf 3539273) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 97926090784102505085681668) (lf 1062977070778040484)) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1466419) (lf 15906480325) (lf 16980484269)) (node (node (lf 12684861595) (lf 12080701492) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 5570617367) (lf 70926889492573)) (node (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 8523604059) (lf 3490067)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 125356808634426) (lf 2751782947) (lf 2751782947)) (lf 1144019871287689374) (lf 14966988961)) (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (lf 11879686315) (lf 13826056326) (lf 61030211084331)) (node (node (lf 119307817394327) (lf 3211649) (lf 119307817394327) (lf 119307817394327)) (lf 29140480991253) (lf 16040845519) (lf 1144045712696787118)) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (lf 11584834533905444192282) (lf 12765570287405265141786) (lf 1720444884026638398))) (node (node (node (lf 319495) (lf 3424565) (lf 319495) (lf 319495)) (node (lf 10920688686960707141640) (lf 15704342600) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 869299194305052832) (lf 876643)) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 50031738707987) (lf 12483338298) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 6107586579) (lf 811091)) (node (node (lf 12953329821) (lf 14630920282) (lf 12953329821) (lf 12953329821)) (lf 33539064504365) (lf 51133398294605) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 3277117) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 136354743648356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14161633475) (lf 1603340847750594628)) (node (node (lf 117108257235091) (lf 3244399) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 7315529805) (lf 16980484331)) (node (node (lf 1286173) (lf 16912523388) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 121510599237829) (lf 206716776947768)) (node (node (lf 11476983971) (lf 116558433779736) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 139103053766861) (lf 3195149))) (node (node (node (lf 9961593105864873607174) (lf 3293515) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 125908377182403) (lf 7449894951)) (node (node (lf 2080579607) (lf 3506553) (lf 2080579607) (lf 2080579607)) (lf 3557187603) (lf 5436465223) (lf 1957999)) (node (node (lf 14832378013) (lf 1572999) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 188022797156374) (lf 1711438235534458940)) (node (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 4228341807) (lf 8523604047) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 139650460008506) (lf 319523) (lf 319523)) (lf 106115691421873) (lf 14564335777)) (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 1477220814650114056) (lf 58830516477995)) (node (node (lf 119309428007061) (lf 1106053) (lf 119309428007061) (lf 119309428007061)) (lf 11363446580124630417428) (lf 14027448525) (lf 16040927441)) (node (node (lf 12819095703) (lf 11275477032) (lf 12819095703) (lf 12819095703)) (lf 103916399648923) (lf 121510733439179) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 3359031) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 119860995244116) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 7181459491)) (node (node (lf 29138736029715) (lf 3424615) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 120410416439491) (lf 1071985919098699946)) (node (node (lf 102815008792731) (lf 1089608) (lf 102815008792731) (lf 102815008792731)) (lf 4228325399) (lf 14698569923) (lf 2023651)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 68725718605853) (lf 3326211))) (node (node (node (lf 1286277) (lf 3391811) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 138554169589866) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 1603340847750348836)) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 14027432139) (lf 130307900350669)) (node (node (lf 2214830101) (lf 1187847) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 990910679573217476) (lf 136905775456441)) (node (node (lf 8338730055520019054755) (lf 136349643374616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 14832803997) (lf 3326221))) (node (node (node (lf 1302663) (lf 3211601) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 1026937276495052932) (lf 196819964149798)) (node (node (lf 188435) (lf 3375485) (lf 188435) (lf 188435)) (lf 3959840803) (lf 6375989323) (lf 69826438324303)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845361676440) (lf 136903762026649) (lf 16980476092)) (node (node (lf 125906229436579) (lf 12080185396) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 17114587355) (lf 3522841))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117051) (lf 140202699612319)) (node (node (lf 1695919) (lf 3473749) (lf 1695919) (lf 1695919)) (lf 4094009387) (lf 4899528771) (lf 16712016101)) (node (node (lf 86871553228934) (lf 3539325) (lf 86871553228934) (lf 86871553228934)) (lf 12550824099) (lf 100949364644900102929465414) (lf 17114718443)) (node (node (lf 6375596059) (lf 15704342535) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 52233044189211) (lf 70927023726687))) (node (node (node (lf 1122437) (lf 3260715) (lf 1122437) (lf 1122437)) (node (lf 95668720124038) (lf 15705047146) (lf 95668720124038) (lf 95668720124038)) (lf 106115557171377) (lf 122060287901856)) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 7969822190145161576584) (lf 10200743941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 6107603027) (lf 15906513073)) (node (node (lf 1297054836638056464) (lf 1572881) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 102816351084699) (lf 120410684874907) (lf 1148553160883421374))) (node (node (node (lf 79791760533807327459983364) (lf 3522871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 15772442787)) (node (node (lf 46731190542357) (lf 3391851) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 102815008776339) (lf 15301640197) (lf 102815008776339) (lf 102815008776339)) (lf 4228177943) (lf 46734814781461) (lf 1728691)) (node (node (lf 3422871587) (lf 17046683665) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 14832853205) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 3408201) (lf 918828892453732484) (lf 918828892453732484)) (lf 96218878664867) (lf 55530505183301) (lf 130307766132901)) (node (node (lf 7822122132367603810436) (lf 3539315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460909) (lf 14832771277) (lf 15906676941)) (node (node (lf 6241624093) (lf 11274616839) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 990910679573102740) (lf 136905708208312)) (node (node (lf 29140078370853) (lf 12886278184) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3522851) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 12482838586) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866527) (lf 14967087265)) (node (node (lf 270353) (lf 3408215) (lf 270353) (lf 270353)) (lf 4094009381) (lf 581699) (lf 136355080077480)) (node (node (lf 10330428896601853558792) (lf 3441023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638579221) (lf 14966972619) (lf 17114718383)) (node (node (lf 10805829787) (lf 16912449543) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 1720445434923434078))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 14227767368) (lf 31338833174537) (lf 31338833174537)) (lf 7121298999747529801888) (lf 7181475939)) (node (node (lf 10134659219) (lf 3391845) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 12175328519692063703115) (lf 131407411962027)) (node (node (lf 32437539397651) (lf 12080021509) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163571364) (lf 680003) (lf 130857723101360)) (node (node (lf 12953329823) (lf 14227767313) (lf 12953329823) (lf 12953329823)) (lf 846779546229620890) (lf 990912328639266970) (lf 3162371))) (node (node (node (lf 237585) (lf 3506491) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 138553095848026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 59930162520101)) (node (node (lf 83418980732527781374738436) (lf 3244397) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 7315497035) (lf 13429720636300764741676)) (node (node (lf 837756402579759250) (lf 16643981317) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103722518) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 121510733455565) (lf 3211529))) (node (node (node (lf 253959) (lf 3162443) (lf 253959) (lf 253959)) (lf 129204227498147) (lf 97926681079912863791333380) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 434227) (lf 15906611405) (lf 139104127590605)) (node (node (lf 14832345243) (lf 12482723847) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 188022797254726) (lf 70926889492541)) (node (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 6376087583) (lf 3522835)))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 128655343566906) (lf 3154452519) (lf 3154452519)) (lf 1144019871287591070) (lf 14832836817)) (node (node (lf 1319057) (lf 3539287) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 40136939708425) (lf 59930565173323)) (node (node (lf 88520954912905) (lf 3244417) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 8781650092566125297862) (lf 16040960233)) (node (node (lf 10671579287) (lf 10200743953) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 122610379350227) (lf 140204310388959))) (node (node (node (lf 581639) (lf 3473717) (lf 581639) (lf 581639)) (node (lf 10920724715757726105608) (lf 16643981384) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 869299194036617376) (lf 811075)) (node (node (lf 12013756563) (lf 3539301) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 120410282221763) (lf 1071986469458690218)) (node (node (lf 10404224882845128286226) (lf 1572869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 14698586323) (lf 811059)) (node (node (lf 12953329817) (lf 15301640209) (lf 12953329817) (lf 12953329817)) (lf 33539064504349) (lf 68725718605909) (lf 3227907))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 138553766936676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235375299) (lf 1603340847750594596)) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 6241755205) (lf 15906726093)) (node (node (lf 1946378261) (lf 17046683653) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 121510599237781) (lf 25233924152)) (node (node (lf 12013854883) (lf 119856968712216) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 139103053766813) (lf 3244301))) (node (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (lf 129205167055019) (lf 125908377247941) (lf 6644359207)) (node (node (lf 2080579607) (lf 3539321) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 6376005711) (lf 8523735147)) (node (node (lf 12684861589) (lf 589831) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 1540282755110715414) (lf 1711438235534327868)) (node (node (lf 125905424130211) (lf 139649252048936) (lf 125905424130211) (lf 125905424130211)) (lf 4228341791) (lf 8523603999) (lf 3375385)))) (node (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 385063) (lf 1572936) (lf 385063) (lf 385063)) (lf 106115691421857) (lf 122060556402896)) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 1477224663142154248) (lf 13355938164705535475786)) (node (node (lf 6789122479188201341064) (lf 139269) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 1712335) (lf 16040927409)) (node (node (lf 14966579351) (lf 12080021521) (lf 14966579351) (lf 14966579351)) (lf 103916399583387) (lf 121510733373595) (lf 140204243271902))) (node (node (node (lf 1630343) (lf 3408183) (lf 1630343) (lf 1630343)) (node (lf 101716705222823) (lf 125358553464916) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 15772459235)) (node (node (lf 46730922074131) (lf 3457383) (lf 46730922074131) (lf 46730922074131)) (lf 7449600047) (lf 129206509461699) (lf 1941613)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 3825524759) (lf 14698569875) (lf 2023635)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 68725718556749) (lf 3350935))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 139653681234026) (lf 58827831861283) (lf 58827831861283)) (lf 55530236715075) (lf 128108474425541)) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 11879702697) (lf 13758980293) (lf 130307900350637)) (node (node (lf 4093911069) (lf 1105937) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 8117540287063797563540) (lf 136905775325369)) (node (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 16980353229) (lf 3162383))) (node (node (node (lf 1433735) (lf 3342673) (lf 1433735) (lf 1433735)) (lf 1053944579064430763) (lf 8412670172895966150788) (lf 1612349146315407398)) (node (node (lf 253975) (lf 3391869) (lf 253975) (lf 253975)) (lf 3959840787) (lf 7449731147) (lf 69826438324271)) (node (node (lf 1302559) (lf 14630469639) (lf 1302559) (lf 1302559)) (lf 1116998273120764072) (lf 16711884953) (lf 16980345020)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 8523341871) (lf 14967070879) (lf 3162395))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26841e983010efe155c19a4c5392ba248404582ef15760d2a628c95d1242022c07880f5156519fe04d8099012a15f434689990e62094412b848d0dea08441a983710cfe268445f82ef01f21f14421834c989f1bd43d04c4d8fa60152625c3530ead31262f48624988f17a43ca4c4586ca1d52621c525188303242a64c3f88d2195261ec8ed0ea130ee1f983a8952b1ec454a4c39891a15ba61acc3511e930de35f8732986b2cfc2a64c3392061f0c618c8ef0ea930be04c809713521dcc3bc87a907660ee44e48435080e2692616c0c9063530ae23486551676152a614c25b04be163c2c68131026a12a42528a8e984f2cc432b486f91f221ba1f5c44f09be11fa1f4c3eb00c20fa2612c5370b552da66128b450dd62da2612c77f0efa17945d6490991fa1f2c4848a7a975f14845d74b4587c22d12611c4e909ca19aa60fcc1f1843177c377877a983f2dbc60ec77b0efa17845a24c1b89de019c2f086f2983313ac23c4c1789d611fa60ac05900b6026c37987329823303437786f11821304e60686ed0dd6304654e8067181f0f843bf4c0d8ef61df41ef8a9c98170d840218112953b175c54e4c098a2214243984c0786ea06dc0934abd957a1d5a5a8c1b716a13016070857b02452a0e0ba84ef1505300e174843098032afc3a84bff858e1caa5fec90f170a1d42434c8db10d12d3e5a788329683008c01082ef16821d525fdc6bf0cd52fe64a586c1128d2fde59988ec97eb1f1c47a4bf38546019a5f8c3730ecd2c4e589867a97df2ccc2a94bed8f9624243ca4beb97ce1dca5f4c90b11f92f9e59688fc97cb1f2c45c868097c71c1c5674be1921622b25efcb0b0add2246478889097bb2a7c2b74bdb921622325eccaeb11592f5e3438bd59762251a5e9c5190c492f4639e8bcf84061a243364bcd8dda0f8c3be4bcb891a19ea5e4c63f0e912f1e10186890c7e1b4c3364b9b89ee2e6a5e2c36916c92f0e1b48b5096cf0c041e3832e8fd30da45b347bf80ea1efc3f44bc187720e3a5dfc8b9121621925dec7450d6d2eee39c854e97731c043c7481f8dce019a3e4c7c9103d2ede59688ac976b20c418e4bb3967a2b9a5d8c02500462c8a5d7c6e70e652eb63758a82975729d441a4b13962623025d4ca7511092e9e316867a974b12345d1c62d0d012e865bf893e973f0b3c0444b9d8be21bf43ca4b9b89f21e3a5ccc85307892e5e1b68766972b24044194b938d1a1d925c8c867171f24044574b8d950a205a5c5c8f5171322ac3fd4b0996122b4a5c3c6f70d092e163e188ee8fff23e43ff4b838f2614143c847e180ea04e43f0880191f620025c0c56f0a061e3a5bfc02500422dca5bec70d16f7147c3974b798c022b025bbc6870ec52dd623b806696e714942a7481b8f8a206a5b8c73b1062242c46e4b6f8de2019a5b6c8330f82206411b4b6b85d210d25b4c5e30ef52d9e174842e96cb0ba421b4b638eee2d864768b5f920223fa580c02500422c025aeca8510612d6e2038a7c96b31f0445d4b5787a61df25aac34916a72bf441e4b5185d210e25a5c53716952d3e3e08b4d91da1d525a5c5c70b5520ee3e4883a96930ddc5934b4786ee1d925a2c3df00cd2d0e3ab8b4191da2404419831c967f1f1c4444b3d8a9e2cee45988db110d2ce64448b37915620e259ac867166724044414b31955620da597c8eb165b242c4844b2b95d623aa594cabf0ead2c9e1748254964b122c33d4b238c5a1962590c86911b623ca58fc9090f9623ac3aa4b1d8f96212258dc6e50ef92c661788b178046008418e4b1591ea2c4e24e8b118f8e21aa587c6db0ef92c36248856f0a0a19ea585c891161323c44874b0786da1d92582c6350e752c0e29685eb092215ba580c5270a9d2bfe479875695fb1f2c57dc8eb0ead2be63ab8af7957a20ca415c0750fbe1ec441582d895eb0f7421c4af387ba1df2413c8d7104d2bc617883b906312bbe3d4875295db0bbc1aa821b063a1a044188aeb921622e2574c4eb00cd2b9e234865895cb18b432b4ae38e962b862bf876695bf11dc2ac833507b60f640334add8a4e1cea564c4e115912b6e337866d09da1ba40334ad98cde19b4276847895af09e435e4ad5910622bc2a786590176077c19a4ad38f521e42568c62f0d821a7a462c90b11892b3e3a5879e959b138c14d80669597242c40b4ac989c61dea563c747073a16aa562c26907592b0e376877c95831c343cf4abf915e2af648088ec957703fc07e8ab295730d2433e8ab790862ad646d88be9567087410f8a7994f2001a558c0bb0a992abe0ef8670955b05342d54aab8f8a22ca554c0f906952a9e10d8348954b15c42a68a9f953e2232551c3ab0e821e82550c7c110660c6a54fc7cb11012a3600381ed15192a762ea806695371adc35e82a709c6019a54cc7070d6d1f563f087b580aa1ed43ea4a978f62030c54ac7af000d2a4e32284c30d752a460658a8f800e2a3602a87af11f21f4a545c8f90f5d2a261a48a8791d62a16485883c95032a043ef4a838dda019a540c8f910f51b8e3e5848d117219ea370c6e30dc2019a53fc4c10c0a16a253ec301078e0eaa53dc3f90f2129e603a87b311f61f8253bc7e100e929d63e1890294e7237448588ea94e3114c22786b494df03842b14a6d81c20cca535c2030cdd29a65338a6906ba080c4f34a6986a60cbc533c35913f5) (q (ReplayFast.packedGroup 6 0x22545fa8756994f325c4404ca58f9622342b84c9999320c6a651c09b01321c1c36a872e994312344d64c9f8b66189264ec5fd0c49326e292854a99332f6c4184c978f9622343e1c0f90ae11b8e37a879e8aaf1b8c456405981a226f431780bb00b226642ab89b1135a14942348bb28aaf02ec3e189c50c5e15f40708557138226843e288ed0f8222bc32b8c8d8d7e1dea60ac6f50e5d1f161ac87568f8718bc36087c30af626c23e1c9ad0a4a29d202cc0d10c961f0c3e28059191a30544e04c9586e21d92649c5250a9932463978c8f8dea2f2a60ac099012e26a421c8761182932364de862f0132025c4d48657087222bc1a98abc8fa70154255886f0fa531b660086568c932afc32b40598c9604243e18c6d0c9227044de862f00f2016402b89250efe155c4d880ed01ce005418280b104fa0ebc4d282f706be1494539c73b14e61d5a324c057124a1d2c3bf855701da039c00a801701660c143244c6d937a1f1431787c318da26d4644c5cb0efd31b604d809700f601dc2c18c6d0aae18243124c6d817626c42938a751359318e317865698b3131c2d847c58f861afc4de86c10efa27123e1c9bd0f861b044e28c590f8a27041d980bb01a226841b28af90641309e47687568f871f144e083b3017603444de862f0f8626841b28c2706411f0e1d989bd0c5e0ca432b88b10f86240c62c8c63138a16cc3bc4a75987e11a459e47c58212192c04d809900ae249453a87c50d7e1ccc3bd875b0aae03b40738325002a005c05986498c921d223e2c0d1137a18bc3e28657115a1f2c45c89ad091a1a04346821b13391f164d680d1137a18bc32b88ad11661f2c3e288b9106e31b43b2874b1392321e2468c718dee19ea636c3b301760d4c1948321134129d605d80d1137a18bc4e286c10af226b44d8852508d22cf432d40d1935219fc4e080d106ee0db44ce81eb134103460ef867f138229d44ce81eb1342192c04c809700b6016421c83dd0de60342633c0f905ee0d2a068c99d01a21f0445d89bd0c5e026c04c872f186f1bd456ac21b0cf929d604c80950d1a095a3e3ca75116119fe06887c111da22ec4d4867f1896026404b875708720f741ac89a08f631bdc33e467f83be26f4317864b00b60164379815d133a026c04c80950eae0d4c12682110e5e1bd433e415d86ba1d5a068c9bd0c5e22bc46f88ff0cfe26740f589a115aa31b406883b3065226a41ee83c7138a26943608c690caa1de42918c8681a319fc4ce8c6d03d626840688c891331034661b89c10cfe267463683530eae23d43e387fb11d61f2c41e8ad50a8207ac4d081e311be077c4de862f12ba2484646833505da319c297853101f20d340038c71045a1ebc08887b102ba0342646cc37138219fc4ce8c6d06a61d5c47a87c70ff602ec07c8c709917119c32a4c778a5e2a52638c353021e010c4d64c6d95aa30dc4e0867f133a07ac4d081df18da26641b3875711d623d43e587c7107a1fec638832f066e0bb405d80f9069a08b40874c718cfe267447f89bd076631c463b89c519031b043bc4c7783d6316a638c3b30cfe26740f589a1186e270447f85b318b2318a636c097012a01dc4b080e10666047c182810698c7192c4de809b0132025c02d8059138a1bcc64287a91352272431284370f3a1cba56ac67f133a07ac4d088df1106077c4de89b115aa318c63b4ad5937a220c46f867f133a07a40f181eb134222bc4d88c790c5e149463381df12ba2484045807b00b6015c4928c81138a31b44cc8c710b66322c19a8ad501ce118c00b809d016602c400384c70f5e1ec43e980550b7216bc4da4c7198f231c42a6846318e5322e4de88af0cfe26740f589a1190231644e24c81936218bc6404c6d823a31b419a4c8986d626a2640c6c11901321e2d9845b0ac9321636087749907086c3404c81987e26b263fc5290a562a3a63cc62f0d8611ac32a4c718c5e19542a9854b0d8631fa61bc67f133a07ac4d088df115e220c0ef8c71186e31e263fc52918e531e64de8c7718f226c263ec11118f720f448587f698f326f431786550d7e1b044e2877b0ba2155c4da83330a5a319a63bc62f0a4a319c2a78c7581760cca61bc9bd0c5e1d8461b865498e331c44d64c7392ba248404580bf018e2a3a638c4690af226c2637c36d135131b61e98c69134931ae2e8877a98d30bdc39d4c6785da1cea61bc09b013230da632c573092e043a3d9c8fb0f651f563ea807498c711a44d64c6181f215ca068c7f101a1317e07c834c98bb0bbc1a54c578d4a1a8426784aa8cff077c4de862f0136026404a867f0d7e1b043978733138a1bd434689c10efa315c12682110cfa22e43e588eb0eae0d6462dc9a118b30f744d44c57938226b4317835318ab1d5c628c6e311d52dce062831a94db03245b9467f915e077c4de862f0132025432a89ad08d226c433f89c118a20d4c126835300f22584113835906be075c4d08a6d133131464de862f03be26b423489b10cfe270404c80950eae23ac3e588b918a209341088c5298a326f431781df135a11a44d8867f13821d5c47587cb1172223441e845f0c96026c04c805b00b22f2c37a872f0de63144629c48d0d01314637c81df18aa0fcc629836906ea26844cc82ef18a20d2a62ac6790dee272437c86f512ba248404587a50bd22aec2ba4c5380f201dc1f9841118a6) (ReplayFast.packedGroup 6 0xa40168562967707ac2348b3a9a731a1c3394d3792ea022256ec46915ba195455588e29a6b139c3bd4d3386aa2cc60f58b3119bd34c64c680889a5f16ac2d68455098d34b60b685ae995731a465587c296b3123439d8b590cf51f7e47c87de96632cc418c4d2b889e131a694c67b17b21952693c02902ee2eb2692c73b195615ba691c029005a1592690c5cb00ad347e17883189677152c59d86589a3b342c2b74d1b956e0d22441c0570b96015c2e3888298e71d2c3b148b98d821dca441c9c50c16026c04b85b31362189c2bf8999135a149424688b91372026c04c86870e661cc435f86d30dea26f431a88831202223c6304883910623fc46388df0a9615343bc86a10e76119422e81c9050e31ca45cc09b013218b4234854b1102220c48589011172219c33d849d0dea010c4ce868d0e6132e6485888d0ae522164788884916323c44584c2f985e2442435ccb910d534660f58aec99b718b466d4c3398661dca68bc6350dee2b5268ac3351341344e47788f1121e1e42423c859108d344635983b09a1f02dc0a74d0d8dea1ada685cab511252bf657e88b89a132cbc3c74d0786161d2267fccc30f1d33f637a8790997b0c045e44caf8da61ad2651c52d187132863a88c6797ee152a59bc3050e91015e02b860b15eb026c04b8626934b1b9404d80990d0e1cca444cbfd0f1d0c3e4448b370635016e22d854a80af0c3c4e0805b00ae15e42f3857f133226c44da852d0b6626944e485ed195e268457a89a8934b0c3c4e0857f1332016c02b85790bce26c430585b30e961e8c1f989a915ea26841ab89a495eb026404b836d15e9269607c80c905de324c1a58a8511010c3e4da805700b616cc65085ed139233f418785e691670d1c341430f93622694187467f86962aec1a4430f81360264651872f137a1afc3728635137219fc32b88ad115e22cc485890111b62374476888715ba1d5c649830f197926964d8852d012e02544d289ad1a0e0d4c63388bb117e123448088db1106224c6498cff0ae5341e4d6875711e6236c45f8c668fc71f8c03a49a5936214b44cc89a906be026404b8cbf0eae268447583dd121610d441e89a499fb26d465085ed1392182c2bd85db135a266467e89a90eae23cc47588db121622fc41e89a50f4a319e37a8849179526961f9840718ce2692682c0f91a0712342b94d0196c21d4265eccbd134133fe05d80ef023d32866508359134232f467ec05700b6179c2bd835f133132864da852d0eae23ac485888d194215ba675c48d189f15bc4498c2f91b622fc33d4be9802e053462c4a8b8a5a1f0a3e5c3b30eed1f061dc87768d3b03e410d834c8c1733ac4e28cfd0c1617a42d98a8b138226a42e389b50a5a1a7461787cb0a5a1f045f44c2f86a62bea5f4c89911ba163c39d812b05de0bdc4d08b5b13491f061a9884917ea1f02424c7070c6a26f23e0c3530136026439786bf0eae1f0c47689990f820dac47f8c2f13411a762f4809b0132025c21b843907e61e7420383b30e5e269435f82f70ef223f43e58849113223741c6858d0e76096434e84a30c561af44de4a8b99d6271467e860b0b66026c04c80970e962a2c3b387650afa26644d4843708721a34343879d080e0ecc4ce89b90e5e26941ad821b0c5a1afc17b8be8951733f43a58ceb138a16cc04d8099012e0d4c545876113520ddc1b687330e6226744d086bf0f3a1c1c1778435137a0ecc10d863517d31de45f48c4e99d7176c3054a8b8ec60d4c67e89a906ee2e5c1bc8687133a26844cc89ad13720bbc10d80430c5a07ac6758236900f001c545880695971cec11b8acb11b933f6305807b00ee171c3044cfb8c5a320a67ccaeb11f933de18083aa99eb03840944cf397ce1dda678cbe70f1d33be31a867a99db0bbc18c4ceb9596313a674c12b0b1d339e1f987a099c302ec6704c4f907a22e41a4867d07e6313a672c0db0669338e1bf80e10709338622d856299bf07ac5724be197c220f266ec75711d61f2c45c8ad499b707ac32c4cd98d5e0ec266bc8eb0ea1335637b878e99a71bd43c74cd18d7e1952667c54b15d62202666c0c90639332e3e588dd05de1cea664c21b0e7619f45accb5911bd331e1a48cc5921e210647888409987243c45ec8f1117933060f5831916622b9a65fc0c9186a1d5a65ec099012e0d4c57a89a89977225465cc8ab108932de634834911be240441f4cab911e240446f4aa58a4a1234234856f153e152a305c60b136232ac4e08aa50a4a17a42d98cb713320d7c3ab8c97992e23aa65bc097012a049c0908353017632d66498abd957a220a658c75517ee324a655c9b1012a2a9404b8cb1024e26643b385250bd216cc04c809700f201dc3a0874b0f8622343e588811926032465589a1135210dc1e38418996326c42f485b3196232dc4cc4bdd97ba324a658cc6f13421494657c0c9194e324a552c0ef136214942f485b3012e025465889a1154a27042b88caf111a02ec06487cb133223ac65a4aa5936216cc2f48cb1134203bc2928cb9133203245524cb9812e025403b8961020e02bc0948cb786f226a2658c097012a01dc4b08cb1196e27040828373025132de0778525012e025403b89610ae222343e588eb020a32d6625812899670d9c3ab4cb181de02ec657c525154932b65ed88ea995702ec0648331134132a629287c297eb))) (q (q (ReplayFast.packedGroup 6 0x1ee400347b78f6e001a56bc64715ad35be3178adc95bf00b456f4d298c5a34a255dc03315752ace01a8ab29507025c5414cbf86ca32fa5f4c53f17d11ebe01187ae9a9f18b46a74b878c6a2e1a5a3c68b168d2d061ac8b4085b3024416c41a7811e069a067c021019d07be01181ee83e3008c0f8446f804a11ba236c02508d9011e00f8046808b007c022451b8126146a024c01f0091033601080cc9a570db45b34c1986d235ba60bc02d1831124e0168c16807f00fc2494495807e125223ec02d08f9013601c804c81cb00a407240e9805203a2073c02901cd03ae01480ea85d7026417541b9812e06e2025c0390095040601d8100820b00ec08241038076040a112c03d0449041e01d810688f300b423c40ed805203b2107c02b041d088e01e8222844f00f4113447f805a11fa23dc02d08f512060168480841b00ac106420980560822105c02b0415081e0158206986300a46c04b0589be34aa1f5c02d07d51ebe31686370c72001c0f887af11f2204241ec06507e1111e4d88941088e100c2038a47107a2c1452283cd18612c16174897d136225043d48a4306ee2c1241ec447136225046db841b107a2914618c77f0efa17845d6483d888e101c5238db9148636dc1b489ff06ea27541a9897d1362100c202808909e60fcc28f883d16132c246184db79b7236dc5214dbd898216a26dcc44712fa26c4201894106ee0ba4582c68d0ed215fc025825504ae073c11348ef836e18a246fc6250c3e06dc2c048af9202237c582483d85de0ba44d7893f12f61bd4398872f0ea628bc34486bf11da23bc4758a3f120223c4485862d115e243c41e86550f260d241a5845f031603c45594db79b7a25f44d8844708061014044851f05d2101c52383f31b6e36e468987529b7b0d641af89ff13aa36ee1e381b7178536e64d889410dea1bdc3978d71148136de1e581b5087136ce1bb8b929b631b543be4da1836210e26c7c5150a161cc26bcc72d0a1a1cca46dc3571551232e46d88ca906720cc3aa483591e220d25aec5ed1479231e48088c691ff05a421948bf8e961e82446c26905a920ce6bc88ec8ff7066c1d54447936225045ae8a43111a111c3d48a4505d2363a223c9b112820ba46db8db316ba290c419837513aa0da44ff8c4511de23c448788ed120223fc44689b112821e3c2f4844707660f2c21483c90eee019c2d985858a421892223ca2f16ba290c446883306a60dd44ea836913fe0ba46d98c4511de23c4487879108021e3c47a88ab0ff623cc46d88bf11da240446f88c711fe0bbc4be89b1128210d40d281b5035e111c6dc86bf0ee626c44a08db10b0a2902223c2ef12fa26bc49f897b136236ec5208635160a19f433d8447068e122c55980bd021916162d985e90c6a2c1434f85230b0a128c6d04dbb8e161c240444db98e5e1cb4290851f048e019c0448269055136ce17489b1128236cc6dbcd8f14892a0e3be8a830efd36ce37a82e916ba290c419837513aa0da44ff8c4511da240447f89b1128236cc1d983cb07921dd40338db58d7e14843974db38dea0ba444689b1128210d40da86f7148236c66b8872f177a148413880669ae31b5c36c8066906722345ae8a4312fa26c44a082e9086210dc1d983c7079a0f2c1e481b713fe2914033804b05de0d64577852111da23cc48088db11fe20cc45f8775063235c435f81df0d121cbc1268a3f0dea0844327867c9b1305943bb47df8fbe01d2446cb5d148628bc5238d8906a60dd41b489d513fe03e4177888d0ead36265ae8a43145e291c1748431086e0f1c0db89ff13aa0bbc1ac875701f222366c488f311d6236c48588bf111a35926d7c29b04f935962468d6499df12346774dad8bd21e926d5c291063136a61e087769b4f0afc15e8348818b03141e0831a9b4b059418d4da38e720d326d0c5a914791f6e02a88a70fb5367e2f6852d0add367639a86549b371d1c1d54b5d92fa26c44a083770d1a0ba4218843707660f1c4ff81b713aa012c07c835716b9366630e87329b2f1cb427487309b2b1a341bb874b0ec9364e0ca84369b230bbc07c8357069a32ec2ba4d8f879a1df41e68bad1b1b06d421a4d8b8c5a28fa3d9c7b3000d362637a87a50bd203e43ab88eb121620f4446834d0cf215d25decbbd0751218647488609b0f0ac415783489b0b02ec18d4d71886235c412b485f91f6217a6c1c3cd0ef93606058816b01d535fe0eb81d5075135f63a2863f0c8609f41d44b5d85de095c12a81df04220c645ae834c9af703e44ea4d79920223fc3ba4d77852e0ea26bac21d0c7219f2540ca8100e935ce13c83a89ae30ecc0ef83189adf080c5b34d6d835e052c0d14d659aca19ea6b5c68b0ec935a61d987749acf14b451e4d658e6a15ca6b1c90f0f1d35861d883a902da2a6a40fc6e9103d357e17b83f9071d357629b85d10efe309420ac5a9054e05b456480668827105404184129ab712343a88cad0ae9356620085f70f25355e166827c9aab2bdc18c4d538bca178c0334d518bbe178403343e780c601941f34d4f8ea62cac3404d4d86660cbc0bb80e695b32b646a5c02d0cdd30ae3168c2a9a931a3464a4d4791be1cea55cc635157135160fb866c9a87086c55c4c69921623746344b1380862c4a5c8cb910939350610d8d1b0cf52e7e01e8b9e9a7f1c3c20687a09a7b0b7c38787309a77) (ReplayFast.packedGroup 6 0x22825a7cb4f06353afe1ab89ca9d7b00444554ebb802223a275cc09f0a6215c275bc69904c5007e010801f01f2043a75aca430a6e1582759c4a113553ac668f8e2b1d5f07845474ead88ea1572755c80502713aa65ca8d850ac13a9e29580c30a993a9655a87ee998318b46604b818bea2e02751c5030add2f7e2fa8bdf17713a863658a8e88c31f7c2308a769d3f18bc5024e9d8efe1df43788a9c9d3718b45734461989a11843d94e998c6618c43d94e978a5214ac3d94e9588b619ba739c63f0cd9303673986e118193a4e1878c929d23202c45686569d1b3a345144e8f88d2153a746c9c112a2304a745c4690a961cd45734e8985660af41194e8788862252742c75511da2ccc61a85531c9211ac6264e838a56030c61a44618a5211842a54e81970a213273fc523101539f6061854e9cf711a432e4e798d0e252273bc0c91ceb11a42a94e738bae303a738c6e5129139be294863b101939b6323826f0d6d39ae29285709cd314944064e6785e20edc065831a9ccb004c007803c9cc7010c11c4e618da619c272fc63f0dbe19c272ec0430941390e0f5862d19be1c0c7214e5b83d619723f0c2b90fc110563bf877b082a16aa6aec6e10ef934b62e8877f0ef60a9c29b8d231aba34b436d86ef00ce05b40bb85af0aca39662878b049a5b17443bf877b054e14dc6918d5d1a5a05dc0338ac90b5e02c46e24d2d854e14dc2e88d230aca13b423d8067089e34b261acc350ea9395e2da8df09cab18d44054e5388b6153a728c3631c570bc47154e4f863a393639a85470cb1392e0f081e718fd3926294852b1529391e29a87b69c8b0fe410d8de29c87196453b84d90f69390635f877c9c7f1b4402a88d2839b097c10981cc9c7b07ac670cb8f172a1964670831c9c7702ec2b14e3991d62cb471bc6f714f538d631d8e338a662252718c219042a29e2717c6f71a1334243a94e2d8cde19ac15282069c570ed40f383189c5312b4713c86f189938961bc8a2c9c4715f470e4e218d0e19b270fc3f9154d38761bc87689c370fe41a54e198a7211d422c4e178eaa37d66fa88ea9c2b18d45294e1387fa0fec3ea4e1186c61d52707c90f05ee2032706c135151d382e2be8dfc9c13136c6264c1d8daa1dea2f2cdf70bca178c3708c1c9c0f0bbc44a49b5936a004c0078011113d3816316880a9c07211c1a44e0185ee22526ffc2f1112937f61bc87669bf71d2c3d14801900204da6fcc6c5120137de3bd877f07c21b826facb2d1b7137ce44a890c9be311ac2a54def8ea223b46f6c62d112920064008a769bd7279c1b189fa9bd3243c5c28de78eaa37961ae835913c5378e17b83489bc309ac35c4ddf84f235826eec0e307b60cc26edc0f90ae937661af835d1395375e1b380430475375640f806708ee19c26e9c2cd05a207726e8c2791ae21ada6e7cd710d693736043850f1b971af448e827a8f6318d43d84dc99b7228326e1cdc31b8f297c3608a589b8b066c0a74dc394be36fc52c405980b226e26e0c62d0d8219526dfc62f0ca9352e0158d4a9b730fe43c94cfb94b233ec4fb4db7805600a41994d818c8e0c0c3a44d478a7219143a44995833e041a4c8c331066e0c0c104404d812a01324c6c00900160c2a4c4c0f913ad26162b181790ab92606182853b0e9125f614a86b692c30054182896092f3018c0a74975805600a419b4971912a1a044b6c56d069925a6338891983a224624b2c1eb15e1258606d895f86660cc4151820892ab14dc26184bb0b3211ec2ae49458986116248ec6b505361af248cc297040d242e538863f08ee131435a490183d22b9247dc8830ef5006e4a0801a91f324e447c48f192aa23c2474c95111d1239e4ac88e691cb253447248e3927a238a470c93111c1237649488dc91af252446b48ab925a22aa453c935114d227e4a2889e81132494044489b924a226a44cc923113100e60138038805f246c0174857803a215a026c0270099012e013804a808f02340234045811a0112024c08d0091011e0188046808b00c4022404980620122044c91d0111004e009808880230044044400f801e022200dc97d003523e64ba801a91e3264400d48e9931a006a473c995003523964c4801a91c725e400d48e192da006a46ec9650035235e4c2801a915725a400d48a792e2006a44fc9810035226e4b0801a9133257c00d407f80fe006a03ec07d003500f601e801a807300e400d402f805e006a42bc91900350206040801a807700ec00d405590ae0152003c857000d01d645380748f77229c3dd4875914e21d23ecc8d70fb11ef646b87bc8f73235c3dc47b791d21eda409c8e910251fce47487f28fa323a43e8487191f621c2411c8fb1045208647c8820901b23c440648959202351a225c9010895073648081cc815b240405648799202226a425c9011095202e485880a8a0f242c28347ed92161fb23f3c90b0fcd216648588988fd721643f547e590b21f92428c85910a11ff642c87fc8fbb22ac3ee485d9156227a42dc8ab11291cee473873a901f239439d480d91c21cea405c8dd0e751fbe471873a8a0f21e4283444b90ba112a3f6c85b0895073640681cc8fd7203c0e647e790160732056c7eb01591f963f780ac8fbb1fb405640758fce01d23ecc7e500e901563ee80548faf1f5c02a47bd8fb20152003c7bd000d1eee3dd80068f73)) (q (ReplayFast.packedGroup 6 0x348c62689410ffe16dc0c18e6a9f7f1d047df87a30f3e1c3c3868089081624e27dfcfb90052009c00485e9132a3ef449481250c26047a7d5c70f1f553ef6006800b0012017447482ed0e8e00b401480f906be0d2c422885b0f8639ac7ddc52d0036227c2e385649f730c0449a800d001600243a08029004e0fcc1fc89590f421e8c387870d0e0e17a4044894d0c0e06540cf8635113e047c2968cab11b93ede724881103dd3ece316821b1bc620fc4218b8f103621a455a86550472128433e86bf1f630b5c28c8c149f5f18c43198a949f4707ac78f4fa197de22ea185c30b0ef93c7e2348ae7063a1cd478f4f9d843608ca73cc6310c662a3a605c2e904ad01763a082ed001a002c004805d1f6225042928e7911c23e7446e80c91f4625246058765127a11a42a7888b11f220ec1bb8fb30639302e064800d00160024346893d115607ac18e848d008603242928837106220e44348bdb167e2e2424f8c390a9a302c28c85e90b6606943124f9d9f5e3e72660c687198225227cec57f0e821d9a73ccf9d0052009c73c89290afe3e841b98f4c9f631d1c2bc8d3a9cf33ec43a082ed0eca1d9c2bc8941127a39e4292862d091a3ed64078ae190b6318202ec009001600347ce874100be01741a98ae112620c044ba83ed172e15fc46e835b1a9224b2570c3530e820d5c57089289f3b3ed47ce4c998a4a032464c87c29f6b0034005800911c6176c4a08fa3129216cc7da85e915493ed62d985db12820024006800b0b96227c7d189490e821494234854b11022bac316848d154a19ec2f686f50f3e25627d9c1eb11553ec61b689389f5f0de449c4fad843622aa7d5c70d01113ea62468d409f4f101c3d14fa58d0203dc7184fa38e8a00b401586870cdd3306006800b00121a344558cc112793e8602f805d06020dcc1f689749f3f11ac2318a8e9f3b24e4696c30b0efd318e28785ae8617002c00483dd079a0c2a492c925001a002c00480f90696211442d87c31cd614b400d8d2d113d1b7e0f68c628dbb1b7c36e80669f37086c31b834d01fa1eda7ccc3731f2f03841984f9580c601843794f9383be0ecc19a4f918ae63e3e68586809f1b12340218681177f2efc24f43e5891e124453c43e387c60f940334ae98efa1dec1f183e515d12fce3be877b0cda05ec5f94f8b91761a027c3c3d507ae3e1a7c4c8470e753e1e6a9806709da1dea712c1450b5d21ae51d8a2d091a389422d82ef06a60de41bb89e113ee03e410d8043069a21ac24e4f858a4a0324187854e9eeb14b44064e259c4a3dd27c1c0f913c13e060b783ae9eff0d2c7bccaa1107d3dd639f875f13c23dd407c82ef06a63de44188a85069a086c4fb8f7d86ee28b27bdc74107560ec414c83f09ef30bbc3ae873d06a60c740ef866f145a29641bb81eb13ed3dde1d5829907613dd605d80c90ac6291a7b9c2b5038a09827b8ccf7075e0b2c6d74f6f840619b27b6c8b1106a3dae32b8f698e6e0c627b3c5371e46171c76a85ab12aa16ba7b2c19503713c6e78d86549c5321e444a858f0b26112434b85f1099e38a2546c1e515193d8e1df86cd0ee93d8631982f311293d7e01b87b51ead3d7607a8ab29eb70ee42db8b3986362ce42a64f5986d62d9a7abc501031a29da7aac34b05760d327a9c52f090a15ca7a8c0bd05ea0c6a5bac5610ac605ec5ba4f4f8cce19a42784dcb8e8a372a01dc011002600ea7a6c1b702513d2e2f88bb89e93077c5784f47805200b42b34f458bda30e2759c093011a3aca7a1cb1b12912ed64058bb49e8314843144f3f8dca1dea79ec2e708693cee293858e9e731bd46844c4585ce1cba57bc0c9188a2bdc18d4f37837e0a141314f35838607c2799c5250ae232b43aa4f2f909a243c7974f31838a08ca797c38d0d2a1e42483c851120d3cb62a78f2b967e203a794c1b70c453c9e29289ea9e4b113423d4f238a6e171c2b04e8f81923a3a790c5d908f53c7e59c854e9e3b20240d348fb95ea1b6c47d4f138af21d9a6fbcdf70bc23c4a78dcaab0fdd3c660f5823696df032460546ef8dde2dba60fc46509312bd660f863f0db600ac01686708c17182c57a4f17805200b44a085db0acd182e04b809b0c1618a278ac62f10153c4e6fb8d5d07be3542788c5db0efd3c3e01b80330ae53c363e68046855f08ec11b82af05b13c2e28c8628983f2c3c1f08c1e9e1306bc21a4f079736140424f4f05891a3c0e33d87350add3c061de877685670acc15e82389dff0a443ba4efd87761dd277dc6c90ee93be631c82150cf93bde2278ef589be11ea774cee909313bce293854a9de318ec3db4eef890a3bba158c2b104713ade0e58eb697572eac3e04c2d86c230b2617c701091630bc5dc4eef8a5e15ba776cb2d1dd733545134ee997b62192773c5250add3b961b08b731c561ed276bced70b513b8e369866a9dc319c476fc9190d753b7652d862f14a93b6e32387489db3010c24e4ed7833616ba76ac16b01620392769c16b0ac936961788da48fc30bc418d838f071a030c0c387e09da31b6c3c04da5876e36925b9c2f1076e2dca767c3bb0eea0a241c64ecd87fa0fec53b4ecb8d9a240270dc2f71c353b2610d8a8915dd3b1e4d0800f002600444704ec58c6e1eda2c3c8ed11d6212c596838f0b0e1e4a0c1c183014e04e2761c48d093d3b0624688a184361a0a2e1c5c30f7a) (ReplayFast.packedGroup 6 0x1e443c783ff1ebe2e9a185c2770d6d011e023893880bb0bb45394047808e0d4c006800b00120174474874105da0c2c4ac85470e1e1c343838089129a18d420587a30c0e227c4c6c52d14e5151e3a0800d001600243cf87a10bd20fcc4c6836b1f7a2372185c04706a60034005800900ba23a417687470e8a248c48d802d003a00ac1858d23128230f447887a90eaa23b44758b3316be2e547df86711292151c496836906ea238446e8f630192031418e8ea103ca16fc742454792920034005800900ba23a43d483530eaa23ac54288ed172a2ccc5c782ed0a8e202c7e38d930b8216fc319863106a60bb4491891b003a1dc4366864f0c9a313418c854f152a24c405f836b12513f1e5af8fc30ee5151e006800b0012017447487a90eaa23ac54288ed172a2d7c5998b8f05da248c48d801d1f921dcc3bb86cd0d963f1c3298547063a24c41808935077a0fe474282131bc53f1e39a8923123600742a9865902c63f1a7e4c7351246246c00e85bf0b82150c32a86590d9a3f1e0f18c7e9f7f0034005800900ba23a447887a906a61d544758b2d11e62ad447682ed0e8a248c48d802d003a00ac7df89490cde1b4c344894d11561ec431a86f70cf6086410a889515a61e3c74b8f569f7f0034005800900ba23a447887a906a61afc419875511da2d7c3b981670b7e23ac5428b9516662e3c1768ea11b2622aa750c3531246246c006800b003a00241b4837511c223747b180c9189a0c740f28e49101619442a74d9385da360c49883011c8a24d26c1ce5b03d634b62a4831c987b34b4185c00d0016002402e88e905da30f43d488f10bb6172c4a0889f0a4e360c4a6830b0d7e1b944a4862f101622b47504d838daa0c2a61ec5b3001a002c004804706a60bb4491891b003a360c47688eb171e2ccc5af8c3d1282364c4a48fbf11e21dcc3bb82930d963f0c7e386530aa6058c18b8c4d126239241b481e311553f1e004800d00161cd47e2cae711c53f0e59988950c9a152a7dfc04706a6360c4758c3d12820c2c2d98353001a002c0048d8311da2d7c6c98949171e1afc36a894d0c5e3a8661f88e29b271d14016800d0016002401586710d7e1b943b988f09b070034005800900ba1d544744c3d801a002c0048c3d0bb623c261ecb2d0b660034005800900ba23a402383530e8a00b4015875511da2d7c3b986bf0ce2252436088e51b06364c61e878e9b2721643a286f50f1a1ad425185b3001a002c00485c7113e14b42c64d83801a002c0048793187b171c4bac5ed113d011e006800b0012017447487470e8a00b4014802b12ea2384023801b1a7615942d98d8312b223e461e88f10f521d4447688eb16be2cb43b987770f821afc1d988a70ce2252436088e51b260fcc1d08d0d15a5364e30c8432987b002c0068009008e30f400d4d8392ea360c4c689389b0700a4004800d00160174474897511c21d0417680270f421e8c387870d0e0e02244a68635032a181c0cf889f023e14b446e880b06ca2bea023c9750e8224e402389591b0626343d087a30e1e1c3438d8d9301112636203898c9b0724e41858d830e8a00b40158671129224e40058009001a25d4470805d11d223c41ac800d0016002402e88e905da248c48d8027003a00ac3ab88ed11e62e3c5ca8ab506320c6c0f581e503da030c065892d05d2093449e821108d218b43408655090e3a826c1c04712b224e40058009001a25d4470874107661df447883b9114e101c69f87a10f4610cc38681950111011e006800b00120174474897511c20bb43a2802d0056011c3d488f11b0622ac1b18fbf0ce21df44a483b303d63f0657c83189f7f0034005800900ba23a435f86d5129a39c41b181eb0c5e3ee659486569b070034005800900ba23a402387a911e224e44ba88e10e8a017c013802b05d2302c1268689127a08444a484690c5a3ee43ab88ed11e62e3c55a86550f6219f435f88e50dea1adc6c182c904f53ee6006800b001201741ac88e89a9706dc21b4047801a002c004805d11d225d447083590016002400689391f7223cc55a88ed171e1d14013802b1a96011c34482e91292093449e821108d218b43d8867d0caa239437a86bf0d6e0b24113404780160024006897511c23ee44768b9516be0bb43a2802d005622ac02383b3063207ac4a486710d7e1b943ba88f0808f24e40058009001a25d44708fb911da23cc40d8d4b1156011c21883f311d62a141768aa6808f2e545af8b33171e0034005800905da1d14491891b005a007401582d70e4a19c44a481eb06320c7411d83b30192030c0658e4d0efa23c47b188951ec218c474c8a950f9e313402385bf1d15352e0058009001a25d447089391f7223ac54288f3103623b45ca82ed0e8a352c4a48c0b115607ac18c83b31f7e0b5c119800d001600247d64fbf801a002c0048c0b11560bb421883f3154d302e013802b18153ee6006800b001201743a888e88c9307ac324875292eb25d449c4c3d8e8e00b401485db0ac925d67dc8fbf12b23f04006800b00120174474897507660c0449a83dd11e21ea461e800d0016002402e88e90f521d1c5af884b0eee357c2d9812b1a4616ac4a085b7113d3f061808935001a002c004805d11d225d41d982ed0e8e248c00e85e912720f7447887a91b72243c486889116be212c76787770eea357c2d9815b09b6)))) (q (q (ReplayFast.packedGroup 6 0x2a1459688f310d223b45ca8b5f16662e3c49e822905de248c48d8029004e00747b18e09128216fc2e084691d421ed473887cf125201140db84a1023e2e6c0778d591eaa29da704c93d0f520d643aa88eb150a23cc55a82ef001a002c004857b11ba03e41a5862d091a356c3c6867a8a8f24f42d987a906b20bbc006800b0012151c46e875511da2e3c5998b5f172a03141748e0912923d8c73f8e719246246c00e85bf01923c7c2348c4d03ca39242a74e0986b21d544758a8505de011c02f8027001600ac3448e090da6094435f821110660d241d983f307520b2413e4cf9880203d41a5454786ea3d3218bccad0ae502a647d87e1070e34ec4ac800d0016002417488e30f52009c01580a912921a2470482510d7e1b4c1088773129a33e43d840a98f520d641778923003a2bbc47688f311d62e3c5af8b9510d22ad45968a850eee1dcc7b183c10d7e1b2c3608c4d0f6a151c39785190c5a225418b831d03ca194c24c8923123600742458487152a02a41a58f551f790c5e3168821150a0bbc48d801d014a0c5c32c845f152a08743f38349056e0992704c02d0056300e344867291f70bbc3f0800d0016002447883cd11f623747888c89128203244a08009001a002c44f85270efe1df47e686d50dca22044a68f1512912d0e29b8564926b0f143de885491f70dd43f083cd004e002c01582e91806093420182268fc334ec49a87e111f62d0c4948959001a002c00488e911e23f4c47083591b6e2d4c0db800b001200347e988e106b20fe417b8923123600a4013801d06960d24077811f06ea24f44558213042e149407f80fd0eae23b44758895165a2f6c70487950ade140c2428a789c13248c48d800d0016007400485ed0bea227c53b85cb1d3239c43bd4db780120034005801b0af63c5a5a1c00d0016002447488f112b20fe417b835f1686006c2ed8d230a4614dc07c889f069617b4422885b0f852d0e4ac80090016003447888e906be3f4c47083f905ee00b401580c91b6e0d245a189490dca19cc3448fac9b6f20fc5998b951fa12d0e5a18923123600740de81ed0eae24f447684690c5a2e3c5998b950a9e154c32a8e671c92382247dc009001600343f088f11a7623ec4ac49258c5a349247dc00b001200347e988e1126a0fe417b8fe5198236dc47d857f124a237444f80f9019232241a583b31ef123ee0058009001a3f4c4708cc11fca3dfc46e80c911f6203c4058b3f10623f4618d83b31f9a1dfa47dc00b0012003431a88e511f618b44a44925926a0fe417b800d001600242bf88dd0bda24927bfc3791e9936de2928cc1801a002c004801b0af23c5a3f0c9351a761f844988cc11fa22542660cd3b0fc224c44ac8db70f520fe417b892312361d5447688eb170a2d7c4258b2d150a2b4c6dc8b8306960d246d3818b00ea20a43d482f707f23b3c0238029001a002c004802b06660cd41b483b311561dd41c682131e5e098a3f0c959001a002c0048fe519821f844744e7f9e8e006a3f0c7a907720fe417b892312360074419875511da23ac5af8b9510962cb43e08ecf15a636e45c185871b4a136c3f085c299833f941dc895907f20bdc006800b001233042bc857f1282237407c80c91efd33067f2895907f20bdc7f3800d001600241bb88ab06f223747f282f719820034005800911563f9418682f7005a1d8c39e80f91c5a0d2c4a4883f172a2592660c3b9005a00a4006800b00121a1c6608949003625942b1862d1cfe20c27f3c3b9005a00a4006800b00121da4660801b0ac61cfc3b34f4d8052009c7a64fe58052009c1a9835706b224a44a88fab8afe3d3269dcfab1fce34ea255c33308360cd221fc43f095534ee004800b001a34ec7d588bf11d236dc3ab88eb17b617a4006800b001217f47f24feb908e0d327f4c2e108693f9e204840b0c0202227f2c89f0a5a30e44714fab9a7600a4013800d001600240158fab11c20bbc3d283f30812102c56788e9020e36dc113875711d62a141a4834b043603e4496892906ea0934212811e95c32b844224fd98a4e3f627edc37915c53eee39f879e9f57011c014802b06660cd420d87a49a77011c014800d001600240158fab1f763f6c4748d3b126236dc199833506d20dac1e388ab11ba24d410d80f905ee1d5c7f1c8eb150a0d327f0c7bd10aa0f0a7efc6070b513f2e33d86830c6e2aea69dcfab1f76003400580091fb623a41ac840b0dea180c3d1873f0eae23ac5ed8fcb003634ec2bd88dd1a0a24f27e5c3590eae23cc55a8d7511d62f6c54288f5035e0bbc0bf892312360034005801d00123f2c46e810301f203240d18f550ae604ac3ee83e49f9700a4013893d091a15cc34180ef04363f2c08f4fdd8c061e8a7edc40b001a002c004874b0f4617a40cf81951fb623743e18893112e2ad442380f90e961bd4006800b00123f4447082ef06ae0d3410d892d168e2524316867b091a24f27edc029004e0de408f4fd981923d6a7e8c047005200ac7e84fd788161e8a7ddc523005a00a4006800b001214947dd4fd5901623aa7e9c047005200ac1ee83349b6f011c1a983591b6e24c27e8c36d06653f3e1e383a89f9b003400580090b66172c44f85270a993f2e1ba892c9f9313442698c9a9f7f059c0b18c929f7b100453b4e858e82101c6c9c5fd0f4530f61ff8da70f21151e491801d0dea) (q (ReplayFast.packedGroup 6 0x3f363bf877b07ae2eb27e2c52714e5322e3658c8a9f7b0ba43994fad94563e8e3d48a2c9f0f0094011865c9f0b249c4cb87da9eff24a417c87b69e9b015446986ce9e8f036c071815098c714dc6318c249e8726640088013001e2372492c2ef12492ba605980e8801300245744f1f80123e1a1f1c00907c500ee004803a8ddf002437746dd80121b726aec0091ab9179600485e497e700245f94b7580122dd220ac00908293a760048e9c981b00246064e65801239926eac0091ba937460048dd09bbf00246ef407f801201fa6e7c0091b9d01f6004807c81030024040403d801200f26a9c0091aa5207e004881e9aa300246a84d61801235826b8c0091ae135360048d4c9837002460d4bad80122eb25b4c00916d130460048c10968b00245a24c138012304a54ec00915392b360048acc95b7002456d40678012019a54dc00915351b8600486e0993b026c04b8c9c9e2f05ec0b783ac9e2b13b423d4eaf88f61592750c5ed0f1d3a6626f84c49137002444d8b6911f13a260b6814e9cff176c3bd4ac3852e09ea02ec3dd15860f7402e877e950705c421a405d80122a0c1b688e906d20d4c44d8c13113e0f746a9801b0a4e1df436a8bad0dca23940bc88d7041218bc02e83349ce305bc0a84a8391360f7454182e905ce1df40048bad0dca26440bc877e950700241ee8a83087135561ac82ef1aaa1d4a730c331066a0dc41044df7801237da546c46b08c62a3272dc1b90c4939362b985010ae1382657289011c11390610c8e890cf9246e2b8891b021938a60f48e0983c62a3a701c1e505e60c726dbc0f902192fde5fb854e9b0f14946c1c0c9167934ee346876897572eac5784bd38e32189259ec469167a2f4a691c0f70bde39aa660c48d08d23b62653c8ed171e2b9a4a6c043129931ee2f9879298cb1c1c3d04c0b8bea2ee24bac52d12e92f4e0f58fa30e6e2b9a5cdc6f70f2125d62f6857092b32e6c28d49518f9a01124a6c487093925262f687929283149444a493d8a4a15ca49cc5a90a2a1ad2498c113093e06945e9492d838e06f418c4009801224e2494c2fb0a56225227ac4f50a35248e22e8a8e9237069462448fb88c6152a403c5b30c3d1f962db87768fc3149c2db854c89131f5c224c81303e10c3e280867a8427086c70140a985a6105a02fc277081a0ec2023c1e71d5d00b62fa84890add00ae4758bdb11e621a42468c39093217a428c861e804f0644083401d819214947c2831b106220e45ed8b8918c900363b387630d1a0df2005c0c9061e310a004c00d001600240158d3b12b21f8401389511a56238400e88f1079a1dfc2d98cc1191202a444f88dd0053149c62185ed194d00760058009001a00ac3f0802712a234ac4708d3b12b2011c00d82ef123600b4014800d001600740048fe50af23dfc2b18f471e462374291873f0b66227c3b385ed06ee03e4455893d00861f0c4478897172a21e444a87fd108e03142c7858d021e044467c834d089202840d38213100d011e0058009001a00ac3f0802712a234ac4708d3b12b20bbc023894900be23741ab80c9127a1f9434588ab0086086c07c8861821e31ec1a647e58a820034005800900562b64315873d0c7e2d1c4a6852511561bdc664405f804e02a44a8404780160024006802b0fc2009c4a88d2b11c20bbc02388b71076017c455835503d60c740648929015315fc7bf404780160024006802b0fc2009c4a88d2b11c2011c496805f86ee1a3460540478c5a0034005800903d63f12013c7e1008e00a4015802712620f1c19a40278fc234ec4ac800d0016002402f88ab004e252405488f106b22bbc4798ab5005a003400580090056086c3d888e50c7e3982054c00d001600244558027079a3d0a013c35905de0e1c006800b001207ac01388f1079a02a4429875711da2e3c5ca831d0632058c1e282930dbe36c447240a986b20bbc004800b001a23c43ab88ed015207ac48d801d171e2e5472d8657063a110c3198a95017a030c6db892881530024005800d1c8223c2013c1eb06b20bbc1c38923003a1ea457788ed11e623ac47b8b8f16be2e5440d8b2d150a3d8c18e83190782151c3da8c4d0fae20b43ff88610abe009c06480bd026e02a439a8659088211b46eb8d8705b1157e200834b03161e4a2a3c6cb1cb6022626b8772804f0d640f582ef15de23b45ca831907820c741c387ff004e0224050813681131ea41ac8aef11da2d7c7b1801d05de2e5418c83c112461dcc36587d70fe60c745c780891c9a3f0a044c929124600b4014800d00160074004801b019e15ec0528e29113e171c29b855e804f24a41ac81eb05de2bbc4768b9506320f041d9831d0f522d7c7b188eb150a2e3c0238923123600a4013800d0016007400487710c92360c72d862f0c6618c400d84d711ca2a543da809f06963d541f98a7707520eac2798277036e15ec0448197024102a6177891b003a22547b08631152a03c405e87e480bf02a42d98d3b12b223ec3d483590fc2003400580090a8e1d544758bdb00be15ec46e8d230a4614dc4ba87c280bf34ec4ac88fb01521f842a38e0912921ea41ac875511da16cc177874f001a002c00489410b6e227c2c087e1008e017c0168029004e002c004802b06ea06dc08f8107132a06742928083029622541d885ad0c5609f435686709c131ea41ac875511d6) (ReplayFast.packedGroup 6 0x34a2838c895121a1e52678ccf1117107260e48262a0df31344108260a0db17dc3c981890aed41ae24686f71a5141a623485250c5a30e4832888ea0cf11a4292862d091a419444788bb18721e1c33d5065971e2ccc32a876d0a95418e234901ca0c30bdc4fc505f89c2131a82eca1503d6279282dc19d082141662d885a902de053a01dc057001e00ea548c52903ca2a4282bc17707e14156388879ea0a71c4c3d0491b85de149407c80c906ae2aa441f884516662e2442d854d0b66246a7bccf791551414602b80110026003c478504f85a2399602b8e649eb7149c7ad4af786ca2bda64cc2ef19311b7e36286dea09b015c0b580669eff1cdc7bf4e29804638a2546c02315190f9601b83e49eb70bc47ad4e4b8046392a718c0351c613f661788fd88c930d8c3244c9986ae32626e6c5151b9931c631a8c709eaf00dc7ab4ffd8c8e3ff280cc74b1e2521ae3a5886a9d6f0a2475b4e198c823862330c66120312b0e0e88ac29a6f015c69b4b9f80ae2e7a732c0111cc92d8e5b187589117006410347fd8ffa222a825c2f70699412617b88aea08f0fe46f15045860e1d22821cb331935410658285a8a07f24641d4445588aa13125b6c04316da333281ec687160d40ee0648357063540e61ab8ccca06f038481ac36f066540ce1dc8774a04f0da41974f6b9fd6230a7a2c74b1c1536762928c2a97270dec5c94d698c5a19520ebc1d7044d34560e8820899e70f4c3c04c9d81760cda64bc2790d6d32361d98c6f9a021dd24e0cb33171e27025c6c01501d527265c78b951ed527166468c3e938336742a549bd85de0d324dcc307075126c61e6878293531c0c56982bb00f526861d9899d9a021dda4ccc1df18d9236e1a68b8d046d182e17788da8137382c5cb80e4813311ec04bc01701c90256292880a811733cc3c8407b8c5a19f203cc3b303be0cba03bccbb1bb501662968f4480af025402b808b136201644e2809b0132025c30586250af217a44e080770bfa27244d4875111da23ac5af8b2d0f1e1e4c37a83f30e5e10d435f8d6880ef022c4d8860b00ee01e403d89b50a5a026c04b80570c4a15e44e0857b133217a404a8c970ea1025602b808b136201644e2809b012e01e403b807b0c1615e42bd89c113321ea44e4835f0eae23ac5ed8c9d0c4a26d42f48a8a80af022c02b89b0811701644e2808b012a2724292899d0f52182c2bf89c0933b26742d989a0935b1e4c0c48570934326a4045860b0afe27044d6875111d62f6c2a0809b11be17a461c499d812a2724045860b0afe27044d48059138a1d4404d8099012e23b44758b5f165a1dcc3bb86bf07661cbc21a86f507e62b4a490c525194121262e08776867316fc232854a812b0ce449089ad0a4a01644e2809b0132025439786bf185621244dc86350da626f2490c059138a026c04b85b3204e1892424c09901361cbc35f848d0a4a30ac4dc86d30d12199c4de899d1092220e45d8c8290932ccc5af88af0a9a1de417680bb06260ecc68a40958116182c4d6848d0afe2704292809b012e025437a8849189e19ec2f488bb11822ad43128b3310b623cc2d985730eae153407783530176047a19cc08b0c1615fc4e089ad0a4a026c04c87310dea1c1c42489bd091a19ec45d88c1156a22bc42d88f30ae60ce43ab408b8a82182c2c08525133201644e2809b0132025c03c807b110618944d685e91242272404587330e621afc38a8c390da6223c4dc8b8f12bb18b461f49218bd214943a590270f86223c599854b188611a44d089b90d0e31bc3b2446f9f8e11ba045c99912ba022c49086870d1a26b44dc899d1982405e2468fa510c922a63df88a90bf1405607b85f70ae13a8e2828ea297032f6c5968b80955b14fc5564d2183fa0cd262dc70315a52fee487890d110a2d7c5fd854a97532ea43f049a581ce0cd2068c4c30b510166690809b012e025430586250bd2405435f89a51382316c1a9835f133215ec4d689b10a4a1b9436a89b901a20164234811f0cba03bc65288ac98b7405c690877f18b626944e089b91a421dfc1d990150d7e182c3ab88ed171e2e547b586d501a126963058579136215fc4cc89ad202a026c04b8d210c4a17a44d286d5137211a435f89bd01a218bc32d88ad17b632a2818c469205d2eee1b28af701922eea817c751157e196202bc5c700ad40b60a683aea0571b0432b502996561d526c4c11d01d90c865ca8b5f078236241904f0591e623ac55a8bdb1e09409e03c807700f616dc2fe89b4a04b16dc3b950238a4a33aa810c45308fd407e0a685aea03b1234694501b88a611ea80cc4531e29405e37290159a421dea809cabf187d404617b8ea4a01f2254806c83f1551402e29c8eaca013116c3354bfb88b62fec3b95007824e04a40578106a00b03842b0500385d21cb24b6c73912d93bd65388ef4a003287468b8a169fff005c0734ffd84f21aea7fac333065e05dc7fa4ffb86020cbc7fcc3cf07a2019a7fbc3030c860ccc197866d0cde05dc2768ff5854e019a7f9c40d04ee1c4c3d3c7a71fe31cf435b4fef84ee0ea416986b69fdb1d041d583b102f60a640334fa595d62f6c781856f0aea1c0439a852f0a623e92781caeb17b63c0a7f3c6430ce13f96277817b00cd391e2998e469fa705a40a84fd19f9a17846a88bad10030f543be45958b2a16340c2815b1001))) (q (q (ReplayFast.packedGroup 6 0x21c0428416a33338548c9519794a628cc8cac48d18e1464e32c8dc1140a07ac4f851898bf646228c8c4210e5d463e1b58f96a31345e429b8019231216a27d6cfa31f592ede52d8a5514c22e6c5db8dc0a31b1bdc52d518b8dee294a8c4c4b308f5461e0fc8ffaa2f317ec8bc51859bd61d628bcd183003211e426f86890cd2190c183808722f216b28c1c01908f946060439176a2d318148b4517f94b6370452a517d94ae263c4e189f514122e661778b98a2f71a0c2468a34a2f30e948bbc22503b938563168e14a2eb12cc23c517397fa1e4a8b8c74d0e9145be197833506de039a8b6c2ef151145ae01f8516a2d316a48b3c53708f9458e2728478a2bf05140bb83ae8d3b05e40bd85b3001e004c3a0916322be229c3aa82f711da23ac5af8a850f8223e4470833106d60da47a1869d1155458e009800f02f205ec8af875502de018c7f69163224a45962038d36a2c701843a0817b02de0ebc13e80631fda0fcc4758b2d11da2d7c2d980130e7a1dcc56986bf0dea1ad42e684c4a2c32acc1a4515f8e820d4c1ac833111c1457603384bb1b9d456e18086b70dae35c484ccff92131065e0ce8197076145661678416816b065c05a8106a2af123429284991622203a8aac06300ca0fba814d02900f5454e18483b081a314f4068515187ea0fdc53b514f84060da419b514d918e22ea8a5c3650ead452610c86fb0cf944960089124a28f13942758628952311a45c78b3318f22b9c75385531522152a8a2c53718c62c142d751438e5e1cac16082950d120baa8a0c73d1b9e35c477a513f876644143bb8fa39f4628a2884c067220a442289ec689217d44ee17f880aa2731d14199513783ee2b6289ac1ff066d38360988e0ca2670ee48198907071d44c638787a0a25f012c126512d819228347ad8a2aa24f448c893512b968a1e0a894c2c50e5d449e0d0851505a64496007801311cd448e28a81a105a60042890c7170ef5447e398872b05420baa88ec8130fad446e26190b080931f3402444f5893a13d4250511980ce11dc2ae4b8b86ce010c3ac8b8b021d445e2bd90b70ac144560fe8332a22701340934ff5840a3fd4338509f8bfe427a888c375036e048a887c3050606239a886c5251a493f2635c86b503b609ea60fcfc9183d442e37b863519d50c5e29283170ea1442606e8330a20f16dc2c9510587b60f640335101a20216aa881c537184a44062d481450976019a87cc35f13a13d963148f650c3d178e78890f90efa1dec2f183e2a0330db480c50ff872a0e4417e82ff077a0eec54750fd83ea0cba87dc77f0ef643e637583e2a1ef23b45af83b905e2161c3e050f58b7a1f52878c73f21e21c3c38680111fbb102c7ee50f384ea0042878c73f1f761e840d0860108120042877c84d071943b62f48cd4a1d70f2c1e48066a1d30bbc45750e787ae0f5403346ef8efe1dec1eb86eea1cb12943ea50e39f9a3c441ea8d5299c70cbc6718334a1c33d1c19a50df891a17b451850dd8bda33aa86dc48d1a494366384870b001d3f967f286450c8e22aa7f2c6b50d760b34384810080af015c7f24fed80ae3fb27fac0571fe93fee02b8ffa9fa3015c7e84fcd80ae3f327fbc0571fed37de02b8df68013015c0044f1f80ae3c7a1f1c05707c51bbe02b86ee8dbb015c36e4d5d80ae35722f2c0570bc92bd602b8af497e7015c5f94b7580ae2dd220ac05708293a7602b8e9c981b015c6064dd580ae37526e8c0571ba1377e02b8dde9b9f015c6e7401180ae0042007c057001d004e02b80129aa7015c6a9481f80ae207a6a8c0571aa1358602b8d609ae3015c6b84d2780ae349a60dc05718352eb602b8bac96d3015c5b44c1180ae30425a2c0571689304e02b8c12953b015c54e4adf80ae2b7a566c05715992b6e02b8ada8097015c025406780ae019a54dc0571535435e1498fe09ce30ebc1d481991ce143562928fd50ea9434e294852b15652a2610d8a890ea543460f68ae505260c62867c0570ba6173c03350cd81c205cc0ba8f970e8e1582865c7d7025a1f8a815c62f20554326151820ca18f190432188e8a18b015c1f1877d21870a9419a4ebb80ae004c75d4d3180ae18143038d30a1831d0c27684ef0ac942fe02b82031ede19bc2768ff4a17b2bac5428c830e6e0d3285dcb1f12913fe602b8ff8a17305ec1f64ebd81ba0dac4c846e180ae1b8435b410180ae004c75e40af815e04023fdc1a10ff52e661aa821b0c5a07ac32c88ad116e2bac54287c9107601ec3408349069a39041198319063a140c0c4828b02c61f7c5cc4ee99dd215ca85bc0570bb2177403350b5998601ea859c5cf0b5d42c635d86b5059a09ea857c0570022003c00988a6a1531ad485486b8a15b1cf43cc86b4a157015c3838dcf0d721e84854c647214f0b2c13d4fad9f5a2982852c0570f5237dc50450a38e961d9a69dc3771a75342e6858574a143006425f827ca13f015c25d80670b9a04fc2d5509d82e206e284dc469093142660a283aea12f1bdc5025095843608740f75093836e189a848c21100f5423e3178a72a11b102c2048ec6a1170b9c21c50898a4a0bdc7ea508780ae1cb439582e70a4235445a28782a10b067405c50838d7e1464395508187f20bdc1a8507f835e3b1a83ec1af0c4541ee3969079852a0baa83bc0570c2a06d46b8872ea0eb2214779507388d2) (ReplayFast.packedGroup 6 0x17a447491eb22e5312e7cc868722ea3e643348c4b23f248441f98de9240246a42f491eb23ce47ec910853d08e616bc1d28399028a019c17382a8a44323a48b988e6a3532ab490d853d11d223c447388e50f521d448d488eaa4372ab48fd85a8a40337a490884169bd3101c6f451f9810e0b2c16291d7160a407c2d7807f07320514239921aa3cf003c287901f8a7e407a8f1c8e70036239491988e29bd348442068de90c0a34da6f4c40d24222ab48fd91e698971dec7cc86871f32312c23b853708ea48848f192110cd245d41f9845b0d12106416982c500fe47e42f48ce5239a1cbc2b085190c2a02ec06a8f8d070610e41d98de924022c526f4cde924453396882830519c947e690891f908312c4e52d8a3713e6277431a86f7091a2c4a58aca63147627dc50589e1091a452c0218b14a42f28d44f8921713b5312e7cc86871895486652e8d1713e935061aa8d40a3230bc48994c4ba442484420c8087160a45d48eb82c505a6478c7cc866907e6116c62587410b5216bc8ec84ab2321312e910921108320b141698f9922ea0fcc22d922f189646462f486890e5e14648c8922d245646d63d4923514b94646911920b1bd337a43c94c4ba2ea3e64910922f0bd248849088419010e2c148ba91d705a6478c7cc866907e6116c34491b524620d4c1b591910a32184490c8f8d189629745329235948a28e4919c52522153e3652d8a3713e6277431a8f8c98971ea45238a3b0a4a00ac6255231866e47642d7522fa42210648eb865f016d48ae5218a1914b628dc9158a06a45b287452f8a471476282c915c2f10c6a455a800d00113c9488e50e82f7237147ae2fd91250026003c8f59050a443478c7cc9175244614dc23b914524421e643cd85a9160a14248fd8143234148867cc865f22ea4882911d2110cbe488c910879b245316a4913c4df089e11e2912d1050669488e29e853f23f617f48d385aca44317f405b521f9e56326a8f1d1e30825487650c8a0705e20e3a90dc2a900cd48662f492150ea623cc4758869165a1e4c51d89f713c2485e2468ed8a42b298c52d8a3717361234909ccc318e1249e4758b2d23e628b200fc01f124d478e2fe91e2a423021458291b6a41f3eb4516920b23ff47fc3a9520b9486286452d8a0705e214946f9c6351be62e6a8ffc8eb165a47ca58ccb19126547ce5cd8a26a3c745d48f1853d0a7e475c03e8410a3c716ac2d48199160a468e0438410816f1d242d585a9016e47ea7ccd17507e6116c8f18537238e47cc8a2814d07321e048fd85a90bd23e6420184070bf64494009905111ca235c6e088ad17db1bdc5f651a1988a019a7ccd1e30a6e47cc8ba9145029a47ec2d485e907321e041d18145074a471c1f9845b2416105c162807f08e2019c15491a103be1a341058f992346467a7c6c21b1f19468e8d1890f23fd483637b8794a343077c2f48fad23422eda905c40d23cd47ee582844f010147ce8f191c723e647ec20c520994aa296c5308a3720d71b0483552018f52286c52e8a0914720bdc1ac86f7091a480418d4cc594ba28244ef86f70c1633143ca520786b2282a902cb531551407652c8a651476371c80e520394b228744f089f706c22592900cf03106147fe3ca91fd8dee289a8fdc2d3058a47ec8e6914523b23c8a8fdd1e323f314dc0439040a2ff1ea48bf51f78dee29728f9c5fd23e547d61b78330a3e7478c8f8c5371dee16a28f7c20b055147a637b9022a3c7478c1f591b723d217ec8f6c01308f947ae3d488e8a3d30fac2d4853d08f9479e8f08d36a3c70b4c16291e2a3cb299c51451e3a38a1cba8f0c6050b52477e29e853f010125e6009800f12f211fa8eec48d2219476e7448780a3b302c48bc51d78a7a14fc03f51d58ece108c31451d394b2291c8348a3a9b87370c53251cf88fa120400b8978a38b139424051b5858a0b4c8e49104a307018c03283eca2eb45d48c191c7002246d48e786430cd247128e8c1f90551473e8ba9183238e004416282d3003211ec8e4c4e50e5d46d68ba9183238e004416582d30a6e46d432186b723922c142d4801105a60b148e6c6110e5d471e0d08199184946d68da91c6a39706d403351c98a6e00548e451a19c2a472c3c991a1121d472e8178a58a39315848bc9144a38f020c8c18019002a11ec031814f228946d632391baa30745d400c91b52306190c33491c50022052c0d085ad160a12ec23c51c5860e0b3c8e1c27303b94706206840f002146fe87c8752a37b2e6c6618d16a36b45d48da51bb85a60b2c35b51b993ee298c505836313ee2a245314bb7976e298a8dac01908fa11e4321866900c6137c8da91b7834206642d651b5802a00445cf814f059616bc3a381dca2f305ac0a75175810a45e40439175083146ce030827ea3532cb45cd517798a628ea8bad1750a6e45e40438085002a181453f85a918c612cc288814f00c209fc8bb4bc185e22f028bbc01908f619a4321868922ee1d043cf5175803245d48d451b197ee1d428d7c6350cf946b631a8a40a357149450851a9810a45e4043841922f2021400c80152312469e0a7806308f1462630285aca2f3021c183917918c60e948c486430cd21a248bb51a58bf616a28d1ce15234322c445e8659232d467e51d89f714be299452c89e1091a370410d80f906b642f4456519d916222f48cc9196a337)) (q (ReplayFast.packedGroup 6 0x19a494352d1892625e423b92cca50b4a14622829905ce4a8e30a8434a50b09ec94282e1239a1582943c53712724a1c35b928f255e30949678561254634da967c611259d4abe9578dd504d649ba967d1430d6d4b362ff8c252502063c879c71d0c4925e6249865f244e11e44bc86b50d76139438490f3259717fc2d6818f0c494b2606f91169273130449c52c784d60b6e16d82a8a5230bdc1ae9290a58b36942e151a589824692961c5ab0b5e1814582426387260e3c15b8262a4530f5c91485370bfa4ab42d45299801e050c94c8066a55b17f495692c18e0e1e9295fcb17125d4af678188ea91ff05b447f52bb91e64ae655a8c82a56f0dfc08f52b1891a320a914c3d70bfa4ac42fe9228a56b123431a92b385ee3492958c73f0f452a0e0bb8a82a55f01840a1807f04f54ab658291670c0a1e92955c525144107be88e81eea55346c40b28ca0a54f03f41f252a586d20cca951d2a109764a3c35b826b25094a8635a82cd0d754a7e1ac831aa53b29145048a6d13bd4a6e0f981dca5331c4c13586b6a52f052403e529583fe0cba8b3c5111609124e8b38492a5270ee41c9529187f22a22947c64721e61ada249d20109254a36323826f0d75124e249868f24be018c03284df08fa49d42d792831dae371400a90d90d7209ec2b082df23994a0609f81492502019a945cdeb1a114a2655f8b22a50f1c2c69b528580ce09ec06c807ea50716a45db85aea50339b403e5061a3b20cd27efc2ef20c1124e8b38492976f066c8ec4493976e124c3bd4bb79fbe49d42fd85ff0bd2116c23d84e50d1e38549358bb71f5a0ba439786f524461ea48bf8557146d488e51c9277244549ae80e91250dea49aa93fcb2d19a53bb65148e378ea23bb44754bb7976e1d4447688eb171e2cb471b89610f2549de1fc8a1a92c30fe493b4027825225840138124a4fb286c51c8a6113be0bdc1fc8bcb06be2adc5545205943629844ef82f707f23764902527b94c6370c4f08aff95560d7c57f4e37943638dc52e5277a4ee285293cca631802370a93bcdc1142d49d677b847b09d616a25dbca1907f22eda7efd1671fbd49ce0f58a0889271744249527185c21cba937c00f029d49b62e384929d033a043a84fdf9dee11ec23e868f00c6139427590b322d23f7c0a7800f0e1e49ae16f872ea4c7289c91b8c851449497651288b9144d49461b68330a47717ec28b4d4185de350291cc30124b945d6343847a8b430b2c16282a887af45d433485a1247614f491c91f9089a113c1eb84eb0b9a019c928853d0b620e941cc82a90e52498a91cc453089e14f435d91bb14e20e942d881a1247149a620686050025499e1ac8a02a4cb09c435d5263855244a438f92618a2e004a92fc68908f547e60d091f8a2db46e48b68a5b237a27ca8b6cde51bce23ac5968791212e2e6c8b689f0a373282c17791b8a4bb0c1c10552358e8a191c91a525b9412182c4ef51278602449a92cc19d00751a7634e9050a4af2a7474ec3d51d3949560d08418a4a7155460b524f8b8e305a23fc53d08fd492e1ae8a8888ff005c261847e8b43492c2d0924f07ad49462fd860d2252004a927c1a108320b4c162860d0e5d49362e68066a49717f42d052498a4a2912923ca411736291a2d0d23b0a7a113c2d083d6a48b425c53d4f2b9486286452d8a070a4a326c31a82f11e55490e4908a44a48305e40bd8334a4570214915523f965e2bba91ec0f9139d48ee1eb85c7182e0f5a211c4230c4d2af655e8c9aa47314540095237877227ea91ac0b900f948b6275922d090145d61eb85c722e948be8828330a2530b4c894522d8a6e3bdc2d0847aa457021c20c520189d611ea8fcc08503322c142d851ed9936290a8bac3d7214f13ac2404c4b85ee3c6a3cec2f721a9168600b847f8b6205bc0cc814e87af0fcc8ba8c4b08fe429c32f866923760f5c2d08475238e1e748f691e7010247e28f6d103184a09c41cc86b71b9b1c7c154479d8a6e37343ce879b0d6e0e843a44dcd8a6e440c612827107461adc3cc8bc887af3b441ea83d7072e019c26f86ba8b4337340d0847f1896429c32f91bb0b4245d41f992272152145400991f8a3532cbc56945a1a14e197c23f8c4b1b9a1e743cd90a90d6e16841d08bc89b9b11fc62592271b99449e7fc8334a14f47b4853847f235248046259175238e479c2f4853707e63bdc85485af0dea145489383a500261aec471862b24471e544879211917a2f2a8f6c47f2352312c3ce91eca40311fc62582d323db3bdc85451a9a3e2429e23f8c4b22ea0fac8db901f1b9a429c854851523d942a635a86b90e860e942d750a785a629c403f4dcd8b5216b43a183a50d7511fe3bd847f215211d48ba91c71896197c8dd90a71b9a0fcc8d491f98d0e003c6f451a9a152471c625847f0cbe45d42fe90a7a37630946de814f00c2429c35b8707083142a6625847f0cbe46ec8ba90a9034237340098978a153312c23f865f22ea03444bc4dbd8a7e36f40074ef5833201f429f85aa92f3489c8fc847888ff42a48ba8c4b08fe471c20c9175189611fc8e390a90a6e29fc00991f10f3a3bd44bc847aa153312c1698ef5235140861af89d888ff0fac8db91a908fe477c2d48dcd0a2a40844bcc065215111fe1f58979002616bc23f874323f3019485851a985a63e666f090a898971dec6254de991ce) (ReplayFast.packedGroup 6 0x49c28c0ca5b14c24bf452a426d8cbe19a490d868904da02dc7e5830722e109b605b8fcb0bfa0c1c2d492d5160a09b48c052d58b5216ac26f814500cd486e7e580b703b2486c2f48e59203e3b5c47488e100fe23941ac85fd11ce1bdc684877b23d54a967e580b722020f543c0527386c63422935c355008603e446d518f84da07727e5c53708fa1a1c29b8fcb08f9405e93989f49f9714dc913853f0a461d0c0ec845b202e23a447088e310ae22641ac848d0eae23b447988eb05de21a455a8bdb115e126461c8d0311ca13dc35a86f51f95405e05b81d90cd214dc8b192271fa200fc969847900ca018c3a3874307ae3ff43449303260a237c7d6930325a61d1c291874307e235fc8e1923b0dea483c514875111da23cc4758ab5165a1e4451391af068222ba6bbccef143d168e13c83b083b302dc1eb83010b460764275855b219e3fe46bb91269c5f26ec4c38a351296276c4f89017242d07662d181d90af23c8c07183d70a6e4b9c05b8e2f1dee11ec93a8ed700ca13942fd918f0d1a08246958f64a31f0c04008827307520f1c7b24e2f8602197c33484770e921d747fd4cf386020f1c8c741dba3c628920ecc3d70b4614dc05b8e2f0ab24b5418092e71dee407c93a85fb0bd211ec2728ed719e6116c34793030e9a1d2446e81f51ffa00440ec81db06664a9493582df06a63eb45148f3905a923762f488dca5ab19a48fdc477224d478e3608a269c5f168c05b8cf307ae14dc2b08e2f01b6401477b868f009649d476b93030bd217ec8f188dd91d2238c03f88dd23d603e46ad51e3860207d4008827304420b7c1d48329049938be06d80e30a6e0c0433484771ff63fe40338353075233dc138826904da052c47488e5243617a42fe91eb1c5e239a2d1cc170b4611f433480b707ae47ec80f830123c61d842bf8d4ca3c70f5c05b91fb203e168c23e847900c619a44d2865f22c633cc8f193031f5a4b54974c8e911c6239497488e6a5ab0c042c0930919e64b4c98292d4a6130cd408e832ea60f29845328a5d14724ba63a8863525d14c162fd92faa5ab0c042d6839f1f5a077410892d514521d444798ab50f62289a981c5fd0f464c0639f85a8a3c74b4c80f89a51ffa02048f145a38b4611f297ecdc10f8e321297dc0112386374c161872ea5f326a43ea52d382964b4a2d1c6870b454bc68eb827ca387470c00851e3a54234da2d1c0b706020f5c8fd8cf3203e19a423c8063134a4be427280650d12197c22d92fb25e217a42fd85ff23c6004413983b10b4645c2978d01f134a3eb42d485ad0a464bf405d92f1241e28a43a891b111e627ac97fcab51a2d4bf67d68301066a0e7c9078a29144e4bf410881dd11f14bf63a888f3156a1ec297dd15d25421c249658d36a5f311e427292f6934b0c041e38f5913494bde2fe861ea5eb1c1c8ae52f194b646c452051fb8602137c1f58ff90cd20ea467b9127029a4134138826d23f54b4629b92830ac149b63a0875d25e20a8c19840b7816e4b442bc8f23257649b429b92f39dee4a0a978c7410eba0cca977cad513c54b8e29b9283228a2c1404291d8a5c315fc5cb52d78f8e1952968c47d25771a1c05b5229866a0cbc1b980e6a40b1d2c6c950018f62296a672cce5244a0c0c4744e3992422882589ca3919de29724bcc777246e283205bd24f0ef602da249ce310d0102de914849308b625e434480b70a6e2c4a58ad2851c721d42589d20f162a4a145898fac962b483c8008b150f524b9c9025001a41e4aec9738f0b9bce38e64798ab5200238e478552bba41e1d444798869156a485c71c9000a52303e470d4e399c721d42907ca6314be27dc51d863506ba09fe246827e9e17285c94889f084ff4aec3ab40b792f2124c344922918aa469c23c84e504fe0f5c05b91551e16483c46f85e90bf64b8a907cc55234e379c4798ab5200237941fc920ea34f286452d89f314860bdc68b86350a4a3a9205bd22912f2124c3448c5508f2139405b8f0b9f5a46d4754c5e911bd02de914897909261a2462a847909ca09fc1eb80b711be17a42fd92e105c21cbc37a8d0906a6352c6ec40b788f2489c334865f23064b5c05b85ad0a7e469a62aca1d14be27dc76482f7043618d496887ee9627296c51b848d18e223045888b13093215ec0db8f0a962b2c543d489f51472282452e86f70c6a0d8c62a4b15943a29944fb8a0b06c60ee41788757162a23b42bd8ea8a5db1ca421b52eb8af606dc2f48622a5d31bdc62852e78af6401296ec5ad25ba053a972ca5b146e48cc52152e3a5b64a1497082e10e5e10c437a83531a114b86008800f23c54b7e8fe8d08a5bb14fc2d452db943a298c52f89f71d92282c1788363246322bc6134dc99642397205bd23106a61d4c4758b2d1b9217a42d680b720c1409e8829026816f1d0418180b6a5b302ec19a52d78bd21d445978dc8a58b007c962427f92f2124c334865f010a2c14344827f0a6e3b5a96aca6314be1d4431a88f325a32ad48bb427f810a2c14041847900ca09fc11292d100fa0524969c5ff0b594b460ee87471dad4abe39f8ed6a50f23cc4f088691cb94a1650c83f924293b262928a4692f348a424986690cbe0f5c34489790a6e11dc49c92d1250e3b2435b928f255e4a146124ec98e16436400890af224a414408088e906ba0bdc1fc8ec8a50f4b44249865f12f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c735409587e20ea41c38e1505da45f4512919314420254456528985c206dc695872f0dea40743c7890f110a467494e4d63870e005c22d84710ac2019c16e82690e5e1bd404d81b925ce45f480e919d1ac5026e875809b24f31d041d4525f889e14f42d78145070e48142ff85fb00261a3434385e908a6116c8ed91c50c521d6c2bf874906020e748cf917d22ea46744878eeaa3b71a3400c857908e218a403382230e521c744465061a20a418419a832f027e0dac07345a5816e113c29e85a50b51418674490609b8b2ad447991851451169605b844f0a7a005c2d28dc50b5e3b5c8ed51b588ea1a2462a8eeda36a4b926e2ceed0b4a02dc227853d002e0f5c2d78ed71b8a3a242fe816922ea3eb290dc0bb244948462928a42a4172cb45ed8eeb14763b2461c51c98bf617fc00982e10bd245d421b910506a64b6c8e48a1907f2482a8e4d2db0ea234244758bdb231f1bdc6b94c5f98be2752776c5fd1dd9460651291e31b7e289a776c3d7016e169429e844f1dae114c0ec85af002e3a246e2816922ea17a477651758bf610d41708012a2d3090416a506b944e287c9198a208b4b3f342d24fe593fe07ac4f54d739ae628d22d2c0b7089e114c0ec853d0b5e051476b85a51fca17f400c91eb1f5a0b842f4845b20d6471439786f5203a46d4904506b9fca00642fe91eb1f5a0b841eb84710d1e019c8758fcb048e10c27f2c5fd003219a423980671f973eb48f590eb05b516962fe85a49e733fe41d44f1fa4720ea216dc26905b5374e65489d09b9b29148358a2e9ae72904477c525187122fe1ae89e691130b0447745a5816e113c29e85af1dae114c0ec85a5028a22fc18085e907ae116c34785fb00260b7c47783a907663fe48c0930309ca222249cc50b0a2a1cba45fc0b7089e14f42d78ed70b4a17a42fd8013016e113c22981d90a7a16bc0a283d708b61a3c16f88bf11de0ea41d99181260624e444484e521d524e6981918123ca4b7a477c269059a472403348bf8d1e0b7c22d839d074e49e445f82a900ce13944449208917f08f412382d508621bd451491e51a1116960a2853d0cd211cc03385fb002609a416e82a9073a0fae3a68d7284db4a2c3c78a5b146e243c31a921083b314f476b89392542004a05bcfcb04da0fac05b826d0ef63f2c1eb845b11de396480f8ed703b218146e685a483b302dc7e5826d08b607643bd88ef1cb2407c6e983070b5e051476b83d70d0e1a348ba847d00ca1394107930907520fc42fd88be9ba7239447888e70d0e235c83588e291df0f5c05b8f3904da076434391751dee11f4272901f11f215e44778f669b9b34a40084d738cbe1d22694c74b1a7d319664c89da917f4bec39e8e0b01ca1e9e2bc85608b4b2394478868711ae238c45f86c1091a1bd469443eb8b52137c8ba439b8e963192136c39b04da3f2c05b83d70b4a0fac2d59101254a0e7c1e487a71f590fae1eb80b71f9609b41cd85a51e7235cc1f5901f0b5e3b5c03f839f0d721dec38391ea87d7137c1f58f1f21d617f47d64d7387ae02dc7e5826d0736169432f877b0bfa374c7d684df21d5169646e87830b4a2ab488088e911e209c43d487a711cd169646e85a5203e3b5c03f85fd23d5169646e85a507560eb418482770d6201f455191ea87370f5c05b826d1b9a3ce42f48fcb03b235cc1cd925f09be407c2d788e911c20e7c1ac86b90dea1c1c68488e69e733ff42d285a29a231d142d28d109ae737342f4826d1f9602dc0ec83d711ba0e6c92f806300ca137c272901f1dae23a4470807f01020d643a988eb165a334c3a283a90d5e23e4174872e99a74bd48ae8cd3224923761838d7287371a3c34486690cbe37341368fcb016e07641eb839b1da2237418382791afe077246ec9391e7217a47f284df0b4a489c1d583ad061209c4033807d259223727f2d01f1dae1ad47f288e911c2239c37a92729e7317a4383860700be4a3c47488ab11c612343a888f311d62ad45ed8c830e6a30e21cdc65f1b9a09b47e580b703b20f5c2fe8dd309be169491385a30bd245a4184839b11d2239c6f28f390d6d45a66e985a5076209c43588067079605dc96785609ba716bc1cf86ba8b470c1c2d1405f8c0e0c240a6805f23cd37367e585a909be497c8b481d904da02dc7e5910104e216ac0a585a909820f5c22d8dd307522ef491c8dcc9ba72ab456383c90546463c3238ddf1ba600428c7c8e911c2235c455918503d64a223d3c7070f4d45a605b826d1f964404138865f0d6e19a46e6826d016e3f2c2d484c10b56052c88082710cbe1adc8278669155a2b1c1e4918f11f109b63bd80b71f964b0c72c85af028a3b5c2f492d522d2486c18381bb04da07641eb845b1f5a17ec008827305c20ea41e4806709ca1cbc37a868f0452407490487a912a6263c51c8a0914ba442c677848d0a6214bc4608ab50f662c4447987cf093a452c02252d5a2d209b496185e925aa11f45b48eed9dda28b2985c22105a94b567e580b72586396476b921b060e0f5c96a83a9261309cc982c5fb00214b5696a925f09ca0194136916903b202dc7e592c31cb216bc0a285e908b60ecc1f882e923024c0c444c72f0dea2222981ca5914be4bf453252c384da3f2c93a5169a43609b47e580b707ae4b0c0a592d51dee45a4008870f04e6088416f82d4a5ab09b434752718e1e) (q (ReplayFast.packedGroup 6 0x123495e8756926317a43a888f311d62ad45968bdb0f1e1e4c5dc86f71376252c51a89f11dde12346ad89311871431e77692e50ea22a0654088ea9df70efc77d4a81965a2f6c8c7878e9263062439a85310925249e1808537002a053455680db1f52173c102912689f3249c29b8689012a171c5a58aad0b5215742b2857b01763b548638931138e264c52f89f71476278431a848d06ce010c3ab88f311ea21a455a8b89093e127433d9149021e13e426880f71502146a498c0bb0d1248543d48a5d13ea28e44ef86f7091a0d9c0218cef11822e245888930a18f431c338820503fa413425b88e8a42b0c04344874d1bb21d243ac86410c8623cc47292ff1155476e37b8c4e8fcf078417982150fcd474e25e8080a36b12f400951859aae450a7d4c5b109c23fe46a0ccf7075e0b2c13e49278d123ea455689271f5a237c290851f1a5e051403391851a8145b63d49218924f3ea45568689124e237c290851f1a5e0514033916d230b08144d24b6d948627cc51b8a0713ba0d54177821b16d9249e7d48aad0d1202544938dc5060202548c287490ce214f40fe88f8a30b190432188f8924f2ab439e873f0e8219c42d485ab028a249c10281fd00ce12dc97449279232429c1d483f3124d429e15183f09f531a2404a85c90b9a019c8538fad1a8208144d29185029a29f26a0cfad242e0fcc9078eed0f0e350450387a9141135066a087a91bca29744fa8a390c6a0bbc7d44d4193e628dc52d8635091a35028c2d1c90ce20e943a186410b62131c288851f1889429e2e485cd00ce1a24853916d060208147fd8f59134a16040a68be91eee147c211516da42e0fcc8b650a7812a1a242e485cd00ce16cc6e28ff9060208147fd83350ce20d4c05d86410c86429c1f992150ea623b44758b33165a324c92350a799ee05345148cb100353716513920f1b8a1bdc6bb506185460eb2493d215124e4612800cc7114b502de29e8013029616c204ad1d3016e429c04a4f3d8e1e1e9205bc0b7012a13ac8da40b7812a172c05b43eb85321df21ebc3f914590a0602692b684db173430c8f3d00cd02de1f592bb089e02dc136853d0b62005c04a816f029e063c8e984eb0cd216cc1eb845b0d12476c3d187a50e821bd438f8281086e41841a98f2b0eae23cc55a8abd148233bc51742819452288445f8abc84db0fac95d844f0a7a02dc2d88017012a05bc0a7818f23a613ac03380190cd2197c2d983d708b609b45388a930e3e0a6421a900084db16c40b7814f010613ac03385b308b60a0480082e70552441413650019f5a38e45144e9d9ff20c04914488d8c3610d21f5d1d3016e025427583d70d0e1a241f584790f4600647f691cf044605bc0a5801300ce1c3c16e888c87d7474c05b809509d6489c23c853d0b6205bc03383eb1d3a40021f5c30107d540068e9809509d6489c05b84790a7a16c40b780670d120f5c80092171f5947b610d89eaa003474c32f9227012a13ac05b84790a7a16c40b7806724ca1a2433485b307ae116c8cf924320021bd493088bb156a2ccc479918523d949869278cef146e2484517524f94b62484520517ba35e45ea800c09509d602dc29e85b102de019c0a5844d0b660f5c927923b002609a416a82a904220ecc3bb8903117a2e148c2900114c548ee28f923aa49f1ca416e9260a48713ac0338689242f0b9c8758435086206dc1c14f39a24e0c0414b8f38a41728948f4c62d1795476e3838a70a39f1c343d251c985ce43ac15440b7812a13ac05b91b5a3a645d634384809f970a6435d4d0ba1d60eb2683ccef091a342a05bc0950b9602da1cec2cd0e5d02de04a84eb23a602dc240426d8e9a341a05bc0b722ea025430684eb0b9a019c16e872f059a473c2fe860f23a617a42d983d708b619a434482a904da46d48e4919f07d2482c47e913e84db025427585cd00ce02dc8ba82dd0c1a1cbc166866905521a2437a91cf0bfa17fc00c85e91f960e741e7826d241d474e2e38094a39f02dc22980950b324a848ba519fa486298205bd24f012b02dc04a844f0a7a16a28cec5790c45464e073895e9113385444451758bf617fc0094d8786021d22444c8b1117a19548cb45a5946a27c45028a411b0e276a1cec66908e60b6e87582db00cd02563bd80b70b4a0254227853d0bfe1a1c1ce91cf0b5d0e762bc92d0813726ec2e14095816e113c22985ff0bf6004c95083d70b4a481434686870bd214f400c845b0b5e051404a839d0c26026c2408065041222248ba91d314c945d670a901d14ba28e48f48a44a03b28945108dcda0d2287a444c615070e17a417081b71a561cbc37a901d1c2a45f48ce890f0f2a222439c9175232637344568bdb251545d66758a329b9b373452048899c2a22248c988ad116a202c58892170a4a3732444ca3323ba28fa04dc889070e006400b845b08e21584033809b05ba06e4973820b22fa0aa41d98a25144e279c4fd86c106aa0bbc598439d889e14f42d78145070e17fc2fd8013240a1a34343845308b6476c8e286290eb615fc3a4919f06020e748be917524bf28946b1ca2120ce287a04ac0b70bfe17ec00985a5089e14f42d7814511120f5c902845325421a1c70a868d0bd2006422d925f0c2a184c6b1848100ca082494481b9012a0c041b983a912be0ecc05d9303144214942a78881165a2f6c40587932517) (ReplayFast.packedGroup 6 0x1bd424686829a1b2134487838d0f220964686409f85022c5436986891e16027c7d690a50f52286c4fa82f106c61d5c4758a8524ee2a9a602c3b905e20e32557c6391f350ac610c82b0813f379c4758b2d013e18fc5578a7a813f3f7c6f28de711da2e5495f88eb150a23cc55a863f12de268c4f289f904362a241a683ff013e2abe37a89690d6d027e684867d1df21a0c7ab86370f66027c557831c962b1a241408d1b162a3eb4602920e89a3127424f84d10a3530163448c0514c227d450d916d24ee230c1ae821b108e378a602c6890f5230128d3c5f70f29301650c89f314b60bdc68b821b07f2230c423834906a20d4c1ad80ef13ba06dc60291a6962b1a2458a920ea44314dc2e392e6962b0a043448b14a3730d744f24f0b8cca025268dc2810d123c2c68d920e9e17160c78589c712ae298c50e8a6514be27dc50582f107720d8c5a7875311da2d7c5ca88af0f8240cc72885451b4a136c2e14f0b9e164a12863cd1713c5346e7ef8d1b1bca45b43d488c313ea49dc1094d1b9fbe296c4f98a0714320d5468b821b07f2346a80fc3af0d5a407c2d787470a7a0ebc1d5827907e648826e2d1010b5a1d1c35683ae98c70f24333c29b07510a0614086670da61a2437486e7103e1c9439181451b8a43ac95b8c63060229f46a087fb08064c12631d0eb028a46e40d08403218e14dc86785af18c6004c26350c78bd2431c90752b7828a495c8c788dea37310c421a81b1070537166e291b9224e3fec06e8384a37317a47d68a29237228b26e2c7231b8a0c04893924102e2189292bd0cf184937167d68dc49b271cf46c951e7891a30e48ebc6810a4a47b28e0c73d23822b048f051c18c86190439e87a30c0a181c69f87a11d8e34c400786f506b21d5c47288e316572cac6775189898e407a8c2c45900fd3aee92b8281012a19c475d81fd230a1034203840f2312479c55651899e0a34da8c2c0950ce23aec0fe82050602495c14091891ff20f1c14091c1076209f48c291d709ba16ba8e0c14d02960e7c7828689044634dc387807f05aa12dc3948f4ea3130c046a083a9029a051413e8f0500ce475c03f84b7092a116275dc0950ce2495c344828112323aec103918923814a9617789fd2562278a8c4c20712324a9420684070732478417591890e1a142439752a5839e0c1c1d881450296429c94580110c0a473a945c70f249b0b8416a4ebb8d122464140829d054607ec8168f051d764786206840723a7103c69b4f05a3a6478275dc919205a334c1d4924d03361d042f489391a7e1e8475d810100261bd41ae87571e0a238a560c60515814a262468a38a4e718d464152618e1a1cba92bc0950ce2495c102918ea4af495c14051c1860e0ebc1d48145081a101c8e0806705d61c3428e872ea4af1a2448c85fd231e0a74151924d081a101c2078b7d1a6d49361d487410f450a0614091eba4ae1dea8dccdeb25bd457600788f8a2132a743bd502d861240b25f5cbeb0f21418686785649f530c040a68fa9155937a629e89598b5616a40a284b700cd22862d987728b2f16cc25185a889f305345568f77231d0a0604a868909f20a0431f8fe9061644944ac863f1fd20c2c892814b0b2e168c6f4459787e610147d691b8850313e431f830b1fd21a2404a8281114224c40a581a10b4641841808cf71eee165a830c1a11bd319c4669c91920c2081a450c28109f218fc344809511420c04338820503fa334c3fd859787a23fe48ae84bb0e3a13c43a685970e91334e2f4863f06163fa4009800f23d637a41f9875111d62cb4669814507a233da5b6c36b2211228631f830b1fd225a454986b70dea17fc2f48011001e3b1c8f5927311550a0627c863f06163fa43448095114224c41408959860219c40fe8958850318fc7f4830b126219c40a5863f03be246454986bb249a12ec103806724c20c1c2d1915f2206065c202819305022db2930c919249a081c033830702f60eba926c2a303f60ebc18488e89263003c75d48a189f218fc3448095126219c410281fd11421ea48c78aad248f034447848a1860222844acc9590a7a14fc03e49598e9a2f22450c63f06163fa4009800f113222ac471802f091a1d4447688f311d62ccc4348b2d17b6302c92185230a6e41b4450801b0dea1c0c60f86b522ba1efc8c785a707a221fc4ac849f00863d0c0d980dd02f9490e8c79100926313e431f830b1fd21a244988fad0f5242944fa8a3920a20d8c0a58405035e2d2c0d18a4501de1d5c4758bdb1d831494681493189f218fc1858fe90d1202544984d1387e61bd468949318c7e1d444988670914323cc55a88a0926323cc55a891915261adc35d86f51a260fcc76089310296485e3a383b0926324644988ec18022003c4558ec111c50c2e385830aa31f17249264fe989821c2435a49318296418484f44f989f21a2490744f989f217a43448095231e24c451b8a5b0dee33bc55a89110f1e1e547d68eed07e6171c2fd85ff078e14dc53e855d029a184c7f48eba926317a44988fad1dda1ea42e385fb0bfe0f1c29b855d20a2184c90ac4031fd1463e27c85e90d1202548638537231e27cc51b8a6114b6281c37b8635091a33bc45d8ab5172a231c488878f0b8e15742b2857b0176313c76a89dd0e7216bc1b0831b09461dbc34f518f8bd224c43d48a5d13ea28e450486f706c6))) (q (q (ReplayFast.packedGroup 6 0xa0c348822912a6263c51c8a45143618b4818875111da23ac5c7895d0482128450484db05e20794368880b07d339244664241952628aa11ec9a101ca4c8c3a8824105ca01842f4858311da23ac47a8b8f172a212c5c4933711c214fc2d591a50256052493790d904d61adc315823d1fbe202c8d583e90766357a1f4c283258e4cec0ef86590cae13642a189af13fe0a04962423d87d20aa411e89c091c317a406882e500c24d0c47086471cda3fa438e870b0c4a06bc00848e191c201f445382f1029e18b440585230b554d0e1f4934111f14cde06882e512f21ddc1d99341266e14fc2d591a50292003c86c826b258e1adc7ef81df0c56202c8d587c113fa40c44ff534183e609bc15442418bd22a4c1208750952707fc172806100ca0da4882933526764b1c19b8dbd01cd09064798ab50bd2034412088f90c8e09bc1818a92848307fc172853f0b5646940588149001e436413586b7227209044e0c41305a9268614180e50d224c8c11485b31342128468093408943254c4c78a39148a2824316846920621d4465081e511da23cc29585290f6e392459989c110d2233c3e685530da2032425053418ea223b42d98fdf0c5a22548d587c1267f14944ff533d835e186c86c872ea6770dd499cc1b708714cde45387c111c1268668089a0a6671914261891c93434c8c141931b03fe0b94032913f13420aa4322826b1fd24ccc009531b947229142348920934307fc1728065050617a489f82a904de09ac4d0853f263616c4260800f26674cd49998750a66b06bc5e153339442287c4798ab50c5a4c0c4758b2d135223b45c78bb110d22ccc3b986cb08d23acc998d2db25f62e0a98dc3052635268603e8081007200f412683691a6d03962f4809f01ca1afc36c8d71220605143a888ed171e2d7c4d0929b92ba295a4d0c6bf0ee61dd42d983b31b89257651c895d1489169e0a2918f1b8a091e0b9862481cb027c07293230bd202541238750849312ec7fe424791d62cb44768b5f14ae42649848247231e019c5569101028a268446b4247a13209c42d382470b662ab42d591a511ae052c99942478eee28941d991c9205a07cc46b40e5813e4c8c12485370bd242642e38b4b234a2ab4880814502964ccc47c85c70a6e4cb41728271012a4c241e491c9048e10e40db80e51d5d169e3a387430d6e1aec37a85a715a642161f983b089f30c2427c9085001d426632284c31fd20c2c05b5091828a16c2689c3012132019a549ce6d25361bd484849a18e862a4a124c095261217a4991862d049226848c7806701a22ab488081450e86148c3a888ed11e623ac5c78b3316be2ad45968bb126062a4c470889911e2006c7b1808913522e0496d4a9384f2168c68986b6934318b498485e904e20b94549933113422ab447c864703e60c1c73681dd0dea08448f29028a667191c1858010934309c454985b313414cc68759331088d26864d08a2a8b3b1d0c2ce92648943011426a84a0934328844d09331855240b40ef81f32062238a124c09526124cb47fc806704924cbe0da8bc2a61314849844249a65e09141248ffaa65b0f3c172932ca65f0c0498a8ff9265a019c8c7814501a20ebc13c82cb1dea105a996c27103fe0aa280fc3011ff2407a661ca5b0dee26fc4a784fb0f1e330c800532b915e22ea6efc647060e377a994c30909f14c9e38084910cf54c965c7884b1d961f6c3da882914ee061c1c881c9071d4c8e04f868ea207433c88151d184de4742990d06100cd45e661280d1241e2d0c9409178a63f003c080531d9772384c3c9531b81620cd298ccd7123414c5e38582e1080641dc21a53159ff20c04986c3ab0752051498649458c8a2512989c2190e0601ea988ca4508d6467c987c4db0ca94c361388066a6131b5c25d93058b9213c2044cb5f171e1b2c0448d68a60700dc01a8680a5f718b44768b8f1c4e23ac59688f3156a26a45d88b5f16661e3403d867b006a140496d52e9953a4402972c5cb183921261e08848a5bf2da45134cd188b6334404a4d15852e345296dc5f714ee1ed47dfc5c11f7e1dda713c46b0d961952678c5cb21f510fe27e843e89f71e3c48688c716be243c4588cf1205637046428ad109ae0a3c0b384fb1c4e10fa96ac8ed11e623ac5c78b5f156a2cb48158dc11172321463889a917360a3c26b81671ebd4b3e0c792c382d206e2721c7011c854afe0f5902aa57b2b544f752bb918e2d7c45c859715a13fd60328ff4a56f148403352858dee285a907c0db168545c604285ff1a5d027e04f910f8dca172c3bd4fc18f5e22526f3c0dd066d346e31b867a94df14dc5374d0d82de16c259bc8ed16be2e141dc90330d7e3432459c48d1166359258ac35913f90a061ac89fe813f0a047858b150c7e1b4c04f8b370ce208140fe90b10986443c473853f22e12cde532868914c61b4c78589f7141628741dc82f10c7e19c41b181df1f81027e58a86d30c7e0a04785809f0ce208140fe90b109862cdc68d88e8966f3c2c04f8b150da618fc3388205050207f434490b10986379c3a6920f115614fc59b520f87f20d7410d8b531bc5418629b80e320c145b60a185aa9bcf229c68dc53f060a45c204fc281162a1b4c31f8689013e346c51b44d18f7e21fc2684d1b9432281c1788a61077227cc10d83f906aa378c41f884310962ad41c682590d6e) (ReplayFast.packedGroup 6 0x1afc8994597813e17a42cb47ed8bd2440c36c82e5213223821cac33b0a6e17a404f8395219e03442d4927509764c821cad3230bd20cec1ca809f0b2f1b6412043959a96440a19dc0e514c2027c52a862d146e290c2348f570676281c1ca8f630d9a4b5a1cac94f131626fc50c82f10c5a0e5448188b1110a20346458ae70a5614a40f287b70fae17040658e74872b286417883b908d218b43bb85bf072a196445688b7101620ec2a2831e872b26fc424894f189a20843ff82f1077211a4348862d1316160c2cb81e511023924406884d04c6061c73e8138867717a489f80e526463d5c2f4833b223602548c787ec867703947ab8a6105060c3450c9323146e027c52a8a4308d218b44df898b129e17a411485830676240c47e88b1110a22f458e8c8b15ce0e542a5880d0b820bf40f743959f6e14a40de81bf00f61e3428290ff030e0e5219dc1ff05ca0184032833b152628a27abc0e50bd23d5c89fc7230db208f46b84f579eae44fa15dc07b05761e4289fd099012a4c248c7806722022ab40a2874311d2168c13c934b032643cc35b4f57a1324c8c17288e191c20f2451445538aa6152c0658c7e9a971b649964c578b8e4c245a191d901c635c496648e184e240b49a088e88fdb4c2403392c522da23a22cbc4690c5a21240f28c4d1c9221bc40582f5152a121c3f684fd095d0cee2d9913f11c228a2072c09f0b06039470a8597136e462c5198a5314ae1d4447688f311d6231c55a8b2d0f6231c45cd82bb0a023d5c243882310e2315c1fc833b1ee61b2414388328b2f039404f8e150b06165c4e18a5d147247dc3a88bbb91da23cc4758b8f118e2ad459687b118e22e6c15d85011eae121c411887118ae0fe47b986c5050a195a2cbcbbb01ca027c99185970ea132461e781ff06020cba2cbc5371c2a17a44768b5f0b2e1afc39287730b66324437984e30b5132464768b5f0d7e1dd4648931b25f6256650283b9142d165e4768b8f19a2160c2cb933112b2352c4768b8f0d823e1c5af8c8511d62cb446386f725aa2e6c35083891345352e4768b5f142e3bf499b8d4a92b3433c476906100ce4c6c4ac933785d2289a77ec6cd1df9256690785370bd225640fa88e5096e16a2998c8ed171e165c4758b2d118e2d7c2c1828305ca32446a586c1205632140ef83b305520964350878d1735352e50b8a0511da2d7c3e082f1077202244a589bb10962e542a085c3144e36940ad835306ca0e3c4ed83f31a95324647681ff2636256651a88f3156a4884025848d17460844998459791da14dc2f4931b146a165c8679257155a16a44ac81450296239403384dd0966004416f88f3156a3242998c24d06d2289a2cbc8ed26360b942cb92faa63714dc2f486f725754bee4758a8511e62ad451a8a0505ca289c1e4933b13b647a4813c78d0c15165e03288ed118e2d7c29b85e9079e07fc18082a9204e096451386c11172165c3514bbb81ca027c5dd8eaba31628cc5298b2b0ea13006600895c9777039404f8e150ea223b447988eb1d562e3c55a8b2d12a6263c4e18a5d147229144ae87b118e22e6c818846918f21b145dd4eab9d5623b45c792fb0d823e1c61f89ab25a94bee4768b8f1c4e23ac59688f3156a2d7c59989bb130e252c51a89a9206230fc1489330a2df441499d4eab948226bc49f92d497770aec0de8f5f1eae3a5c9544b37955a018418083cf03fe45ba43ec9af0b851f3e36086cb0ee226ec4a58a35148211a42e08bbb0f6a1f3c43e804509e903960728d710db21c8c2f4809f166e14dc86792570b5205ac77b8b42966f17a411ed18f268d039607285e9013e08f488d8eab166e14dc867931b24ad2cde072809f1d56285452b8a3f0ea223ac97d8a0305e21494405862b07f22cda97dceab01ca08f488d85e92646027c97d531b8b5212ec033813f02864d2c46b52fb812a4c248c78067258a45b446b52c583ea0c0c99b934a9d5708f404a85e925f64b143a888ed171e4c6c4ae43958e7214ac7db81bd037e01ec3c68703072a0e343ec81591d554c6e5228a390c5a40c414889c312a61a44984931b00ce136c0aa8e3ea5f714dc86792570b5212ec8268b42a58b1d44072823d26864b1296dcf6318994b1688d80950bd24c248c7806722da05544758b2d11e62ad447685e925f64b6c9a5813f0b56148c96282f11c094b165af8b33171e27f44ff899f125e25ac96252fb91d62cb44798ab511da2d7c50889f9126625bc4d188a71ec602244d4934b189a4bec0bf8b830fbd4d0e11e934326454d2e3238fe9134326840085349a5521f6a64ec1df1939446e00c864522354d0e04a85e92612463c033934322db14fc8b653438bd2463c06880952612019c96d93430e3a4d1e30f8625268b06cc2c053438c8e3fa418181f5251e4cde0d486230b02037481a4e399c72287c2348a20a5b723ac59688f3156a23b45af8b33171e006c01788e31132215c962c4690c5a02244d485f5205e35a414892da938323e469b89a18e164a3a11ec0e50bd2027c991823d14ae28544db894705061a441208a3f0ea223b45af89a114061f0481988490b7e3d324d0c24105ca018403281ff13422a4c51249a18b6644fc51288e186d22f0c99d8337267a039a11ec0e50bd2027c11e82418a6e01942e38b4b01a24b348ec8eae847b03942f4932313420904680823c8483)) (q (ReplayFast.packedGroup 6 0x2e3c5ca8c791cce380c63f4e3780ca23840ff85a1083105260328a1b013e295c3168a450db203443478a39152611a450482f102920a6471b81af0c4a1c7435b92810e8616aa71bca3901a21b649a588f121b231146dec51922ad052636c82e70c5a4cec66189df0a7e452c1b285ab11da05245dd8dbd03be4b1a59bc0e50f523eb45408b371bc238dc727c52111bd38de0338145047a34bc28485ac9bc32ab42cb80d12202019c87588f10e8e051413c83ae966f03947d687a9264628e41748a81013e295c1e4933b13be29142348b371412452c4768b332539330e0308d712682491a540c5cb150217a42d9809f01ca1ea452b8a45154a28e25f7cd710e163782548d0eb080610d2540c5cb013e1a3c54085b301ca1ea47d68953131e270c52b8a39148a17248c782e90c5a11a41418bef14ba330c8828a91141133fe47687c499874cec02589df10de28241b481ff0b320cdc10880bb1f421ec25f7ca1b0b662fbc50482f10a4a487a5f7c5cd1ae20ba48c785c911c244145e1847f26824cf44784bbb971e2e547278894950303943d485cb15012a463e28a9111d92a0604f868f0b663eb452b8a39148a17342e4918f05d243ac234933b0096277c4378a0911c20da40ff859908060cdc11389c5802a039a437d14b01922fbc476459986d207fc12640e581ca3a3443780e50b3217a44e28b691c6d27163a885e915011666437809f1d5621bc04f80e51c2a160c66189c50dee16645b4875111d62cb466a89a7177516662c187510dee23cc4758869165a166466a49c5998621bc04f80e50b964b7c70a8a410ea223b45c789c4998721bc661809f01ca172c70a8a0f19e227f4178875111da22542918414998703942cdc5cb1f9916665dd89af08d23aca1eaca9d0b32166c1ea827124ca1d141d74c6b91de287a5fec315236121be97280e489f71b5463543e98b961052072c09f0b0603941f484fb14aa330c53044fb8b06027c07283e9260e13ec8c58cff232d13ee70a84fb185e12346ad875111da23cc4758b8f10d22ad45ed8bb118022e8c368ceef157513ee49d89ab146a1bdc3c784fb24251286147877487d3128451b80e5013e29543168c2f137e253c24683e914322ff46dc43e9a646128451b809f07d212342e385370b2e039452a862d185e26fc4a7886f0da22ff64878891117a2e8c77787ed957615d2368c5c70f1e1e4c37a83f30da21fb451444a1813e12840728a33136e251c2468d5b0ea223cc4758ab5165a2f6c5dc8c391dde1cd455d868089432ff407284a10ea223cc55a8793091a356c1a38ba29c4b171c29b855d1686038c6b8806722f20b948e64df58312356a600c093011a3b0a474c48d1bb521be04a8ef71c4a35c2250c0e5264628e425088e917fa27f450789ab12ee24ec3488bb921fd128699183e901ca12843168597162a1d4c47688eb171e2cb4668886e919b43ac986486f8b8e1e3c3c986f507e61b4450f87ed85d243ac21a861d036a4c62368c5370ab912866a58597219e4c546898067074a418480f809487d31a44072809f2646160c1f4894f131626fc52a8a3714c2290c3168c2f0942281c225888f148612be4778a36889711a43168b8f16be2b9c7138f631092079462687d710de3924257889505ea1edc243844a8943290c51b84a10f260fcc4108a288943243c44888ee87d3039404f932304521fb446683e9142a37d43a843e98d2218b47ab8953131e28e45228c0114362824818829105e21d440f284a111da136c44a83e90da13d5e316869120fe30bc7ab897b135e24fc50889ff21ff1d4417883b911da23ac5af8b951096022459687c11dfa1e4c7668e13104605940ad831f03ca098a7abc62d185e11a48188751004623b447988eb171e2ccc5af808910d22ad45968c3f1d664c0c3c986cd21fe3d5c4fc507f927625dc4d58a0f145e27f43a888ed11d62d7c0448b2d1dfa212498e4e7d99161cd419c48cd919a28cc51f875111d62f6c47748cd8d2208a43168e7d12a6263c4e18a39148a30045048469206207b40f284a109b61b4446688d11c924d2273ec62d0b2e1d4447688f311d621a455a8b2d13522ee43c787931cfa4c0c37a833b07e62e3c5d8808916be2ccc3168469206230fc75982910d7e43fc4fd82e921d61cbc5de84350a3e09dc83f50ff909207946268e4910163ede18a854e9cfb28bc4fe89ab12ee24ec5af80891ec6212462684010fbd1fb607293230fda1d444758b2d0f260fcc4108a2a8fdb039404f93230fda1d444758b2d0f260fcc51288218b2e23823f6ce7d0fda039499185971042019c0aa8bfd0c5a30bc3c983f311c22884316846920621d4401188ed11e62e3c0448869156a30fc75993030d9a384c506482197fa0a0c3168c2f0f260fcc4108a0d144225cc4d389370ea223b45af80891eaf384c780c5c11e01208617288209cfb039499188e98b2e2ff43c98a1f07e623861748369220a10c2410c36907b210c23f6c0e50ea223ac596879307e64c542cbc6d7012a4c2219dc4471441039604f80e514aa28dc19d8a5b0b2e1fb452147c78dbe1f1c7b147ed8dee298451b931b117633ba2cbca5b0dee295453083958d82418a19dc0e514c217a4991833b0a6e0e5450387ed14320bc42cb90cf24ae03442d4812b09761304033813f028624c4474870b05be09d4985934b07e6) (ReplayFast.packedGroup 6 0xf601e8077148e07cc50e8e37013e29643168a3b08d2239c7018a0a91cf01dc523809f14b238dc01e868f147611a4531862d11ce2aac4798757152644142cb85210c4a06dc93d4a939c6e0ba403b8a63267625561af89e091cf291c52c8a3b08d230fc6e186bf0b2e2a4c882932f00cd00f603b8a4703e6287404f8a590c5a16cc01e8a0b05e228ec2348a471d92487a462ce4922762a5201ec077148e07cc71b809f14b217248c7910505ce4c8c99d8a3b009611a401e927a83e701dc71b809f14c607cc4628a5f11ce14dc61285a90d1e28ec77b82e912aa282c55090eb1bc2148427181b70e5e278437a8e4f9656452a550c95526762a824aac14b078e0da42188b431922100c82684b32249239e03b8a65013e38dc0f988c51b8e29643168a63148e239c51d8c3f155623cc903875691cf01dc523809f1c6e07cc4628a59078e4c8c17488e690df11a443741f380ee027c71b85c9231e07cc2e38a4705ce43ac52c932311cf4cec51d846924f5231655688c501a243ac47382498dae09220f9c3c90db209c484c902d2392255447381f324720eba71bc077145925562cf814d251a239a462caad01a2239c13c830711ba0ebc0cc81451ae24d2a0a4c307075d01de0a48e8d00ed20862e5877b048f1c8c1238bac8f770bbc31681eb06aa345c120cbbb1175039616583aa80ef027c0a48a550c5a03947d68a61104209042f485fb0bfe24c4155868f146e41a42468a4300ee296c90490010d821bdc22f88bb156a2e3c463891120561a843ca8285037e1eec1fc8a188f77262c4a78387078e098450388290f7614c417a87ee80ef171c29b85ff0bf624c417085e90b2e1c2c66190eb220a281c4aa89dd118a35c40b685af0d5a01dc8b48436918b171c29b8095239a15723e9c2f11015090641083b3029229840728fad013e295431689bf129e160c51b824114b61b0437b8e37035e393c50c87d31486171c9048cef08b622ec5a188c723b22312727ca5b0dee295436083c921d636f48c78e4e9c6f05241208a5b0dee027c52a8a610d8203947d68821146e0ecc31689bf129e160c6f08a190fa6290c2e386250c464824290857b19de116c88288bb1686231c76a88c58d3e128c2d647d38dee1b04316846920e645fc2458487115a2aac46289050d3e1a843bc825b0b8216fc3e94de1879243ac8c78584848303947d6809f029229544108a3714c209048338a4298af12cc62b84f0904303947d6809f029220842f485fb0bfe24c4170868f146e4cec246804b13ba378452d86f701f2341a6f0c5ff0bf624c4170933b13ba17a411e8cc3140e10d403bc3f300ee182a661c2e10e1641da410c0e5104205245308fad013e29543478cc314b61b0437b8dbd946e171c29b8a550c5a16a4251869f229a33ba661c2e92676012c2e38537234a034411e85ab24ea2a8262bc7170a2d2cde423834e95f309a41d4482181ca05245218a61013e29548338a36847b0ba42cb882117864cd45cf81b50b32019a01ed18f05d217346b8934110422f0c2cc847f267a00f20a4c149047a0cf62e88f11183a1dec5d68d2702da45145a1423d829203943d4809f1f5a1a3c51c823d166e17a42468af914ba47dc6778d071e062ad447589110eae0cf43ca4af98bfe17ec82885e914720ba42cb870b21d6441483b8a0915f225544ef4af9891a452c57c88eb086e2a141f9860a92ab0ba438590770b8e15ec1ba862912aa10dc3918f98966f08f40728fad0f52052404f8a571472171c1208a5d23ee2cdc62b8a0919de2ad4479914b13be31fe2bd8f2898af28e431685c7220a148431281af19de22ec5c78cd1241e3a245a54b379472171c87583c70a4228243128cef036e2ad44ef88f3229509062cb8b4b21d644140b683ef1ae2090211ec0e51f5a1ea404f8a5714721a3c174862d2676277c11e85e90bf617fc828848d15f210e4218840305a6488c83b91f695f30d4c3ab88eb17b6376a11ec0e50f523eb404f814914ae1a3c11e91f715f247dc174933b0c5a49f257cca5d05d24cec4ef8a3914ae18b42e385370b52128c67788bb156a231c479869f0d4a1d5c8a586bf04b20d4c5048431192231fc689423d8f520ba499d85c70a6e03445a59275047a315c550ced5168508f61748aad198637820a4c23d18260522540caf91a3d05260a4823d0bd22a0460e906a847b05242f480e51dda03947d681490bf61ea42ff905105c22914292809f14ae18b42f485970e1641dc5488a1b0d1e28e42468d2505e242948828bc2829305245408aa10ef61c8c11e8bac95431bb43bd41499502027c07287a91f5a295c5228b371436052471b932314722a8472784690c5a019c88281b5141218941788dbc95432974522809f14ae2a840da8e4f00cd31fe290809509e21cbc89484b30e292a86174933b13be286c4e1898f12a610e45e1835314121d5c7ef8c7f019223b41da8aa09c6f052407287a9166e286c04f8a570c5a29147d68a810b2e019c3478a39036a08f423486230a3238dc1ed8a0905e2455a71bcfad12bb0ba499d8580829303943d48b371436027c52b862d148a3eb4540806502924c8c51c846912ba44145048e0385e236f446f495d94ba0b9c1418a1b148a270c4c789532676012c4ef8c7f14124cd42cc8e3704221afc3d88bd912b931fe31682f10192452c1b28a7311da)))) (q (q (ReplayFast.packedGroup 6 0x251c368497191d62a144798ab511da0d7410d82f712e12a763e7803d0d460cf429b85fd0b8e2d2c2d48ef7153a101c0a587a50e1e1c3474490511b8222ea54ec03d067a1d4447688f318ba2ad451c8a9d19dd370695d86f50f491b46677848d0dea1be434087a50bd21b446ad4c5d96be22e42d9853725762a7637a8e3703b11f3e01e86a30a6e017c52985fd0b8e16a451a8ef70ea223cc55a91e90dea38dc3d2840703b11b161b189648d4728947c18c5d0f9e2a74351830d070e017c70a85830ea223b45af8f0311e621a45c78f991b82254c52286c5147137065af8b8f190a1b048158dc11f0e3e4a7cccc0113553e4e26b828f02ce3f8254ecbcd153a3f327c1c05f144d21f6008801311ad1f3e3518c5d00be38542c1868f04521f3c2cd875110fa3ca647988eb156a3e0a43eca1f0ea223b45af8f03171e21f44a989c3148a1b1694d931108d2149436292a90b8921f66458dc1190a40ac5d8846902ce0a3c43e47cf9c2a294c50289bb1296290451a8751206211a4292848d11da23cc0f6924f25522e3c5998869187e307c3e785c48d4700f419e805f0bfa289c3a88a2b0a6e317402f8e15144a23b45af8b8f117237045d884d716be22e42d98c85171e40ac14781670d82231c1c392bb0b52128c35181bf05723ca27c1cbdb146628fc24685251d823d5e340834510153ca64d3906e9e0722e45228a3908d2467a62ec03d18ba17f4688c5cb1a213bb64778a3e9d8728bc4fe85250fa53ace50791ab18713a2637a870f0022003c00988e323d2235a740cbcb146538e68f48a2e9c4b0214043870d08221e9262cd26f00263162688cd110e7e1052688d1210f3d32c68da84c698bb28ac62e803d0ea223b45af868f0bfa017c70a925d0b6632c468885ab0b5a1cfc3a3853d1f762b04263871d23064bdc3128581023247d2688c03d00be38542fe8c5d0ea232c44768b5f24ba16cc6888e250f4a1c74387870d25ee18942c08169035a49ba712c19923b2289c512874116be2e3c8158f931909370e50a8a17141e28443608c3e9a2317f4560879f0f461c74387819925ee18940079345029d32c64768b5f1fbe225493191aa98bb00f42fe89c18a6e171c5a585a91dee15948ec8199031e43cc3d2423d8a92196202fc03d00be1c8c6b8823d0d3b17f42e684fb836a18921eac375086d08f602f86d91ae21c8c01e823d0bfa169a11ec05f0daa1afc11e8751145623b45af8a0d246e1dd202fc03d0e0e0f5402f85fd0d39017e01e870700be38dc1ea80950b8e17f40ecc5370b5647642b2405f87aa14dc01e870709f6171c0ec8a7f0d3a181c02f89c08d3b440c3cf82711fe113ee01e85fd007a32c438383d5047a13ec3cf87a50e7a46ec85686b723ca130c70187530b66370a1eac23d007a1a3c1ea869d05d24b947408c5c9963018c0328cb098bb1c1c71b85fd16fa1e7c3d28fdf0e7a0fcc204908d0d6e42bc82883b904b20e321f5c3eb22111a7601e87070bfa165c3cf87a50e7a42b435b91bb0986380c2d98e391449076632284c303b10f5601e870707aa101c2fe87a487ab00f4383869d18ba1e941ea877a98bb1c1c206840f26961d444758bdb1d121cfc1f5879b25d11a7601e87070ea223ac5ed869d1bbe1e843d2873d0c0a181c1858d108d3b1c1c206840f26963174744873d0e7e1e6c7f492f50d3a440262ec70704e21adc35c84c118ba10348e94dc391da2d7c4bc8a2a8dc31adc3a283b087d70184383873d07d61b82688c01322b9317639e8d110f4508f601e823d0a6e31746b885d31b863bdc2fe85a898bb08f404a868f18ba370e030906098bb025429b803d1c4a019425d85cf1b863172712c70700ce352c7124eab8e820cc2746c40925153a26207879f158217a4934800f003623bc4714e378816181c3d249458a7a2512658d2f51962019a701c73f0f36324c2d54dc38e0e4bd4033873d097642a43d04cb18e7a12ec8554c7584124902125c6071a6d08f601e87070bfa165c3d2879f0e7a1d0489f8fe923761adc63a8407220a2b0c347832f049608f263ac7070bfa1e7c3a0873d1f761e9485691bb0d6e130c64985ab18ea2882649d281074a104263ac5b3231e0a6414b832f066a0d4c05d8cb098bb4a0c5a14aff828a16aa550ced522890b26138902c83ab0b240ea82269147053404045c580aa228c2e24a9386b231720f9c27903b9027e0b88173066101de2d9918f192607fc63a403d807a304c71b403d80ee4c8c51d8a65007a17a404f8a5914c62a845238aff143a38dc0f98757240e171c29b92e712a907ce2e38537147612342f488ed11d62e545ed8c390aea1ce407781f31416481c1dc8a930636278405d857b22212bfe9918077007a17ec2ff912505be298c2f4809f14b218b471b840315fe1d5c1a98437086206dc1e389e106ca282a57fc403147612344ab89c711e623ac55a8bdb1e0645dc77785750dea084416a827714be1be455d4aa191de41a4473ccad0ea107ce9738f82807b38dc609803d00ee07cc50e8a651c6e027c52c8a630b8e1a3c51d88e714162a4c63f89e095270bc41dc862d1326255c4e383650eae23b45c78b95112a322c8688f5116e62bc462681e518ed239e2e38537152644141ed85210c4a06bc473801724ea483a549d22113c24cd45e181b515fe171c52c862d19a2483c473c14f1695) (q (ReplayFast.packedGroup 6 0x45ea13fc6d100ee18d434e89e5237209fc507469d8da201dc34e4a8999623eec71b8a888d3b18d417b8a9d0a4a1fbc40588af156a23ac447875706ba1a744f44a9d93d60d744b8875680ef01dc34489c1007919fe68687a480ef1b443448e1500be19fc03b8a1b2356370c5078a15115a12345758bdb10162e8c1a28d028cff1a2470a8a4114ba28d45298525091a11a4832888f117623b46818ba3067e1d5a03bc6891c2a160c03b8a5712a6270c52287cf147211a429282f7115a220432c854b0a9e3c6c63c829102ca171203bc6891c2a01dc5128a1f14421b0462540778da21a2470a82f7007a42941748cb10d1219fc2928077115e2b0445d8a9c8cff28fc49f89af145e2aec29790a90eae23cc4758ab51c721bd4542893f0f4a38dc1f9892709e619fa854c35f050245bc4ea50a58a42172446f4abb891a1b044578f1b111e22ec22f8d03161a2aec5d140778a4a22bc405888f117623b4440875706be01dc34ec48d0d3a340a03bc3530e820ba458a89d300ee4cec46f90898a424412837c69d0ead1b4652d86350da241bc34789f3007a3c2c51b848d18d228643cf87a50e7a0fcc53f821b1906433c46186e9108e19c46f1820520ff0d54503506f8da227cc31a8a430a4a286451b848d20d70bdc6decea519051b4601e863514c228643448a3714aa1b046258a430a6e171c5a58dbd0b521bd477b86d0989714942348c4aa0c303e41ad834c909b21341c750318812102c498501f840a19c2800ca2113f633344e84ff58a22131a33fc97b135e19fa7f9c08523453fa6151816d00cd3e6e26b930e9f1718b45014ebba31e16aa702d18f213e16a26c9d28f253201fa48ec4c11239250636e84aa924f42bc0098011001e006c46b82f70a4a38121f6ca9b05320fb2455c369245d228617b894082031024205905080bf00f42fe803d00be22ac49381011142364c31f87070da63e2a450c05f020228dc01e88ab091a249c530868913e61c345608fbb0e7a1a8c52d8ebb0c6a1afc40f8c83028a22ec2d58b5f11413e2e7f990990d6e24c413c8fe8915700f42fe81011156290c50c805f146e1a244f98f0b007a12342928f8b05ee086c5148cb1126238dc37a870722f64cac52d4f8b94321c343d28e8914b60bdc7c1c21b0c6a22bc7c548ab820200f402f8f0b115628a465889311c6e31a638e8c6899631c3c20487a49157017c78580851f05040602f803d0202249c2fe88aa924f1b948f548ab80be0404493803d0d1222ac6588d939b263aec38b91e10f49364e01e873d0c82190c6c98d3f1fd24592658c03d00be1a24080892711561c3456087a51f761cf42038ebb0ea21afc40f88ed028a2d7c2d585b30ee628aa455c63f0e0e1b4c7f990990d6e32c413c8fe9001e1d4444c802f11c622ac42b801b091a086c1ae88f311d6149418b8ab5150a2f6c61c818b19061a0c39b86391f36369c28287e29fd3103c994807c924f3fd48f5803d1fea3fa475d8d93124e47827fac6e9103e051492b4927807a3fa432086432382249c0404fe98c7e1c1c36986b704e2440a658c63f1fd1040601e85fd020129a621b843305ce0fba080c05f221e017c785803d02021e8c39e87a50e2e1c7438f86710f4a1c34383870f0dea1cfc7c9918f196229a41518f089f2716ac3128dc1831e05a49374cb1943e1d444798ab519de289a634c5c716962d0c31286e3831e4762080c03d00be3c2c7448dc10d121b8c205840915121cfc29e853f21e22b0447288a702021d4431a8970951329a446f85a90a42147c6584a69a31e17342e486e905ce2df462c46e39f263c2c74483f30d121e142c1875111e623ac4348ab5150a2f6c50f8f990dc640043cf8fbb0e7a1d042d5819908220aac544835314d23fd40b683ec95132a2431a8c6919de4c0c8f38ec10df2062c45446e3a31e1ba41028a270ce233bc39e86e29f273c2c74483f30d121d447ef8de511d62a144768a891f2631a2800c71d0e1e18940c984109f4312cc0334c69942247b46f14a8998d227c439b8a889f2714944574f299d8e0ee48574e898e0e1b4c2554dc180be34c67858d0d8b8e29fe6128b4303324762255c63f23761adc561867080bf12ac2cd803d0bfa017a34ec33f0d01017e02f8a610956295401e8e89080e1a72351c4c11e06343453f44ab8956304c74443eb8e0e1b541f5879e8957017c52a862d007a29847448dc11486149425585fd0d3b1e8c39f86a289572864530840b081224c469882f70e1a2b04406880b1f761cf43a08903115a147c34e8f0314b61b0445c902b206616cc0ef8a070b5647642554dc180be00f45308a550a6e3ca42fe86a38c5a1e9435187071b8222ea794c03d1d12017c20584091a623ca47c1c5c703b134ce17b83b91a653ca691691f09e0735c47f44e8980be28a26e0cdc114b51b463d2819903b11a8e3d286f5179628da02fc05f1c2a1b443518f290ea11a8e368803d0d46017c70a85fd18263c0c2038e890f4a1bd43a888f3156a2f2c51a4f03807a1a8c368805f1c2a31a4744c5fd0ea223b45af8f030b66237c38e85210a3e3eec71b87a50b5210246584c6994821d448448a1698bb10248984a9d8f461e7c2058e888f9f286c522852518d11b4601e86a300be385429b87cf153a17f42e385a914663bdc368840708160762368c75111d62f6c4798ab5136e) (ReplayFast.packedGroup 6 0x19e633c8ec29b870ba412a8257039e43241068439054a366233cc0770ed215fc025909b072a19e44b0ca3f13b228cc52c89ef0a4a0fe443ec48d10f919e603b87690afe012c84d83950c5a31644b08fe9210619e47ef8b071b861cfc11e509b85d2095412b81cf044e0b4416787310c3a10da33cc62d0a4a1cec4078895108e216c48683f901f229ec1a886790ae5420e17b8fb09fd3012c49f89af13aa28bc68682f7091a03e47f4835104222c9c8f64fe98c5a20fc4218841112a2ad4487852f0a624c9c5d18d5915650e563a5920517c62b3c5608cb10dea0e5262ccec9147627842468c589f6318b44e985251d4b3a948024ec3944a01dc51087690afe18b476187650e7e1d047f485ab0b660bdc50f85251f613b0e3b4857f1fbe27ec761906b86ae2742761d2370c5a2744064831b106e20c455a90051d85416e0ef8ae69fd33fac198833323063fa2808c2a300cd4016292862d0fde2aac23491e922ae195437a90829fd702c40b580e69f6b0bb439c8ab1066139de50f8e7713a13ece3168fb188d2487a736c3db02f23aaa701c9ff140636744fe482182da05cc69785ad0a12189203bc0771042322259dca0b147627dc7648b3a9a6318d45ac4ce181f20072634c2cf044d2efe29b85c7166f15e42ae4a6d891a149443ec21b07d9027e882809f08651b8e5df867a893f11a451d427f853a0a7c19a423d80c6019425d85c91c0a4b7211dc00f10f901de13f807717c61a340268687047a27dc51d8a1d14ca296431686e30a6e12345368a0b05e207ac11d857d19f60d54403423b94b227dc0f58a1d07720bc424689e12406010c1b088371662206c4348ab50d7e08ec24f8fb123d129b64fb802719f60bdc10d89e1118625e61ad80f91fd51b8e03b868704fe2f8c11e8a590c5a287451d868d13ee291c2cb8ec90dc639b450546e39d92291c52c862d14da28b211ec0770dc601dc343823d14ae18b451c8a1b04fe1a3452285970a4a25e45368a2a92f3282480b82f11c0508f603b86e30479009e07083730afa009a403cce111751dc629b8e0b01c215f4802926d219d08f603b8687047a497c03b86870ee228fc50a85250d0e28cc246868d13de25ac1fc821b07da27623b8c0770ee228448338a0e8ee318b4346896b089734c4316848d20ce27ac8f689d505ee320c1ad8ab718bd08f603b8687047a28543438a3f0a4a28cc246868d13de0fe410d83ed13b225ac51243ed98c203e41ad8b37112d08f603b827f047a0fb45068a1f144218b434884690a4a3f7c3b8880d22ae15fc4818519100e25e21f6c27f047a283403b86870d1a09fc11e8a1f07f218b42468a21255631a437a83ed0896272c62cc2f71f6915ae42d880e889711a462c89d087db0dcc2bf856b17e21cf41f685cd0366188a11ec62d00ee165c348868d0b0608f449989a313ca28448d5896f141e12345ef8a6d13f2112c4414a6d86da4414649423d8c5a01dc2cb86910d1a370c53689e9145e3b0c4fe88ad11fa20c417883b903d61f0411e831e94db3f7c4b587718c5a1a342468cc108d214945ef8fb310161dc44408a6d13c533064f591ed13fe3f9493589d492d71a340268379036e15fc0938627200e067497647718a4a11a43168cc110ce21945c78b331bfe2bac5ed8bd71916195464d896b133e47a49898c390b821dc43c693249f6727344e58e6d85e207ac701c80b115a2b9a6e1c62d009a0db48828c9d0ad634c64e989e9145e03e429282f704363e248404d1188d2316264ec1b70afe049c803819d086515ae316848d193a3c9c2928d0d1906230c55a8847122215ac6dc4c9d8c5a324c83589ea992711a45d982ed101622b44408ae7193a153a5d9c46906620cbc05d81df1765316602183f906b63eca62ac9030ee9312e234919884ff09fc03b868d0d0e2584371c5370b8e2d2c2bc919d0dc615824b0ce15114231546258c9324ee2f2c45d8ab5171e2584686852508d231643f74d0d87f22842450ce1518aa312c6498bcb18d222ec50d88a11489324e4f48a35145e283c29290111a2d31a65e588bb11862ad442389110f221e542b5852520ce225462cc2f7142915ae50891ed05ee0d442b587ee98970fac53f92850dee1494246906b13e12aee84b8a0a94ff28d437b8a3a924f462c52c43eb94821bdc523427f80ee1a1c3a58dfb15821e7c37a870f0e2e02541f5853714fe173c2e98c59081606642d884a31456385413f88bb118e289c5688a248da31b046ce43eb80ee1d2c3cf870f0dea2b046fd8687072a1a1c37a8e1507d60bdc50643eba5561b443f7439588160404008800f0026238c46b88e5072a006a03bc03d00ee0fac49349c18e7a1e7a493c077007a1c1c3d289271a622702493c03d00ee1c1c3d28927227e0254255868e953b463c7c9492780be1a244938a1914c2290c51b8a550a4a18b42348c4b05ee202c3b688811935249e01e80770e0e3eec3cf873d0d46125434487410f4a165c89f84810d6e46ec4a28ac3124e104482d8c931c0638142d982991cda01f405c80bb144232d41a9832f23c9249e38382e91c6e1cbc9478927001e146443288e311ae006c246909a80ef00f46888076882b14dc2e884148da32ad413fcbcb143d01de13f803d00ee1a3c7858c690cfd09fe368803d00ee1a3c13f89f1144e0d7410d8a890eae1bd434ec8f3156a))) (q (q (ReplayFast.packedGroup 6 0x2b0c35b4c11a1a2289a606cc11181a38528bfc62d1449414e20490529c0f46ac7598e07111d45ee246916ea2f3310c4f04c5d8e9631728b0c00f002645828b7c00f0026004447151618022006a795c2f11e55429631f86d323753cae5108525112a223c6354a898d1a1cb248ac52f091e3492053c0770092029c316863514b6295418690d08913012c12b40a7a2c201248b78a5518420124530804922de295403b830d21a245840248a4314320bc42928895111e203448788c90e762144405883111fa22048b78a55131626fc4a78a5b122a298c37b8a891e5612244ee81b70c4a28dc852851f091a23bc01685730f1617dc5e08c050256029c12f825d0b5a1f8c263843b0f6d12261dc82f10192310c616831f0eda16fc2e086a1050a097c2444f2ba2c201245218077061a16cc2e6918f1886207c17389dd1af21cb40db87151e560b4c22d8435054619ca544c3b90eea21245cd8c0b0d921b1c7094915a2c201245218a1905e214943f78ab5101620c447e8881077245bc52a898b129e0c343c2903b13ba45e42d98a371e562a243bb848d08ba1bd43d686851d4e245410e87b2a2f306dc3128a3715121434390848d206210dc641837513e545be0248a1900ee45ba8bbc8cb0fdd45be1788a431d4a28da255c6d30e0e1e9435a9227095545b6065854ca2c301245144f7985de3de2044c7a901113af61ed8ebca29319148a451078a4e441a5e6cbcd1aa243ea610cb1b18422d12862c34b01fe03f48b04e099f0e382227cc14d09f12f7e39b92a48b4f01842d3449189222f7a4b5c96b1c39091e02b8246905702444154d4186023502136c5c904d942f603290c49ee3086c85e4ebd80c23af2351c3011ee1181630286a2a2d301948e44f3980ca3ce28b2c55b25c53bd60d08ef4a2931d0c91a5115860e470a859c63522912fbe0308bee8b330b8c2cc47e78c721f9a854c6ed188911fe178929281a311fc0684dd18a6e42ca266c6471ba110fe266843ea1430c348f24ff7860644527e9c08721413ca60c78fd29d33113c74c4057854e015a75dcfd50ea1322637d821f235d31de0508262956f19ac854866c9043385444a404980924b940248c1319e2172c644877b07ce20845d64395944a3a9450f4323956e1a0a024c39500ee0c8c024836d1c3a2c1c39e873f0e8231dc88285c90b52489c670c4e30cd531de1978331040a3fac75d4c599422291c4ea8d0d145e27ac8f680f9091a42041f688430e6a4ae24d1c53118ed04060fe8ff680930c8c1ca80770b063f7c70e80491436254c4e18a451412277c1ab80f90202299493b8e1b1ef220fc1da83b71666310c94e84d70b8925be7948a46809301dc868807719c238747ef8c5922ca268c508896f235627e450b89cf115e03241ab80f90ff220fc447810f19f23d544de85731c9a1f7c10d848d0091459603b8e1d19c2316479485251fbe459450289cd115e03e44478573091a27f28b2c3b90a4a01dc70e83f91ef2276c31a88af0e7622ec4288bc10256274c884848d168e3f5e64189ca9ef303241ab8f789e533f7c49f89af12f627fc6868a4107d627541dc860b06ae20fc4208b95109622bc4878f5115e230142978795037e09742fa85f714f1316662c8a1c99c338747ef874b240a3f5c6588765158200440078f2900260d4c8468f430036338447141018e9637ec5608100a2bb20fc3054323864628aa868d0d1226143fe2bf911a86470e5487f832300ee44ec506914d809644fc51683f914db28844e88a1f14da279a89fc20306e23fdc129c25704a60b7c1134c5994be18d462c513b8afe0dcc3b443238e9648143cf82d306461042899c625258616b287fd0ff072944c631f86d30cd619b49138edea1ff01dc87f511b86f61da287fcfdf21fe1cf439f9109186202d488d8a0d1442274450f89fb246e03e41ab801ca23715fc3b4837b009a04840d981ad103e053c3358017244e305c2d451098e7e1cf42d585b1231e489c374866aa1ff3f7c3b2876306a615fc5068a2113a2287c4fd923719c143ce56d881f053a1cca86cc63f0da619ac3369227040a07f485850d18c7e1b4c335866d244e08040fb90b0a15707f456c50a9a44e420e9508ac30d753a560ef8e94864737ec3a580770eca2b3c386870f17c6352411283230e861d1c29f853d00fa07f456d91b303b90c8e0cc91f90b5616c427084c70c821d24191866e872b0e545228a1b00ee295c51c900585ee3a96292862d1d493fa623492fc9c3b15fc70e439580ee0e541a98fe921060db41bb83791fbe401450a8a0313b228cc07c83b9003940167ef9005235627e44f289cf12c2283a802c62d0a4a202c44a8fb1115a20c4432888f1176416c7138bb11f323c3c586900522a227a477289fca10728348418a2495c315fc51989d9091a2b845545083872a42ac3168fe900ee149484183731fbe225445d9005143d420e316835300ee31cc8549082a15b1ccc39886d90e2942ae1ca8fe900ee15fc841862d06a642ac854cc5907f242a2855c353240a0fcc854c2f720b71494316900e9fd328fc510836d06ee0de47ef8cc1145d0e5603b87690afe012c1ca8a15139e46ac507862d091a283484d89e51d8703e410d8f908cf308445c7905b04a50e5603b8ec3072a112c33c4d838a4a25861b08d8288971da42bf804b21362584316844b18b1) (ReplayFast.packedGroup 6 0x3e424684691dd12b86570905b1f61313e0a580850d1a43fc7e89329245e040c38a81a303523dec3b186190c3a4b2c8b884e30e552ffe3438c4f0bf617fc670903f1a6e366c5ff80a9058a0b2c5d7872d0dd2344a5ffd109028a3fac40f8f3900ce14845ff8baea2130c0467b83b11ff20b045d74d9b8bfe1a1c1be91eb0eca18446cd80a9058a1cc281fcce1189e17fc2fd85e90d0e15fc89d876322621cf439f84f71b3602a41628731175e1cb4306881f028a16bc91384c7003238b26cdc7410e7a3f446cd814515b6429c81f4d9b8e821cfc39e8f7b0762173413985af244e38b2670cc4f0bfe17ec34390ff009644fc69b82df175e44cc2e6814519c20ecc072874106121d8c074861302f93386627868721fe012c89f85e921fe28844e88c9913f5313e3438c4f19c2021c28f84172652366c9198d2f0b9217348c7881f247235e41be8295053e49e43b24d9b8a3e1a1c87f8d2f0b9a463c40f82e51af134be31292cf037216ac0b98d9a99c3313c6708d2f2466442469b92030b9217348c78be92471480e5568e5b240607f4102924ea4af2ab41398269249f37a403f4e5b9ff20f442908e5aa21348cc3438fd106fa34dc8f587650e7a1cfc3a09109028a207c56d866b214e246491383a90b52185c8945233809a1a1c7e8857f22761d8c39e873f0e8244240a280b51862207c56d81210cd6429c48c9227075216a40548417058a186c3984d2f99c21a1c87f804b1a6e0b7c5d791330b9a0514697513385be1a1c40f806715120804827825099c341a436992272132305c23c85210c3e15fc8994c4f8d0e0214041814b22121d8c6278ce10e2a173430b881f0e55313e83480b7245e489c60b91b689ef458427b912488a7114c23c44f78026003c008916f24662392155ca451386263c51c8a5d23ee41444fa89df0a4a123431a82ab008631c43718c4f118213dc2fb8b1109a135ce4488d729dc73b8c4fc50079c3a0de40db857f200e1a2c02647ed86f206dc3f6524782e210e264ec37919391b7631f82710dba1aea81dc2ef207548e61028e9ca46b28ec8318a58a45b052c91692d2a45f02dc0a593290b4601f205bc083010a02da670c14b25a616ac8b892270e863382916c62109ba45c2911c1eb17753626184814d001e02e407281771b1109064fb8a5919f60d540f582ef0481484e4a5898713761f52907c947130626dc3ea520994120bbc504903913bd481674d8a56a4070c04914814501c947e619480e4a08b190c82240e581ca0eba163c7330e560b1c17551f1948a295c51c846922f9478e3608a049cef39dc5124edb860e3b6a8ecc20d04a5474e52b8a3914ba2b9c5eccbd90f6144fe345913ea0bf16c482f85aaa39327ec4f387bb144d0fc615383f0a3731cfc3b24cc7998e1e428d1cd150751467e26091df0b5d46668f18a2aa2b70bec3db42498602191c13c914d22b61c24008814b075e09247fc4bdd8a4a2f728a6c70b04ee456a0f9c63f060207f40f9511b80c2081456d50db8d160dc485f50d986023fe47fd8331040a037403350d18ce2025433650919eee09f268dc48f1a3541a63438c2c8c0f181c7f4c40f0f453ed601b8033006a3e4205bc4c3016d30363c9878f07e61bd46ef424b9a522b041258c0c9e0713048488f0298b3130c13c807c981b34a48e98dfa813f01242ff85fb06da17f4343876921b2184c308809f05c210dc1698730813f1c5420c809e895f03fc953444b809217fc2fd8cf10bfa112c25748a185c21c2c6618439220a165c6cb444b809217f42f48525181a316422588ef111e225c4488b33108e243c5bf82f707f222543ca862d0c6e18e433a87010e0626dc4c1908101fe03f453c444b99e20db402485fd0bf617fc51c916f07f2112c170868d1142330c2cb8e07a20a10e262cce070c5a28cc4778b0b1b7130be6b8872e981b296451d862d181912be1b69161147e28bc5228a470bd23434257844b0d1a228462c804d19861fb62bf9006895f1234316893f135e36e42578c2f121e14bc44888bd0fda2e8a771cee31b9a27fc02485ff0bd2470c8cf8fdf140a18d48e44ee3809237342ff85e91f1627fc29291c3195627326e6ca0d13f63b8c6e64f6f8d163dba771c0490bfa1a1c89d914c9b9b27ec678917f144201242fe85e91b99383e8348fe89b9b28b47038a2b1b9a2892703c525095d30b631f8ee2813f1a1c1b68b070e561d04373809f103d303617b90da8f972ccc5af88950f963ed2257ce0f1b71029e053896f148628642ff85fb0bfa24c401e8c0d095e18b431a8a5514b6304617086d30e161cb2257c5e90a4a37fc44784ae981b28a44b7c0a7061a381c4b7862d0c6a468a4b7c5fd0bfe17a46088c0d0e6e0c34316863512de0c348e18c2d0d0e43448cc4c2d80960c3452b8a3313b20ee4477888f172a30b48dc89ee98230c343168635144a1a1c6084f2b8d1a446a703c0a70bd2381c05385e923b2304c79551b3a3661d8a8f5c37d0ed1479e3ca8889121d476605385ff0bfa17a41868f2b12de470c17891c98a4a203c692885b091a39ac8e0c0f913a525be52291c1147e1a1c8688e1d12dd47068e091c39c3a06dc1bc857f0d1a013480351c18c96012c62c91b98d1a370e1bb8dc31a7546ce435876895130b7c54451a586f21d928d1ca15142e467e34390d0a33329741dc8c64a307)) (q (ReplayFast.packedGroup 6 0x22c445e8c4b232d068e0418d2f231e09a416e872f05aa015c0d141dd816e021c24a81d7009a2ffc51680e70a4212040ee82c5059e1cb41078295852a2882107cd710db2083c2e6853f22010a568e48a24841f020c04389450db201fc107864722290776073852101063f44994810703ba173430d861701d604848f541dda4ae313c0a2806705ba1cb416a83f1034735fc11140ed9bbe251403f40e781061cc416282dd231e34ba05bc1d717fe077407380b7060203b438e81a3082e4ca469785c90b9a3fe48d18e9c83471c5c04a871d010a088424a8715032609242cb89450c4a3fe403e82c9231d03b65ff81d7016e077407380ed0a42147c3918d371ff20c040a58c59075e17348c78d1504e22fa491440ed860203b40d1841726522b14697872f0b9217348c781f9854a3a720d1c301010a068c0c986250c4e17242e6918f0afe1d845f48e9d03f2464a0d1c14b06022b1467b8f7707621cbc1e8918f159a4b4a076c2490b2e169c7fc93150e5e426420b82eb059201f205bc1dd01ce068c14a871d0e2e105c04281930e2a189431380b70b9a463c2bf875b01da167476d84f900f90a560d183f303ae077420b8193052a075c5ff81dd01ce068c20b8193033a052c04283f3009a14843918c590b9a463c30b8b3d17d203ac0908a6c967b09c435b873d22921d9c05d83531442287c51289e713f6149459e4c5982962ab496991710b5631643a186b6852b189c2bf8a6c83473f445ff81d703ba039c1c381a30e3a088469785b323e234dc3848a1f144228942348c4b116a2cfc64d41a39fa22ffc0eb81dd01ce0e1c8f88a2d0346371417582a10e520a7c562829505da2ef41d68a1f144234bc0ed8d9a8347075c0a581a305d60a7c14a83ac9b8b371428c851f047645bc8b08ec70c5a11a472dc2ef22ad37161c391f103ba1cbc35f85a7143e28847ca83f115120ea41d682ed1b3634be697857f0c3d366e70a859f1a6e48ec2418d9b2316312c23488ad1e362bac8eb4a899b5e2b3400c80110ccf00fc91d45a78b4e35c20d1c1d717fe3f440ee9329029648bc5168a1f1442199c1be8103034606a47bd87670c3a1864965872f09c645c2333d22f029615fc0d68623231e3ddc1768e15144e1bdc23ec52516b107762fd85ff1a6d039e0eb8bff1fa207740738417010a052c3338715016e092423e8ef500fa4c248c78ff90591199e180911f0a423fe41d7907b0536463c6e286f281cf077489d830103ae2ffc7e89329158a199c1108d370a3e35e43848d2f1f2a463c0738f388ccf0c046cb872d1ff24c543798f95054a48a20eec1d7151247ac1be87650e7e1d040ee8417010a052c2d585b1231e185c88f90ad0e2a1ac414f83ae83bb1d0456281dd044234dc28f8d790cce34ba702ca4514ae28e450489f51b06277a6cdca21143e418c5124bb3948a295c8318a3895c33d0c98f823b22de45846c18ec69513075c0268fd117fe0e1c2bf87690ec647c439f8a8907e6105c042814b035a06742d581210b6617242e6918f01d62fa41648d7107660a7c39686f510d6497c0454a898e822a24562c2eb052a0a7c1d44a898e8207741108d370a3e35e430f8667a31e015c3334221810a48bc38a41dda23e365c28f823f029634da0ebc68d21fe012c0eb85fb0bfe34dc16f81dd06e21da412a861105a21cc20eec68d21fe075c2fd85ff1a6e0b7c0258bff03ba02a43988519144214946cd839483bb0b7c2ff85fb0d1a3f4411087630c221cc4399904f03ba094418382e5854a0832110c2df0d1a1d040ee8a891b2e0b943a08f7b076209dc7ca41d78d1a43fc02581d701060b7c562837104aa095c8ac822103fe4ca403f8ac7a31e37a2562c1d705be020c34690ff00962ffc7e88ac507e602a48ac8a890e62365c12882550a320a941a9918f0de64404291873f15c21d8a562c1d705be020c043868d21fe012c5ff8fd117661d8c3b28353158a05149678ac71ae20fc4702904f17a60944152918e9c0b1cc430b925707520b541768211144238542928895107e0d346a6c0f913a12b1e16f8083010e1a3487f804b15121c2c82781dd04a20bb40ef8ac699c3371c91a4ac79c2a2884292880b10624002562cac7189e463c02b8ac4989f495c90b85aa958f0b7c3468a890e660b340ee8617158e0eb25d9c2df0d1a1d040ee8a891b2e08fc172c14500ce0fc457c423f8e7e3fb42d541dd8106021c166904f07620ea41288145214d075e34690ff17fe075c1808d4906e21cfc3b481dd082e4ca46a681ff03ea463c6f488d70036238c72d862d0a4a2eca0eec085029616ac8c7861705ca42b20ebc68d21fe012c7e881dd082e34dc28f8d2f0b9a463c1728d7905360a941f8825103ae0ea20eec68d010a052c627819303ba1c5411f8ce10c4a1cac39882a1231d3386290861722e108fe0a5868d1fa248b43b185cd231e1d04172872d05360fc41d741dd989e064c1f9868d21fe2ffc0ee86d91ae2463c70285a70c46148c39f85190eca0d4c57041dd989e0fcc0a580850d1a43fc5ff81dd0e7e1d0470282e504e242b41d78519076608fa435c86b141508fe510852519c23de44e841dd816e1a3487f8bff0ec61d941a98ee905ca090c11f918f1c0a2ab49698ef50e861d1c62c81dc9dd30fcc0a587330a32185c2d5852315c328845708d9b85de33864e689fd1406) (ReplayFast.packedGroup 6 0x182c4f04241a2f2291a110c2710db21ada0fcd02b03f1083e031883c83f339ec51a41dd85de280a0d1ca471476282c4fb89e112c22962024c03f0bfa01243a58fa7049503b61b98ae281d7123449240e78d1a43fa05bcfeb075d02be0c98626813f18d4350403f8e9e00fc4b780491b9a3b8c2f485fb0bfe0db404f844b1422287450790af142a18b44509285204500fe05b803f060234ac1e3836d066202bc075804b1fd60ebc68a868d01cd03ae70e8c9d0d1a0132057c36d015e10141e38d2b207a401c0fe82050e7e3fac8c78d410b5e489c83440af878e29f421981b71fd500fe05b8fd1070e02bc1f98405080603b4074804d23e207e457080eb0556147c0d187090b4e00fc08141a39c2a09040ee8abb0dee246c4ed40ed8d0e401c02580e701da147c2fd81030a22068c6bc86e9103e463c0da8bd281db03b48b041038a3e17ec39882e7084a463c31240ed9e8645bc763931f01f203241ab804305de086c43040af9fa202dc0818083238602bc0748e05055603b437a870b1c2a09040eece15049210b42ab8c4a81db02dc08180af01d2021c04191c31fa20aac702849505c207740768e1504421afc120820f08620d4c16486f7073e114c108825905a9083e70a82410d7e0ecc87583c900ae138c13682d50422083c2f4839f09062aea1cfc2491c2a0e7c2168bd91895083e70a82410b52148c10742419476282c2468240841f083c481877508fa2aec3c384838dee319223ec2491c2a0e7c23e846920ca22ec3d8447d852a280a1cfd06314a509b6139839f25e216ba110c2e10e5e14848758a91036a185430d806724ae11f20eec2e11b2e1cc48758a910c3a185430d876324ae49e2057c2e10d0e02bc5d782cd21d62a441d481b50e82207c6cc876282073f4405b838702061bd40ee80e9009a47c40fc80eb04422b8428f85110e1209b438b871f012a4c148758435086206d41a98067059211f412c82ab08a63382155c9ff05de0aaa229ce15041e092446484530d4111f678f916888a73854360842d9406149414ac2ef16b109b67e88103016e0774074804d03f203ac1108ae10e123854288851f070e47c437a81a31af21afc14a843106a60b2421688c90d4209641d487470e8216a41368762885b385445e83f11c7248d4107c20f04910fc651992b113dd0b262d28a52849309244fe42959bc210a402b93010ec907763438e1d0096039c89887150a3e17ec28881a3175e35e487581d79b1a207a0d1c2e7231e18942d4842d2371040e7e880b7015e03a402681a303ba38540fc80eb2652040c6b68ae10a3e00fc35f87251f2a2a240eb90eb075210c4176830706a61d84040861f236a16cc91d8e0309060aac14a8240855728bc6608a3e852b38541248295124e11f214ac5a50dee41ca124ca3514661eec4f441d780ca17240eb403f8a3e311404a918f1bd2189401f81b518ae019a0fcc96b0bfe1fb20eec0e9009a165c87588cd193a1d143a380eb1e0648bc57041a3815e03a47e88e1d01d64ca40d181031ada2b8428f87310e560b9c8c786f303af37a42598666834703ac9178ae10a3e169c39540eb8bf617fc57040e98d1a370c87f804a815f1a1c70e804b01ce44c4057852121d603ac39680e905ce24644dc820681d7148487586e9103e1c9c8c781b5028a2a0c0be40e98d0e34e4229866c815f1cc439582e70dce207c8c790eb036a05140be86250c5210cc8b880e9015e2ba42fd8d8881cf0ddc84d8d3a816f3f445ff80b7010603ac18080e70e160b341698e1507520ecc7fc85210b9234bc2f4829481cf2ffc0eb80eb016e3f4407383f3058a0b2c0d181dd03f214843918ff91a2616840ef8249145a38545128a1f14422b9c4568b2d15d60aac8f9878717950aae80e8792849338545228a6513ea086c8e941f99fa202dc0758bff03ae039c16582c50346077489486bf1f2a07e412485e9145a289450f8a2108d22224487901d1dd509261658301049240b40729229054a463c30f86250afe4b3a124cff90732015c27185ac83f329948fb8bb283bb453412485970c8a3fe4816807e8347365c3968ff91a2640b403081f881cf021c24a81dd07663fe429081a30bd2039c0768e15052b0a541558a47147629647078a5e8557289480e8a1f144211a477592fd1ae6243a14aca4514ca28e48fb902281cf07747fc8521060244ec07341dd860233dc1d48145029a345491440e7945a021c24a808301ce1cc439585e905820a541d483b30556287c5108a25203a11a497e8e2e81d702dc0eb8bff01d61c2c16440eb83ae3f445ff838703ba17a407583f323e228b480e8a210f26243c4488c6a85d71e4c5f3877481d707742f480b7010e12540eb804d1fa22ffc1c382eb0c2a1484306861107e2021c8f587630e8212040758017231103ae4ca8121186203ac0bb80e489031d0439e82771ac10bae0ee85e9016e021c24a81d71fa22ffc1c382eb07e303b48f88a2d203a287c5108eeb041e243a076c2770b2e0a548ba86e1029a03b2175c7310e560b0416e82951f2a1bcc1f884e309da0ea481687450e8e0c1c8c242958dae35c4240814522a603b20eec0b703ae2ffc0ee82eb059628b427c8723052a146435b862b1442287c51284691cb627ea27cca2d2252169c14a42eb816e021c24a81d717fe4ca40d191c501da0b2614a8a2c841f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc46c80d10b361cfc0a78395081606bc71b86070b4e31ac3ab460791b20d4406885fd00be01dc2cd873f029e0e5471b86f5035e102c50891ad0c0e0d4c1ae843705d227aa303c75705ee25ec4d7893f02fe23b44758971172a231c4578a8517b627ac297853105d2315c21b89d51af6317c1b48f55043a2acc4ff83e50f6e03146ed85f909fa1a7a1cac0d10bfa01dc2cd87410e7a2834510852505ee22bc476875706a6299c45f90bf0729169e1a984370e420b9c54e414f8bfa004c008814e8b371e7c2cd86f50a4a19847ee90af1cca004417b85a7115e23b43ab835306ba181a330ca0d0c6a0bdc44a88bb1aed181e593931e8b3745847ee8a2086a308fc46c85fd06a20fa42cd8a2686a323642fe87ab06a2166e20391ce86a31f1446c805f01a21eac5108ac10c6a149439f87cf111e0d442cd80650eae0d4c8c38a668b3717f42cd435195821cfc0688a210a4a17f4303888110160bbc17d82f913f60d440408aad029a3ea42e4866101a643e43ab4351926e25cc0688a2109e61e142c1843b0f6e0d42303c60714ce1d5a3e7cac10c6a1c3428f80d114422e3c599889505de27ec30387cf114a2892303cac10e7e034451085fd0c0e2ab40a68fa90b66172455886608c0f1c34560851f01a228842fe88f91e0a2b1c2d98607143e152c2348a248f8b236402f80d10f5617f447688eb17b6147c560870d0e7e1e942038a210c6a149444a82ef13f61f144728a250c0e1f3c7d4808091cb03445108635171e22963608c3f143d1f3e39f85fd03fa181c632918f15fe207a3e2c93712e6034451084f30f0a160c21d8f7f06a3287c45283508f5708fc0689161001e004469b8525080e3a1413681450f563b1c177835924611eae1e389a517b20ea22fcc6c70d921f5a1f4c013001e0044472435191de3b040c585f880bf23642fe87c500ee017c042870d0f4a040c208405f87d21f1450d88d901a2017c52e8635148a14944c7895313861e14828817f05ee225441f888f117628ac3d58e3712261bd41a847c587d223642fe823f20a21c343d284071455181e3748c65053a1cba02fc3e901a21f3c46c83e90bfa017c11f90510a3e2b0438687310e561cfc150859ba31e16a45f385aa847f17f4207814b0c0e08fc39f85c90b550fa65a183e911b203442cd8b79221e33c48b08a891d8e23ac3e24b438bfa0fa43d185cb033246dc564917091b317f45a185fd01a223646588a27141a288431a82f70a4a22bc44788bb11da287c246906f1d8131ae292863511da23cc47588af156a2f6c17b8a0f091a0d1476048d98bfa23621f4c73f0bfa0fa2632c73d21a131663e98afa98af06ac1ea44c7a48248a20a7c00f20be4164007814f098d313e5138aa90c5e3e224b7c85b0ae509ee3cf84c10e7a1cfc48e86bd12de005413d4ba7827206fc1c9435185ee35d468d89a3174e2a5410f83f501fa0d42625ca210a4a28945068bff85ee37ba5f4c21b04711f3e52e86350f9e335a5d9c35917652f9e0a28fa097b30a5c13e4bcb84060dbc1974bb385de435249ec037006624f25d3c7df152a03f47264317806e00cc18b4a89801e004c00890af04763b1c2928a8911c92e9651b846914a92d0e6588a28967b1b4c31f900896272b6c1008066868b0d1434044af8a4a23b4475889517b618e477384af1cd523563db88d495f310c421b90eb220a0a9c0b983ee95d323ac5ed8c39143d2b3665589dc951318bc3e94a6d907e26f2534cfdf1fc526e602b90c2932b2e9c52b496f810a130482c494586b20d7c4e648898402093a0a7c063096e01f40a7467f83fa3f9a302c40d15f108f652e862f14ad047620487130f4903462fe811d0a6e1c1c3d2879f0e7a18144a28077047a19fc06885c7169649d48e386d31b2622224a2c2212205246e51c8ba514ad245650791e91429233632984989113460c336447d840a397a20ac9a31129076631b8914823b17f40ec85370b8e16a45a58cb1082a01dc08e44159962171c63f85370b522d2c2038e8502961e9495691b50e1a3fd40088b4300ca09f47e78ed483b314dc2fe85c70b52128c5a5841508fa233448d85190a42147c03b84c7160a006422b867f0dea1c3c38c87211b8246d4311813f0af6019c0258b430cd6089c76a81d91f1a07fc12841d99c2a43e44448756823b251438691671b823e4c0ec85210e4204fc2058067086a0f6408e49458a6e171c2d4867f0f4a040c582488991da23cc4638ab516263a04568888892372d2c0a585370b8e16a446685210a3e131c8da88d9881a3cf2466cb4b0b8e4bdc312857b259d23260258250914323643824889946a47a4529483d809a047a08ec33d0a6e16ac3d2870d1b8207645a1855d027e3b5408e8a6883f7190c0fd866c900f038419b47bb8ea22afc6b446f3946a4ac44f846e1a3322892333ca5b14aa1b0453046618602449c1e78297075d169e00780130071169631682ef190607ac40345a181aa158a2cec57d06f9165e77b85970d7111f623e85fd17c5165e77b86610d7911f63a58ac108f9155e35f912889f3274450f842d13cd120e17b842c88fb14dc2e38bbf0bfa4102229c42d091a1cd4630444b8d0e235c316842d891a086c1ad80f91ed6320a1cfcad91c5a081c032847885ab374c51042c9882e09b2155c88f0add09b684883b0849718443b142499416) (q (ReplayFast.packedGroup 6 0x1d5c4798ab502a61cdc8bd868082a70954763801d136a08ec4988039263e34dc1ae81530a5a1d5c476889f115e0fa436987071215095600e89b5047624c401c931f001e0044009835d0eae23ac5ed8b030a5a086c54288f3156a23b444c8857005e0bbc4de8349112a062455787e31b4e22cc8b74153847624c40088013001e006c12a9051003a26d42db852700724c7c69b875711da23cc5998879156a152c22d87dd1d8e227c39b803d15aa04ac0a986f51e76101c6d6489f80724c7c10d823b12621d5c4758a8511da0074009800f115e22541a483e90c560fcc36987070ce21adc6578ac28fbb0044009800f003600744da88790b6e149c11d82ef115e22541f4862b0da61c1c35a84a3098a13742708ea90b1909566108d36807300e469b424d847624c48d48750807b004c008800f05de0bdc7638b5b114d00ee8a580c917ed00e601e9125003a26d4296803b1cca08ec49880130022003c01c82e922de123412a8ec706d209343ee8f4306be2fd463047dd86d206dc99d832d023d095612a80130022003c34488d70c5a08ec498803d224a00744da852d05de0d64539425585d200f4892801d136a14b4732823b12620044009800f007209541b483751d8e3d0c07c916f0ee3340c656914a807b45bc11d8931007a26d429685ed00b2442c42d83e911ea37dc82887a90ea100f68b7848d047624c43c280130022003c01c8e65007a1dc43a888f311d62ad45428bdb05d209541b483751d8e3d0c6ed80f90c161e346b24771847624c40098011001e1ea460988f089ef0bc4296813501e602f47a887dd10710e7e68e8682847734dc8b7823b0e960e7c5838ec71cca004c008800f0072112c98f8d6d234a3d0a1cfce6500260044007803908964c7c11d821b003a26d4343916f11ae18b4246852d1f2203e43f68f42847739940098011001e00e4225931f073e3b1c11d868722de235c316821b224a004c008800f091a2e8c460885b00b2227c01f87711e8610b439c8c60847739940098011001e00e4225839f1d8e0db4892931f160e1da439e84f722de123410d89b500b2224c55a8ba31a2e1a0c11d83e90dea1b4c83486b51216489a27bc579007d112e3468b48873f0c3489280110026112c02489b50bda2b8411d868709ee18fc1cf4ae18022004c007830d0072192c3f68ae088974c7c225873f22de0d542468d6d1e860de42be87690b4a1a1c11d4d6d84360d5417780f908a632ec4de444ba63e0bbc0098011001e382c7a1916f0af2112c3b14d678bb630726b0c0df036604826a6ce1d1daa0db43b44d2f8c5e22e268dc52f0c762252657ca7d078e0544794806302d61fa42629127195e3452689cdb3145533de0bd85e699e31394275862499c315ec7564c91894e1be434f453585de2a144058a93069214d42998f5c91a7015c0bd864511a52afe02b817b0c8a19c4469c4eb089e3f2c03348a38a7211d42b280570ce11f3e3ab8abf20551a5e1b48c9088df26cc00e89c6800b2d7c59985270fca1dcc2a5829302c6136462687bd00aa1fd443188d30d2e001406683130f9e228c44a4005800a028c23746979666149c2a584d910f211a422e86cf0f9e033405180a1112a1a5c88347cf9666152c26c8ea70f9e2a5266bc0050142441c79d84fd095933067858bbe993b067c0934c559eda3152635c5791e45319612e838c98bf410c4474c4f9d922f9e00e8a8c974b0ebc1d4819901512d0e1f983a907af0f5c5064b279bc648f41a74aff9b8e2992563c5ed0f292b065248a4f0d82292a558c7e10a9e2ab651c846914ad29d65248a3d149629d45184a9d8a420b1a53ac62f14e92a362928d66951328ac2db8a2094cf35342b949a587ae378a3fec7fd022525f67bb9057075523e694a80668b4315f429d85a091cb086c4de48e3840a019a46cc487091629e245bc2ef115a22dc54287c9107626f411b810b063922e61ac88a585de3f12451cfaf0c761b3a3e7cf6105e61b3c3e2c63d11291eae72387e28d3b1d143a384588cc318b463646078b32019a2fec01d0079169e1688d968b37005c08344ab833a106224fcb8f2056079436f8b5f0c5e22e46428f9b06220f0444a87d71c8e170a1eac1df210618ac32c43958a1a145431343518146058c54742a181c60dcc2be90cd025109ee2938a50847f2a342a7411d89c2019a081c3f3036e0f52068ca47093e296203bcba51485007606880490039017e51289d105ee313a00ec01d0bfa01dc043871100be09ea03bc5fd003a0344081811d0e0e4b043cf8e37080e1cf400990af001e00448b0807709560bdc46b8ea511c5040e00e85fd01a21c1c3cf8fbb0e7a040c03b84ab141a28845129005143d040e38385fd0205053e36c897d0e59040e1109242814f0a84153843480bf130438885fd15ae477c92185b12666228a00ec5fd00be1c343d2801d00ee040c7f9401d8bfa017c00e870d0f4a101c514405f803a2364498823f14320bdc0688a5b148614940538635115e281c45d8a29206206bc71b8bc50dea2b544f9401d86a217f400e807700be1c3408187a480bf0d442fe8e25003b017c1a888d9029e0fa4513840b035e00741a9835d086e0ba44f8401d87d2289c71b86f5003a27c410d869d0ead00761f481af0816285c17b80d114820ba45e28c5712b228144ed80f9003a28d20a7c3510bfa) (ReplayFast.packedGroup 6 0x46e38386d51ae21b64369870b0e1200446ba81930342066438c871b0e2e1aa437a86bf07e6046c52c862d04260d4c1728413143a0bdc1c08bc31a8627da1c0ca1d08260d4c52c8a0b1a6627dc1ba89e109f642dc8c78a471fb22942172c70b0e0e1c2400884051459084e52c862d0d7e10e42098149075e089c3a083010eca0b945058fad14c6093c32489f682371c1c36a8d710db21b4c353870b0e1200446ba81930342066438d87170d521bd435f83f30426104c0a483af044e1d0418082e502361d947d68d7717d5046e3a0811b0ec60dfc2bf837c86ff0dec464411b9f5a0dfc1c08beb04a216cc08d817c8427064c0d081990e361bd435f83f3080a10e41a98d7f1fbe3624109890311fa21045968b1d0f2a2b4c584862d101a148c2d88d9706ee281c6c98a4c9b2f2a9c4f189ed1b27162c5e04b0986a62954553837713dd084e35f82131b26280a109c3530e321bd435f8b0904260ddc50383b90ef216cc27d42138dea1afc10986bf13c6364e1dc8d770ef1084e316821325de0ee459842138426230a6c4c353142a27e45848a1906ee0de482e89e5139e337c10d88b696131ea45844d7f8e36064c21c8353080a068438c86f50d7e0fcc5e1836d1afe2fac3d489f309f6086c85b918f1486293452a862d0a4e286465bc2f7196d35fe0c981a11aef16cc5e94d75832606846b9c05717a535963a18d5d8d6e144435d44e38d6e1af427184c49a6f068400841258afa0dcc0708124862b22c4442880d15ce0c542a84d1d875e0ea40cc841698c70eac631816f00cd32be2bc89310ac23ab406cc0d900f92fde1779038975330c44be4b4997524092491c5270fc2152c19c80c7017e248a58dc8ed11e623ac5af8089156a2cb43ba877713521b3487a414984f20522570c70307f61e424dac6371c65003e2058409001d24d639f8b78926342dc88c490b8cda19ac102847700cd23e607188f18bba158246bcf87128d23563a0832e914f10141d4453f880a004229ec06705c64cea03fc53f0a7a01f603e807e81030da46ee910511f101fe040807f0021226e36b85210e55226687584050869215e52185b714991c162c086228db73b348d38a768d47216c4ba465381761f8451042bf8f1e0afc3c945d186ea2d92281c8230f6604d413145018a5a2d62263c74b1fba414c008860120a912be29390dc892717b48ed43438e7e44ec97380e124da42da14dc63f0db609363bd866b09d62fca11dc6b915361cbc22b851f0989078e8bf880c82bb13b42ae40b788d2274a02ec3311a2a02da01ec55d0ac213b4826403987a61dfc01e80390ba2012201ec3d30efa1dfc27788b30602005401e8d5d00ce1a8c05890bc807b01840bc8e6080730f4c3be877f09de22cc1808e710536354c03384c702f20744730402f8b7e1b1c3b9401b863a0c640b182931269004e02184d0802334dc007c0390022004c007802f11e2006c45383cd1b6100e6009800f002208ec4988039263e00bc478805d1d8e0d8c3ab88f3156a00f48928d1707d1006e11d893100724c7c0078013002200bc478805d1d8e0d8c3ab88ed05e205741f486351bfe226c609801b0a4e26d20aec5e515ea006c46b862d2445054e1ae8e44805f0044009800f047624c401c931f007a44943d4875111d62a1459688f3156a226442b802f049a1e4c381835d0436492c1a7815d0e6e0bec17c8f5703160f92017c03d224a08ec4988039263e1ea43a888eb165a00bc3c787030022004c00781530036226442b835d1e660d0c257402f8022004c007823b126200e498f803d224a1ea43a8889910ae00bc3c687dc82a708ec4988039263e00f489287a90ea223ac5428b2d11e62ad40098011001e226442b802f06ba086c21e81530e6e0bbc17b82fb05f22b5476388a70e0633cc7a181e30f6e1f8c20080f5069d078e0a9823b126200e498f821b007a44943d4875111e62ad439b8681090e45ba0a9c23b126200e498f803d224a1ea43a888eb165a0d740a98a8511da004c008800f1132215c017889524960ffc0f1443d97721c04280868283c7157c5578c0b0fc5057639c873515aa1e3492541538e6a08ec4988039263e00f489287a90ea223ac59688f3156a004c008800f1132215c60585310a5e054c2fb85690925054e01e823b001e0044009852f0a6224c489287a900724c7c3a888eb165a302c4798ab50e6a226442b879322de12346ad8681031238c201ec23b126200744da81530eae23b4296803c82a700e498f823b06ba24c201ec23b126200e498f803d11e6057201ec0130022003c11d893102a6235c316890b20a222545c7878500724c7c42b802f10362ad401e902b164618b41ae821b15aa0bec17c8e411746140c21e88d50e0900f60098011001e054c46b862d003a26d44859051112a2e3c01c931f1d962d7c599889910ae00bc0ef81e30ca6006c69b8013001e004417b88a705de3b1c176801d007a0f1c87046538b6e1f84713854b08c6194c1a8877892172e545c780130022003c0a988d7047624c401c931f12163b1c1b182ef03d6337c18c86bf07661df2485c0130022003c02e8d3691670f4c58d489f8db618fc77047dd91d62a1410d835d11e62ad433e8737069a0d240c486370d063be45ed881b116603e407e83e5152a3c3415842558a5a22520a9c039263e08ec498835d0436))) (q (q (ReplayFast.packedGroup 6 0x41c013830508ee3e5c80883328b4304941b9857d19ea06442d081069aa70bbc31683551c79317610d8819107e22ec48682330abe4c4c21e882a97e7086c1aa8f188fab04cc3ea4b9981de25d2550c2ef03d63a42400c40708650dee34680490af21da4024837b06e231ac378cbbf0b8e2a82377c6ef1aa61bc44004acb859e08924d2c2ef08d218b40f5880b115a2c8a389c68b094d1c4651089d113f644b451145a58e221c4c00844a78c8644da241d06b13f50cf625390e4849b0bc44074243891a3e3c61c41a38bda288a01fc9ed0bda27da01cc24d067a288c12681a3007e1a34121804d0072009c5f985e90bda28b456785db2241068e12681a3144109360d185a5007e1a341218b69147e28bc4f5862d091a320c45d8fd11bee2f347ef8820807309342f1803886fb0fe465b4039849a00e40d1803f0d1a090c51f8a2f13d62754508862d090509360d185a5007e1a34126837d21c628bc4f589d513fe3f948f6862d06c2010c1778aca86fb3f7c12681a30b4a00fc346862d06fa28bc4f589d513fe3f948f6836100862b2a1bec03f049a18b47ef868d16d213e2126c03f0d1a090c50189ef146635b44ec41a38b4a0cf401f868d048615044d28b9918ba3f446fb8fdf104222ec6cc81a3049a0df26d6c9272579366e74789ca849b1d7c2f68d17049936664d2803f0d1a350e02683790fda15fc4b5819f1b59317601f89a50d1a090c6a146198c32366a60dc5df16892e664d2874b18ba2e645bccb7900212e664d2874b1fb926964d28a1f1fa22f342d2824317e63f7c2f48acf17c61bd470a8b58934b287c19e8a23134a2e6401c8a2d141a0bdc31685ed23b92e661218a24934b00fc34682430ed628944b989a713ce27ec234821b06aa306c4d28b988b4b0cf42d28a8c9a870db41ee8d430ef934f65248527147d34e679285168b4b148c19e803f0d1a01341218b691a7215f4013852d17e629244f68a010ad20d542d24d39807e1a3419e8d118e721cd42968a3113da10b44eb4d0d9a1a291a14fc4130e5d08ee14c829f0475306e4218ab5103620fc5c7862d13ce086c64181eb06aa08dc24b8b2297e7287c1218a25007e1a3419e8bf3091a18b464189ed13c603ae29680ea97e72cec460885b18710cf619e8048972718b427c4b3b8a5a288a43aca51149228c44f689d71426344451e437d949228c44f68a0113ae360c51e424d942e27c46bf89da80bf02140418714807f00fc3b1857f007e017c43a90fb0eca09345d6877f07c20df23d3c9e505e2278a3afc9f1232a27a201fc05f049a2eb443a877f1a4e0f8487d8fcd0daa1afc121873f0f4e3f7c70a874b007e2a3444a87ef11762aac50f83f10cae3a947f2405fa1fe093436a88751f9a017c3a590fb1fbe090c376877f1a4e1d7c70a803f151a1cec41d8bad07c20ecc51089fb207627423afc73f0ac215943af857d00963c5400c91d8817302e403e405f80be1d8c2bc824b80922a3202fc24d175a21d43bf83e11f9a092c36a876506a62e4c12183d700bd092e43a824d175a1dfc0b9824b17a62b3a125cb09049634f202fc05f141921d612686ed0daa090c60d46179d3e280a27ec40b086910fe5108527144509ee13d8a46884f0fe4906424d8ef6177c12643e3948e18b459d424d849a1d2c3bd877d02f6090c03383e3168a439c14f83d71fbe1ccc39686f50bb6172c30b8a8d0ed221ac0f1890f0f2a0b0c3168895117647a450f42c38bda29220f1cfdf03c509363bd877d02f61d8c2ef8067053e185c39942438d0e1b94161824d0e7a1d943bd877d02f60a7c213806709d6139c69c8243058d0936372868704990b0e37286870e660b0c37286870e661cf43b186170ef50b0e6118bf284c30b44161872c80eb13f4130882910ea01d42f9843e9b13102c00849419bb2279c6f28353036e25044fb87a913ea366c6cc86e51b1125066f28353036e37145848dc70816004428f870d0c4a250439780570871250620e89409b8f06dc6e28b0913d200744f6843325821e941e389f10dea279431a82f70a0137161708409086d25060db843308721024205840705ce00444f2851f0c021c3417b86250f3e16cc85b89e90e823aac7368f2713d63ecc5b680bb13de13ac2a68941110239544f84dc393e21b044f74dc188ea19c2631c4ef00ae318a6cdcd9b1aa136b60db91129b370f7c8454d99836e0dac1ee8bc308723af41738bad1aa236220e3c639112a071c34040b7816e27526cbc5db0f051e0633686730c82305c3c04d9386de379a6c4c3dd0f0535fe07c835b0f8632ec70d4d778032190c8554d758d1632526a1c3dd175a1bb43929247132134ce181830500f92fae6a8877a81af035c03e4b098c022c225f0c73d0e82436a594c63f0da6388244fcac909d6227a584c6030021213e42e884e86130c2403e496f92de203a464c6d30d4f18fc335866d2106246474c85110d6d065638e8629032a187a209c7090e1600421c0d09f1dad0b961aa838082371b4c36a86bf0dea1c2c35487090e2e1c6c38380110332064c6ba811b14ae0b945158a0914ae064c1f9843906a60e044fa841306ee2982209c3f314ae28241a9838113ea0dd41778b53069208445948ae503be23221c0c2ef19be2f8455342e58c5a2994109841314362f0c4fa8ad5156a10e41b6884302a62982109c301075d) (ReplayFast.packedGroup 6 0x294c4db87f30bf10fc670a876b1dc2199c3d48aff003a2b041f88ed71956009c78f82e705c22c247938ec71e5222941174f29a16e31fa793c22b0ed63b843338f1f05ae32ac0138dc300863c963ab88f310362fa278fcee119561afc78f868f0e653c7e3b58ee10cce1afc3d48aff19563c345be801108163ab401383f11dae00745608e151e063be4178898c9e1b1c3c347872c99571dac77086670f522bfc00e8ac11c2a1afc1748f0d081249c465885210bd2185454885d11df214b46558ec69e1b1afc3b58ee10cce1ea457f82e916fa0fc476b801d1582385400881af081610dc1a982ef13190fc63b58ee10cce1ea457f86bf07e2370c1748f0d0812102c5be80109e1b0ba45e288e1035e1484938926100210fc63b58ee10cce08a40138e151e1a2bf411483f09e1b1dac77086670f522bfc00e8ac11c2a3c3412a82290ed6009c6134f0d8ed63b843338229004e1ea457f876d05da0bdc77c83c7080e0ea468a8f0d045e4b6465a4f0d8ed63b8433387a915fe0bdc77c840704520bb41e383a91a2a2d6c36089bb130e009c00e8bf9066a3d1c04187571d5a1bd43ee4ee19c2a3b846a1cf0d1a863b1a78cc2ef03d60c6441b8831156a2a1456a8789154d2e462bc8d3b1b863b1c80c8b909e1b397c770cee11cb715fc72d4ee19d8e08bc3b580491582149c70a8bf91a7a1b04366898713763b82785c2ef16e240ea782cd3f16121e7a781c1af0e42148444c4ef9942e1b0450a4ef58d961b1c5294ee9858a0042771c7a90eaa2cbc7504ec98e5a35e438a4d3d9d92012469e876b158208bc5718ec71c2a294c36489b7128e260c770c22b091a16dc07c8c6112de223c17c8b3312453b265718ec71c2a350e2bc8d3b1b86086c07c822b085a123439c8f9097233b5c6b6822a95c71d3c3b5866715c60de45124ae38ed6199c5c88ae315fd2e463b58667172201245608e15045e462c257822a9723397c5124a97972a0ee41788d1b152e0c6a3e2c2f90f890b7e16f872c8dc31b8452986cd24251b8636486c1241d009e0138dc30dc20d7433349ad8d821b344dd8e2e923717dc4d646e18dc2350c76442318afe0492117ca410d8228fa115ca350d8228ca013c9f5004e0d54504402793ea3b241ae8667004e291451c848d14ae2ab4118891b045608bc5c89204846322ec4608b8f16222c8c118849c8f971f2c4474ed7a3c6280a764cec913ea0d6c4ef4ec99b860d6c763c9db0d82276275ed105086610c40da8eb385ce019a756cb090f492cde39f8b3689fb06bc27e4eaba12649c4584430f97721c041874ea991d62cb47a58b1a9b570efc6d5877496c31d445b088489d470d64177855e9d3f1c045924e9d836e174274ac6cd0fad34b63288d2c9d1f15e43b14e858cda242c10281fd0e253a066c0807c9ce315f404b4e458afe2fc26caca0d141e391450880491426149c6ca80390d0e286c2db8e1d247a273c025848d0ae6223c4498b33156a326c621845b13f241a489f8a1724e62792735c57916ed391672289f91b2a1a1c73589e50436283c013848d139e48f41ad80431ee2283440b8865160e08dc24e873d1d2939166ca86871cd627945068e231c8939ae7358377141939ae6ca868b1ccb15e43b44e398422112a716c64100f936565068e2d1b2a38e2716ce390e9638b44f285791cca28345cb8e4513f139967168e391e8a283272fc5791cb734ec02681249c8b273c6b68a0e9c7b1cfc6a94e399c5a15e471c89e5142a38b42bc8a1d0c5a283c2468c831182216c02c8a130a6e3c8c5df85c725e538e669d8a0c9c5b012471c8e2d142138e650a80491426284401c8a1b0b6e283c23485271856152c3608881142e2f6c5f185e91d6538de1778fb29c5b284c50a8a1d141e17b455285b70072286a6d8c7370cee0d3266bc1e51c5a3d8260eca0d007238dc50c423b803a1b543838c1d0bc235442ef823b1b6101ce293858f0b1a335c09b8073095938de5e689f9003a284c5b48c21142228546978df7142d38ce2e080c718690c263aa88ed16be16fc18484d90ee538be04492f8800b2ccc00287e09c5b1cd439c8bba9c1f061c0c6921c9c0b42dc2ae4907a066241c6024def835e1892632c2f70f6e1ecc3f1915118c932be2bd85612016035264ec0db0e91090e31682428ffb1ff42a6453586b214d245bc35b116d0d460108350892718d42494c9181b632ba389c0db193914ee00c8712894f006425341918c6a32420a8c5370321036e29c815080fb036c03e4141828201f20a3c14700f9035606a807c81a7034c03e414d829a01f2059c0b300f9054629d807c816302c403e409d813a01f200bc01702a1005600a8150820f00540834de993aa275c3f289de9bcf27b42db89ea9bc32a245114dd38bde03fc7354dcd860e2f226e3d209148905ce0b981690291369e2db80289b3315c461c91c0993b17746574c6793a20d6c4f3487d93a2279c43e8a1e930326046a3807c8703463c1c04143828601f2557c10101ae0cc24b5c52517010c262928c670ea90c1e18383088fdb1cd43b985430ca916861ae88f311d61f7455a8a8517b63dc464180ff0e6a1cdc5578ea31b4e1f8a1a2c737091a149c44788bb068a15ca182c04d1f550a86246852d1f05064606f85d30ac104961bc81b70fda32744b5402781c20dcc2be804d054233d409281910b42)) (q (ReplayFast.packedGroup 6 0x365415e83f30f0a15e4627857f0e96007420684eb0ff220fc4478d9900720bdc29a8d75168e120c92d8a21098e007c2cc899713ae17ac2db90c50c6e117490f45358f0a313c29a8d9505ee1d2c5538c67207a1b82388c7b31e3913ae20683171b2a0af41f987850af2313c2bf874b0e220bdc44a863509d6276c44b80f9108e0d2c263835b168e27c2388c6d30c7e46ec5848be2898f182c43e8d7513f5103618b8d950f0a15e4627857f081a28cc4ec848d05ee31844478821098e2892206c3171b2a0af41f987850af2313c2bf862d1c021e14627874b107e219c44788bb1b3217a45f184eb081a274c17b8a1f155236cc1ad89e8881b3c3c6cc862d091a15cc1178f99161a062c3f184d10fa2123417b8f8318c2011218bc2bd0e9610342078b78857b0af418b46e186aa0d6c4e64599946227f45178fd913a515c617b8d6e89d728d468289da87e316dc49143179b2a0e6c2bf85790e96007401c831714ba292c51a8a4113b616dc1f886870eca0d4c7ec8a05207a289a1f8ca53004e367218bc5790afe0c5a1a0c9d7019228f218bc6350f0a313c3a5801d062e0fc4407834110b60d4c3b084eb0a6b272c68289e889d700e46d98c950e210fc617b8d9486831d2c407885b1b3217a43d286f50eca1a345ac89e8862f18d46ca8785189e086c17b880f0fde216c55a8d990bd21e9437a91ae857b34a45848dfa81ef14b42f780f70ae100162db8004845f1a0415e867a8457487c2a582f905f6221c54a88691299076e031852109d63d92013c1db04561dac0138667045e0d04246857d00963b1c18b8ed7014635b46c88e391b850d063b580270cce08bc69d8dc304560c5c76b8e15091a35b46418ec71176382c71e8ae2862f08ac3b580270cce08bc1b6831711262ad4732876b004e199c2468e150d1a1a0410d8dc2862f1dac0138667045e028c35f8c39062e14b47638ac11c4615f404a8a6e862f12340518dda845f08ac1a0822f0ed6009c333831706da012456085270b6e028c1f88e150f963bb21a0c76b004e199c1178049158216dc0518aa4862f1dac01386671dae08bc0248ac10a4e028c70a82ef1a4a123411540a38ed6009c33380a315fe0c5c02485ed15810c5e3b580270cce38546a1426185de07ac62e88950a46354a051c0a304c21dac0138b910ccd09863b580270cce17a43a58fa7003a2b041f88e15045e16dc2938d3d0d8208ac234854b110a240c3f283b312b20db464940a38ed6009c72d866681370d0444a402784560c5c17480270bd20fc4115876b0ea223ac5ed80a3165a2bfc3c983f30f1e1bd418b86bf0e5e148430a88e1086a10dc76b83530135028e2f4876b003a328c560402787e2385435f826104561d444798ab5004e2df40078c8f0f49009e1f8876b01463b1c115875111e6206c16b82e91b86009c0218be884c30984115831787e21dac013875311e6206c6e180a31d8e1d3c021868f062e0b5c5f4431787e21d4c4798ab51c2a1afc61b872c84c30c5c0d781b504c20fcc174876b15fe028c3a783f11c2a2fe435f804b0ea223cc4758ab5165a4c0c3c8879317361bd48c589bb20061cbc2fe85210a3e2b040338011173e17cc201859912b23aa2130c2e90ed62bfc0518ec70e9e0fc470a8ef50d7e09841a9836508623b5c1d99105078e148477c872f0e661bd42fe8ac104561d4447688f311d62d7c55a8b2d0eee3a7c57087910b7a0ff43704261862e06bc3b58aff01460fc470a8bf90a6a148428f88e10456012c0088ed70eb223b447988eb156a2cb45429303061e321c4dd8a5304c20f0475189ac84c30fc44798ab51c2a1dac57f88eb165a0c3c981874f17f209842fe8ac1163632ac63d426185d21afc130825103be3552655c76b15fe0fc45fc8401163522962de8da88a6b0ba43b58aff0e9e1afc39787330dea17f47718ac0862f0ba41f88317086a10dc5e283b306a63b5c04d86250b662d8a04dc0a31d8e0fc41d982ef15ee1dac57f8bf91dea14848758ef90eb20fe487b8b631aaa2d3c5c28f2f0522059404d431787e20c5c3aa83f30ed62bfc0518ec70e9e0fc470a8bf90d7e23ac59687930f222e0c37a918b20061b042fe898713762b042f98ea90a6a0ecc5e18ed6862f028c1af8ec681470fc40db80a3045e22947948c7f00ca0b9c2d98cab1dc24cec1d99105062e2d8a770c74f07e21afc3b580270d1e2d8c3968ec907660b4c21a4cab8ed6028c11788a518fe15ec849851f0b663ca417381b707e232c4008840b09fa17441d9802716c522960db874f0d7e229458482e10812174478648a58d7e06dc2f480a3045e15ec3a783f10ed62bfc45280271a121bd46558629188a42da655c57b0a42147c347804d0e5a0b9c17080670022067c6b048a58ed62bfc35f81b70bd20fc417485d112724cec1f981a10f2600444879129170a14845779105062f0d6476b40a3862e04241f880a30bd21d3c1f886bf0ed600742fe85ff0bf62bfc00882e10ea21cb493f88ea862f06dc084874f07e21afc3b5875111d62cb4051801d15fe17f418b806505ce3b243968a910dea29ec77c43178212028c00e876b15fe1d444758bdb165a23cc55a88ed17f2463c312852100ce0c5c8cb81550a4a25ac48d89ac814708ac3b5875111da2d7c5998e1517f22b043f285b70a4e1f8475d8ca102c6028c1898469019a) (ReplayFast.packedGroup 6 0x1cf43d1402b8f0a2e541dc82f10c022c24387927105c218343088615086e0d4c18d80bb005619c42b3862b123d00ae00e82c310960ee4178845b1d3231f452d8a4b146a14b401587569c4318fc38386b71232361634490028fab0b0c4a7898b011e212c6028bc104ba04c43ea4d438a1e3a643384b79909638d434c8b7899cf162472381bf08fd31f635c86b504b21cf4673838c96f338341c942c3815e0b0a590ca23104f14b445744898522447441342c380b60b0c24483e30d1a46ca4adcd4307c523462ae8ef725a112261618b950afa278424483e28b170b0c5ca858b11a200741f180490afa2784244c35715e2077c2448a2c91a30b0c2c580af11a1247e627889491a32ccc52885790afe291c2db82408b170b0c5bc4323954e086c19142c380b615e45ca83b905e20b0c4688a250d0e1da41a98af10636077c05d858a91a3016c1618b9507720bc4316889511a2279c1aa896491a315e418680e709060c6c29680bb1e46288a161c05b0af2023c4258b9507720bc469d8e5f119e2bc418d81df01763c8c46889650b1629244da89831abe0fe41618c048b1715e43438b770e7a1cfc4788ada85872e542bc8d3b1cbe233c18d80a102ae078405d81df162e2d7c02387b70b7620943bc86bf0d8e3cdc15a82b90692210448787950b1622543158e210af23c8c16148d1972a0ee417888cf06362bc458b808f10962d7c4e5896713da357c1fc80bd136a301414281bf1c1a2a542dd88110ef21b2c0f848cf861a1b8475f446f80e204e202dc049172a11bc02d8a3d1492288c367859913ad1b3e3438e1c80b711bc5ca82f100b6288451f86871c3a27545468357115e2bc452081df1651016e2938dff0c560ee429385b705e2016c5128b95207627641bc80e7009a27bc7d583551b09016e5af83b90ef21afc599868700b619aa237c2f10c5a2a3444a408f934e1b3c4d788cf137e02340478b9505e2234457881df0912266c0f589b70d0e388c4cb846f01f231f494844899a761a341bb82e90afa1222237c1df00da01ac0348053009e01444e3846f0e9636cc4d5899b03d626dc59482a12425234672f8357132d1b8e24686f70dc5233e1ac88098eae2c847cc46cf96be0ee417888090ef21f0446889bf0f5211bc2938fc30a4e22544ad8053123e014459989b5115e18e475386cf0f6e233a468ccab1366149c5af880907721de4029804f00a20bc405789c7134e22bc44a862d136e1b3c34388d11c3a00a47c248098a8216dc4d98809009226fa404cb9507720bc44048545253d202640482f1077216dc23787a916be40cc35f874f13662e5459988951c56030c18f81df0c9e26dc2fe8e530ce538ae178889516be11bc3d4903300d601a4027884b1c56200c41281391d6e11fa715c2f1112a01445ca83b91026209c1ac8d1e904f193c79a480996be16dc23787a9206601ac034804f10962e541dc82f106c60fe418d8c051782030c2a28139112a20144138eb6834f0d841dc8f5116e63b947588809196601bc019836111ea2e240d381109bf711047434dcd89b2135c3bc4dc38086397427a84d509a61de26d4c22907c6298c1b3875711da2e545b98e2b11d6271c4ab89930fae0bc49188e4704be1f9a6c8c5bd16c535d603280610bcd350e69d8a2c90d70f8c1b8886a9a7b351c03e4d298b8e0122667ca91002132ae2a08048992b0f8c4fb836314c5323e1ae89f6990f18cc17ec2fd101511ee2b0856311a611ea612c5c7029617fc6124c7781aa158a639c0190c8e228a633c2a302ee019a16ac1a305a9317e0d1878e986f0b0c65489d897f3292c2db8a4095872b0c0438e98972703642b04b91860e1d225bac9e1153628ea59ac4751b9913ae07084ea96372cd472e4ae39aa622ea1f1ca3b13ee0f8c0268a9b13c22b8c51643e39636291c01c8a65009229442db8b7514160f8c52c8b798d0e46ca5baca47007229940248a510b6e09ec51d89f7153612344f0913b0d0e03446678cfa963728ec4fb857f1536278257fc0d50ac12b8e2bc8124953725e439a8a6f8e7210b24bcc0f9091a086c6308f91112e1cdc4bc49ad835e22624acc1990029248e180898104f22a6c0a448a38d6e1aec28884c48fc7019427782c68fa3317c77347cb80fa0cc23b0c88117b625d23acc579172d17ae06f85668b330ee481d4535877e3bfc7b444eb890a08145ba8563066211d46994485866613ac19b4443819e000c63b410b890a110c7a9810b093913ae3a288a31a6513963218e2c881b2c247f48010873705dc1d642bd8b7a1f5a057c74b057a2ddc05740ed80ce42dc30f84e50ab902be07682bd18e60e6c6fd82d30e1a1c740578010873703b418bc70f16110936169925881db09343a582bd0ece0dc40768b971e0a0c5c6ca82f7172509363a582bd0ece0d4c1cd8f051b2a0c5c00e862d081a3f6c1bb8039098e18b4688824d0fde202c42d8ab5106213ac4f48965147113ae2468c611fad131e4fe89cd085a278a206c9fb057a31cc34683170e960af43b3835307363c14206801d16751036316803914563654405883112ca279a1cdc74b1e0a3f7a18bc74b081a1e8437a840d0736289418b82bd0e961d9c7ed835306ee27640ee89ef1c2a03e410d8f6b15a9108e0d78010881b2894204840b00222c2415e851f0846428a18bc74b057a2e5c51242bd862e)))) (q (q (ReplayFast.packedGroup 6 0x77c047884b172a2d7c1dc82f11abe0fe41ab812b180a06fc14288890f4229544b289f305d2302439987310d7e1c243bc8a5b0b6616b40c8488993ba17a42fd8d8f149a0ba42968d7f13e51e8628f8b3b1af219cc1738477216e13ec03340bd80560b0c5ca83b91a3e02f43d0888906ae277259dc6e9103e42dc27d488980560b0c1dc8b951a3e02f43d0888906aa27ca444c02b058602f47d181b716760bc41dc8b951a3e0c7c05d87a1131600841a9808f10962d7c17486890ba22c841f98c051782055c05081cb00222e7c1698c111112093c3968a5b03ee1afc12d825f0ef2104452180db222d104601085bf0a8a10443eb41cb836e17444c58b5f166605fc0ce9111146e15ec5218525112a0ce40e58ec510061f5c09c82890b6e1de259dc02b05860bc41dc8b951a3e0c7c05e87a114c6023c4258b8f1abe0d5c0ab80a114aa18b451b8a5500422cec2a080cf0fe6195c6458e94967728dc52a8ae714852c860db846f26711fd62c485c28f430c343d4920688df147c6bc87311b1e35ca05ecb9505e20ee418f80211a3e023c4258b5f20661ddc26d8165017a192c2378b210f7a3d3440287f516760d9444a8699071a0e4c0c280a10f4204e259dc08f16be0ee43bb903309b62e54178831f004202f4325816516423d34237802b0586212c59d8a6296f32d7c819884b05e22cee44a83f90d323012590cb950772347c1ac8b5f05860bc44258ecf00560fe4531446f972a0bc41dc831f16be1ddc0b290331a3e023c4258545014a11bc1448ecf072606142c4813910061fcc590446f814a15140b284db00421ef43fa8b20817b2e5417883b9063e2d7c3bb81650042347c05e8545014a11bc590c357019d2c5e20986b688df2d7c1dc87772066136c015808f10960bc43f887f50ffe1ef47b182891d9e29641c983fd0b1204e205ecb9505e20ee418f8b5f0eee059481984db0042347c161808f112a11bc1b280bd131629547d792da88df0bc45af9033004e1a445ca83b9063e347c161830d08de499c52a47a18fca033a237cb5f07721ddc0b2903309b60084047884b05e23d8c7b087bd0fb620143fa88290886098c2db846e8ccb18fc868446f96be21241dc87772066212c17885450186225409c8185180a2f042378eb689d32d7c1dc87770b7a40cc26d808f10960bc467384e88bf33cdc60244e9891222520d4c08f16be0ee481987770b7a06a42fc44119de222520d3cb5f2066150436483b9190a1ddc2d984db011e2e541788b1715e20c6c6d285c3017617e471a8561102615ec0d480010062258c0d381f08353136c047884b07720bc40538ce71129029e31e86c916f100ae00e81a9167613a40d48b5f077200ac35f87790b660074161876b05e20c341c3841116121c3c20482e1014e1cc43d083530cca14b452647a18862455457c46658e6a148c35f8b95171e0c6c05d856508b6199432a898d1491104627481a90a462d7c1dc802b0d7e1de42d9801d0586212c5ca82f1070e32c416087a507e6102c5e0858908222932160ccb1058113a65f381a885831c342118bd283530bc4015889516be0ee435f8779003a06a431a862d17f21b4c51f85b7149106a6178802b058222541c38b5f07721afc3bc81a90b662e543d084ed09d232c43d2840b082113a62f48b09014e13a43148dc50af60d4c54cc75711d62f6c6cc44e9998606d440f8e14814f2c2420484e90e4e184430a80a68f4318d43168a270da62892053c0a700ce2a0c2b084eda1e2036a208c0110a3e10441ac84fb0636207c05d85651dee13b469c42c185e20b0c00e8a9914b62254369862d14a906a62d987070e1a1c3c38c8b09002218940d4881f104100ae00e82c305e200ac54c82c10e1a1c3c008802b003a0bc43d0840b16411e8663287a100551e8e3878b090f461c34008866d19e219c2632c2c10056007459d870d0e1e00440d78b090f4600743c28b9516be0ee417883591e92313c29186f50d220d6418d80bb18ca15ec2968a311c9e275a632c6270ac21c742d9866d004e1de253cc98b129e29e20c8c8c71096262c4a78a4d1c6a04cc09a8e0d18ca1b1c0c849c185862e5452689ed0d8a2922160c02b05e20b04161801d05e2270454cc82714992706226873f0f0a2e541dc82f10f42313c1ac831b0176247c58492710c1a18442b0491f8f4a003c5be851f05ce109485b86248f430bc4457444d8f421e7c2048b0885830074590402b87720bc40158a270e0e212c63e84a3003a21e43b58a230a5a225431586b704b20e341f987a10f4a3ab439f85e90c020b042c68e99239a16cc2ae8de080570074161808f10962e545af83b905e200ac48f80271496261c4a58a53089a1de457885bb0b7a07b43eb8ce71041247e00e8785058621e44258b9507720bc43838c7d094627043d092c11d5a247c39f85e90c0249c417083531d3218343088f0d063615741ba8c4f068222542c6862d0b6e28fa4e0c3f30812301458482591fe21e7a48fc70725823ab46618dc480570b0c5ca83b9061a00ac0ef8d1f1c42113228bc63f153111361ac8a5a805700ac205840900222c245be851f0e1a0b9c21286250c4e42dc22689c10ce11136929922707d3113428b402b8ed600ac65892c10f4a1c341f4891f19e21e8c3364cf1835e33c400e871f0e3a13f431286270aaa33da48fc6710f47) (q (ReplayFast.packedGroup 6 0x2c84127872d059e2e7c1269111034231a45a58b8c8397212c1f98bc105e202ac6f641a9832202f442582c3036e27cc2e883f3180a0a140df8bc10056262c0478b5f16660ee417883870352072c0bf81a107f61de42d9862318fe0b3c11f8a4287f71b2c24542cf8af648420e5c1b713e617441678418832302f442582c3036e27cc2e883f3180a0a140df8bc10056077c011808f07720bc41c380bb02ae02840c88a5503520b3c2558a5513162ccc888857b148601dc64d85250b7e39e444a41a9858627cc1ba80bd03be0ba44c5808f16be2e3c1dc82f1049e28dc2fe8a4d0f5e04cc3ea8c8b09161de20c8c0a102ae02ec0db85d106ea0ba434481cb16422e7c1274071858600044c58181017a008c047884b172a2ccc1dc82f103ce07840c883530636357c1fc81570142301451b81a90af6290c29283390f7a1f6c6268047100a20a454b8dfb1e6e0fec03885b7027106a61dc8b5f011e0b0c05e81df0046060400081eb03ce2e54178819106a60c6c05d884b1abe055c1fc8c05146e09640508a5503c206dc0848b330352296c208854109d2293442b87790b0e3d32274c1eb14aa18fc36985fd0d6e13a420945878a4e0ce2208c6d31316033c33287f1149a26d454a41a9817607840f3898b16be161c3bc85b308223ad40d485bb1499161e4c586c70d3206a4725889489d308a4026812103d629540ef8b5f033e188c2d987790d7e19cc22d84e907f707840f3898b00462ccc2a981a883230b0c05e8181000208a40db808f10962e5459983b905e2357c1aa831b0176055c050883d01de386c422885b045220f4077898b004628dc02681290af6290c2928f530672011a000cb9516be0ee43d4877700020d646d2406f817a2d7c819829107721ddc26d808f00461f6c41487d710261ef4402884b05e207c46428263015604e403881850bf1000605e802316be1ea481983b90eee136c148808f0f7a2014626818110960bc418681b7055a122400088951bca17441f98c05178206fc05585890b8604e40378e4883030b0c1fd89dd030206422a2c6350dc5141e369866483030b0c1dc80bd172a0bc41b08a3700863d4406281e10046212c0c08d5e89d31afc36384e88303262c94880f9108a2e2442d81111ea6060438841a983d6079c4c5802316be011c4da85c30ef2346c7a6419185860fec4ee835707f60b0c4ee8b9507720bc418d80c91ea203144c581a9032202f4011808f10962d7c6af83f9180a06fc14285070ef215143eb85c310261edc2c481f10c6222522a2cb5f07720bc404782c3017a06440d483fb172a27740628f5106360324521884b1abe0fe460281bf050a141c3bc85b301760c341c384cb0b7629342a28803104a04e40388e0f19f23cdc420890f084d151629b898b0046204c3db81f10876192c757450793e60ba44c581df0d7e400c0258251209e05fc24586cb0d8e2954274ce7314b5122e01187bd0fae122440287b7112a14cc09c43fb972a2d7c1dc87a90eee0ab41ac81a79b4a0006178808f017a008c5af83b90eee40cc26d8489112a148c14887db1052212c5ca831b0a8a170c15e8589000225ec0d38262855b02f45af87a920660a441dc877709b6008c047884b172a0bc436283f906c62f0418d8da51e9a2de42a287f4835302f4011808f172a2d7c1dc82f103521ea4819877709b60a4415686c507f20d8c6d28aef1e9a2e1479742ad8f520b0c1568963057a17f44eb42bd817a2d7c819829107721ddc26d8023011e13a415e42ad8f520ee41788af70b0d06a605e80230586023c4258b5f171e0ee4178898b13ba17f452681a913e61a2452a8a3703da07944da862d112a322c7238e0d104a1f5c13185bd190106a616180bd0bfa29340478b9516be0ee41788361018a3d443d08a371b9a16ec021877909aa133c0d4848b0be21c042838865093506a616180bd0bfa2e5417883b916be29340478361018a3d443d085bb0ef21b1c0f38023131607844da87b7104a212c1318133152a21ec3d98a37008637347668e3114f230141568239103a2c446e1419185862d7c1dc84f3032206a41fd8779111217f452648898586262c05e8023011e212c1dc82f10b7a16ec3ea838f08fe0a1470947d58b7616f4161898b017a023c1788589026a1e844f9868914aa07b47e047a19316008c4da804687f7147c0c881a90faa0b0c4ee898b09e6021405e8023011e0bc435f876d0bfa29341fd8133026a04c43d086c70d96296c52a84130d121cbc4f98a3705ae0d8402189b51c6208e440b87ab97b601621fdc0bd0046023c43c884b07720bc41c7847f0f160ff41fd81bf0f56163a3d0c0bd05221afc161898b0046023c3d047d58586262c2798085017a008c0478b5f077240cc3bb86bf09b60a442fe8a4d0b7a1e8670987d514b63d3420981eb0e5e0ba44f941a989e602f401182c3011e2d7c1dc87a920661ddc26d82910bfa1e842a0858712c6275c0d485bd1e9a1f5c0f584e88b0f02f45af87a920660a441dc877709b6008c0478b9505e20d940628aef0b860fe42c347a1817a2d7c3d4903305220ee43bb84db0046023c5ca876b05e237a41b28af7018a2bbc4bd8a3d1c26161a0c8c51f017a077c1618b5f077206443d490330eee1afc2d9872b0e12145401387a111bd06461618b9513ba06442cc8a4283230b0c4ee851f017a) (ReplayFast.packedGroup 6 0xaf675380fd0ec10ade01c8a4c855b012462f41a98b7e37c2048c0f9069a0d3c39c818d0f85013e04889bf009e26cc02485790559013e15b81090352270c04889bf009e266c05789c70bda0ab42bc89af1356012c2db848d154a2f744db80c9227e267a156c091055a26fa15bc091137e013c4cd80e7132d0ab6027899b1a76269a0d4c091035109ee34486e51f7a34d45a2877c849b06dc1ba8e9d267637142378d88847f147c00842358bb23d020ffcf051a7e1c3420641f780022d320f0c79718c60b02048c0911011072e0a08066814716dc64d40938e7e15ec88b80df12610146029805081230d4c027899b06b20d7c4cf8997134e06dc1748e9d02060fcc1d9910507ba0f1c29089c300da271c3d4808d0c4a17a40d082eb0aae1062046c5b309de3054045406d8a4237142058b0900221894277926080d70ba447688eb16be2cb43c8878f07e62f1475e8431035e0ecc2098775014601a63448bae80a740dc0fa80da80a3038481b81ff222d013e02789bf012202341ae8f24809f3e64027899f10da1f24048808d06aa2fa2027c9a71356086c0278091011a024c81e874b138e30042a2886d13761f2459481df0469013e034806b00a201b40278053241e18b410d89ab180212345f28864837f176c372912a835300e44df41a789c21aea0c8c56508b60f520c0c77515ca1fb41de83bb190e07ba09cd2970bfe16aa09ac00106c62d32085c1af0c360a7a081c36b2671030613883ae817b0da45b3408f817a00e4532808f07c61a2c0608a47147643fc4f081031ad62f840248a0b091a29440648c61153e1f82081cf7d07c502f61f180bd1a9203a451640c1809209ea05ec3e30d1a29640478c4f10d6291c1f180e70c5a28ec24689e1009603e46308f910cf2223a053c66b0cda11dc0fb82010e26019a047c57912b501c60fb82011921000e40f86e9259100061dc82f116be2e54425808f005602f401180011326000c4fb8c9503c20c6c05d8071014e36945b98e6702ae03043bc89e1148e0e3c23f81b70af60adc7918a3b009a294409080ef136a239410d83f70f6e210c46c8825156a3adc34040a780e22e541dc82f1005600040018c9506360b0c53189f70d8a02f40f08e511326008c047884b16be2ccc08181350fb61f5c41487f31c8e225405387790b6616dc5238a3b0eae23cc475886917b604e413184430216383209cc99300460bc471a80471b523ae497589e0814f029c7a641358b06325418d80bb1b9a16ec3bc84d5026a291c13d854a826b32544fb8a3b009a04bc4f081b70af604840778b5311c904be6e48cb282072e541dc82f1005600040018c95063602ec1618a6313ee1b1452c80bd03be2d7c52881031b9a04bc3bc85bf09a6291c7918a3b0af64a1c3ab412f8d8e141c52f4103805600045ca82c314c6000c4fb86c514b229442fe83b905e202f40f08e511326008c0ef808f16be313408187790d7e19b43158414820702f40118b9500560b0c0008a63000627dc728808f189a0ee41788c95063607844c985c31c92030c44a8637008d01c601580011459000e0158001145a00ac00082c314c60c34903800280df03e42968770800700ac000806f14b2000c4f080bd03be0b0c531804b0d120ba4128821101f226f442388f72295000e015800100de296434483b9017a077c5ca82f1063628ec05d82e9000608a4011808f10962ccc0db83751d3a2c8412783f3173e30140ce81bf050a048c0f8857b102a291c62783390fb501be0158001077202f40ef82c314c62e54178831b00de02841748003011e07b40f28071020627841ba8e9d049e0fcc1088b5482070bc404782c3005602f4000800303ca2e541dc831b00de02840f6807103be298c51d82e900460424025875704a223ac1088a85137a0d2407a83f5020501be1dc82f1000600ac00082c3017a023c425838f08fe0fcc0df828500dd040e10889930eae23cc55a88d9174501c6114899300462e3c2fe868914a229640818a3a80df2e5474e89e11ea208a44c98023171e01c45288a3b00de1a2452c81038f5e26d46458a8e80df0ba40378a6280e30ba453185fd00df278407c81df009609441088b531379000e01580010586212c5ca83b905e2000c7d182e900de0c6c5b9815713c2040c1c7406f805600041618a63061a481a001c02b00020b0c5318b9516be0ee41868777240e3692000c00300e22d7c1dc82c3005600047d18777172a0c346f582ad034d000e5af83b9058600ac0008fa30eee2e54114800321423692001cb5f058600ac0008fa320660ee43bb84db017a0a44011808f10960bc43de8489100a225409783fd12e60af40378003174d04be5af83b90eee02f44258c05178206fc2c4806e80e30b0c5148001817a008c0ef82c3011e212c5af8b3307721dac178830d070e060400081b700e227cc17483750ba24ce41f99155180a2f040df8285032206a452a81f10d12204440a8b21049e2e7c0d0812f0fb6373409c80ab026a29340e58a430b7e15420e5c5c718fd04e60db85d105d20dd4344824f16422e7c0bf87ff13162a544da8138825f262c0aa812f0262207c54a8a4d0ce610ec23c85c7238d06a642582c3036e27cc2e883f3178204ac1ba82e9267202f40ef8b5f07721dac178830d070e072c0d4815502b604c41f78779149a0a9c32785fd112a))) (q (q (ReplayFast.packedGroup 6 0x6dc0da85210131057639f90b702ba019a09cca3913be35b45044095827202520edcd5314d90256694809482a303e41ad834e812b01243a5808f0e821cfc0a882a518d62efc2bc837b0176459422d914502963bdc2d485e90bf600440c0922103b6413413482dd012a3fe45a186bf23fa479a04ac0950ed20cac19482a88303287c512848d095500c601883e2809f013c0c047dd809e29e23edc04f1e990016018804f000909860188260845700c4115433d809e00c419e47d9806231723ebc04f006238ba2d0c031009e168203ac031009e01d236dc04f00621b6a023c04f0062011a3eac031009e23621f8c031009e0fc23dfc031009e1f721a8c031009e0d423dec031009e3e7a24fc04f0062127a00dc04f0035004e018804f002507be02781ee8f7300c402788a88f6f013c86247b58062268a3d9c04f1c7d1ebe01888c48b8b013c2e247a1809e3f823cbc03110551346027803109a1154e02780310aa51dc6018804f1c191d86027803121951d7602790d68e43013c86945958062013c2ca47138062391a388c04f00623e92380c031009e38a2371c04f006238221f2c04f07c91b160278f5e8d4f00c474b46998062392233ec04f0062390a33cc031009e3b322e1c04f0b851186018804f08c1001e01880068cdf00c43dc466580621eca30dc0310f6d17f60188a948bf300c40278a768be3013c01887de8bcb00c402787be8b1300c402787d88b0f013c3de4557809e1f6a02ac04f00a9151602787d68a0f013c3da4503809e3132280c04f1c6113a6018804f1851134e0278ab2854b012439f816b0aba15848a282a5012a3532152c0490e7e05ac2ae856122ca451401e82a51a56397c76a416b8af201220a8c04918d62efc2bc8cc1228a05440b5881e82a305ac39f900b126207ec0584139809215e45df8d290e7a05443698cc1201611dc59480a71d0a246409c4151809215e40a880e70d1a39941b88f6682a301242bc8bbf09a60544092914089a701245df8d290e7e15e439e8f671dee23e495784131b9d11ee45e889111d247a44ec41ad8e7a19ac23b8475027219b42bc874b0e821cfc02f8381216e24c42b0915f02e206b21c0c74b0e820a8c14e8ba50752100c76441398e7e1cf445186b71a52104c09c81fb07010496092841288df1cf48a08221216e2cda161c687103e242a105c48d17b9078e7ef83d713ce287c2468322835b0e543048622834f1a1c8f58125015e06b41ca8609034d06b639e861b02ea1f8c8798066834f1a1c8f581250ed200e439e83950c4e004438c82cd0cd619b40d38d751116305a0d3c0af06a6013437a8741216e156c1518121174a2d0c0778fdf1b2a049c0cfc9f525120c8a093c35313f60b0c41f834a824b15fc0268125007202bc37a873d010a017c0d684d3024e1d740cf86270c461c6469481a7165219ac48c8e990d75069e01c80af011e188c5128a1f0c4e1c6439085210dea069c0f1820b0e7e12348f48ab51222317c23790b704e20aa423d80bb095718b44fd8d1913cd078e7ef86a71446289450f862d0a01067e3a6857f009a04940d6808f0e8217a42ff81a1033e066c090897d07ae1e5448788bd143e232490541a780321d3401c86270c46148438c84c518e6069c7fe928d04b22ca47ef83d71b2a42dc5158a8d03c648dc8774127835a15fc09384ab0ed1134e0d6857f06e644ec09384ab8e3a067c31341d3878e229a0d3c1d303a2069a24ed02b14ae291411e8aad0cb1069e0d38c7289173ff42708c728913013c018848d117e16843ab446f944a358c515444385ee286221dc6bd0a1e138a20ac1d301a6190410441ab803a0dac1e3830116b6101c20a88ff0356005c00a80d3066110561e38800882332d452243f5803242c2192c1b71a661d041b58411089a048c1ca832507e910463a08fdd0b3510360d0860887eb1d047ee84391dd210ca08bcd33155d040633786730e8a190c320881f01ae0cd201bc20306d20ba4344810104ae093c01a914f18d2012c08b87e8806b0da4344820305d2095c08083db15b6190489c80d3009500ce31f86d320d21cac28f8e990d6900c64bb803512fe14b41fa8031006600dc6818fb5112618d43168869130e260c59e849c806b00d44c78c1312e500d6206898b003a264c3d48977006a00cc01b875111e623ac55a8bdb0d021cd4681440d87ea103470e8972881b0124732835318d602ec01a8031006600dc4b18861021e1ce465c87f687eb00d401b83f5131610344c1862d174622ec4608b8f10b624f44bd841112fe33445df441187ea262c01b8035081a260c5d188c110b600cc29685770bda02bc047440d87ea1a1c4c543f58e9e17f44bf852d006a00cc01b8f9107ea18b44c1868906ba259a1fdc6430c8231da1fac757195a3c3a1f1c2f922b50e2e2c7838b0f250f5613c8271028e04f425c806685370f5436a8af3007229543bd8b0f05362d14344889e87ab00e436a8a370efa00e42f28a4308d218b436a8af3140e0f3450c8c1305e20adc29383dd07aa0ba440589f3115a336a1eec52116890f560278039079a28645a28c13056e179452185270daa2bcc50382f109960ecc234862d0d22253c4c583d50e5e298c37a8dff10161cec45d88ad10a23a7c33d867d0cb2121c0de81ed1c1a140c766838e87ab0f7c5a283cd0daa1c1c9388ac91f91) (ReplayFast.packedGroup 6 0x49c049809500e22a343a5808f000e2d7452289ff13d6111c5178d95091a016c1554007824e024c04a8071151a001c4f68a0106ee28c424680e90a761a2c70e804b13ae094c63081df111e2e545fb4007824e1d2c049808f0e7a001c50489fd13c617b42db848d1a7623bc55287d10eb615fc4498a0308b6012c55a866b0da628142258211170d001e3a5808f000e28e44f485b70052039c4e940078e96023c2f682ef024e02540498071151a1cf424688ef124a44340ec888f0c6a18e45ca800714ae29744fa86d30d1619b470e81df1b8d001e5998b7f10f217b42db80010fc20ce415e80cb000e19bc43b880500e5049e3a5807102ba01340cb8127012a2a340d18d9911262ad44478b33011e069c4f489f51bce1d7c552854b039e27ba0d3c74b00e205740268197024e025454681a31b32223c5998b7f112e211c4498ab5011e345c0d389d713a6277c4ed85b706e2152c0e7c45b20d1069e10d80f906b605441a6840107fe1cdc17c82fb0655068e3a5807102ba01340cb8095151a023c01fc5ed007e28c40cfc97913ad057e0af80c70ff9065e118809282bb024c69d80930eb615fc025836d05d2112c12b81cf18d2089c2d388e0824f1d2c0388093012a2a3404787410e7a2d74517848d024a436c2238a3f1b2a18b4959412580e2024c04a8a8d009a08c407640a78bfa140a049c0a713ce287c0388095151a024c4bc89d081db27ac4ea8979145d029e049809500e21d2c0478229014e2a3416a89371446287c5108a25111e224c2f6848d08d218b41218b8f166621a455289250caa196410e8c1f0b720a440f740a7812602540388a8d0e96023c3a0873d21b60b5451189d1144227ec44785ed00520bbc4578c990b66378451383b31da1024e073857f00e2024c1b987690d0e00e404a874b011e068c50f8a211bc22a9451240998be2140a049c09500e22a3404989fb144a279c50f82ef0549024e026857f00e21d2c39e86870ed20d4c0498ad915b62ca43368099036600e42bf8071012a1d2c3a080a7024205e45d4862323361032053c0190e82166c0418daf032d0266053808e812715fc343876906a61d2c038808f0e82246404986d30dce02646338c31075e029e8fe81e281271a1c038873d0cd6024c14e82c7040e148400c8478813324642bf86870ed20d4c01c804d0e96023c3a086d3103e1ba40d98207024203bc08381971b2a3f7c1eb812723ee067a049c687175e24642bf876906a601c43a5873d0cd61cb423c86f5024a0064103838103c501c604a873f0e7a15e404c868701da057403880e70006024c335866d03f611d414e80d50e5a069c2b0407182ba03b404c86871cca0d4c01c8579012a1d2c04787410e7e1cf402591eb014e1b4c40f85dd0ac201c40bb81710c52188c28f87270bd2182412887fb042236541eb8b27198a20fc422858b10b60d0a0aec0ed0af202543a58e5f1a76076c161821b02ba27344fe8d11091a0fb20aec74b012a02640768e5f0af234ec01c813903b60b0c3438e6506a6023c1778aa7107e21042c5890f1b2a05740d68a3114fe2b1a161c03f13c6272c4f4860b197623a209cc13913e9076e3a5808f012a03b472f85791a760fe46ca815d0586076c44b8343035a28d468886350e750d0e500832980b227f2161c7370e720bbc50089fd157643720edc5791a761d2c04783f91b2a057472f80ed03b6281431a84c683b7211c2bc8d3b1cbe02643438e6506a6076c4e989e901f223920edc5791a761d2c04783f91b2a057472f8095035b344424681ad1ada36f431a89da835b12344e589f101f218d44b7415d81da0264343809500661b4c5948919035903b604c85790e7e1cf447c82c28133026416e8343012a1d040ed836d0652086c0769251065e077c68a815d1466274c688862d06b60dec11982d7086210e41f98193196e3d1c1d78d9486f71d0440c88171c022a146ca8c3b02a1057604c82dd06520d0c1b840ed8af21cfc47c80950e9644141ec823501da05740d7842b127218221b8c21b0e9602540478d1112f2275c4ec85ed04850ca604c857905ba0d0c39f88f90e96025404789ed007e27bc4f48d110c5a123467592b309261bd46ca846f13e10b7634683711cc9076e4f38a2501320d0c04a8a1f0c5a34442468c831182216c53340998af202640738e5f144a287c4fd848d13ce18b439f8d53110502663a58579011e026469d81db0bda14b40c089fd1f1627344f1848d1d85060617788cf0302274c4ec89cb054b12343168dbc83030bbc07c81810c5a1cec44a8847111e0d34474821b13d106064f78d6d146502668bf8483013242dc2d9874b011e1d040ed89fb13a217b429682ef201e20341f983d7113a33a47bb40998af21cfc2b080bb0132039c72f8180813315e439f85610176076c2968ed5013227ec512848313a20bbc31680f9054a1cea04cc73f0af2158476a874b011e02542ae80bb03b614b404c8d3b05ba24bc7c589cd13c603e41ad821b0652211c1a6834f05f20bec20083ff06570f947c8432991862f7c39d42dd8a5a233c17782dd01f2272c4ec81eb0c5a2ed216ec2ef054a225c39d85770c5a123451942a585de1d2c04787411076211c18d834b1c360ecc1f983ab1b29076e2bc80950e7e29245118a011cbe34ec467898913da086c0ed40998bd217b4311861f1446)) (q (ReplayFast.packedGroup 6 0x17a439486248aaf019454e44ff8c3a148470344d5815e0564003854100920c142db8e45011e289450f8469193622045ed82d4816f0c142db85270a8202bc04788b1110a22445eb854d0a9630dc05b864d0d9a02fc063880d05f21ef21f8c3d710f90df62db85270a8240945a4890311622214448854b186e02dc231846b08d202fc06386e313d10c560bc862883d31adc83c872e82bf11a46df4159800e0c543a5831502b203a40af86e1119e278a0afccab060a16dc2938159062a03a40af8903116222141be81e90c5a31044ec41e98b6e149c27f8a0313fa27344f1863303d23a2a1bec5b70a4e221427f88b1101a077417782f913fa27344f18ae703d307a41f8415f82b20c540748cab0aae0e1c18285b70a4e02bc04790250fca0a4c26a837d125e280c4fe89cd13c61b2c021815f0f410df60cb86911092163c177880d10161fbc39d890f115a220455a88470abe0df45d8867d15a9163e4a381dd0fb6136490f44d599560c1481287e5052605642db81970d220c540748f8b109218b431c8947146627644f787db07e2136426a8b1a8aaf0c142db85271b2a3f7c2c787c10eee40944978a0313fa27344f183bd07761b2c23480430aae487c7e3882f0c9e2064157458f9fbe3654057808f12062424420880d0cea411a18ac541015e023c2c789fb02b21504057808f0afe3cac0248a25060a18b429385b70d3a1ddc50f890308d20c522c7c58f0d190036003800c82b332ac18285b70a4e02bc047800716ee15fc2f68d99111e22445af8879121e1f940ac87728e9715fc6fe458f93f6369c4e8402980522762112c223044a2b2c1688dde89ff00940108550899f22bc51342bf912a223c6cc41fb8c7e1b4c55b418593fa03244e940a18142055c09b41598526163c0ac86bf0b1a133c25187930f1e0afc0c286f50d2613fc0fd92128d9f0324002469d8c5a0efc4f382ef06aa07ac44a87d88d1b0124182460b807204e21becd9b13d10de630d8824856f051c1d54139827215fc51c837913ea182c4ef924912f104e6346813901ce27d209cc60b148a02bc02482b70a4e04e452b862d0d1a2994556822904361a74504917d06aa0df234ec00717e11a364ef8a2b1472182c522813914ae001c69d8b9713ea360c504460b947204e452b862d0c16277c1bc89f514de25e2345c62d15c62b52337d0b70acd182e0038e0b145504e651580070d0e36cc583813886f3001c68941398eca0de409c430386063482053c0c30196029a2d3c5f102b9162e4b788bb067e2e8a29dcc8907c9124e2058c56890b23b447589b5150a1eda240c7bf0ead0fee1b5880687db1d0c1fd43e38e8615820eac22703aa1c2c35b439f89023ab2182c0af056f288c182839f14920f8c51e82b714020db45468a310c5a324a15bc4851b2a1d3c15b8a4f077214ea1f1c74f056e293c2428d95011e0fb44f6839f1492001c3ac8a0107720c62182c39f1446001c18287591c8a12141f68874860b0f8c5278a23090a36541f689ed073e292450081eb13820bc441f8305106e2aac24989d706c212146ca808f07da387c4f64493873e29240038e0b147a3a6c518430587c6293c2428d9505e20fb44f6839f149207ac51183b315e20c7c1a9836101760c144eb4485890a0ecc2498a0107c6293c29dc08f07da27b41cf8a49063318b40f582ef06aa0c645988f19172a1b343ec4485892628041f689ed073e29242c586bf090a0fcc1724485944612142c58d71036a1b6429d458b8926288c24283ed073e12ac2d3858b080609dc5de45a7944612142098405035e14ee29d84348b170e7c1f684850926288c25584eb0a770b5c2498a0107da27b41aa82ef073e29240f5862d043608cc40c8b8f177622545918a3d0a46116c2bc8e0489d71cbc28f8521135a0042255c06505ce09c463991ee89270e7c1f68a2300bb0c04003836d078e34ac970875900b912161f1839f000e2b042428a010602288c1b683c70eb20cc454680bb14e91216525839f14920f8c52783ed13da4afc4568aeb1a2e023a241c579000e1a343b1446f800e3522225d0b50f2110360038db287db001c6d98a22873f0e7c51143e38e9e0ada1cfc74f149a001c367903d140228c45268007168e27b46b689d687031794450437b8d3a0c1a1b8c3011f9d0d364f989dd12f228da049c73915d62f6c0494343891a124a19ec25d04b60cf2195c007060209e464e425384a612b2163c0db0ac90af61018c0285570dbc89a42a580fa158214ec0e109d63fdc06d425784be1dc2029c74700a5094e43885f8848703841b782030909076e23b81da8463001c73541fb8c7e1ad20fac0e309ca407c03341e781be05f20f1c6410c86034a0edc6e70ce507660f383bf1aa9073e0fa80bc835b3fe407241a7851e068e0b385c2833f296c1ac8a04832f009c3b941818886202a0aec6c90d8e140a093cde520fe27ca092c1fd1eb102564758bdb11e62ad4049cf570ae501c661c8a3080b719bc402403f8a5a2802003c039012a01c4546874b011e049c003822900b601340cb813900e60bbc049803f0b6e067a049ca311b4e274a039c9fd12f2273201fc74b012a001c114804d032e023c038805b007e086c546807313a6060424681ad0d0e0e7c37a803280e70254546874b011e00a44bc8a30807f08a4546803e80b7001c1148124800f) (ReplayFast.packedGroup 6 0xc14526843d089306dc2bd823519ea44145e1804c887f0c4c1a98305149a1ea45118a5106be0d744eb89ed036e3a741748bc3009f01b4882403586260d4c1828a4d06be0d7451189d713da06dc74e82e9178600d48828a490a4201b452889ed05d210fc5098313061a0d4c1828a4d12861d4447688eb171e2ccc5af806b0e5e28c435f8e7d009d01ae37a806a887f0c14526843d14460c4c6dd8305149a0d744f6443d86be275a1a3c62d061e1f5a189ca01060a0d645264265860a1d44526422d861a081c51182e9242a22646bc801081fb03f41f2416382c61e820e1c8ed172a2d7c1828a4d14a21ea41778dab060a293452887a911d62cb454282ef187a3a8c4768b5f10922ccc2a08943045a08740e185f906263a0c23041c3944608b44a18305149a294413289ed0f5223ac5968a8505de30f475188ed16be21244798ab5061e2e0c39a834707e6070c74e89d6845b250c1828a4d14a21ea44758b2d150a0bbc61e8ea311da2d7c42488f3156a10f43d4822c84cb1ea44758b2d150a0bbc61e8ea311da2d7c42488f3156a0004599854103b2086c68b843d0bf2208c18982651d061f9c230441d9492007452c43c58b0e1f6c42a8c3307890fc63d4875511d62e0411643478f520d1c5c1822d8be20c2428141c38eaa23d45c488ed172a0bbc0648bf7186a043c11681c2854b036c152438b8bc6438c7ef436d9a6626021b0c62d13190d065218527115d0c4e18985bb0b6e24fc2834313928628f42df8506838717042df8b951666153c18e831b1a5a070c1df84490a890b9628f852111c244145e18193036a2e7c30342d593ae0d941a08a3d146214845a282d5225616cc8a582ef11da28c451e8b33172a39d46668a4903be1a243c042d58d7e1b543728a4b149218bc809875685930d9c73142ad93ba28645218a4d140e0d5c7ec429793ae284c1af929083c7078c89c426d85c21c6c75642618002309a129c4090816004420e805724c1092e3a0844c84570b9c44c41d785de3d520ddc0dd03c62b6a0d4c3751b4106168548d5082bf07ac7dc415985d24cea074c68905d2075c801405f8a62134a019c0af011e00cc2bc805f13ce0d541188a250c5a0c641df82610ede0b9455087890a461a2a073cb0b1b3d017e0198579061a039c0064033944200a63b5854100be06140138029143e2894513862f08d200cc0ac815f13f622d45558b3f120a0124182843f1bc22b742a883130ef100ce0148a1f030a2894234805f144e18bc013876b0a82012423780e7087e37844fd8e77110e221455589030cb61de4188921e80530614014846f01d100a62928029037615fc02f8185015e023c65583050b6e08ac019824b0da206a2125c9d313d217b465492ff112500ce0c28032845727f450186d1140900a62a080290b6e1a32014c541015e017c0c281bb0afe092c0248305011e009c01482530455092e2a0824a8377017c0c280270ed615040038b9719560c142db8e151c06396c0dd42538c5e276c4f88961146906ee293822b13b207740dd422b8a4e0bbc5508add13d106ee40580c911022ac20c2c05f015e023c0c28a1f144e14942a0804906860c120c2c05f015e023c2a0800700920c145bb903d0afe14942f68d99111e224c5998ab50fc206148ca80b7940a03244ed405f800e017c05b903d00be02bc047854100920c142db8a1f20d217b4246845b0fa102de02f868700be1b4c2a08049060a16dc31f80070ec619ac336857f08b6489c64d888117b63b7c057808f000e2d1c16a405f8d22017c05b8033800e39142928033146606a64ec897913dd00ce2a08049060a16dc0ac8525015e001c1b68e45011e00cc49d89d313d206ec45688b504562cfc0d441bb8bda18b42db876b1d96389c11588811562152c05d80bf018e1ef40dd895f1b320bb42b5422b8bda18b45758bdb10b21c449899327202a16342478252806700cc0579067011d056600380331c8a1dac2a08a1f126e28944f389d108d2010c024843f1bc218b40ac40b780be150402483050a4e02dc2bf822b1cb6287c51289a513cd08ae0038dfd13f502de2a0803300be012418285b70a4e02dc49789fd14063e2c4e689e308d2010c0accc2b20ca1b2c43384f5045621ea05bc0af011e017c3b5854100920c1429385b7016e28cc4ec80c915621eac44040b78a82012418285270c5a02dc4e989e906c207ac1778b71199902de234862d0a820124182852705de487a02fc46f015e023c01980e9143e419c512403382b21504057808f000e012418285270b6e02dc81e868700be2fec15686f5006604062f68eea80bf056405b8687000e1d942a08d77207a39146a480af0e861d1431f864104da0e2c02f8101052e47e405c42979fd6050440f855711c6449a080c011082e0b245628141103e35e202fc08300be447c29091631ff234740a38101052e35021c5c0af02b2001c05b903d0a82012418285271c8a35241f8426d816e18fc3a280af02b2001c34385411aee40f402483050a4e39146a480b5020a020c0ce826d07e10df613b9084816f15040ac8049060a16dc29380071c8a3524057808f09aa2c1c1b68b9706fa1afc01380b7113a240c48787e5076613fc4c8855f041234ac6ca85ed071513fe03282e71d7a13fc1f98cfd0e5d157e7f583b3015e023c0a489c51b2a06d40bc838b0872))))) (q (q (q (ReplayFast.packedGroup 6 0xc145268185149e00ac038803d103e06d421a826d14a21ea439386bf006a2bbc61988eb0b662cb48768624807b01c40c28a4f005601ac5008305149a2924518818911da2e3c0008a130386292c013862f257e04bc61f89ed0f5228f41748a5109da10d412587a51d5a2a8c30286150c26183c01e9270838701ac5008185149e00ac524818911da000450988f3103601c401a81c3177a09dc27582d705d227b40f58f9c838701ac500802b030a293c518818911da2d7c1828a4d00e2000450981c314a21ea47b18b8f12861afc6b887750ee606d421a82e913da07ac2a38e7b0345070e3d293171d5901c60c28a4f00d62804038852121d6284c00088ed031300d41828757149901c61d98185149e00d41828a4d00d6280403886bf0312292440f83cb04c2284a0c4c185149e00d40158305149a01ac5008943031227b474e89d714621d5c476862d171e2d7c5ca89c9191630fc3bc81ed0b860bbc0624189830a293c01a8305149a01ac50081eb1392309a038c3b3030a293c01a802b060a293439782e908560b844f68ead14a21ea45778b6311e623ac2d98ab5165a2f6c31285e9060a29343c98943146201c46ad8eef1772123439a8531031214043404185830a308452441858056070c11f8185039618543938434830b08fc0158305149a01ac50081850f061afc36a8bad149606d43178433086a0d4c174815f13d908fe1828a4d00d628041d983cd168a284c29086eb0e5e0ba44f6836303d62a020e1c1c3168a177c29086eb0c4a10ac39741c38386072c5d687271b19072e290908722561ca444641c3830a1e0c27d8bac834f09dc13883d5002212d47e981ca80570c14526806b14020d6401540ad8bc235442ef83df0a7900ae0358a01060a29340158a51034e293c3d480ad0a3e04d40fb8a12815b0c14526802b14a2069c52787a9015a0fcc0358a010e5e1afc6198aef0b6623ac5968a850f2617a43128a93036e26220d3c02b14a202b41f98305149a069c39781850daa2eb452584fb0bd21d5c5f688ea834f0fcc1ee8b6900d628041778305149a1d5c4758a85154e27b40ac82d4826b100c29f402b815a101c20584091612284c008802b0a3e2df43988185048e1dfa015c305149a01ac5008a4f0056309a056c2c5015a04d4205823e826b02b452882c500d628041828a4d05d2147c394872713da00448438405149e284c3d48134815b02b41628b09034218242f483f3245629441828a4d1fa2293c3d48793165e0992056c2e913da0b9c2128421060a29340358a010c4e189430c90b7149e28f40568a510f52070c70840ad87e6101c50982ef000220fc553406b860a293421f806b0f52294401a80ad0dea1c3c383870d1496003c0088635035e2f1466e89ec815b0c14526843f00d61ea45288035015a0a2c0d3884711ee0c14526843f006a1d5a145c305149a10fc056803516a60c14526843f00d61ea4528821b13da00dc524862d1462101c50982f7001e13cc1f9803512861edc246852f012b02543ab40ad860a293421f806b0f52294401a87a51d5a17a405689d70eae23ac5ed88e9146102b61b581b71b8901ae21f8035060a29340358a51015a27b410d875311da23cc4758b5f156a2a145ed81a7051617a4584870f05c213fc08189d71312368c3e1428b8f4a4b0437a91af1495069e1f984071bc6284a09dc51f0a4200448828cb108120b8495140ad80d6294451882e9087e00d41828a4d006e1d4c52488ed0c5a2d7c0978707015a13fc28f800f022104be1828a4d006a1d4c4768b8f1492322c5af89431496009c0cb8c85034e40aa056c305149a10fc01a806b14a21d4c4768b5f006e2924316836905d21c1c125872f09fe0cbc35f899880d710fc01a8305149a2c7c1828a4d087e02b437a879107e629ec50983c7022227b43c785e9006a2bbc4798ab500d604bc61981af1e06327a088c2e906d210c2035c0ad0dea29ec50983c7060a293421f879107e600d457788f3156a01ac4f6812f022206bc4eb836b086501ae1b4806a82230c14526843f006a2bbc4798869103623ac05686f50f220ffc3c7846f022228c2097c413027504460218f0709aa0a343cb40ad88de10fc01a8305149a0c344a18aef11da23ac47a8b5f171213d427f810313ae0a5c1c380ad0a3228c402582e513da010c097828b0d7e13ac90a81a513120442145caef11e6206c4768b5f18661dd426b81670f420a3c14540ad860a293421f803515de23ac4768b5f09fe040c14b8301070e275c4798ab50e5e1afc6198775015a292460c86d313da04ee68b8a4a815b059c5c7830d12862b940ef828f0f420f0c7cd88530e6a1cdc31986310ffe17f409d80f125b202b2145c28b1bad13fe1d991051b6a1dd227ac305149a10fc01a8aef11d62f6c479881b12860b5c17489ed146213544eb836b08922a3403890df0b4113561828a4d0212375c07c829703be2e2c18083c725b1123e365850688df0c14526843f08021e4c0c58ad30dea05fc01a8aef11d62a1470d834f14260844247846f0022100c13b924c891f2e6c52541a7987e069a237c305149a10fc2008793010e062c01a8e1b14260f1c1a78ad30dea086c4f682e9178613ac0da8d70887f2f34527443d994e1d5a14bca85060a0a5c52643d981c201443a3911707b20aaa01ac313087e00d451e8a2306a6) (q (ReplayFast.packedGroup 6 0x22dc5f988db102e03d4575867d00f50036054800d01b6168c29b88dd02da00540c78193028e4672006c00d000e3b6c04b803d012e02a40038d470c8a0e9c05986bb089e00e478b8ed28073025c0038d47074e191405986bb089e0c042bc80390ac502ce6b8800d012e04f42094097800e3b6c00680a901b2351c18080970d520eb41538057016611c423a80671a1608340bb870b0e361c5c2b082270eca0dfc2ce40b38aca15740bb8e70812f001c054800d01b2351c08d8097016615e42b140b388e202cc0334097800e02a400680d90236351c1808039812e001c6a380071c1600e208dc0a9001a046c0bb817902e20eb413b86b1023a156409c8011000e065474741398a2a1434310411d800e02a400680d91a8e0dec2898494823715e447840d9860e33645c840b38e8a0c1c2279264815b1ad453884b9130a019a006c00d015a00e618080390271003600680ad060e0c040548ddf04e2036c0038579216e3a3c705855d0ac2025c5388725150502b600380a91bbe036c6a38c9d179202b41d580d90af20a942ae901b0072083c059914681b3003413890b68167001c2148766815b003413890b7000e02a46ef8c9d1a8e02c42bc83e2801b02a46ef8007001a02b46a380b1076102b6056800d0152377c06d874506020c1c35e844f0aba15f404b8ed5073502b600680a91e2e02cc6b88ddf177a1adc7fc90e721d61d1432280b112f90036056800d016713bc27086b8801b02a40568f17001a43ac6b88bbc815b02a46ef80db000e159459a8596801b019c11080a900ce3ce46ef86450c7e0032054c0d9015a0e9400383a31a8e02cc06d814d016205040cc80a91ae21ae408d84c51d3213842b2411ba336143c56740d9800e02b41d180b31a8e053406d8bc9028202c41d28399026a49443848db31ae2165c25586b9023a1592059c007015a0e8c6a383a51db6191c29b895900c6228c08d80071db602cc29b80ad12b20e8c09a816f02e6191c6a383a515ae10ec2848310816702b41d280071db614dc1d18d470c8e066405484e308762f8c8cd40ad800e02b405980d91db609e40a482c718e6359409a8039041d0b1e06c8149058e0f2c6b842c781b202b413c8647003202bc8cd811b09c5064e13c80570915036601c80d9016604e61638138801b036c2bc800d05aa3c8463b40d9800e064c06c841b1e25064e09a80071a8e191425f83a10e121af206cc405026a036c003830717220ebc13886ab0d661abc06c80b91cbe041206cc0d900ce064c28590b7000e13c42ac91d4832714748b540b3800e0c046a38193078e49440a480b31d01064e0568007060a1d0c06d832b02923fe41e88923224602a40c98d7109163ff426e83118af21882182c0070602351c76d8d87197a3a0405c819d060a02a41888271072e3982188c2130d7243047fc40a98b4a02a2182c6b304263fe427084df0ac902b6003801d0a6e309476d80ad082e0c1416582131ff212ec6e840ad8a6e04d48cf84c10b9e433c2d890eb04e202b41d7874512390c1600385371db6171c2d784c305aa15e400642d581b615f457f42c7806627ea162c03313fd039e0738948858300a4305429785e204cc406884c819f033c18f428d9b2a2862145c08f14c509b67f78d1c84cb191c64b424789ca198c8fd423f8e6a19448d8422d8c8237020e5cdb10ae5070e1ff8c5a83130f1c180833506620da4104414791ba168c0cd816d002901c67fc84770ce207f419682c680d717c44a884d0807b051c209402b8056288a01acb2d19a900ae0158305149a01ac5008943007a1afc38c8189149e00d403885b303860b0427d8a511ae2207c3d487531496292470a883318da23b404487c70f76068c18885431d75070e01585e903860c5c52841c3805600f40c48a4f006a1bd41828a4d0f5234220c4c7190e361bac5d68b450bc206d421a8625015b0b4c0d08515002101c6015803d0e360c1452680710f522944387870d16120044160805709f901c601a803d0d7e0c146198a4c807b28c40358a01060a293401e8a4900e2293c31681c3015a27b40f581890bb610f451e418980d6280401e8a49015a27b40f5830500e2293c0e18a4d0f060ecc1e68a81142502b601e8a490c5a0c14526802b0dea01ac50080ad1d3a275c628914a815b00f40388a4f149202b43c183cd22560ba401582d30312061420d806d24a902b60358a01060a29342d985db015a28f443789d6831300ac01e8071149e070c524806b140206bc20f84130f06062452541c380d60c4a0c4c305149a250c2d985db1aa228f414184690eae23b45c78b3319ae31e42a941858b0a44aa038c305149a292401586f5006a01c45288aef11e62ad48f4407180561c1c038403d807a3084527406985d201a201ec03d00e301c4525412f85de30f2038c035060a29343ab802b0dea2caa01ec64b00561bd41828a4d00d628044a1869115ea1c1c31f8413149e29440d780350f521d4c68488ed0bd22d7c0008a13080a3c0c31285b30eee0ecc1e083bf078a10d446e84cb0e3e0b9c116866c805701ac500802b030a293c038803d01d204bc52586d30c7e06244768001142623745de86b51232069c1d5830714e219c2097c185149e0624097802b00e200f407489ed030a293c0358a0111da23cc0008ab51426345c52887a51d5a49c430a9214825f) (ReplayFast.packedGroup 6 0x943de41ef804607ba163c75102810b161b5844883a70c040e942c38af63582160c53919c10ade58a813c855b499c08c4281850204da13ad207051509ae5a0816a849725040b842459bca05c211dc5a9005508c62d6802a841316c401540d780ce035c91288ab0411001e003918c844f001c1a0419f800e067a111c00723c9049e00381268303001c0c0420f800e0d32106c0070885082e00387dc83d3001c16741d7800e3b720e8c0070e0901de00380768373001c33341b3800e40c20d3c00711bd06560038ce48327001c90e417b800e338a0bcc0071f5905d6003838482e3001c4f9416b800e253a0a7c00714b5051e00383828283001c530413d800e28da09cc0070b0104de0038a428243001c503411d800e277208dc0070e9904660038a54822b001c3474105804a248449f40d9895a164a066c0db00fa0a949008562815b0bbc75d408585de3f52014cbff14ad007600380ad0e0e0074015800f010a00a45148a0d144a0bdc05c8a1e810b02b400783f3010a478406640b98c5a14b44c6848d01710336003801d005603345148a0d144a0bdc1b04095891a0252066c01d005628345128a1f05ee14b4246862d017322542c540af800e43e4514409d800e2b3450c4085800e003c38380ad010a180449a851f013a187c31280af0372160484e80630aca3abc77b83e8815f1c1c300879f0e821cf40078e25126a06cc08a8119099a35c46e78033097e02e204ec707001e1804712879f0e7a08843a08fd10a3e13cc056801d005642dc057817502de05ec3138149013a1ad435f800702f605e42d98581019a47d463a40cd800e03b48f28e030eae23b45c78bd505de121204ec0070a3e18040078e251fa21c1c3cf873d044242dc057816f0e8205ec1d7814902f205543c28c4f0b660e1c49a84f3010e0214056801d0056128c25f86ad013a02e4397872b03d203bc0828245206a04240668a371486295471b8a06819b001c8f2875711da23ac5998879150a16342c98a21030e04dc5588803100a1fcc2c481d7019902be383801d0bce13846e7400f800e0364057800f0a3e1c1c226879b080e02b439e87850d1e1cac398814f0d7e35c4210842509f639b431385b3216e05e47ef8127189e160441e80ef01da1d5c47688eb14d222545ed86770ae503b60038a3701da290a06cc007015e003c28f8707089a1e6c1748b7d1ae21b640da84fb0c4e094c85b895c815f02b46fb8707089a1cfc39e824b003a00ac96080291d5a17a4661860105c2371421a8353015e1af435a8dcf04ea1afc02b83db150605b406c845b01d61d5c4768b8f1ad2295c50a8001140503ae0038a37140e03ac52a40d9800e0d4c00e87850aca313c24a8459017203bc06c8a3714c2290c42b80ed9b3a295206cc757194a23aa057c7071d5a4b046618dc506a60b8421a86010bd200a40568df7089a1cfc00e87851d3203646b886d70d5a015c1ed8a83098a3a342b28019015e088a06cc00706a60b8430185e9003a1e14938872d239a04ec306868f0aba02be1ba8c4f1532001c1568a60815b1c1c00e863f0da602bc35a80ad1b0a03649608ead0a1e180c9388e99027625a206cc707015a1134076863f0da61ad4744879b123e489a056c63f0e0e1b4c35a80af003a450c28f8e99015a4294008840f1d1102b600387070da602bc8a1851f0c7e1ad400e852108aa13143c280290f4a3ab411d85e90c2a1844301826b01b202b42cd8689189e013408d8a3714c2290c42b820b069a02ec090411b8f0a313c45f8ae90ead03b605787070da6099431f86b5034e00742038d8516b64b046698d4281b31b4c31f866d158630b2057c6d30a2d023e70a875311da231c35089f114a619245024049800e28a201fc307056d00ce35b81a70d6900a61cf81fe801b1c3c0084007800e00cc01f8759006600fc076800d1b2a001c057860b25c200a44ea80d913d6343417b8d7b06b60d2c422885b08a500fe01f8049046200fc024811b0b8e023a08dc16b007d023e01f80490a6e0034468403f858200ac019800d1b2a02bc047811b13fe00fc72d85ed0af2273469d83f91afe0b0a08dc02b015e023c0068d950c160004447805901db03b41608a2e81db00cc0068d95000e02bc3058e0b0eb215e4047876713a63f7c4fe83f906a6000480640d9881a00ca059c01d005502a650f8fb31449025e1938d3c80e71a8419e869e806700346ca80070c1600a45108231090615e40198a250ece27ec316837305ee13e2006c073000e182c0198029001a111c1bb8f12801b02a4039830d001a025c2bc80b30de23c8a059c02b0a5a01cc057808f05de00340598e150fde2ad43798d170ebd02ce0038e6b012f02a430580290092025a054c0730c1600a401980af05de00340038e0b0092111c54691ad07d633244f54073801a001c0548e5b0166281431a8db3098e278c39c80728167182c01480070eb2012422380968153182c014800d000e289c4fd8a210c6a0b747228a1f13ce274427c873912f101760e88bd8807300c42a2400d80ba003401c80490c1600a40038b770afe025e54680ec80bb00e4369863f0c1600a400684471ede0b1201cc60b0052003419d8038807b04d478440398c1600a40068a210c1600a4057808f001a28fc4f591ed127e01744ff8e5b1fca28bc1778355063227541e083bf0086))) (q (q (ReplayFast.packedGroup 6 0x2ce2099c68905d206bc5d7889881ff053c3648027004604dc0b586bf02661bd437c86fb0d2604f407f81711b0a012207fc48d0c6a16dc293821b05420be417d8f9101260d1407f888110f211843f08157220d04ce0988023026e009c293814f0d7e04cc1778121009207fc5e881ab041d04ce31a81370b6e149c4058881009204dc20382691d3a00dc08e8c43024104c60118137029e05ac35f828d041a012409981b90282094405985270c6a202c407883110ba04c413482e9006e2df409081b30b323a7408e4269826e02cc2938cc902e104c637c86fb0d2604c4883425184a20a3414583f9029e04cc0a086c70d92083401180070c6a37cc457907110161cec3b7876d121a22044288d5f071a097409b816b0bea1b6c28381570a9909460118525026d06fe68b8170832b0d5c08e413380921afc3be83df17d5045e31e80468047012409986bf022e0654011806300ca14842ec89310c3e13c480583170a1e0e62011c195029e1afc09981170c6a04f40df81410d8e008c875820d04a219c433983ed0d120474216817084a30a8c633866e8047053c31a813d004604741f682c502b219c4090817103be0bbc24682a115da0c5c71d4023827a053c0118256832b1afc0998117027a053c2bd811d032a365c0a086c704ae09440114257891a25e46308171111e00dc8748120821f18d4062c48d12dd008e6cb81410a461ce4296852f0a6202cc19685650176008c0fa8120804703e409e8357004620c441c8a8517122aa40878db707e6010c0d28b6b02e1008e062831d03be008c1198170832b15ec08e81950a5a02cc1e8828b028209448759105051a04841fc800122b9094639c87350af604742168250832b15ec08e819512f209460348170832b15ec08e81bf21d644140a0828d024200044478d04822f04cc09e816b0d7e11dc0df814104a215ec08e80f9022e0ecc8759105051a0834090800106ae20fc44792911552412c7a9828b07ee02cc29684f71c9a134a08bc57b023a03e42ac847708ea04f40a78117032a048431a848d05de35b44b781710a5a02cc11941178af604742aa866904ae0ba40b88117051602cc296897884af03e46bc872d0e662c14308861d086a10e40d9813505a60d4c145828d00224a440cc88450d4608c2128c13308ee1afc12b825105160b345be84fd04d20044334870f0e590b3617382e1216e019c58481b50c4509a65be84fd0366004418484350f4a1854938425188ee11d40a78785000e045c11981710436345c4618ab5108e2444128865f059a0e3c03382a904d2156c0ca8121024e0bbc55382d187e610d421881b7028d09a616881af036e04741ad9047051a09a427580110e3a24e430f438f836a1774168c4350c460fcc62342cd85ce1ca485b8dd5036a18a2128c47708ea19b43a1864304a20b9c85b8b9300cd09463968ec905a60b3421a82a9239508ce0ac868905d236140258ec905a2094208bc78508ee19a4331811705d236140538ec905a6363208bc6630cd2077c3c2847708ea053c0b8821b1a2e230c3e481170e5a3b241698435086206d40db890b028d045e16b82e70466019c1a98117024d095e0a78133071e18d412b438f88ee06fc0a09105024243ac1468001121a053c0598317065a0a2c2b084270bd2187c63f851f1daa2c14118425788ee43ac106813d0d7e095c145840b16121c3c150838e881711dc0df8141220a0484875828d0002223c09e840b023a14b4682440b9d563ca428f82a303660c243d2425788ee06fc0a09105024243ac1468001121a08341d9816b0bda095a1c7cd8502e1095e1fc86c70d92095c6dc876d071d04ce35f8e7f037104c609881330b4d10261988335040605d21d6c6890e663b2439682d3059a0eb41d481450e8a308c05343eb82e246f40a743e9843641821f1c6431a890f7632084750cd50dee3448203179e091c339436186f60d8403343d58426039402e43d18efa1dec1b08b44878718bc12f81e5043a1faa1c7c6950786213c1fc838c84af1e54838890d0a66212c1c7825707190f1611d8bb700550f0e37e86ff0d261644099813101310ec6552813c84a7094c4fd43a58c6a1be459242538242094c1d283a7928a3a7409342538242094c4a283a484a71024584908d036e147c312825302b2049c1d2c3a5074e23b44798ab517be02cc00e882714090e9e3ab8120874b27f409080b30a5a1d5c4758bdb074a3a7468289cc874b02cc00e82e90242101c8468fdf0e1a147c4c687310d12185a1d1c375087205dc09143138d220c4a049c73701250e8624685a084cb149c558403384ca00ca1cfc0610db900562c18014802f160c00b439b8b0613121ccc583099100ae2d7802a872f16ac015414d829a00aa0a1c14300550e1625e802a8707173c015437f8ba600aa1bdc5d700550dde2cf802a827f04fc0154145828a00aa0a5c14b00550dce25b802a86c3175401543558bfe00aa1a6c5fb00550d0e2e6802a8683172c015433d8b9200aa196c5c700550cae260802a864f12cc015431f898600aa18cc4bb005501fe03f802a862f14dc015408d89ce0232189c64b093900a60148140825f0d64097431186ba1202184cc210f45035e69980d681fb03fc07e43058a5a0d0a16ec41102810b563d48308820b04140b540a78d122c4a023c021014d008e0118046859f) (ReplayFast.packedGroup 6 0x6dc5a88e9d168a01b40c241b1813206cc146822300ae09a404c8223024e033c02b81b104ea17b407541b38132088c09380cf00ae04840d882750bda14b4000888f117624341fc87950dea361409e82ad091a18b4340833f0aed06c61748b7d03663a720d4c31f0c8a1ad20d0c3ff0e06087c225419f830a3a720cac39509d5061e3a28645029a0eba0aac27124ca04d41bb8d0a82470cac09a410786560e7c7fe82da8133049c04c83b306a6033c5a8822281cf1ad4110831900cd026604c835904a6282c0678223056e2da450487a9036e15ec1d383f3091a45cc07385e9065a188a06fc31707ba0f8c11b4099824e033c111835305d24ce41408359125e094c50580cf04460e9c0db83f3030a28243d480df0eea1f943bb85b309b617040ae81351fbe27e43a8917311da23ac4258b2d1abe0e347678ad31706061c15c809881bf1ea46804057819e049c11183530d7e0ba4091805706b2094c5058a090f52323499c40ab8caa1974319828f03dd015e0aa8223024e033c091814102420bbc1a980ab05d206dc74e933901be015c0308281020e07a40ca8d7107de075c09a921f0b6e05720cac0cf06a6088c09380ab055a048417782e902463a7499c80df00c20a0402b81b7028204f41e5828d0002223c0ca86250e463a920cac5e911dd041e174933900ae037c74e81b71e82188c31480670342147c39183a3173e093c08390c880c306dc2bd82351e52019c0d0806082ab0d4c09380cf0156088c174845b00ee06dc99c857b01be08d402b85eb00cd048e17481a8819f25140ca812081571b4c06780ab06b2094c55d40cf81560d64093894504460d4c06780ab06b2094c5058353044625141f983f913f2207c0d883cb0865033e1298a0b0d7e0ba43728a090f522b4c4868b5f0eea0ecc99c40ab8d7e049c111812106ae047434486e50dd2207c0a081590766015c0b680ab0ef2033c2f48f29050216dc1848396819f1b940a0812304ea088c09382fd02420d5c40f86d3023a06c40cf85d1026a0a34000890d084d02ae372814102420bf4111812706ae047440f81b106a6192c177812304ea1b9c36982e905be067c05585d1026a0a34000890d02aa1ba448188fd110a2c74602825b04ba033c3ca869b101a148c00185250501033e0908001121a223c1118357023a049c0ac8057027a05ac2f487871e52188c14081e9067200b428386da8157055408e816b0d7e08a41538135051a00041dc90332322241c48682eb1206061c12d825f04ba1e445c188350be217e434d87f1102220340f886a70156033a153c1b116c904fe09f839682471b9411182fd0366049c1a982e90dce2be206fc2e3054e4cea030c57b00c2037c88b8123020e036a184c4a700fd0bf6093822306a60ba434482fd02420d5c590811c85fb049c11182e906a62c844a242df87e60fe421790eb0519003617490031af2003216dc13100fe0b4619582cd869a08ea128c3c9079624c20c2cb4507c20f345d68c1b0a4248ac8948d37030906a63758bad168a06a2122c30d06c6091211cc68905bd08de0a6839684131dec0bc41bf9fa20a320dcc5ed11dd055e17e87ae82630cf41a1806682271a240b840ff8a3e144427d91a081e30b841ce4063802e02c2011c6bf004604c407f80b3051601240dc800701e20f1c03181170472044a08bc33d06863acc08b4113823a018c0598c1902e2086c0a7813d235e23044618b890f92074416b8baf0225018e60c8171078e0c04059828b029e06fc09e88c304361f24104815700c6019411c811d00860d6c11b81df066a3fac4e28d4084730f1c0db836b02ba04d421941d180860d6c11c41578412053c059828b037e23045c4830102260b9c1708b6d00ce07440da815d0021044e09e8c1902e20f1c180810302ae04740d281b500860d6c0338113040a486a104c3c7060202cc19e834300ce0b9c1028103244a0b6c7f58fff138a13ac7fa807f0e2a24e410440f1809204c407f81b901660a2c003814f0d7e0484177826901e20cf41a190eb00ce0b9c08b868902e2086c1688ab8822f35e43998135111903c609082ef01fe02cc14580490262001c0a78023026e03c41f9811704a2047431a85251e1506fe34481be83a30d540d781d084a306dc0ae82cd00220d5412886250a4243aa166c13d036e0b845488f4103d234c20aec51f069a189208bc0ff01660a2c078840107fe0fcc0908049026206e46108141029e05ac35f83b3078205742f884f3022e06dc90a801104a3052c1aa83ab0e8e0e5a08bc117002204cc0d781bd828e10ca08bc0b305c210c41d6814681e31afc0988049037203fc610814104d2048417780b30516001c0a786c9004604dc0b58251022e0ecc3b783c10f22331c0ae890f108239bc1a582cd023a2fdc07881bd0bf90b36059828b02b20faa134c121024e0d5c34482e9023a35e409a8e9c822f0bbc61081410d8e1b24059828b04a20c6c09e81170a4a0bbc18d880b0e7620344408847121e0d243c8892d0eda011c22e8c9a822f18ec08b425181660a2c1c3816b106e20c44658b2d150a1e541a485e91caa148c39a852b0a5208ec25186a51ee607141bc41b9809203fc09886bf03720d044d840ff826203fc7e8814081ff03fc1458007004604dc0a78635095e04f20abca9111323b2427580110e3a24e431240cb8196)) (q (ReplayFast.packedGroup 6 0x18b419f888f117623b461c91e90f0e0b1a13dc75111da2d7c7b18b8f16c2389c28186991d760bd41678bfd205d0976501825d14150826104875084d340bc6b48291056d09760048a090f5224bc99f8751092223b447988eb16662d7c55a8b2d17b63efc48d87d70d9a128433042458eaa23ac5ed8b2d12360fc2111cbdb150a2cb429282d512d6246c283812f0bf1085e3aa826b0413001447641bf86762842085c3cb041103f60048a2a801f00245328a5913ee097452f4009801230845e6800e81f703e44ba400f80122da40048df7001d02860858434801f028408c81d7044604dc0908527001e05c40df81eb0fa622b4573813c8143088c00780fb042e091407e80a113d63f4429387a706b103f600780fb042e091451f852706b5028600780fb042e091417780a11482149c1ac40a185de003c122862f05e6291c49f8fd1189e3074050873b04360f0c664883f117626f434086fb01f9085e1298a0a81f7003c07d89ef13e2278c69789ea81f7015c1348a0314a6077451f80fb1fa228520cfc135002206bc21940fb928e28cc7e2863d0c760fe43ab88ed11d62ccc5ca819f165a2a141a58e5108ca2e748238e1b0a8a140c10b80fb0c3509a67e880571fbe09a45208a05142e07ac293875711da2ccc5ca8cd71bfe0bfc7288345063909a67ef80570a5a423a01dc03b029d067e2938b33172a1f1471a854f0a9639441b140739c2a36b201dc0070c6a01ca007c00904f62f3400482bd00ae09a4296800f1fa22da47ef83590232008c0a7813d1ade04da007c00905362da4007819f007509a602b8009057a02cc20e82691fa2282c5b48c4f057d0d6e7e88fdf06b3385453942bf94be18bc1458c5914390af67e88bcd044617b429682690f0a067c7ef8e15057d067e00481b7033e056201dca0b148e034401d89e084d337dc004422380120f443768bad06c2303a104c1350869050e23a814282ab18fc0aa832b073d05de2d9839682df2b544f840098012012206cd1770d41016e599835b1d4e016a004c2090012094c0598177044600745108a2705de149c91840a19b162252004c0490412007410480a101660d642938a2711661b945068009057a09a43ab904911d902a631a83768143082400e80a88063149c599854b08c6153458082ff10f2225417b8031100621cc05080d8815305bc10490fb0b6602cc0bb8a0d1442149c17b80a882df43ec1e9830116ae2eb4920816f07a90e06282838080631ce447d803086b7149c599835a86f34bfc479437791da22544798ab511d6024c49487c50a750d6e43c854d01423cea04dc721013509ae135892e81f703ec2f8435982ee2882179c1eb0a4e18bc3ab908f11da0bcc17a8b8f16661b7c32c82cf0697149c2dc916c86832aec75042a3869a1c5214cc355162d082602482090daa2f341a58fd10c7e2c3c3bd83e71aa20d0414c82a31aba1aec55f839a86973f44512862d06b50826516835906963f441eb86e502ee289c5068a210c6a0bdc29282090dee41c42f6834086b30de47e8817706ee291c52f863506b10de65e6805686ef3f441eb91fe86c716d4023435b82ee283451082f70a4a2f3444a8057184d0d663ce8a1c86af29043178a3e8297052c1aa8396869705dc5e68057144e288451289fb0a4a18bc1778a72868b18c4023433f971e2ccc44a8fb715cd0c6e02385c51d2500ee293803a862b0d5400842ff8a4e395a166c279007d08de03f823682ef359c2f182cd0166094c0bb86ef0092289c1118a0d05e20bf631a898c859b05dc16685db0dca08220bbc0491cfe178c5d68223144a289c31785e313f63f4450682f10bb63c444c6817685c7328c51a42df83ca40ba16dc319005601b6036814b08250b360248d670bc6176c79f877b1e22349c1c580570eaa23b4166852310410b3651286bf0aca116c3dd4177862e05dc0b682ad0ac90ae617f8664856f07040f742ad805639641cb42a7881e005a140c385059909d66a38e81066909a645f804884bf001c8f44235836e15ec11a425d83d61f3a127cafb051501ce09b85270d22008c0b587ef101a41c4465889d07fa1a8403985b909d108c64568aeb1a2d05ce28f8019060e133456b827902e60f2c2878f810c4908be0338b6d066204e418a421f836a109461741f1867a04c488282e70db2042c21c41e99a6643f403e41b38e8a191c32287ca8337420c1e28336830b1d1c87e80da824f0c6435d40cf805608ec0cd8d0e813300cc53e406d828a06a4266814c80af01b4059809902420bbc02b80cf024e088c1a981b716a23a741d98185028206cc2d98131065a0a8c14c82810a4a07a464d921f110a18ac481877900461aec913862d180604620f4c45b180601da0d9c09904460d4c09380cf16a206dc03680b31d3a06140a08121036243ac14680011176223c4338057027a09d4084822903663614156848d174618b4117833f1d3e01ac2fb8574836702641118353024e033c5a881b700da02cc74e8185028204840d890eb051a0004486922b07e6015c13a86f505a61e5400885e90332188c63f8625046207a438e9227036618ac316866b023106ce37a809904460d4c09380cf16a206dc03680b31d3a06140a08121036243ac1468001117604f4177848d12de0cfc34241b1867a45540ae813480db049c11182e90132033c1a981b10282) (ReplayFast.packedGroup 6 0x1b2c36686bf0a820ba409e91e9091a1bd4340872f0a32082c4668baa84170504090828d07720bc40b585c31b4a056c4188b1d101611fc0c9852f0a6207141fe820a8053003c0244009801200a216ec00905b90c4e004831286770024544426580120992194c00924910c860048af8847b002411e431d801242e217ac00923ed0bce004921885bf002493b4179801205e216dc00912a50b3e0048a5c828300240a042bf8012282214dc00913bd07760048a44839b00245324123801228e2056c00914ad029600489f4811f002450d40858d9a123a007c00f010a007470a81dd131a02ca042c00f144a00240078a57010a296457788eb17b601645194085801e280c02a8009065a295c52c8aef11da23cc0008ab5142a465c036c317052201b4091802a80db017c14890eb1a160eac138830700ce0c7c1bf802a80bf0e0c36b82da803725b46a7400f801e094c3168757016614b4042400f8012006c02a800f02f21d4c4768b8f17aa28b43a988eb165a23b42a0805f062e0cb44fd8001093e2834513814b05220e5c01585e9069a0c7c3c98011060e0df202fc75311d62cb44798ab50c5a0c3c4768b8f16be0adc542829b13f5003e00d800f00aa0ba4036805f1416023c18b832d14761d5c47688f300022ad450e91e902960a4437a80a4811f017c505875711d618b4047405f80da003c174801b00aa2bbc4768b8f17aa0afc18b832d00be000405681cc80bf18b43d48aef11da23ac59688f3156a0c3c0d88869011227f42468d4f057a17c443d851b0932117c02f8094857f18b43d48aef11da2e3c5af82b711d62cb44798ab5061e2a1415f829b914a0a6a163c72f09d6148413b90eb17790afe57788eb17b60ca215bc6cd0eea0a3c32b42af8be610043c9425d95de23ac59688f3156a23b43d4824f077a3642127cb5f0f523bf4316830f0fae0fe463d40ad82960a4420980a5872e00ac83b834d0632333a036c01b00da1ea45058e15001e093c5758a8517b60294613805514be282c0008a1d147633bc24683a50df602b4124c159046a43aa056c9e101f215d4124818d0f710296127808f8a5a332a036c01b004e385402a854118661d4c47688f311d62e3c5af8ab5165a2f6c5ea8ae51f361dd414781a300da282c24f8a5e80db0c3c052834080370024532801b001218b44a980450eae23cc4758ab5150a2f6c4ca93270f0e1e242b787390a5e1eda022c0092511006e0048a09001e002453280090c5a1d4c4758b2d11e62ad418781b110d208a49448a39132a0af40358bdb150a409c6ed400f8036023c0078c270f5227dc0f58b8f172a337c3b78cec801f023c007801b00aa0114516875311da2e3c4fb81eb19be1afc5918b5f0a8e000450e8f6317aa23cc55a881b00da2294283882d055e28ec24b8cfa80db0c5c196814b022a030a022c01b011e003c3a988ed171e2f5402a806d01122d7c7b1854113ce07ac190862d008a097405640c388261cac396851f018501b63a988ed171e2f54316806d008a27a2036c75311e623ac596862d156a0c3c4768b8f19be1afc5ea88eb17b62cb44798ab50002029418b832d022a07340a5806d08260e5c396834d018507363168045141d0296316852d112a0bd415b408f8036282c577807593c624bc1d089fc801f006c02a854100ea023c3d4800e811f009c70a87530c9223b4495849f13e101d60138a0b140a278c84b87a915de40a4684808f11da23ac10c8215171e2d7c4638b2d1ad224043ba8ad10f220e2403a401b8012282480b80a5184e00240e689f512a62e3c5ca8cdf1646136400d41cd80121a444fa8c270012254c5c78b9519be2c8c7288d1f09b20edc3d940a58012299480b8a09014a22ec90c40a58012029452e89f512a62e3c5ca8cdf0d86006a052c00914ba27d44a98c2705e218b45c78b951bfe337c5918df91a3e0c7422086c3076e02942a281cd0c35006e177801a80c30dd40308e9c857723b40008a0c84f70c7c35e403f807e004209fc355027d07b60da810a82bf059c32b8f9b051e170a061c2e1002101de249800c80ab057c08c8137024204f403b82ef0186015c02a40c380120504059801d0a4e16dc0118c2a80ab00240b5814105161494316833f1f66032c4058f1b1e5a219c45d85bf115a1b340618e9f15ce079402a41bf877e07b462a40cb8782170406541b18e060aea0afc1b113fe28fc6c5827b148e007402b8009148a009c51f875702be23b44f58001037d09ee004893f13fe29140228a2e80ab0154281887f0bfa146c22f8487093101163d4875111e62ad44758b2d13520c3c4768b5f1ec621a424680ad0a5e14c45d18739057a1f5c2f884d10a0209ec3e6836500890af62fb8df522e50ade7b089a90f522d7c7b18089000221e42f688a51292140c3eb85950bfa1114836429b9d461f5a12ec52f0a62097213dc3c116c605945a7425d80aa140c43185fd08da0b7a056c7a9015906c60d8801d04a6385445c80b2820b16dc08282088363097413d81b114b10a460a28d7100d906c65198a250012295c3d4875111da0a444ec88eb17b606e40008a15036e0a6c74e8159036243aa14dc009128e295c3d48751074227ba148c75111d62f6c07c8ec084f70974148862d04f61ea46278a3b01a20cfc67f427b8ea223b45c78bd504f614947b04291801229949248a39155a)))) (q (q (q (ReplayFast.packedGroup 6 0x23cc5998ab516fe1d7c68b83a1146901d60ee89eb148201b61bc8aee807f18fc3698291020e04d401f85a3082601fc0a5833d02aa04c2023c0690d12042c8758343103e045a005c00b1416287414582610399002e02a8047028205ac0908137051a0bc4000888f11762434024813d0a4a123401680cb0016053c01180070c6a2e1c06c880b056a096c44086db0672141a005c1370a4a05040908001111e003c09e88ef0bd200b441f87f907720bc4036878b00ea047409c800b0b66188c0d281af16de044c0c94075826e04f4292816b154e1edc0b8863708ba1a2474e8309243e064c0cc817680db003c369863f02420504000890d07f21e4437a8d850d6e1ad448c92270ce1011e02a8075001e035416d82bf03ba048c194808f008a1d5c47688f311d62ccc5ca884b1bfe21a455a8b2d17b6307c73386370c72037c477802d0bee01b43c580eb076a171402382dc81d7399c17882db1a3e0c6c142838c80db023c16d8ae100da17e40528e510a0d03563d4875511da23cc4758b3316be212c4348ab5165a2f6c06a892f13fe27e499f89fd1f7e2b8416a848d0922246c68185890bf2179412281c7100a21fc1dd81830a3620cc24c828908ba0ae41c940d58f521d544768b95000203bc58c91ab01d501b6369868920061bd416f879080ab01b4024806d145a01b4007805501a9037e09182f519de0b3a02ac0df02f201543aa88f3156a1d7c68b8a2681bf0cb418b814b0c7e1b4c209811b03522e4202ac32d062e05e43aa88eb165a00a406f881f028a01541cb40df8d120cb418b814b01be17a41a6878f00221bd411c40d580da01d60bc875513f60aec07e406d865a003c18b806d00ea0a340a08121051604f4000848d107e219c45d890d027e31c40a786d305a20354369863f02e204f41968317023a3b6422d85650ce23b5448c8299072d04fe196813f029e109c94885e918fe047203ac00f00da01d40e6808f008a1d5c47988eb156a2a1463882cf027e054c0524075801e01b403a87a91416051e1308a1c80db0cb4036810b028d01d600781c30eaa051c03a875511da000450e81d7037d051e19683170296079400882e103da04d440f811b208a32bc0a3843708620944875861d0c2611dc2788373046d079619683170a3e0d3427d823b103e0c9c07f41d7865a0c5c0f286d305a2075c06ac57b18fe0b042b08355134203520ebc75511da23cc4758001103621a45968a0f13ca273c605848d057a010c009870305622b4a0e1c32d001e04fc3aa88ed0216070c50e80011415070e4758b2d037e49144fc410b85d201a487583ad103e06d40ae810a837f23b44798001156a283c9428cef142d04fe3448069065a0c5c31f8193027e029a0c9c6d3018500162db8527197e0012064c8f3156a032405b812d9a2e272a077c1dd00022842075c75511d62f6c596891b11da2d7c4248b9503862ecc29a83f081cf2ccc2db8c430009031634c821d170d00fe14885a30d6e1ad407381a904ee0cac1e5803e80671b4c31f878f00661e4a014c11b005101562f48eea808327941d08a0e806730341f986f5044200cc103822d1baa0c1c1e583aa80531a24369802907ba0c1a014c6890da62f241f180da801f003c024800f0052007401181d7029e048417780b30f0a04640b5814100aa03ac0b88041027a1eb4489891701de0a34124811d01f214b406240ef8772000441f88bb074a32242f883f7052e0d2410e871281d70bbc05981eb0a5a3a42020c00f00520074011814f01660464090816b028201542a082e9027a1f1c24f888f11760e946448041120622943ba8773076616ec99d8503023a03dc2f84041801e00a400e812103ae0bbc7ba80b28053010401440b5a16e06dc11a90eb00ce0b0c05a81e68083003c14581bf01d60102030c0870e1213aa020c00f0082053c0118121023201840b8823119bd0186020800f000e053c02a8121023205ac030828d0492047417780f901de14bc09e825f1a0e230c3c585f5108e1eda077c00f03ae2d6409e4061801e048408c81410002082a020c05503ca003c0a08121051a000445d888f07720bc408c805501de2cc40b88041027a1b648f4878711d2018408e40ef801e0464316814102420a3400088bb264e2064178816b00aa150435f86cb008205c40f589651c8220dc4188aab163a202c591852f0a6203bc096885f0cca11b410a8c52825b0504090828d077219e42fc812d032503be4b28831163a07ac36586cd0002206404283f90a0620b460287b505b23cc2020c00f023218b40a08121000222ec993888f10ce20fc178816b00aa0ba409e848d23d21bd43c487870e5e146470d88e90f6e03bc08e845f0af6301c020849a837f003c14581bf00aa1504007812102d604640a0814f093e082e45d825f027906fe007828b001e015408c81210d22082c0df828d01d60796196806c837f05040df862d02d60bc400083b9206622ec4868c55120623f499381b103ca22c44068b1d0caa14bc298813d08ce186c412876104c5082e10580eb8bda03aa050d0b705ce0f2405040eb801e03aa105c00f0282046436586cd0c5a048402a8541065a01b414682f1000222ec486932703620cfc0b881eb12ca0fe45d588310f26082c40585690d010cfe00781190282048402a832d00da0a3400088bb121a06c4316932710ce) (ReplayFast.packedGroup 6 0x3f400d8a2d0036289400d81790c5a2bbc47688f311d62e3c5af8ab5165a2f5415b8089141a00841a38f0114410226000801b02f22bbc4758b2d0c5a23cc55a830f135223b45c78b5f056e2f5447a8b890112212c073825d062e028436080210bf20d1c41183bd16c616cc0b2815b02c24b9c4e8810d01e603a439c856d04c60e4c0e28ba281d32f6c425862d112a321c0e483e5072219ec3c6856e81cf283400dc0010036023c0e680ad0c5a039c14d82c50652025409140e796a64a4200dc00100361ea44ab8a1d14b218b402d89e1058a313c037c0951475016e17b80f90eae23b447988eb112a2ad45428bdb0a6214bc554904b1eaa0fdc10e84d307ca19ec6ed86f90701006e000801b14b2285417b83f9249627bc17480e913b20b1499d9105014e385c19e85210bd2069a00dc06900b6255c50e862d05ee1d4c86a88ed11d625c45238b8f16be212c44a8a8513ee0adc29185310a5a14bc00d821d0f6a186c4088825212a2b9481586bf004e1b2c036850307661ddc0ad826280b7039c316875311da23cc4758b8f16662d7c4258ab5165a2f5415b89a9061e01bc8d5805b1421039e00080e70ea623b44758b8f17b62f5412e82c50bda2a2c4e740e98eaa2a1c94840e7862e0cb4316875311da23cc4758b8f16be212c55a8b2d17aa0adc18780e700df00843eb83bd00de1dda073c00125ce273c91e8bdb150a283c48a88e9091a3d4c3c680930f6d037e000831707060c641e2819106650316000802706d20ba417281f11bde02d205bc0690fca058c3f040b58d7e0a7c01340a18ea623b45c7862d16be0adc4758c330eea35a41de81a308c6140c3f6815680ef02945a9815280df056c6af406d80020da40d9806d0e8223540408319210501b6000836903660ba43a48d811a66075418f908307f644ba034c30d0001016e7df824480af0c7c70c405584e204c2014c14b05a20042010c5f707fa1e4a000c0570001000e12783bd0b7a1dda000c00300920004059852d000600745138a1f0c6a0252007c937001b287c24489e680070004129800f000602cc296801d029e0bbc002811d04ae04f2002c01d029e02cc09e82a102e21a2401440038002094c00180b305de007417e82ce800700041298003016614b4010801d0065000e001800104a60074059800f0d120034014805b000900a6174824c80070004129801d0166000c0148033929628d401989f08007003c0008253003a02cc001805500b600360348689080e07fc09990eb0e8200340f080e880b73f7c17e4055946a01bc4ed400385d21a24276800300ed00a6296802185de48c2005c52d0129001650b8a41016e3d6a000c00500920014145812102d6050400083870016003c2f6852d004204dc2db813d091a23bc3e8888f1126117443c8ab50b1a128c18281c7029e016c31f86d302fe104c35a4021801600142968001001e04f4010811d005204cc02a4029827a008408e852d005201564bc81708043092406f804d004100160058005145a011e06a8a1e805f279c0368a26800b0004005800f000a255c505802f0266010e4fb8a3b00670e843ab402f8a5a255c0e68a3b0eae23b447988eb1666206c4348ab517b62c0c61c85ef0066291c2db8241005e0e844fb40339476123406f802913c227dc009c013008608641598682800b002c02a8001001603643d480050eaa23b44758bdb0066016449d80e7145d00ce06c87a9001e04cc3aa88eb17b62cb44798ab5009a00840648405026606bc3698033014203146244021835e08d411580b4800b002c06c8001008e001408480d90f521d54010821704d628bc1d089ea808f002c06c8001001e00a400787a90eaa23cc4758ab5165a2f6c02380c98ebe345c2f682e2808f18fc36984130066032411086b50bd242dc25a80fe805301a401482e921d603ac2ee81b51522011a075c069103e019c1008232808f0ba434480690022011c28f8d8f09f5037e2bd8249036e08d402690eb016a485437482e7032a0042062c405035e148487581bc800b1ea43aa88f51712007c479881b11da003c01080c501921b4c030800505ae28bc4f591ed03a22752064c413002204d417081ed103e0b1a062c7a90eaa23b459980c501921f82010c4470b6e149c3aa8c3511da008436740c5888e01d2053c7a907f242ea02ac0d513f9011e40f8689014e18fc7644001808e0a340058121027a0504000888f00b20a2a023c00b008e282c15f89fd0f520312023c055008e036609180d597ea0162023c7a9008e032e50780c591ce016202ac1470399011e3d481f6805f01a48758158801700bc0248055005e04dc14581210016003c01f814f000e18d42928295027900be0058055001e00bc5168a47007e297c023863513ee313c3ab88f311d62ad45ed90b3161a28ec47787b90316340a017c00b001e00bc15f87a90eaa23cc55a89fb007e281402390c6805f032c07e80cb02f21d5402a80cb01aa28840bc88eb165a3bac4768b5f10922a144798ab5126e289c8f982ef025e00bc77d88af0d8a031428140d5801e002c065817900aa03f4510875501aa23b45af884916662dfc47586d3020e18fc185801106aa0a443448309072e04c4141822281ab1d544768b5f10922ccc5bf88eb13ce076411140cb801e002c01f804700aa032c57e80de819701d43d4875511da)) (q (ReplayFast.packedGroup 6 0x15c014405580aa084a028c00b14590086034862f0ee6059c00183871f0e3e6c0104039801603f401c800b02f2042405c800100060c04028800b1441022e08480a3144100e600580fd001605e4000800300ee009c18080510452002c637875111da2e3c5af88d7032e022c51280690b7e31bc0b380ab0fda07e42318549047e0a3c01c8eba8117235c51f835702bd01de00083011a960a4402b8131005301fc0158029063206b202bc001052209e40a486471ff21b5c093400b8002000c0d5800100ee0734001800b06020f1c5e58057011a036203bc00100160dac00190d906020f1c198812501a611cc05d8bcb19e604243738057036e148490a819f096213c406285b3148e323c65a40578002002c00183c706022f2c1b590d906620494032832f082a01fc08d874880a723cc55a8a3b13d2345c51a401b96662d7c05b400b8036002c04680010006002c0d5801b19e60f1c084804d0206323c06587a9020a016a00dc00100060dac1e3800b0356006c0e6804d0eae040c045805a80370004001800b035633cc1b583c7009a1d5c47688eb16662cb40db810308660fcc02d80570f522522005c0011b76000e005801b015e002c00d88bf0002014c121800b06a6080c0f1801b000602cc3448bcf01fa2b6c53586bf1b26116c1d980770b6e1de483a890280ef006c51040538016006c45f801b01fa000c059801d144e009c02980771419014e000801b01fa009c51380e100a615ec88b85610ac60aac2d9845b07661de448188b11b7e2892027ca2514420cec6ce8a1e8037002c0278dd9009e002c046800b009e006c06580030212023c05980b98b6e028e2938ca1004a0822047c35d0495006e00d8002809f000401b80030016013c81080b3008a023c06885b70a4e00740138c2b06be274a027c04f0005023e00080370016023c0519021000602cc005835f05ee02e44e94079800231bc03c8c6c819f27ac1b389d481970d744f540a3819e002a047c3d9000102361ae80a4811723b44758b3317b62e640514009814a0d9c14d40038002002c1a9800302f222fc05783d7145a00246258689178e080c0f18a6b22362b6c51381bb066e028456c845102da0c7417682ad0a5a37ca004c00101fa28b405788bf02f20144029824301c215ec69992e7222e158c2d982ab08b60ecc469808b144e4bf449340038016000c004804586be0a6a004c00100060734047800b02460d7417b80a5006e02b431682c5065201140048d250f0e2d62001c0010016000c0468dd9191e042416280c58f521d4447688eb16662f6c5d0820900b30164517408d8002000c00583531bb2323c0db87a9009a016c99c8437076644141f9808d0a4231248b9405b80020b1417082e7009604c402d9089034d012e1a68314800700040058037009603144aa90210f52032c3a888ed11e623ac5c78b5f156a2cb45ea8002818b000402580371d3a0fcc0628a1d14b228ec17b80b8818b1ea42f69172816b000488288e1178648ac16984228097000401b80e7016a002c4aa87a905d20d4c025875105ca23b44798b8f16be2ad43ba83b3178604440d7922b08322e7c169912f043e077c70a8657232d02d600082e900960b9406283550169039e000803705d2002c1a982c51d3a2d441f983b307b6441419e8521034e17a41aa8419016a44a46b880e7143a28ec62792b514bd039e3d482ea81bb27dc1b389e081a30d7c4ea40cf86be273a053c0011a660c7c3a282e91b9609ec35a82cb0dae0c82051c001058a06dc0ee811f0176099204ac00106d615ec14e4077943e28942b88a2080b700041b58103036e0b84173815d086600440ce8355023e069c06e92b680af291c06880a280830004699831f00820f6c06740338eae23b44758895150a2f6c0e5401b800215ec070836b036e0c9409480510099002e02b801b003a02cc3c2800b0eae23d45c4801f0066285c31a80948027123458180128067289c31a805a8017015c03b801b003a02cc0538033003602cc31a800b143d029e00082030d120dbc0f190bf0a5a0bb43ab84cf11d9028689e8000802703dc0094057800201dc01b801b003a02cc01987570c6a23b402b80958016283a02dc05b13a101de3ab801b003a385403b88ea8113374c0544077803602cc296880b05ee0254507404f80020ba41b481b71d3a013c5a8405785ee0952010c2b70f41006e00d802101f9006e0108a2d000200841eb81790036283417b924b13ce2f1c91f91f280870004369863f03521ad4699874900fe489c33f4021800200840e6808f003600dc03b4021800200844ab801b006e010a020c001063e066a010c041014e022200cc001065a015c073881f0042006433f81fd0c8634cc23b8dd515be441417382a904ce028428f801106aa41f2050cc450546187a010c001062e0cb407380a1103e00842b284e501d10086000847708ea19a401040e980020cb418b86710aca07d403e852106e63d3a073c001065a0c5c0da83db01c605f42b2830302850286000881f12160f743a2864309ca0a942b2866315bd015e000832d062e18fc6c082d106da125402b40898002046c57788eb165a006c01b80410f5229ec37a86f7006618fc36981a90d6a1adc69983190e9201fc18b867f04de489c1fa84788083006c5778001126600dc02040219a6601f4912401b8036) (ReplayFast.packedGroup 6 0x4429380ad0c5a225417c800b05362ccc17f8929171e1a4416d8f4b03420abc2fc80310cca16e42318069129a048a008c0ab0522030401c4009801e03f4004800f002208f4167800b05360b6c00180a1004e101c0228111014a14b407c821b06b20c443ab8f9105f20bec37d88eb07ca2f6c07b40278012003c0e6800b0246011406a4009801e03f400780110166073417a800300160b6c00d80a50012120200dc0a1062e0cb401381250222053414081348023003c07e800f002200740e6800b053604bc0048bf501f5004600e8003002201dc00d40278156039402583968023000c03b805e801f003c0058033002200746ec80b30a5a1d5c47688eb171e2f6c5ea80890006002c05580a1020e101c7f5811f1a2a02e2007c033001e00cc008801d1c2a009c00180ab0142101c08f8d15017203140018407023e0964083800b003a3764059875700a61bd43d28ead0c0609cc031405391e62ad447688c70d4205ba010c00b019e01d45234011802200cc0058dd90eae23cc55a807300421ea44fb89e11536014a010c75711da2e3c5ea8b5f1c2a009c0018387186631bc15b8f9b02ce03ca00dc3170156028408d808b028e34540104011802201bc03c87a9003501e60058033148e27dc52c895713c203742db8abd196a1d5c316846b08c6031c05f88ed11e623ac3808b8f10362ad45ed86571c82348c58180850bf1006e0058751003623ac4ea8a4717b603ea037c00300530a440148131014609c40824011800600cc008817901de017a009c00b13ee27840098a3a80bf02ac18b805f052203840828d1501cd00460198003004a02ac08d8d4700de00442098115018605cc44d86d901ad01be0508113080a0b32019c03300de01e40058093015e02cc3ab8be711da23ac5c78bdb17aa022651380891441024e00e806e80f3000c00580ab014201540838feb016d01be049806f02f200cc03c8a20812701bc0bc803300ee006c510406f8066002c00184470126385403c87a9189e255403740799c2a009c00183870ea231bc4768b8f16be231c5ea81970b8216fc03c409380aa000c05080250069006e3a888ed16be16dc00d877280f303cc15b828714b2294c8c5809e806b032c174819f036a35c40304025880609dc08f401b8a4e16dc00183870ea2267465088ed0526009426c801a8067002c01a8079016624dc4e8801d0a5a0d7c513875701f223b447988eb00661f1455a8bdb05f6024c64480f707c901e601a8097045201e470a81790a82002c05791bf186623b44758b8f16be2f543ba8167144a3e6c15b865701fe0704405852d02bd01e601a817901de01da01ac0030156028402a8125017a03640808145025e00d40598107080e005c08f808300b900d60978e150006049408080bb017a077c0508097001600d43d480cb14b227840d2865712aa22d45c48db6806b002c02a80030142055c0558097024a02040808145025e00d43a888eb17b6385403c89d901f6296201ace15000602ac1c18373047617a43a8807911d6296401a8a52825f000c05580a100aa049408081451a8e007408d4097804e04bc00e809702f104be013801d02b10406080812e82b3056404b80ef8ea223ac5ed800b145a03ec4e84097804e000c0778125017a04bc08d809682b3009c03bc0770005019e1c1837f01d2023c033408b81560c5c3a440218c8e061a005c00301560084045800b001d01a60348268800308bc0004157830a00020aac3d50001054e33f800082970dec000414983e200020a3c2750001026604c8000828b07a400041438812000206bc0d7000104fe1b68000812f025c000413b978e0002099c247000101c6038800082230444000412f83120002094c13b0001049e1628000824b073c000412188fa000208fc3710001045e1818000806f00dc00041038206000205ec0bd0001044e0e98000821b06ac000410b89ca0002083cb5b000101f603e8000820b084c000408181020002080c697000103fe03481ee81e701a43d040ef9a960002075cf39000103a6893800081cf05ec00040e380d21d72070cff90001036e7fd800081b3377400040d39b020002068cc19000103365e8800081972f0c00040c581c6000205cc335000102de198800081570c0400040a3879e0002050c3c70001023e102800080ff07f400040578406000202ac3690001013e1b580008043002c07e8021003a009c00180550166002c0274055800207fc39f830101c24b9c88b89b91e7209fc8f0879916f5014608d80568043002c07e8051000201fc00183010042022c0058179117e1d4c4758b2d00aa046c080808d80020c0431f822503e6260203fc00100060c04010808b001605e4046875111da2ccc5d0800c80af000402b807f1979022e000836f0406078c0504039826200a2010c00b01fa023c00581790072008402ac0550016022a02ac00b06750086000800b117e1d4c4768b5f0006008402a8b628043002c512800b117e1d4c4768b8f000616cc014802716be00843ba408f8002002c0bc8039117e1d4c4768b5f171e000c070857b011e00040bc83010b6642dc0cb83cf137209fc13891d11a3a09b4066845717dd023e000857b01c2002c00192e70ace036c22d8ef708a23c547fe9180811b0004196831725cd00860108a2680ab065c1d9829100aa00a600083010522))) (q (q (ReplayFast.packedGroup 5 0x17dc09e825f021e230c2978531108e134c840400d80060a2c08d820d024e04741968317023218b4069813d085a05c402a800d0e8a029c02086d7016900360018055062e0a3408c808107060c6436b802b00da037c09583b3115a2c746af400b800605aa004c1410007004407e80110016000c00780af002602cc00480ab0eae23b4599800d0ca6050a006c00b001e004400180af0eae23d45c4801f0012038437381ff019a0032009c0150022000c00780090026005c07086e70bb207fc39e8070802f000c004800f001605d401780b30156050c07380c500fe005c0aa82a70161005e05980ab07520eac13e80b10106005a00ac01d001d0046001800f080e047c08380a10012002c055801d00223fac08b80b901d6355c02e87a5010e0b8490a861503da207c9384011801e00740018407023e041c0598009002205a40c7881f002a005c09480f104fa01f40754011814202ac21a921505ce35f402e80b9018a3752007c00f01fa002c007829b008a1d5c4798ab51036073400480030142034405282f304361b4c012812305920b5c2758061007a104a007c00f0f5200240bc800301a227dc0058b74801f003c0048011001602ba008c00b000603446ec400f801e00840088a2d0ea623ac59688f3156a23b449b8a2723e618d43d8830f0802026a010c011001e0084510402f80ca023c06d4021801e00240018013005e28b2009c0570d12052c0ed881f018a03a2008c00f000628b40238028801f1d4c47a8b8911d62f6c54280090016000c06880110a82004c007801f004227dc52f8c4f0436024405440218ea6002400180d10022004c00588f51712003c00f88eb165a23cc55a88ed0042335431a87b117360c3c0c6809a804323ac5ed8a8513e2086c65487bf0f1a0542009c01100060024028800b0ea623d45c4801f11da2d7c5998003070e16dc29387e5041230cc7798e3309b2038a008c009000603443a988eb17b623cc55a8869103600440108027002623ac5ed88f3156a0322013c3170236022c099810b00ce1592008c7530012000c4758bdb0022291c02c803e8023002400180d102360232007c8f3156a002c4f0812d13b50026005800f053600240ee8011003a01143ab88eb17b60b3c059852705b6348c0544011801e03f40078011059e073417a8009015a002c022875711da23cc5c78ab500f60bcc108805505d244bc0ef83128023000c00780ad0c5a02840e6800903ba002c14d82db0022149c022875711da23cc4758895125221a455a8b2d150a0be40138031014a4c4c10d8ad517461e241a780f50faa048a018c0250142015401a4027801e002400181dd0142) (ReplayFast.packedGroup 4 0x472006c0030092000c00881370a4a00340058037014200540a7813d009a095c08e805b020500560068051001500460058027001b000c024800300160a2c01b8171001a053c0038635002204dc292820d19910046005811b00310036001800b006e05c4146828b001a004437a841306aa04f40fd820d091a1c741fc8323034e0d4c0a44011801a002c08d8042801b002c369863f062e046c069813f08ea0c7c09090b08017000c02480030516002c0068003001217b409b85b707620462006c003001600340088171024e0474296801392f204f2008c003051600c4007c14f00060c1409e400d801600340048003026e149c2db8119041a000c09b8fb302790036001800b051617b42968127023218b404e400b80060a2c005800d000600a40038023026e0464831813c801b000c0058137023218b4106800d02e2086c29288951176003c340400d800608340058137023218b41458e690a4a243c0c0889510ca223c45d800d023a03e44b7800f891a04f2006c003001214941148109027a419c246802d03623564035400b80060a2c093811d001600a400d814f0046001c0b8821b1a2e22ec46188c7108e027c0a8825907e6047a005c003024e0a2c146820d001a053c003800b084e243c23d813c8017000c005814f023a03e408c828b0bea)) (q (ReplayFast.packedGroup 3 0x2cc296801d029e04f4087820d0142101c0884001800601240018009051600340008023000e053c31a800b006e05c400781370b6e149c6648d1705f222ec5998b5f118e1de4350869f050e129425483510fc1000600880a1001e02ac00580250002104c38481af1e061fec0cf8627009e04e2000c0250da618fc05080ab0d6a088404c84eb026a1094210851f096a0002008c003001e0a34006828b0bda0044106803a80230024001800d051617b4005800f026e16dc293863f0da604f40dc848d111e1f4443c845b0b1a04840a984a32161003e001804900060034145800f001600342968003027a04ec0b8809512f2) (ReplayFast.packedGroup 2 0x6012400180010166001c01b852d000a0834086820e800b000c003803702e20004059852d001600740a78227000a20fc004400b80060254009811c80130fa408e40078012000c000801d004602cc00381370b6e03b2003c003000202cc2968127023a001c0098170800f000c000811d01f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h43 h44 h51 h52 h58 h59 h61 h91 h100 h107 h112 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4054,Z884,Z884⟩,(R u27 Z1553 27),(R u112 Z2416 112)⟩,⟨⟨(R u71 Z310 71),Z3707,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1056 u69 69),(R Z1745 u100 100),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z521 u91 91),Z3875,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1249 121),(R u7 Z1976 7),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z688 7),Z3962,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1424 u91 91),(R (R Z2273 u100 100) u107 107),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,(R Z4091 u32 32),Z925,Z925⟩,Z1618,(R u112 Z2483 112)⟩,⟨⟨(R u1 Z373 1),Z3746,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),(R (R Z1825 u44 44) u52 52),(R Z2722 u61 61)⟩,⟨⟨Z575,Z3900,Z575,Z575⟩,(R Z1295 u58 58),(R u120 (R u112 Z2051 112) 120),(R u120 Z2895 120)⟩,⟨⟨(R u71 Z732 71),Z3984,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1465,Z2313,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z986,Z4118,Z986,Z986⟩,(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨Z427,Z3791,Z427,Z427⟩,(R u71 Z1139 71),Z1892,Z2758⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,(R u27 Z1333 27),Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z800 1),Z4010,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,Z2348,Z3331⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3635,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4165,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2573⟩,⟨⟨Z463,Z3837,Z463,Z463⟩,(R u120 Z1198 120),(R u70 Z1940 70),Z2787⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R Z2166 u122 122),Z3098⟩,⟨⟨Z847,Z4031,Z847,Z847⟩,Z1523,(R u112 Z2371 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4061,Z894,Z894⟩,Z1569,(R Z2434 u107 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3713,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1067 6),(R u43 Z1751 43),(R u120 Z2686 120)⟩,⟨⟨Z527,Z3880,Z527,Z527⟩,(R u121 Z1261 121),(R u71 Z1988 71),(R u120 Z2835 120)⟩,⟨⟨(R u7 Z703 7),Z3970,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,Z2283,Z3220⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,(R Z4099 u32 32),Z951,Z951⟩,Z1625,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u1 Z383 1),Z3757,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1869,Z2730⟩,⟨⟨Z579,Z3904,Z579,Z579⟩,Z1307,(R u57 Z2072 57),(R u120 Z2904 120)⟩,⟨⟨(R u112 Z769 112),(R Z3990 u32 32),(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1476 u125 125),(R Z2323 u125 125),Z3265⟩⟩,⟨⟨⟨Z164,Z3589,Z164,Z164⟩,⟨Z995,Z4133,Z995,Z995⟩,(R u1 Z1659 1),(R Z2537 u115 115)⟩,⟨⟨Z437,Z3805,Z437,Z437⟩,(R u71 Z1148 71),(R Z1904 u69 69),Z2762⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,(R (R u27 Z1344 27) u59 59),Z2135,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z809 1),Z4014,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1509,(R u112 Z2357 112),Z3339⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3656,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1032,Z1707,Z2583⟩,⟨⟨Z471,Z3854,Z471,Z471⟩,(R u120 Z1207 120),(R u70 Z1947 70),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z661 70),Z3946,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R u43 Z2181 43),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z858,(R Z4036 u100 100),Z858,Z858⟩,Z1529,Z2382,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4079,Z898,Z898⟩,(R Z1581 u91 91),(R u112 Z2466 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3719,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1076 6),(R u51 (R u43 Z1763 43) 51),Z2700⟩,⟨⟨(R Z552 u44 44),Z3884,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1274,(R u71 Z2000 71),Z2846⟩,⟨⟨(R u71 Z717 71),Z3976,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1452 u61 61),(R Z2300 u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3563,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z965,(R Z4104 u100 100),Z965,Z965⟩,(R Z1635 u128 128),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1879,Z2742⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,(R Z1318 u122 122),(R u57 (R u43 Z2080 43) 57),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z777,Z3994,Z777,Z777⟩,(R Z1480 u125 125),(R Z2328 u125 125),Z3318⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3596,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4139,Z1000,Z1000⟩,(R u65 Z1675 65),Z2551⟩,⟨⟨Z446,Z3816,Z446,Z446⟩,(R u71 Z1155 71),(R u6 Z1918 6),(R Z2777 u56 56)⟩,⟨⟨(R Z628 u69 69),Z3934,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R Z2142 u58 58),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z824 65),(R Z4019 u32 32),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2361,Z3353⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3663,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1039,Z1724,(R Z2592 u122 122)⟩,⟨⟨(R u27 Z477 27),Z3861,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1223 57),Z1952,Z2797⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3178⟩,⟨⟨Z868,Z4043,Z868,Z868⟩,Z1533,Z2396,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z905 51),Z4087,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1586 u91 91),(R u112 Z2474 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3733,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1091 70),(R (R Z1820 u44 44) u52 52),Z2707⟩,⟨⟨Z566,Z3896,Z566,Z566⟩,(R Z1291 u58 58),Z2011,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z726 71),Z3980,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2304,Z3255⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3569,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u52 52),(R Z4111 u100 100),(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1639 u128 128),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z417,Z3784,Z417,Z417⟩,(R u7 Z1126 7),Z1884,(R Z2750 u125 125)⟩,⟨⟨(R Z602 u5 5),(R Z3914 u32 32),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1325 27),(R u121 Z2098 121),(R u57 Z2928 57)⟩,⟨⟨Z786,Z4002,Z786,Z786⟩,Z1488,Z2336,Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3620,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1004,Z4152,Z1004,Z1004⟩,Z1687,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z454,Z3825,Z454,Z454⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1924 6),(R u120 Z2783 120)⟩,⟨⟨(R u6 Z641 6),Z3938,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1379 27),Z2158,(R (R (R Z3078 u44 44) u52 52) u58 58)⟩,⟨⟨(R u65 Z834 65),Z4025,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1518,(R u112 Z2366 112),Z3376⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3680,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1048,(R Z1741 u100 100),(R u51 Z2613 51)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3866,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1968 7),(R u51 Z2818 51)⟩,⟨⟨(R u70 Z677 70),(R Z3956 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,(R u112 Z2261 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z876,Z4049,Z876,Z876⟩,(R u27 Z1547 27),(R Z2406 u48 48),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4056,Z886,Z886⟩,Z1562,(R u112 Z2418 112)⟩,⟨⟨(R u71 Z311 71),Z3708,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,Z1746,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3876,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u121 Z1251 121),(R u7 Z1977 7),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z697 7),Z3965,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1425 u91 91),Z2276,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z948 u91 91) u115 115),(R Z4093 u32 32),(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1619,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u1 Z376 1),Z3749,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),Z1852,(R Z2725 u61 61)⟩,⟨⟨Z576,Z3901,Z576,Z576⟩,Z1297,Z2064,(R u120 Z2897 120)⟩,⟨⟨Z735,Z3987,Z735,Z735⟩,Z1466,Z2315,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨Z161,Z3577,Z161,Z161⟩,⟨Z988,Z4120,Z988,Z988⟩,(R u1 Z1650 1),(R u121 Z2523 121)⟩,⟨⟨Z431,Z3792,Z431,Z431⟩,(R u71 Z1142 71),Z1895,Z2759⟩,⟨⟨Z613,Z3921,Z613,Z613⟩,(R u27 Z1334 27),Z2122,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1502 u32 32),(R Z2351 u48 48),Z3333⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4166,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1701,Z2577⟩,⟨⟨Z466,Z3839,Z466,Z466⟩,Z1200,(R u70 Z1941 70),Z2788⟩,⟨⟨(R u6 Z650 6),Z3943,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,(R Z2167 u122 122),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z849,Z4032,Z849,Z849⟩,Z1525,Z2372,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3477,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z4062,Z895,Z895⟩,Z1570,(R u112 Z2462 112)⟩,⟨⟨Z315,Z3715,Z315,Z315⟩,(R u6 Z1071 6),(R u51 Z1752 51),Z2688⟩,⟨⟨Z529,Z3881,Z529,Z529⟩,(R Z1263 u91 91),(R u71 Z1993 71),(R u120 Z2836 120)⟩,⟨⟨(R u7 Z704 7),Z3973,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,Z2289,Z3221⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z953,(R Z4100 u32 32),Z953,Z953⟩,Z1627,Z2488⟩,⟨⟨(R u1 Z386 1),Z3763,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,(R Z1874 u5 5),Z2733⟩,⟨⟨Z580,Z3905,Z580,Z580⟩,Z1309,(R u57 Z2074 57),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z771,(R Z3991 u100 100),Z771,Z771⟩,(R Z1477 u125 125),(R Z2325 u125 125),(R (R (R Z3288 u32 32) u48 48) u56 56)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3591,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z997,Z4135,Z997,Z997⟩,Z1661,Z2541⟩,⟨⟨Z440,Z3806,Z440,Z440⟩,(R u71 Z1150 71),Z1905,Z2770⟩,⟨⟨Z622,Z3929,Z622,Z622⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2138 u44 44) u58 58),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,(R u112 Z2358 112),Z3341⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3658,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1034,Z1710,(R Z2588 u122 122)⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,Z1210,(R u70 Z1949 70),(R u120 Z2793 120)⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R u43 Z2183 43),Z3158⟩,⟨⟨Z860,Z4037,Z860,Z860⟩,Z1530,(R u43 Z2393 43),Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z4081,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1582 u91 91),(R u112 Z2468 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3721,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1077 6),(R (R (R Z1796 u100 100) u107 107) u115 115),Z2703⟩,⟨⟨(R Z553 u44 44),Z3887,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1275,(R u71 Z2003 71),Z2847⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1453 u61 61),(R Z2301 u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3564,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),(R Z4106 u100 100),(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1636 u128 128),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z403 65),Z3780,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1120 7),Z1880,Z2745⟩,⟨⟨Z596,Z3911,Z596,Z596⟩,(R Z1319 u122 122),(R u57 Z2081 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u112 Z778 112),Z3997,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1481,Z2329,Z3319⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3598,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4148,Z1001,Z1001⟩,(R u65 Z1676 65),Z2560⟩,⟨⟨Z450,Z3817,Z450,Z450⟩,(R u71 Z1156 71),(R u6 Z1920 6),(R u120 Z2780 120)⟩,⟨⟨(R Z632 u69 69),Z3935,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1375,(R (R Z2143 u44 44) u58 58),(R (R (R Z3074 u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z828 65),(R Z4020 u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2362,Z3372⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3665,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1041,Z1725,(R Z2593 u122 122)⟩,⟨⟨(R u43 Z478 43),Z3862,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1225 57),Z1958,Z2804⟩,⟨⟨(R u70 Z673 70),(R Z3953 u32 32),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z872,Z4045,Z872,Z872⟩,Z1534,Z2398,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4088,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1614,(R u112 Z2476 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1093 70),(R Z1822 u52 52),Z2713⟩,⟨⟨Z567,Z3897,Z567,Z567⟩,(R Z1292 u58 58),(R (R Z2035 u48 48) u56 56),(R u120 Z2889 120)⟩,⟨⟨(R u71 Z727 71),Z3981,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1459,Z2306,Z3256⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3570,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u52 52),(R Z4112 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1640,(R u57 Z2505 57)⟩,⟨⟨Z421,Z3786,Z421,Z421⟩,(R u7 Z1127 7),Z1886,(R Z2751 u125 125)⟩,⟨⟨(R Z604 u5 5),(R Z3915 u100 100),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1327 27),(R u121 Z2100 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,Z1490,Z2337,Z3325⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3621,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z4159,Z1013,Z1013⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨Z457,Z3830,Z457,Z457⟩,Z1191,(R u6 Z1925 6),Z2784⟩,⟨⟨(R u6 Z642 6),Z3939,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1383 27),Z2161,Z3086⟩,⟨⟨(R u65 Z837 65),Z4027,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,(R u112 Z2367 112),Z3378⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3689,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1051 u69 69),(R Z1742 u100 100),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u27 Z486 27),Z3868,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1971 7),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z679 70),Z3957,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R u112 Z2262 112),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z878,(R Z4050 u32 32),Z878,Z878⟩,Z1549,(R u112 Z2410 112),Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4058,Z889,Z889⟩,Z1563,Z2422⟩,⟨⟨(R u71 Z312 71),Z3710,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),(R u43 Z1748 43),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3877,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u121 Z1252 121),(R u7 Z1978 7),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z700 7),Z3966,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1426 u91 91),Z2277,Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z949 u91 91) u115 115),(R Z4095 u32 32),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1621,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u1 Z377 1),Z3753,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1102 70),Z1860,(R Z2726 u61 61)⟩,⟨⟨Z577,Z3902,Z577,Z577⟩,Z1301,(R u57 (R u43 Z2067 43) 57),(R u120 Z2898 120)⟩,⟨⟨Z739,Z3988,Z739,Z739⟩,Z1468,Z2317,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨Z162,Z3578,Z162,Z162⟩,⟨Z990,Z4121,Z990,Z990⟩,(R u1 Z1653 1),(R u121 Z2531 121)⟩,⟨⟨Z433,Z3801,Z433,Z433⟩,(R u71 Z1144 71),(R Z1900 u69 69),Z2760⟩,⟨⟨Z616,Z3922,Z616,Z616⟩,(R u27 Z1336 27),Z2124,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1505 u32 32),(R Z2353 u48 48),Z3335⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3652,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1028 u5 5),Z4167,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1704,Z2579⟩,⟨⟨Z468,Z3840,Z468,Z468⟩,(R u120 Z1202 120),(R u70 Z1944 70),(R u120 Z2790 120)⟩,⟨⟨(R u6 Z651 6),Z3944,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R Z2168 u122 122),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,Z1526,Z2374,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3479,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,(R Z4077 u32 32),Z896,Z896⟩,Z1575,(R u112 Z2463 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3716,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1073 6),(R u51 (R u43 Z1754 43) 51),(R u120 Z2691 120)⟩,⟨⟨(R Z550 u44 44),Z3882,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,(R u71 Z1994 71),(R u120 Z2840 120)⟩,⟨⟨(R u7 Z706 7),Z3974,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),(R Z2297 u61 61),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z954,(R Z4101 u32 32),Z954,Z954⟩,Z1630,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z391,Z3775,Z391,Z391⟩,(R u7 Z1113 7),(R Z1875 u5 5),Z2736⟩,⟨⟨Z583,Z3906,Z583,Z583⟩,Z1312,(R u57 (R u43 Z2076 43) 57),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u112 Z772 112),(R Z3992 u100 100),(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R (R (R Z3289 u32 32) u48 48) u56 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3593,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z998,Z4137,Z998,Z998⟩,(R u65 Z1670 65),Z2547⟩,⟨⟨Z442,Z3810,Z442,Z442⟩,(R u71 Z1152 71),(R u6 Z1912 6),Z2771⟩,⟨⟨Z625,Z3930,Z625,Z625⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2140 u44 44) u58 58),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨Z814,Z4016,Z814,Z814⟩,Z1511,(R u112 Z2359 112),Z3351⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3660,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,Z1715,(R Z2589 u122 122)⟩,⟨⟨Z473,Z3859,Z473,Z473⟩,Z1216,(R u70 Z1950 70),(R u120 Z2794 120)⟩,⟨⟨(R u70 Z667 70),Z3948,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,(R u43 Z2185 43),Z3172⟩,⟨⟨Z863,Z4039,Z863,Z863⟩,Z1531,(R u43 Z2394 43),Z3408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z902 51),Z4083,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1583 u91 91),(R u112 Z2470 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1086 70),(R (R (R Z1797 u100 100) u107 107) u115 115),Z2704⟩,⟨⟨Z560,Z3888,Z560,Z560⟩,Z1277,(R u71 Z2004 71),(R Z2858 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3978,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u61 61),(R Z2302 u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3566,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z974 u52 52),(R Z4108 u100 100),(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1637 u128 128),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u65 Z405 65),Z3782,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),Z1881,(R Z2747 u125 125)⟩,⟨⟨Z599,Z3912,Z599,Z599⟩,(R Z1320 u122 122),(R u57 Z2083 57),(R u57 Z2926 57)⟩,⟨⟨(R u112 Z781 112),Z3998,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1486,Z2334,Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3602,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z4150,Z1002,Z1002⟩,(R u65 Z1684 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z451,Z3821,Z451,Z451⟩,Z1158,(R u6 Z1921 6),(R u120 Z2781 120)⟩,⟨⟨Z633,Z3936,Z633,Z633⟩,(R u27 Z1377 27),Z2154,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z830 65),Z4021,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2363,Z3373⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3668,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1043,Z1727,(R u51 Z2607 51)⟩,⟨⟨(R u27 Z480 27),Z3863,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1226 57),(R u7 Z1965 7),Z2806⟩,⟨⟨(R u70 Z674 70),(R Z3954 u32 32),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z873,Z4046,Z873,Z873⟩,(R u27 Z1545 27),(R u43 Z2399 43),Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨(R u51 (R u27 Z913 27) 51),Z4089,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1615,(R u112 Z2479 112)⟩,⟨⟨Z368,Z3737,Z368,Z368⟩,(R u70 Z1095 70),(R (R Z1823 u44 44) u52 52),Z2719⟩,⟨⟨Z569,Z3898,Z569,Z569⟩,(R Z1293 u58 58),(R u120 Z2040 120),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z729 71),Z3982,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1460,Z2307,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3572,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4114,Z981,Z981⟩,(R u1 Z1644 1),(R u57 Z2506 57)⟩,⟨⟨Z424,Z3787,Z424,Z424⟩,(R u7 Z1129 7),Z1889,(R Z2752 u125 125)⟩,⟨⟨Z609,(R Z3916 u100 100),Z609,Z609⟩,(R u27 Z1328 27),(R u121 Z2107 121),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2339,Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3623,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z4160,Z1019,Z1019⟩,Z1695,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,(R u120 Z1193 120),(R u70 Z1935 70),Z2785⟩,⟨⟨(R u6 Z644 6),Z3940,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1384 27),(R Z2164 u122 122),Z3087⟩,⟨⟨Z840,Z4029,Z840,Z840⟩,Z1520,(R u112 Z2368 112),Z3380⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3690,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1053 u69 69),(R Z1743 u100 100),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3873,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1234 57),(R u7 Z1973 7),Z2820⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,(R Z1422 u91 91),Z2265,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z880,(R Z4051 u100 100),Z880,Z880⟩,Z1550,(R u112 Z2411 112),Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3469,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4060,Z892,Z892⟩,Z1564,Z2424⟩,⟨⟨(R u71 Z313 71),Z3712,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1065 6),(R u51 Z1749 51),(R u120 Z2684 120)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3879,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u121 Z1260 121),Z1979,(R u120 Z2834 120)⟩,⟨⟨(R u7 Z701 7),Z3969,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,Z2280,Z3219⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3522,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z950 u91 91) u115 115),(R Z4097 u32 32),(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1624,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),Z1866,Z2729⟩,⟨⟨Z578,Z3903,Z578,Z578⟩,Z1303,(R u57 Z2070 57),(R u120 Z2901 120)⟩,⟨⟨(R (R Z763 u32 32) u48 48),(R Z3989 u32 32),(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1471,Z2320,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z163,Z3579,Z163,Z163⟩,⟨Z992,Z4122,Z992,Z992⟩,(R u1 Z1655 1),(R u121 Z2532 121)⟩,⟨⟨Z434,Z3803,Z434,Z434⟩,(R u71 Z1146 71),(R Z1901 u69 69),Z2761⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,(R u27 Z1339 27),Z2126,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z806 1),Z4013,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,(R u112 Z2356 112),Z3337⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3653,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1031,Z1705,Z2580⟩,⟨⟨Z469,Z3841,Z469,Z469⟩,(R u120 Z1204 120),(R u70 Z1946 70),(R u120 Z2791 120)⟩,⟨⟨(R u6 Z653 6),Z3945,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R Z2169 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z856,(R Z4035 u32 32),Z856,Z856⟩,Z1528,Z2380,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3486,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R Z4078 u100 100),Z897,Z897⟩,Z1576,(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3718,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1074 6),(R u51 (R u43 Z1760 43) 51),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R Z551 u44 44),Z3883,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1272,(R u71 Z1999 71),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z714 71),Z3975,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R Z2299 u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨Z959,(R Z4102 u100 100),Z959,Z959⟩,Z1634,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z396 65),Z3776,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),(R Z1876 u5 5),Z2739⟩,⟨⟨Z586,Z3907,Z586,Z586⟩,(R Z1317 u122 122),(R u57 (R u43 Z2078 43) 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u112 Z775 112),Z3993,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1479 u125 125),(R Z2327 u125 125),Z3317⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3595,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4138,Z999,Z999⟩,(R u65 Z1673 65),Z2548⟩,⟨⟨Z443,Z3813,Z443,Z443⟩,(R u71 Z1153 71),(R u6 Z1915 6),(R Z2776 u56 56)⟩,⟨⟨(R Z627 u69 69),Z3933,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2360,Z3352⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3661,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1037,Z1716,(R Z2591 u122 122)⟩,⟨⟨Z474,Z3860,Z474,Z474⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1951 70),Z2796⟩,⟨⟨(R u70 Z668 70),Z3951,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3173⟩,⟨⟨Z866,Z4041,Z866,Z866⟩,Z1532,(R u43 Z2395 43),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z903 27),Z4085,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1585 u91 91),(R u112 Z2472 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3724,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),Z1803,Z2706⟩,⟨⟨Z564,Z3889,Z564,Z564⟩,Z1286,Z2005,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z723 71),Z3979,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,Z2303,Z3254⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3568,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u52 52),(R Z4110 u100 100),(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1638 u128 128),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u65 Z411 65),Z3783,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),Z1883,(R Z2748 u125 125)⟩,⟨⟨(R Z601 u5 5),(R Z3913 u32 32),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨(R u112 Z784 112),Z4001,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1487,Z2335,Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z4151,Z1003,Z1003⟩,(R u65 Z1685 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,Z1163,(R u6 Z1923 6),(R u120 Z2782 120)⟩,⟨⟨(R u6 Z638 6),Z3937,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1378 27),Z2156,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z832 65),Z4023,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2365,Z3375⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1045,Z1736,(R u51 Z2610 51)⟩,⟨⟨(R u43 Z481 43),Z3864,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1967 7),(R u51 Z2817 51)⟩,⟨⟨(R u70 Z676 70),(R Z3955 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,(R (R u43 Z2196 43) u59 59),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z875,Z4047,Z875,Z875⟩,(R u27 Z1546 27),(R u43 Z2401 43),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),(R (R Z4090 u32 32) u100 100),(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1616,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u1 Z370 1),Z3739,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1097 70),(R (R Z1824 u44 44) u52 52),(R Z2721 u61 61)⟩,⟨⟨Z574,Z3899,Z574,Z574⟩,(R Z1294 u58 58),(R u120 (R u112 Z2045 112) 120),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z730 71),Z3983,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1462,Z2311,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3574,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4116,Z982,Z982⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨Z425,Z3789,Z425,Z425⟩,(R u7 Z1130 7),Z1890,Z2753⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,(R u27 Z1330 27),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,Z2346,Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z4161,Z1022,Z1022⟩,Z1696,Z2570⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,(R u120 Z1196 120),(R u70 Z1938 70),Z2786⟩,⟨⟨(R u6 Z647 6),Z3941,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1385 27),Z2165,Z3088⟩,⟨⟨Z845,Z4030,Z845,Z845⟩,Z1522,(R u112 Z2369 112),Z3382⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3696,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1054 u69 69),Z1744,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3874,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 Z1235 57),(R u7 Z1974 7),Z2821⟩,⟨⟨Z686,Z3961,Z686,Z686⟩,(R Z1423 u91 91),(R u112 Z2268 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z882,Z4052,Z882,Z882⟩,(R u27 Z1552 27),(R u112 Z2412 112),Z3441⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
