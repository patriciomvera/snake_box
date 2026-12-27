import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2473544 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 25636487230) (lf 286725) (lf 286725)) (node (lf 15369347237) (lf 14228267092) (lf 15369347237) (lf 15369347237)) (lf 4228341791) (lf 999919527894007962)) (node (node (lf 1695889) (lf 3162407) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 117661166649416) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 1062975421309026468)) (node (node (lf 84023517438318590189256710) (lf 3211615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550840499) (lf 120410416439491) (lf 1941613)) (node (node (lf 2080595991) (lf 12483338298) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 5704933443) (lf 1080995317913796814))) (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 11208532105) (lf 16912621692) (lf 11208532105) (lf 11208532105)) (lf 11806208975238779502624) (lf 17248805073)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 14631485526) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 131407143297191)) (node (node (lf 88520954912905) (lf 3457387) (lf 88520954912905) (lf 88520954912905)) (lf 101716973740181) (lf 7315497029) (lf 68726792429613)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 35738222026797) (lf 5704933445) (lf 132507192074449))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 109963242962996) (lf 828759099600830600) (lf 828759099600830600)) (lf 9445602264933595545760) (lf 6913024067)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (lf 8486430125394151096454) (lf 15638257865)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973103820822) (lf 6375989319) (lf 139104396091565)) (node (node (lf 1335331) (lf 12886007872) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 6376054867) (lf 811091))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 126456320278586) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 1603340847750594628)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 128106595131529) (lf 61030076801067)) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (lf 106115288703129) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 15235080355) (lf 16107233392) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401697964) (lf 5839167513) (lf 140754200363192)))) (node (node (node (node (lf 9518817198302440767492) (lf 210014103650366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 1786001) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 1826911)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 128656283091016) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 56631493189671)) (node (node (lf 118208171532435) (lf 3391845) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 981897982156300482) (lf 62129722712109)) (node (node (lf 6375596055) (lf 13422862408) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 12470386349580669698066) (lf 1076488969238724782))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 15637815463) (lf 109961363914776) (lf 15637815463) (lf 15637815463)) (lf 106115691421857) (lf 17181688016)) (node (node (lf 5570207763) (lf 3359031) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 1044962122311188646)) (node (node (lf 828750302635278484) (lf 3285391) (lf 828750302635278484) (lf 828750302635278484)) (lf 103916265447573) (lf 15906480331) (lf 139104396091627)) (node (node (lf 35736342732825) (lf 16644087928) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 46734814781461) (lf 141303419347177))) (node (node (node (lf 237585) (lf 3293453) (lf 237585) (lf 237585)) (node (lf 1044936280432230536) (lf 125356405981236) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1597507) (lf 15504023779)) (node (node (lf 29138736029715) (lf 3522881) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1646665) (lf 136904835899593)) (node (node (lf 120409073901723) (lf 3449251) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 14966989007) (lf 9298240007368016167084)) (node (node (lf 6644080675) (lf 14228185172) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 52232641470487) (lf 1859795))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 138550948364346) (lf 129205167055019) (lf 129205167055019)) (lf 15235375299) (lf 130307766132963)) (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (lf 16174817457) (lf 1044945627757707400) (lf 13355938164155175485482)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 14027448525) (lf 7449960527)) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 8120868937) (lf 208915598770236)))) (node (node (node (node (lf 1204359) (lf 17249050865) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 15436226662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 105565935485086) (lf 14967070935)) (node (node (lf 139273) (lf 3309867) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 117661971955796) (lf 11879686309) (lf 11879686309)) (lf 7822338331541218279556) (lf 1612349146650951718)) (node (node (lf 963857191810515078) (lf 3359079) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661834789) (lf 5436448843) (lf 68726792478797)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 14295916691) (lf 1657386792662171728))) (node (node (node (lf 1105927) (lf 3326211) (lf 1105927) (lf 1105927)) (node (lf 12416589989) (lf 125354526933016) (lf 12416589989) (lf 12416589989)) (lf 106115557171361) (lf 140752388227232)) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 15436824678) (lf 7449468967) (lf 7449468967)) (lf 118211393167559) (lf 136904835916005)) (node (node (lf 1269787) (lf 3441009) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 1062963875027697860) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 1187975) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 117112149942421) (lf 141303419314385))) (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 136351522422836) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 15772475619)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 138554169589866) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 5436416069) (lf 16712081641)) (node (node (lf 981886983818403986) (lf 3219847) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362543129) (lf 16040714443) (lf 9298240007367613317292)) (node (node (lf 3422904355) (lf 1785991) (lf 3422904355) (lf 3422904355)) (lf 106115557138605) (lf 122609976533143) (lf 2039929))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 14631305280) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505150531) (lf 125909316706469)) (node (node (lf 7822230220957683957892) (lf 3277139) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 58829174300739) (lf 131407411962027)) (node (node (lf 12684894365) (lf 1106053) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 16174948559) (lf 110620845065368920025317422)) (node (node (lf 10773348923200854310916) (lf 12080783412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4362592315) (lf 122610245066955) (lf 17181941996)))) (node (node (node (node (lf 1597587) (lf 141303956250817) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 16107315312) (lf 127005338427555) (lf 127005338427555)) (lf 35738222010417) (lf 14967038111)) (node (node (lf 1187977) (lf 3260721) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 8412670172896167501956) (lf 131407277777063)) (node (node (lf 2214797335) (lf 3539303) (lf 2214797335) (lf 2214797335)) (lf 11363464596172608782356) (lf 5436448837) (lf 62129722662957)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 14698569923) (lf 1657386792527724592))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 15637880997) (lf 136349643374616) (lf 15637880997) (lf 15637880997)) (lf 141300197695665) (lf 7181475939)) (node (node (lf 14161191059) (lf 3522875) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 16913219708) (lf 12819243183) (lf 12819243183)) (lf 127007486173379) (lf 132506789404873)) (node (node (lf 1270046982769180699) (lf 3391859) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 4228325415) (lf 6376005711) (lf 139104396091621)) (node (node (lf 10805813401) (lf 12080701492) (lf 10805813401) (lf 10805813401)) (lf 68723570810925) (lf 117112082825364) (lf 8892402629997261095088))) (node (node (node (lf 1286289) (lf 3391763) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 116560715481146) (lf 96218878664867) (lf 96218878664867)) (lf 13356277955) (lf 15772442787)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783085) (lf 110514274869385) (lf 1925227)) (node (node (lf 4093878299) (lf 3441021) (lf 4093878299) (lf 4093878299)) (lf 66524816023605) (lf 8781650092566125297862) (lf 62129856929871)) (node (node (lf 12013838499) (lf 15436144742) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 122060220711062) (lf 140754200363192))) (node (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 131954281152576) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 2080579607) (lf 3178845) (lf 2080579607) (lf 2080579607)) (lf 417827) (lf 129206509478091) (lf 8781713157805590528170)) (node (node (lf 2214846491) (lf 10201636888) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 16174948553) (lf 132507192058063)) (node (node (lf 99517413499043) (lf 12886089792) (lf 99517413499043) (lf 99517413499043)) (lf 4362592303) (lf 122060489244874) (lf 16980476092))))) (node (node (node (node (node (lf 548869) (lf 25636356158) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 14362001425) (lf 15369412773) (lf 15369412773)) (lf 516143) (lf 68725718556749)) (node (node (lf 1302663) (lf 3211559) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 14631370824) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 1062977070777794724)) (node (node (lf 87421443301523) (lf 3277151) (lf 87421443301523) (lf 87421443301523)) (lf 12148170915) (lf 129206509461699) (lf 62129722712165)) (node (node (lf 4228112411) (lf 12885426181) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 5704933395) (lf 1080995317913796782))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 15637733541) (lf 98966247473176) (lf 15637733541) (lf 15637733541)) (lf 11806208975238511067168) (lf 14966988961)) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 125358687682646) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 1071984270166999238)) (node (node (lf 101715631349909) (lf 3195245) (lf 101715631349909) (lf 101715631349909)) (lf 103915996995733) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026781) (lf 5704933397) (lf 132507192074417))) (node (node (node (lf 9739988966106397196292) (lf 3195149) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230564) (lf 116560312827956) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 9445602264933595480224) (lf 6913024035)) (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 138553766936676) (lf 12819226791) (lf 12819226791)) (lf 8486466154191170060422) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 3375481) (lf 120409073885339) (lf 120409073885339)) (lf 1396146674166186006) (lf 7449862223) (lf 139104127590605)) (node (node (lf 2617548835) (lf 13422362631) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 6376054855) (lf 811059))) (node (node (node (lf 1679493) (lf 3227927) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (lf 14161600707) (lf 1603340847750594596)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (lf 12953460909) (lf 1044949476249747652) (lf 13355938164705535475786)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 12396576851988690042896) (lf 7584211023)) (node (node (lf 12013887651) (lf 16643981319) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401697948) (lf 8120885321) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 141304224751857) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 15301640209) (lf 56628003266595) (lf 56628003266595)) (lf 105565935583406) (lf 6376054863)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 131954818023496) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 1612349146651181126)) (node (node (lf 711652314142883974) (lf 3424613) (lf 711652314142883974) (lf 711652314142883974)) (lf 837768498751226002) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 6375858207) (lf 14227767301) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 14430150867) (lf 1974385))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 12416508041) (lf 116558433779736) (lf 12416508041) (lf 12416508041)) (lf 106115691389089) (lf 14899871904)) (node (node (lf 1812127763) (lf 3408183) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 1071984270166769830)) (node (node (lf 828746454143238280) (lf 3309935) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915996881045) (lf 14027432133) (lf 132507057873101)) (node (node (lf 10625473221738958618640) (lf 16912449541) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860077) (lf 6241820741) (lf 132507057856721))) (node (node (node (lf 368657) (lf 3326221) (lf 368657) (lf 368657)) (node (lf 1044936280432214152) (lf 126455917625396) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 4765294659) (lf 15772459235)) (node (node (lf 29139004465171) (lf 3547567) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 44535120453701) (lf 16712016101)) (node (node (lf 120409073868947) (lf 3473785) (lf 120409073868947) (lf 120409073868947)) (lf 4362543157) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 2886000675) (lf 14362001415) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 47834326425623) (lf 1859763))) (node (node (node (lf 918828892453732484) (lf 3244315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 109964048269376) (lf 129205167022243) (lf 129205167022243)) (lf 8338874188302428700867) (lf 128108474425541)) (node (node (lf 6641530511650192507012) (lf 3211601) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320592) (lf 1044949476249747592) (lf 131407546245323)) (node (node (lf 10537361557) (lf 57349) (lf 10537361557) (lf 10537361557)) (lf 12953526425) (lf 132505178595533) (lf 7449960495)) (node (node (lf 55528894275619) (lf 10200743953) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 5704851481) (lf 208915598639164)))) (node (node (node (node (lf 1335431) (lf 141304224686273) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 15704342545) (lf 11745419427) (lf 11745419427)) (lf 105015844126878) (lf 14967070927)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 14631469140) (lf 12685025453) (lf 12685025453)) (lf 8412634141899923931268) (lf 13208364209366475784230)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (lf 33538930286629) (lf 5167996997) (lf 68726792478765)) (node (node (lf 12819112095) (lf 1785861) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 14698602707) (lf 1657386792662171696))) (node (node (node (lf 73735) (lf 3350935) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 126454038577176) (lf 11879620745) (lf 11879620745)) (lf 141300197728441) (lf 17181573280)) (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 15705260138) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 128108608659657)) (node (node (lf 32437673631771) (lf 3457393) (lf 32437673631771) (lf 32437673631771)) (lf 846776247694688404) (lf 1695823) (lf 130307900350637)) (node (node (lf 10805829785) (lf 10200743943) (lf 10805829785) (lf 10805829785)) (lf 68723839311925) (lf 14295908548) (lf 141303419314353))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 138550545711156) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 15504007363)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 136355548954736) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12101424440460528091144) (lf 16175145161)) (node (node (lf 1286173) (lf 3375485) (lf 1286173) (lf 1286173)) (lf 8120705081) (lf 14966972615) (lf 1957999)) (node (node (lf 6644129827) (lf 15301640199) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 122060220809414) (lf 25233924152))) (node (node (node (lf 253959) (lf 3211553) (lf 253959) (lf 253959)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 130307766132933)) (node (node (lf 7822230220957885309060) (lf 3424597) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187619) (lf 1486230763086635074) (lf 129207851638955)) (node (node (lf 12684861589) (lf 1089553) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764056) (lf 14027432137) (lf 132507192090855)) (node (node (lf 11611185315) (lf 12482723857) (lf 11611185315) (lf 11611185315)) (lf 4362592303) (lf 122610245066907) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 17249018049) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 16643981329) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 35738221944865) (lf 122610245099727)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 128108608413863)) (node (node (lf 88520954929301) (lf 3359083) (lf 88520954929301) (lf 88520954929301)) (lf 11363446580124630417428) (lf 6241787981) (lf 68727060930637)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 14698569875) (lf 141303419363565))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 15637717129) (lf 138548666662936) (lf 15637717129) (lf 15637717129)) (lf 141300197630113) (lf 6778806339)) (node (node (lf 10403111059) (lf 3178813) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (lf 127008023044291) (lf 16175145191)) (node (node (lf 102815008792731) (lf 3424627) (lf 102815008792731) (lf 102815008792731)) (lf 4228325399) (lf 7449747535) (lf 132507057823949)) (node (node (lf 12953329821) (lf 12482723847) (lf 12953329821) (lf 12953329821)) (lf 68723570810909) (lf 117112082825364) (lf 9445818464107209818288))) (node (node (node (lf 1417361) (lf 3178773) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 117660227125306) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 8634112179769926238370)) (node (node (lf 117108257235091) (lf 3424585) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 128107132035271) (lf 61030211084387)) (node (node (lf 6241361947) (lf 3473789) (lf 6241361947) (lf 6241361947)) (lf 66524279119897) (lf 1712209) (lf 62129856929839)) (node (node (lf 15235063971) (lf 15704342535) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 999917328870719638) (lf 17181909176))) (node (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 136352327729216) (lf 7315234859) (lf 7315234859)) (lf 97926090784102505085681668) (lf 1062977070778040516)) (node (node (lf 5838675991) (lf 3195229) (lf 5838675991) (lf 5838675991)) (lf 417811) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 2214846487) (lf 12080021509) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 4362592287) (lf 122060489244826) (lf 140754468831420))))) (node (node (node (node (node (lf 286739) (lf 210014103650366) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 516127) (lf 68725718556701)) (node (node (lf 1433735) (lf 3227943) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 125357748158536) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 1892455)) (node (node (lf 118207768879251) (lf 3318163) (lf 118207768879251) (lf 118207768879251)) (lf 12148170899) (lf 129207314800843) (lf 68727060930667)) (node (node (lf 6375596059) (lf 12885991488) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 5839151171) (lf 1080995317913600174))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 12416589991) (lf 102264782405656) (lf 12416589991) (lf 12416589991)) (lf 11806208974138999439392) (lf 17248805025)) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 1071984270166999206)) (node (node (lf 6789122479188201341064) (lf 3342701) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99517816152213) (lf 14027432139) (lf 110016824881924623630434348)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 68723839311931) (lf 51132995625029) (lf 141303419363505))) (node (node (node (lf 13490135177) (lf 3244301) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 117659824472116) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 9445602264933327044768) (lf 7181459523)) (node (node (lf 7748434236364146507923) (lf 3408193) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 128658296356966) (lf 16040452263) (lf 16040452263)) (lf 8486466157489772093574) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 3408249) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103722518) (lf 14027448523) (lf 139104127590573)) (node (node (lf 2885984291) (lf 13422878792) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 6376054807) (lf 679987))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 131953878499386) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 1603336999258325028)) (node (node (lf 117108525703317) (lf 3293515) (lf 117108525703317) (lf 117108525703317)) (lf 16174686381) (lf 936859236700815496) (lf 13355938164705535475754)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 12416622745) (lf 12396716465226540220432) (lf 7584210991)) (node (node (lf 15235113123) (lf 16644104312) (lf 15235113123) (lf 15235113123)) (lf 9298023808194401632412) (lf 5839069209) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 1335429) (lf 1335429)) (node (lf 6912532515) (lf 15302008932) (lf 6912532515) (lf 6912532515)) (lf 105565935583390) (lf 6376054815)) (node (node (lf 1695919) (lf 3244331) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 136352864600136) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 1612349146651181094)) (node (node (lf 963853893275631750) (lf 3457381) (lf 963853893275631750) (lf 963853893275631750)) (lf 1482805) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 86441664369572614550798358) (lf 14228168788) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911276699) (lf 14698586323) (lf 62129856946257))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 15637880999) (lf 117657945423896) (lf 15637880999) (lf 15637880999)) (lf 141300197744825) (lf 17181687968)) (node (node (lf 5570224147) (lf 3424567) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 138552827412566) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 1071983720075411622)) (node (node (lf 828750302635278472) (lf 3375473) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163571364) (lf 15906513101) (lf 132507057873069)) (node (node (lf 106113677910173) (lf 16912523388) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 6241820693) (lf 141303419347153))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 128654940913716) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 15369789635)) (node (node (lf 46732801122323) (lf 3391811) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446959) (lf 131957099724906) (lf 62126769446959) (lf 62126769446959)) (lf 4899528773) (lf 15638241481)) (node (node (lf 837756402579759250) (lf 3539321) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639449) (lf 13893198023) (lf 9298240007368015970476)) (node (node (lf 3422871587) (lf 14362402902) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 12617996332616565440534) (lf 1728691))) (node (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 116561118134336) (lf 837765199746654370) (lf 837765199746654370)) (lf 1613893) (lf 128108474425509)) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 1044949476249731208) (lf 131407546245291)) (node (node (lf 12684861595) (lf 1105925) (lf 12684861595) (lf 12684861595)) (lf 16711688377) (lf 14027448521) (lf 7449927759)) (node (node (lf 55528894341157) (lf 10201735192) (lf 55528894341157) (lf 55528894341157)) (lf 4362592315) (lf 8120868889) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 17249050817) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 15704662122) (lf 15503515811) (lf 15503515811)) (lf 1581121) (lf 14967070879)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 125358553464916) (lf 15906250925) (lf 15906250925)) (lf 8412670170696942895236) (lf 128108608643271)) (node (node (lf 18143619768341) (lf 3424615) (lf 18143619768341) (lf 18143619768341)) (lf 31339638464533) (lf 6241755211) (lf 68727060930661)) (node (node (lf 14966595743) (lf 1785989) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 14430134467) (lf 13577312605488510795824))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 15637815461) (lf 128653061865496) (lf 15637815461) (lf 15637815461)) (lf 141300197728433) (lf 1859683)) (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 16107913328) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 15638257893)) (node (node (lf 32437539397651) (lf 3482023) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163456660) (lf 5436465227) (lf 139104127639757)) (node (node (lf 12953329823) (lf 10201653272) (lf 12953329823) (lf 12953329823)) (lf 68723839311917) (lf 117112082825364) (lf 9445818464107210014928))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 105565599039546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570650179) (lf 15504007331)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333661712) (lf 138554572243056) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 114912455614661) (lf 16712016073)) (node (node (lf 2214830107) (lf 3391869) (lf 2214830107) (lf 2214830107)) (lf 8120639513) (lf 16040714439) (lf 62129856929895)) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 122060220809366) (lf 141303956185273))) (node (node (node (lf 385031) (lf 3277089) (lf 385031) (lf 385031)) (node (lf 3288703019) (lf 126456722931776) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 130307766132901)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 1486246156383649867) (lf 1071986469458690250)) (node (node (lf 846764701413228692) (lf 1187973) (lf 846764701413228692) (lf 846764701413228692)) (lf 1531963) (lf 132505178579145) (lf 132507192090831)) (node (node (lf 12148056227) (lf 12483436602) (lf 12148056227) (lf 12148056227)) (lf 4362592287) (lf 122610245001371) (lf 17181941948)))) (node (node (node (node (lf 873787397950718084) (lf 17248952513) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637157) (lf 16644186232) (lf 11879637157) (lf 11879637157)) (lf 11806208975238779568176) (lf 122610245099679)) (node (node (lf 1450129) (lf 3326257) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56629748359235) (lf 131407143526599)) (node (node (lf 84122774184073) (lf 3391851) (lf 84122774184073) (lf 84122774184073)) (lf 11363464594523139899412) (lf 7315529805) (lf 68727060930605)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 1744981) (lf 132507192107217))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 15637881009) (lf 102266661453876) (lf 15637881009) (lf 15637881009)) (lf 7121298999747529801888) (lf 6778806307)) (node (node (lf 12013723795) (lf 3195197) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 128658162139236) (lf 11745452199) (lf 11745452199)) (lf 127008023109831) (lf 136904835915977)) (node (node (lf 120407194837147) (lf 3473779) (lf 120407194837147) (lf 120407194837147)) (lf 4228276263) (lf 5302214727) (lf 132507057823917)) (node (node (lf 12953329817) (lf 12483354682) (lf 12953329817) (lf 12953329817)) (lf 95507501207548606221221916) (lf 14295793812) (lf 9445818464106941382832))) (node (node (node (lf 1679505) (lf 3227925) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 14631256122) (lf 129204361732267) (lf 129204361732267)) (lf 14161584323) (lf 1876069)) (node (node (lf 99516339626131) (lf 3457353) (lf 99516339626131) (lf 99516339626131)) (lf 12953460911) (lf 114912455614601) (lf 61030211084331)) (node (node (lf 2214830101) (lf 3539325) (lf 2214830101) (lf 2214830101)) (lf 66524816023577) (lf 62127843434573) (lf 7584211047)) (node (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 5839167561) (lf 16712007864))) (node (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 1062977070778040484)) (node (node (lf 5838659603) (lf 3277149) (lf 5838659603) (lf 5838659603)) (lf 3959840803) (lf 129206375243971) (lf 1062978719843958954)) (node (node (lf 4228128799) (lf 12080685108) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 1728595) (lf 131407411994831)) (node (node (lf 125906229436579) (lf 13422960712) (lf 125906229436579) (lf 125906229436579)) (lf 516155) (lf 122060489179290) (lf 7449862207))))) (node (node (node (node (node (lf 548899) (lf 210014103650366) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1785873) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 1567303803253391388)) (node (node (lf 1695879) (lf 3309863) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 126457259802696) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3375461) (lf 118208171548823) (lf 118208171548823)) (lf 12550824099) (lf 129207314768067) (lf 62129722712141)) (node (node (lf 4228112407) (lf 13422362629) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 5839151123) (lf 1080995317645164718))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 11879637129) (lf 105563317338136) (lf 11879637129) (lf 11879637129)) (lf 106115691421881) (lf 17248690337)) (node (node (lf 3422724115) (lf 3522869) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 98530627489893313900199942) (lf 8781695141208057757862)) (node (node (lf 720660063086346376) (lf 3162479) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447589) (lf 13758980293) (lf 132507057873125)) (node (node (lf 35736342749209) (lf 16643981317) (lf 35736342749209) (lf 35736342749209)) (lf 33539064504349) (lf 51132995624981) (lf 132507191877809))) (node (node (node (lf 7379382255801213173892) (lf 3260685) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 14631206964) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 9445602263833815416992) (lf 7181459491)) (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 8486466157489704943750) (lf 16175145189)) (node (node (lf 120407194820755) (lf 3424633) (lf 120407194820755) (lf 120407194820755)) (lf 1396149972701069334) (lf 14027448519) (lf 9298240007368016167116)) (node (node (lf 3422855203) (lf 14227767303) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 52232641470535) (lf 203416228479026))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 136351925076026) (lf 129204361715875) (lf 129204361715875)) (lf 14161633475) (lf 1603340847750348836)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607917) (lf 8560226109437932765320) (lf 13355938164705535279146)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 16711622837) (lf 114912858317001) (lf 7449960551)) (node (node (lf 8338730055520019054755) (lf 16912449543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298010295745849426076) (lf 8120885273) (lf 208915598770268)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 15435874321) (lf 6912598055) (lf 6912598055)) (lf 864796144299262110) (lf 1576312102153994270)) (node (node (lf 927837191354318982) (lf 3260715) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 138551887888456) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 1612345298024710182)) (node (node (lf 963857191877664902) (lf 3539301) (lf 963857191877664902) (lf 963857191877664902)) (lf 33538930286643) (lf 1679437) (lf 59930565189677)) (node (node (lf 10805829787) (lf 14362001413) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 14295916739) (lf 62129856946225))) (node (node (node (lf 1613957) (lf 3293443) (lf 1613957) (lf 1613957)) (node (lf 15637733513) (lf 14630977560) (lf 15637733513) (lf 15637733513)) (lf 141300197744801) (lf 140752388227232)) (node (node (lf 5570256915) (lf 3473719) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 15302606948) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 132506789404901)) (node (node (lf 828750302635262088) (lf 3408241) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163571348) (lf 15906480325) (lf 139104127639781)) (node (node (lf 10805829789) (lf 1105937) (lf 10805829789) (lf 10805829789)) (lf 35738221977645) (lf 12544200348022960848916) (lf 132507057660081))) (node (node (node (lf 237573) (lf 3211535) (lf 237573) (lf 237573)) (node (lf 58827831877675) (lf 131953475846196) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 15369789603)) (node (node (lf 29139004497941) (lf 3178821) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 136355146301546) (lf 62126769446957) (lf 62126769446957)) (lf 5436416071) (lf 136905372803273)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639541) (lf 14966972619) (lf 9298226494919463764140)) (node (node (lf 6644097059) (lf 1785863) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 122609976631447) (lf 15168323762))) (node (node (node (lf 385041) (lf 3522847) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 117660629778496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 130307497681093)) (node (node (lf 7822230218758660702340) (lf 3342673) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 434227) (lf 1663051) (lf 130307900137643)) (node (node (lf 10805813397) (lf 1089543) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 132505178595529) (lf 7449927727)) (node (node (lf 10773132750418740527108) (lf 12080021521) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 35738356244511) (lf 8120770585) (lf 141304224653501)))) (node (node (node (node (lf 1335443) (lf 17249018097) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 16107044881) (lf 15503581351) (lf 15503581351)) (lf 35738356260913) (lf 14967038159)) (node (node (lf 663569) (lf 3244337) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 126458065109076) (lf 12684992677) (lf 12684992677)) (lf 8412670172895966150788) (lf 131407277777095)) (node (node (lf 1677910037) (lf 3457383) (lf 1677910037) (lf 1677910037)) (lf 11363464596172608782372) (lf 7315497035) (lf 62129722662989)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 14430134419) (lf 1657386792661942320))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 131951596797976) (lf 12416491657) (lf 12416491657)) (lf 141300197728417) (lf 6913040483)) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 16644784248) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 136905372803303)) (node (node (lf 1270031589472165906) (lf 3359091) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 3825623079) (lf 5436465223) (lf 139104127639725)) (node (node (lf 106113677893785) (lf 12080021511) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311901) (lf 14295908500) (lf 9445818464107210014896))) (node (node (node (lf 9887797121271134814212) (lf 3326223) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 109963645616186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97322144410151951708749891) (lf 15772442819)) (node (node (lf 86321931657363) (lf 3211591) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 138555109113976) (lf 11879702701) (lf 11879702701)) (lf 128106595147973) (lf 9150666052579048063176)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 16040845519) (lf 7584211051)) (node (node (lf 11476967587) (lf 15435874311) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 118211594469526) (lf 17181909224))) (node (node (node (lf 385055) (lf 3178789) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 128655746220096) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 128108474179749)) (node (node (lf 1677910035) (lf 3424599) (lf 1677910035) (lf 1677910035)) (lf 483379) (lf 120410416455883) (lf 1071986469458690218)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 33539064487979) (lf 16174948557) (lf 132507192090799)) (node (node (lf 15369281699) (lf 12885426193) (lf 15369281699) (lf 15369281699)) (lf 532543) (lf 120410684874907) (lf 140754468831420)))) (node (node (node (node (lf 1089541) (lf 1157563659344281792) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 16912449553) (lf 12416508069) (lf 12416508069)) (lf 11806208975238779568160) (lf 1004422578034032798)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 127008828350631)) (node (node (lf 101715094462613) (lf 3441003) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608667668) (lf 6241755205) (lf 68726792429645)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 6241820755) (lf 141303419363561))) (node (node (node (lf 1368199) (lf 3211529) (lf 1368199) (lf 1368199)) (node (lf 15637815433) (lf 105565196386356) (lf 15637815433) (lf 15637815433)) (lf 9445602264933595545776) (lf 7181492323)) (node (node (lf 14161207443) (lf 3277117) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 131956697071716) (lf 12819226795) (lf 12819226795)) (lf 7896134315035445444742) (lf 16712016103)) (node (node (lf 102814874558611) (lf 3539315) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103820838) (lf 6375989323) (lf 139104396091597)) (node (node (lf 7084274890716363292816) (lf 12885426183) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187765) (lf 1761367) (lf 9445818463007429755056))) (node (node (node (lf 1286277) (lf 3277077) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 59930162520101)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (lf 16174686383) (lf 128107132035269) (lf 59930565173291)) (node (node (lf 4093911069) (lf 3359103) (lf 4093911069) (lf 4093911069)) (lf 12953526453) (lf 62127843434569) (lf 62129856897103)) (node (node (lf 12013854883) (lf 16107044871) (lf 12013854883) (lf 12013854883)) (lf 7084401006900703232156) (lf 8120885333) (lf 140754200363192))) (node (node (node (lf 1433745) (lf 3326245) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 116561655005256) (lf 4094042157) (lf 4094042157)) (lf 117111478853827) (lf 1044961022799544484)) (node (node (lf 5838725143) (lf 3162463) (lf 5838725143) (lf 5838725143)) (lf 3959840787) (lf 129207314784459) (lf 1071985919098699946)) (node (node (lf 6375612447) (lf 12482723845) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 5839167571) (lf 131407411994799)) (node (node (lf 12148121765) (lf 14227767313) (lf 12148121765) (lf 12148121765)) (lf 4228341807) (lf 120410617757850) (lf 25636487262))))))
set_option maxRecDepth 524288 in
private def p2473544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a420f883b9076232241ec95f107a241c3314cdf8ece1a2a66ec2f706812ba6574890a99b71d9c3464cd988ea198266bc5851045335630485f899a703ec668c3ed0681333e40887f0999b20443fd4ccb8b02160c585470d8c721c3423c866099931c2c3f44cc787ee331619f8cc396fa22b2660c639197f1c0c330482592a2209258ccb1900f532f6177834099771ba4372851709e532e63b38c5c996f0e7c20f4cb586b232ce178839f062d2106420805699631d5c50c4aeb95d6251a657c4770cc12c461f583929047208c5884cad87d60e742214cab940a32a63088a08994f0ecc3f54ca581a20c625dec593177924ae03d877110aa2414495480587e22012582cb0509e5237e4a788de87c7116c293849687c30f8c03283e08e83204c3a04ca38fd632864a98c9f907a257c57d4c198aee306264ec0bd02150f5e1ec83d6993714b4295867a99331dec10c86a4992b325464bc7430fe132565dc87f0992706ec3164c69897a31a2647c7f10e861d146474c918c9219fa3a0c7f10e821cfc647c06b191b0f643fa4c8b86d632260de812c990f0f541974c8589661a8a641c7c90b71320630b85d898ff185c3144b598ef62d6263ec94b0fa52e860de8ba098f7039c0944c798c12313a63bc4810cfd31d63df82bb0f6931ce2ef898a98e30b8c1254c6f86a61f4a636c213048d237649a88dc98d7185c25885d898d31de43514835914220d4633c9450fa531963a98bf898c708243564c61891a16f262fc99f0e16265a62ec3f71001316e5ef8c4e98b30da43ec4c578ca21a8a62ac7e718a72e544a94c518eba2e72627c3f7100523de4a488f691eb258447a4c4d86d21f6a625c3690fb931265b88906988f156c3174c4584061b1c33e48bd92a222f2621c63f188312843454c3f8c961f3a61ec2030d8e192c393867c980314e46004c3b86be2f1a61cc35f174123fe4a788fe986f09ac57287ce986b0c041df832c90af0d7c174843c906701ec4198856905b214c41689030c1d30ce1d4837a98631f2c37b4bf78b262fda617c99b1716265a616c459098130ae177831a98530f2c3fc4c2782960e6a612c73b00d5308e1ea87f498431db43ff4c1f972a241a60ec3d506592e2e01380251715306e246867a98331cec3df4bf38e7e2fca60bcae9114530563ae8c138c6e1a2a608c6370d1d303e31b875d0d1930363248c0b896a1a8a604c2c3011d301e35b87d6980b126c3454c0397fa2312600c53b0ffd2ffe1b187da97fb255c4504bfb8c122fe65ef87fe97ef18442ea4bf592ae24225f9c74100d52fc63e9875d17312df65be880097df1b3c3eb4bed896a17625f5c2ed07292fa63b3869297cf12242d94be5915225844614837906e251a5f1cbdf1005219e4a7886697c320045efc95f107a2f764a187d297b7251c4a488c697b320dc4a387d297af1b545cd4bd5834210425e9c8030a8620025e8c39d0fe92f3e180839490d325444344bcd972e200a5e5c7630ffd2f2641e895f10052f1e1748444978b0f2c1ca4bc384061b3433e4bc1874a1faa5dfc7c7113e258449b4bbd8c3614143004bbb8c2217ea5dcc74500d52ede35f8bb586da1f625d9c6090ffd2ec64a28baf92ae25525d6c81b0fad2eae5ca889e975318642ea4ba78c12200a5d2c83512252e8e30485d497430ba42234b9f8b1a17ea453c83b114d2e7641e895f10010f5e1eb806a97370d9c3ee4b9990022e5e4a18b9592c2257a5c9cb7112852e463cb8b8f928e25244984b8d893e1a2a5c5c6370cc922164a08884916720f44594b8985e22e1e012802306352e1625a8b7897071234276482780f6209c4274b818d621f5a5bfc72f0fe5209e4138869026d2df64a4896496f712d43544b798b16175a5a0cb4111412dde35b8b75902e1f5a447c86d1252223a5b9c2f107520c5a5b8c96112212dbe23b866496db18dc3314b6b8e361c7402b4b698b1617525b3c2ef12be259441e8837113e230c4568319083e04541a04b6585420952467c8df129e233a5b1c67f0cfa14bc39e806a96c319fc33e852f09212d4e2aa8b5296bf09ac37f4b5d8c721c0c3724b5b842a1afc3544b598ef2023a5abc6390e161b8a5aac9531237258448d4b53858e023a5a8c65500392d3e294828f00d52d36132839a969714a43f84b498f9a0e1c2fd4b478caa1f3a5a2c64f0f9d2d0e4848b4192ae251259fc0ff01fa2cea59ec935122d2cee106820f15df2bbc0044b398daa1f5a59bc317166b07a43404b33817a1f3a598c5910f9d2cbe063831a965b0e540d085fa921b052c2fd483990722432595c0fb06812ca641a88a106312c9e32887ce964b1b2c33d4b09801207b45844b238b36166400e4b21879e2bfa58fc3070612007258ec6f70dfe0a6c294806a96370b0c0f34b19909e2c5e02b8b15904e210a589c7550d192c464108008961f195c28386fc961b195c32c801c96170024584c0571042253c4204b0792c222a2581cb0310992c1646f8b03929e23a2580c4830b652bfe39b873500d52bf618083bf07292bee1fe880095f31c5457bc3b30fd12bd625a85d295e712ac578c50108d52bbe03d882512a2213a576c84f00f52bae3f38ae9906e2562573c45f08b61bd2572c5950b2e0072571c2150d512b8624385b895bf01141234add840619fa56dc0e901ce01ac4f6835113f12b661a78353147d) (q (ReplayFast.packedGroup 6 0x21e45b581f1019e0c6a701c43f048638061ce81e9062d37063668107008a0414124824705ba07dc047801d096237026ffc6cd0fba2a746fc8a4305de03d46ff8a2b069a1f4c4a2894b1286255c49a8961114224cc4548343041237546ed89c9131a1d746b08911087a042c16581970f260e5438087cb1bf537fe6fc8a430d9a37f60228b2f8fba2a741a787d305de25144a1895712c22284454834304120924123843b03d22cbc0974dfb963e120433d4dd5873a10d46ea4df9840630d26afc7930d1a0b2c10482488b9f272454a8dcb153a173c6af8a2b06aa1f4c4a2894b12ae24d44aa89331bee2a7c6fc8a9b05d21b4c21f839d0fd21c042bc87be9bf31d746f94df7878a11044888191021537ce38a87930fd20b2c1ce843e9abf173c54a8dcb153a2a444c68107008a37cc54f8d5f15360ba4369843f049609241df83c103aa081a6f9c045139228044c683c5087e110416e82e3036e023c03584b10ace139429787f69abf1d7438a8df10fa60d3c0de8a43077e11022e7ca951b962a442e78d5f1bb5375618b81e9048535860c884371ac1357e54e8a2b06aa1f4c4a3894912ca252c49a8917128a255c49c86370eba303c60a8801067a2c3624d86f892230c246af46f98f8e1ffc2be86090ba5173e54a86370d0a2a444e4898d008a04142e78a9b05d21b4c125824903d208240ea801d043612b415e82c509d213ac23683e308be1eb433286f9120e2a644b0876712221a322e7ca951522372c54e8df3153e2a544e4898d0b9e2c343e68b1f1b7712b42e94b0d878a04140228107152a27244c68393072a2c34572859304d607740eb814f1b76091a586c105139228044c68b0d1ba9173e3ae8105139228044c686090b9e1ffc6ea8965161a25241808947148637d61a787d29be72a444e48a01131a1c546ea8593152537c631b89451296255c49a89091266245c6f7c6630f261a340f482cb041209026f6c5930f9d37ae1a78a429bab1d7431b8107008a04146f587ff0c12174c24d84b1095a3054047801d042637526f5c75d0c6e25944b38949126a242c48a89330cc230543c8846d0936375a6f4c75d0c6e25944b38949126a242c48a89330cc230543c88519089611ea6f3c48b00d532260228c889bcb2a7454885e71456378e0228c8a9bc3178c53f4ddf952237762f38a2a9bb7207454d4dd98c6e1d7454e8a910bc6179c40a8a7f14562a7c02287151baa305424d85c30ffe25944b38949126a242c49986610f2211b46ebc55b09c93756489891112ae2584484892d0cc61e4c0f482cb0481374e36887d89ba31b2c3ec4dcf8e2a1fa2690cd211221373630d8a928fbf1b543ef4dcb8daa1f726e4c3bf078603c26e3c81d0af21ef26e2ca01131a111421e8813073a0f0c1e08a9f0fd201ac38085750f71370e39586f49b8312042744dbf8f2636f63f48baf125d342e1cd839302da2c72612c349069e290c1df843c8e931cf461247478e8e01a43a440c38186342a6ddc7f90fea1ea46da48d5929e23526dcc6630cce18ec23d4b0d939226343818b0d153136de17b83fd06f536d603380650e9536ce2c687f5173e10362fc829b02da2d2c035440b881a02242054db1880a36be30688029b5b349457d4dab8f8635cc4004da98d222df448a4da796820c5a6d2c06700d20f7a6d1c7050f2136863e98b930d1d367e198832d02e603b26ceca63074a29da5b0cb61005e19fa6cdc2f707da0cfa6ccc9390f8d365e0fb867c981300fc6044d958d861f5a6c9c9d1011d36462c585b69b1f06742ed4d8d8bf617f4233850a9b1718dc31c8ac4974b12843e38ba50d1521364a7884c9b13116c2854c498d1631243304d87805605cc5f94d858b1a2ae26c1c02b005e16ea6c0c1730b6d249e4a789269aff0bc418b4d7d8e161f9a699c6371a6523ce4a488f29af70e443e74d799292242a6b9cd7312cd35de20f8be5068134a638a8c151a521f9a46dc94911b535d64ac8cfb068122c646588b09ae72cf43454d718de60e6a6b7c75d0eae28443288a149adb080c1204d6b818205326b4c0190976042c2ed4d678c6e1c546574d658ea61bda6b1c36b087935860858c9d1abf02ec1ca4b0d961a1f3a6aec6d509d5356e60a8cf91005356667c87fe9aaf207440b89f906a628726aac2150d49354e3a988009aa30c0461f4d4f8d621a926a6c6c91705352e25d85d29a9324d44994d47860a1f3a6a2c58b0ba5350e32482030d6a19fa6a0c3f1100134fe2508c129a7b0d0459f833e90a3214403d4d3b8d5e19ea69cc58b15e934de38287e696ab2d543724d358bbe2802699c7150cc1347604d809906d23472698c3a90fd534be1ac87d29a5b16343e74b83813e02645c14d2b8da21f5a575c7d30e2a2baa694cb7112a5349e3ff8d258f22348e4af8d2192c224b268fc7870de93476073812e9a37314c3f54d1998a61ffa68bcaeb0fa534563f58d1397b22562688c7550c7e1a2a687c2ef062d343638087f29a1733d43e74d098de20e6a683c6b10f0d341638086609a07034418d4ba5974a24e2680c3f7189e33fe19f8cfd92ca33ee4a488ac99f3259467bc949122933d600b80190cb52d464d889750ca62d42679c6490f9d33c61ce87ea99df17744fe4ced87ee0d12675c5e113d933a63ab87fe99cf0d9c3ec4ce59686198a671c74b0ff1338631c86629193) (ReplayFast.packedGroup 6 0x132420a8815153a1f4c4a58935122e384c4a3894912ca24cc4a289571142255417789ff1316271c54f8e0710020a94581871d1bf60b444a8889496072a7c3c88b030fcd389e4a189611152252c49a891706861a4407a8e05893617626e2c6cd1392263425a86491c361aa410482171b8937ee38e8e04981b1d4c7118a9b1bf6303454b4dfb8ea62724500898d0ece2a6432587270dee098c3dc82690aea15bc035808f027637ec1ca4de58b9e0db454e836b1456179c6f24b1585a2015c58a88949bcb37946ed4c3198620e4a6f2ca911bca173c1a4836d153a1f4c4a3894912ca252c49a89330992388c40a8a9d153e1c543c88aeb1607146c5814e238ea61d743ab8a971532315e25a8c569c030a94151833e9bcb173c1b68a9d06d628ac2f386d30d822a5c2e7834906da2a741af8a430fa6251c4a48965129624d448b894512ae24e41778a910c6e2a6c60a875d161937060638318965f10fc700824a8b9f173c6e08a2b165e388a468c95111a12cbe59787de9b832cbc2e785bf0fbe01144c68dc11bc938961e287f69c47179c54e4e218e062a626e0c1bd025e37042204e1f816a05ac0784e1d83ae081a70ac045024937f624d84ea9bef077c0ee83929a47348c3c94ddd808a04b2597cb2f0b9e16fc6f287dd165e173c2df86d51bc9372602284ec965f2cbc6fc8a430d9a03d42e785bf1392372421a89111bfa04326eac75d152d37265978df914860bbc36680f50b9e16fc4e487dd153a0d3c3e989451286255c4b088a111520d0c10482491baa011421e8191021d322662987e8965f372421a89c90b9e16fc4888111032e2bf4521810d008a2a5464480f5165d372654a8c890fba2a742e7898d1b9237726ecc95712aa1fa26e4c045037a04bc21e8dc181663722644c5cf0d821b543698a97153632241148dc09b9b065c1ca4dc18b7e3762644c6d5153a173c6ee86d5153a1b4c54d86c1152e10544ff898b008a06f46128dc10fa5173e4e4898d1522173c54b84b50d82386c64486491bf21f743548a43153a082410b82ef069e37163e9894312c222a41a180f51b9932264c689c91522173c54b84b50d82386c2eb8a911b8a1f7c54e8a011392173c54b86c1152a12d44c68c8905d20b7454d8e15145637dc1aa8a9f0fa625144a58957126a25544998df31c331d4c3ab8e1c991312d43608e1b087e111464483bf078206440858017040e174c1218617042e023a6e2c98d13922a442e78a97096a1b0470d8dc505ba38646e6cdcd0bb5387662b8a989c371f245718ae49c33371421a82dd1522173c54b86c1096a272407a8de7153a385451583550fa6250c4b088a91222042c0cb83950f960bb43548e1784120d0a70ac9c914022634022810709d613a4047852b0a92125c2ca85d29b8b2a5454885cf152e1b0425a89c9140226346448a2b1b8a1f7454e8355102a1f4c4a2895712aa376c54f87150fd217641ce8dff8c4a10f26e2c98d1402272454885cf152e322451586c11bce2a741aa8dff0fa62a7c4a2895712aa385454d8d611b8a10f43b9839d19922a626ffc3c51bfd38564e48a9f0e2a1fa41ce8dff9ac210f26f3c6c10fb9322636084b5008a092c12484eb03aa085c57285d70ba6041c2a4808e8b9f2a444ff898b138e28044c685cf191219743668df90fba290c54e82ef069e37fc3e989451296255c49a8955114224cc707843f08820b2c17482e315361d743c987970e02156c6f38a2b1c0e1fcc54f4e07869e1f4c4a58935122e1d74709894712922594499894512ae22841778801080a100c7034e13841a190c3464de78d9a01140db8de709d9383e500898d073a0f141e183c1062e2a7c03581e909161fa438086829bff1b343ee8a9d1bf2290c1a784c90fa6252c4a38935129224cc4b28dff05960ba454d875d0f261e5c28e8b0393fe271c3ff88011802158c0c58403160537fe3668df914861f7454e834f0fa6251c4a489651bb61d74500898d0ffe18246ff83c3086e0f040358e038ae618aa6ffc43d036a06ec4c689c91bfe0e54686cbf70baa165c0a74c899402263454a8c891456380c3ef8a9d06aa34343e98a9b128a0ba43698957087e25541ce83c507860f0454f806b0aea1fa438087be9a1b28ac1aa875d0fa625144a58957126a25544998df3153e0f1421f82cb1a1a1e4a701cc891522372c54e8e031c1e376a708c7670ffd2c0e581807a9c1f28ac1aa87d3129624d448b8933128a255c4848a950c6e1d7460782091c1e0b2c21a87930e021c543fc8a9e9c1f2a5412181e90cc61c547044e03953a28ac1aa87d3129624d448b8a950c6e1b4c54d875d181e305424d8e029b9b27245008dcd011e18745494e0d8f9a2b94705c26b0725380e54e8a2b06aa1f4c4a3894912ca25144ab89391c05382640a8a9e9c07200419e86f89bff1f3458f84ad0bad32262e78c889be30c041c94dc18eba18dc2648945129637c44ab89350e2e1c644848933122e303c60a8209041e126c12081e90cca11b4225847b09ca234c2ad89410f2e225c16845cf952227244ff898b138e28044c680f50b9e19743668df914860bbc3ee8a9d1bfe0d3c3e989451296251c4a18957126a25244b088a1126625944548341068610142018209041a37045158df7153e380c1658e0705d22a6a703c75d0f261e5c38e8c0100f6213c4a88e059086))) (q (q (ReplayFast.packedGroup 6 0x19443be86f496472c8c2fc4db9844a10b446988ec984b17f454948d38d7e1f72421c7150fce1fa40b3879304fe015c4238843108a24a44a88941117e225446983bd184a36e417783131c0123b611283eb10362a744768a951b9a207454b8bf1153523b640e88ec961b011427548ed952e18dc40d8a9d044a10b41f58a9b0eba23b453f8815153e1c54400891512ca2c343c848ed952e206c26488ed1c1137a62c985d291db089454d875d0c6e2a7421689c91402101c204808f0a660fac4ff898b0e2a200448a87911bd225944b188d31292255c4a0890b12aa23b433087e70a3e158a6f9c34d1655248649a89209bb712d42714dd9808a04ba6e6c349069e373261bc317114725244514b6b840219f2597c945123b255c48e4b1f89161a0a48bcdd9128922860cd8394909f15dc317443b8e561cb403542259b7a2a741128a7f1c5210ea424c263072510ee21d8dbd153a08944e48a01131a212454d82e9087e11141ce83bf078a0f0c1e081bd14862a7c035804705de0d3c3e98577128a252c4ab893512aa228448b87e9062e2cbc38081e90d8e1aec3dd8241152a2a5c3a982090cbe1a32424cdbd153a10ec1128a7f13fe262c4e38ddb14860d3c3e989451296251c4ab893512922554450893312ca30dc42482cb0f2e1e4c2af87011c4a0d3c17788010806101403d884f12a2210c58f8b6a909330dc6de8a9d1bb6290c1a787d3129624d448b8933128a255c450895505de10ec11289c913fe262c500898d087e11141ce83c5037a2a7c0238df3165e1fa454a88490d6a384c54b4c37887628044c68757153230dc54f83c508821fdc0dd8afe986f376c5218c3705c60b743ae8a971b7a2a741a787d3128a255c4aa843b044a29fc70b8715152a1ad47118d609c2f1d744e48a01131a1fa41ce8441037606d40358e2d011d30de3ae8a970eae2a6432887531b7a2a741a787d312862584454894512ae228421d8225087e385c61b8a909c5b2a5c2b487530eae2a642f184f91522185c25e8558909b213403d4e27851e09ba712ce25153d385e17789c91402263421f8445073a06f418b8a2b008e07a407d8e170481376e6de8a9d0876089453f83bf088206f4713443b8876376a715c2b305620cfa21dcdbd153a089453f843b1c530dac713c5ef1455381e06783bb063110ee6de8a9d044a29fc21d8d60963f0eec3f5895f82ca0c6221dc43b1c112456498892d1292258448a894712be1f4c400834f0672290c6078df9152910ee21d8dbd1c4616fc54e822514fe27244ff89c7131a2c7c382871515322a546fc8a4305de0d3c3e989451296251c4ab893512922554450893312ca20043ff8403080a389c70382cb0f2e157c416c82d00f5389e3048715152a1c044e489ff131628044c6839d07860f04424831700d607040f48ae50d06149c2fc8a92963f10ec6de8e23153a2724500898d163e0b2c16e84350f2624c4496894912c224544a3895f0fa620043ff834f06aa0ce43048a4314560c046fc8a95181e2a5c6868ae5186a075c1c94d0d8ba6175425e8107011d2c7e4e48b1f1a19388e4e48a01131a1d4c3ae8757152e2a6432886a30d4a12f425d8217042a023c00e8619036a051408481a2887710ec70448498e3a1fac18b831903e2059443e884916d5386e02b8849920a212221dcdbd153a089453f843b1ac3178c5484c258fd21e4c13f82d0963f0e7421b87e9184a344a21dcdbd163e2a744e48a01131a358416582dd05c610ec11f8e1b0d6a2a5438a8793126224b44a48961128e257c3e987ff069e0d543048a431456322c097862b01c6041c0358569011d386e6de8a9d0f16089436b8df914860d3c3e9894b128e24d44a4893312ca1e5c3ff855b1c1f18243154d619b7a2c7c54e89c913fe262c686839d077e10dc5218c2505de1f4c4a2894b12ae24d44aa88a1122e1fa43f5831706321c5438e8165152a2dac35a8845152e2504709887b03e1343621e8625037606f40da8d610baa3434706c7cd07292c7e4e48a01131a1d4c3ae8757152e2a643288c371c0e0b7411486ad097a12ec0478b1f1a160e541358145003930de4e48a01131a0f0c58e8385186d381e706843d0c4a06f46b085d49bf71c143f44de58f6e14b43de4dcd9bf2290a6dec81b16052c364a4890b122a19842658c1496070db43ed46f99b7a1e42344cce918a634da2e7c6cb0fb908962e7836d06d62a7451585e70b9e0d241b68a9d0fa6251c4a48965131a27245488689152e1b0425a8e1b044a2ecc2e94689952208942e7834906da2a741af8a4316061be454d82e90da60bbc2bc86890f7d24e60dd84428d131c043e98de5128a252c4a38957126a25244aa8939122e2594344839d078a1fa454f468994022634221868903761a2c3a489118c6e2a5237cca910b9e0d241b68a9d06be290c177836b044a1f4c6f28947129225944a58935122e25144ab8939114225544e4898d161a2a543668e0f0d121a2c31f87ff1532182470685d50ba62444256810b163e3732344c49b0d121be2586c637161a30526f2c947129225945d98e26844b173c3a98dc5152e12d436086ab1c4608946e38a9a9b8b1d4c3ae8a9b181b0ba43698dc6904b20940044b038b9e0db454e836b1456179c2e7836d153a0dac515835f148610e421983491bca2a543668a91181a0bbc6e28a971bb6) (ReplayFast.packedGroup 6 0x16ca4d6c50708d5269637a828f0dfd25d6573864b091e142437a493585de24d24b8c815192925b62ca8d68803b269400e49579322255a4a8c98d12a1253e4c2894e929326b44a449419352250249fc9a1127d24f64c4893c927725f449d493792f224da494c99d1251248e4cc8922920b260448248fb932a23ea047c975011d23c64ba88f091cb25cc472403b805200ea018c96f0061230600f88c092c300b46164933856a24ca023c029008d008604880330041023e4b8808e802b005404740138026023a008c011011d00764f0801c92af273400e4951939200724a7c9c1003925264f4801c9283279400e493f93ba007249ec9c5003924ee4dc801c926f26d400e492993b20072491c9d5003924164de801c91f7274400e48f193620072472c9af00390216042801c8107020c00e40418082007201fc03f003900ee01d801c806300c400e48c192da0072043c087003900f601e801c80af230402b40099182002244ec8c1113921fe460887e80f7241403d482f920a20ba470c90511c9211e4948846906324a4418482b925220aa44cc929113120a64a0882890f7250443d48639282218a42ec94110b923364a889229197254447d48b992a22382445c951111521e64a888789113253c4444881929e220242ac94910a922d64ab8d9888af255c22b40b192ae02c2437c9571169214e4b08852831b232c0c64859919622e23e3c93f0f8d215649d87c690a724dc3e3484b927a1f1a2c4c8f10b11115e4668456831b21bc0c640b190b202c203dc85500f5211e429807a80af212c02b4845908a015a418c84700ad00264188008905f20bc004482b90560022414c82900112d7e32c8b5e96cf0d345b34c498c6e312259fc035167d2cee01b8b3a818703040614d69802a35a256dc02b15b5208601288209b4318dc6d04dcd8eaa310a5f4c63f17d137161b887de9b131b2c5da4d6186e237725e2c3011789326632a8c9896b720546494101806a0402169c09505a50b5604a82d48357024c0d540d580460352168c09505a107be01281ee83e300940f84211806e0842253c039094d12a601c84a888f7009c23d4563812e158a021c65516b5008601080428acb025c2b24c9d8d921f72616c28b1c3924ce04e893296fb0d7c6fc4b65808230b25acc03d1939131e02084c6897f010425f44c38082130a262c0410989130602084c0892b00bc24a457b813e15ea075c02b01d503be01580ee81db00ac07640f1805603c20dfc09b037d011e01d804696a709d45b24ae580822d4a085c03d0215043e01e810e821b00f40864111807a0442248c02f092103ce01580f285d70274175421b807e086a24bc02f092d124e0178492893300bc24c4207805a081a4aac02b1c3d251e2938d8887c700bc1f148218c6e1904321800903e220844a78876926b1f0c17c81ef0cc524ce14482ea922b01a41f4490b90262c0a476c5050bf122a62b384e4908720646e94225844a272450084070812023c47688a910860ba45ac86bb0ae21ef2421ca9b115223b411289c91402101c204808f07d6210c1a4836d08562a745f08a9d0ea61d5c54c86511ac208b435685470aa618c2421ca9b11da25545818842921312f43564843953a23b411283eb153e210c400896512ce252449a89471266242454a8dcd0fa5242638a87d30f220d542ad8a2b115b06f43194843844a2a7445488ed139228042038409011e0fac3a987571532210c521834f115a1f4a421c8a9044a1d5c54c86510ea62a7c54e88ed139228042038409011e0fac20a83751bf22a544218a7f15ca22b64a3894912ca200c304890b0a8e18a2454c915152e23b411289c91402101c204808f0a660fac2b88e19153a38a4711836b08560d7c5158a4305de22a45be88ad068203ec54886170c6122a617782e9152e27fc4c589c70ea637143de87bb0fa629fc3638701128a251c4a18a9512ae25244b0863712122594454866110060cfc1a0846f031203dc59d4e239c5227245008225080e1024047857105d20fac7118e2517c138a61a78355148628ac1df81bd18713896500898d0ea61d9c3dd843b1531388e1e181bb088d38661b68dd29c2f1ca43f94db9836e111a686c5570a921ef2591c7b70a961efa48aca97044a2a6c3ae88ed07d6255454e891506922f8248aca971536245454f8b03878a1fd248ac2250eba0fac400891512ca25244a387d3069e0d546e68a4314562a541df81bd0e2a111c165879292ab23b458144cb89961e42476c81d044a10b46dc8a9d11da272450084070812023c1f58a9b12aa1ad43248df91b9a290c1778d611a1a2c8a6b0ce191a1b12cc25e8c259ac229fa591c6a9041233124aaca9b044a36e454e88ed085e272450084070812023c1f5841506ea2a5440a8a9f0e2a210c53f89551002259c49a89330f22178c2ad8a910c2e18aa4aac375082a08941f589c91402101c204808f11da36e454e8a95102a2a7c4218a7f0ea61d5c54c865115ca251c4a4895495cb2724500898d0fa60d542f18a2b1522185c25e8d0d0d5a0854572495591da194411289c91402101c204808f07d6259440186091216153437f838f1849242e30486511392263435682151526141459148438e2a27fc4c584c909661b0470c880112ca258c4b3894912ae24d448588ad12aa24cc3f388431c13146c3c84e018a0a)) (q (ReplayFast.packedGroup 6 0x4ba7ebc5eb15193f563b986a49fa700ac01785bc98ff15c463f4fd18bae154c5b24fcf8bde17945554fcd8bde29fa7e5c46d0b653f262478d3a9f8f1ce43f84fc58aee18ca7e1c0b301d53f0617387ba9f7f20443fa4fbd9f760de25a0cb4106313eee0e2827704ad3b8e18e8ee306fd3e067c0895a839307240f84b9d973a254a7dcc81b0c513ede40d8f849f6b206c72e4fb3830a0ab45764fad916e25947d64fb18e2a1e627d7c7150f213eb61bc86dd10013eae2ef8aa89f532a747d3ce9f156d3e962ef89c69f4721644ae4fa18fa62ada652c35719493e7e40685bd0c6618b42a4852b0fae137c2bd4c5198a22ac27cec29b07bd3e6e26b845909253e6672b88009f2f11842a684be9f2b18b431985490af53e4e40d8e849f231ffc674875d15893e3e40d8e7e9f1b23a42b14f8b8c32185c7564f8999823e1e60f8ce89f0b06f43164f839072212a7c0cd490f213dfe54285e915293df63e98c9f993e250a79bc0971e6d3dee1ff8f798eca20025dcc74317713dde23b8cc09eeb178c5414f7392e226846474f7182de18ca7b7c59d1ed6396a7b6c5e9150925c64b8864b0e5e00b401786809bc3177c6f04f6b805600bc2de898c9ed3026c04f8632932b2d6c00589950b263b942fd81b502993d9e31f88b49ecb177c54d4ee58c2218b25bfc56300ae23ba1d3c2f1074e3b924b8cb7f07b225c278cc6491e313d8e2f68a9a9ec3178c5474f5f89fe15ea7aec5df14d93d6e2c68ee89eb30eac7abc71d0fd13d562d98f5388b63d4629384929e9f3c6c2dd4f058d663c127a6c25706f1320e364848d190619fa7a5c48d1e93162c2d94f1d81ca16da776cf1d0355074e0e98eec9e8f228c18c4f4582b623f27a1c5630f293d0629385fe9e7f2ebc4554f3d85a21e6279dc67d0d021b242484c17982e0c626b9c76d093e35cc6104f39975e2e8a79bc0950f2d3cd635887dc9e67235c2534f3187e2200a797ce250bfd3cb678d8d909e57364478d8b9e9e5315342854f1f9e3e17e2793c88904ad3c96567863915813c8e2b087070f213c8632c87ce9e3f066c2ff4f1d908e21d278dc16b016a03aa78ac2f11e293c663598c0a904f0bc418c837b06f203340c288269e2f1cbc3fc4f15874e257a789c523162d3c4639786809e1f252c59e86909e1b0eac3f4827b06f13c2e20083ff15d939ee17b8e7a9e130de41be82ff026d3c1e4f88011002a004c49d4f058c92306a781c48d19213c062c585b89dff060405581369dfb228c45b48fd8c0e20c447e4efb82ca3be641a83189def004c4a04e639cc6035277acae90fd13bce32586809de31d9c5644eef818e3642776c6df04ad3bae74f8a9c9dd312342d94589890e16ca003c005000e1622773c6e104ad3b96069831c9dc7033409b4ee1967a212a750c7f10fea1634750840c9dbf18e45264edd949e1d745254edb949a1d5c5274ed98d72302a76bc4f311722bb276ac63d0c762092769c5810b062092768c64b0cf93b3e0ee826c974722ac4b18341100603d45d14ecd896a175a765c1310bf51fde3fb85fb1d930e74763c13106f5218e1a08e2b10c60402762c4770ccd3b0e3ae8a74911f04dc44782569d832afc3ab8abc9d7f29dc3ab8a789d7b18e45534ebb8b02191442a4eb998060c6275bc65904c21bda75ac57f10a93ace17883a71d63034c18c4eaf832a110a756c015002200fa755c0a5026d3aa622182cb0f313a9e32486af0cf93a861ec83d7169614bc2ff8ea10b753a9606385b6904f0ab4413440d8fea1fc420685fa9d47153c4a34db38fea1fc414d858d1b0636cc74f817300d62d2c2ff8ea1816a389274fc58d0b6d3a763b986a29d371d5c57d4e9990b225a22d4c31b0f8216a43324e978eba2bea74ac49b18293a4e2c0858310453a4653986b114e93a3e30480f516d11c96392805712493a3650789d716313a2e1cf83189d131d9c5fc4e878eae2ad2742c72f0fe13a0e46f88409d0320ec4b44e7f8d921f5a73ec36f0fc139ee1fe83409cf30d2c18c4e778c7e1d9c45a8e7592c61ffa739c555097d39c632486b10d4539be2c7848708d539b6324867a9cd710041ff8b189cd318e445a4e6781aa20ac42f4e6585ee395a731c85d1089398635e87d69b2728246c94e5f85e222d272ec36f0fb5396e3f887f507b22bfa431c86310a139666e98e57916a258a254c7010fe1002601c853d0952002446c4e559052238a729c6371169394617b833e9c9f097437d4e4d8a92154c2754e4b87da0e9420e4e4984d6342a723c0e907a60cba722c74900d6390e24786809c830b0416281e69c7f08643564e3d9ba6299a71dc26b08761bda71cc43b0de938de046854f1c6b1bfc4d2826c9c671ae43514e318aa6153c2354e2f808200f42eb4e2d8aa6131a66dc63f19b538766e98e1c9c531d543714e2583360532711cd8b1c3f1c2c3304e1d989e295270cc93f124637e631c866093c32784566870b157d374e1fe88029b3300b401583309ad3196464ac3030f9d30b63cf87a90de92cc62c786570f9d27a632986a293cb0c0c3e781db0659278638287151579277607d8a2e93b3006c0f185090dfd275632b8659003927461828b30939b0a2437b49c988b6120c4d849c59a621f9c4e0c715149126f6033814c937300b40158334936b010401f86ac93631bd44d28750935f163428384ff0926) (ReplayFast.packedGroup 6 0x2c1c5ca894510de2ff45d7805f103a2614835800f001a002c176897312de007c7d98905060224ec1d98ca715ee0fdc1a0833f062e107c0b0860310022f4c0bd82b1050a2c627d9c97312de007c1f883a51a822f047868bd306f60de420f81610c062c5c7d95073a0de250c5ca805f103a313c4c2506f80be20744c2906920d7003c006800b208a0d4c4a05065880638ac40047f384d21bda02fc7f300bd26e62dd89508fe7003c006800b208a250481786d31371017e007800b001a41943e5805f0fe626148358943160e41bc3528929129a20ec5ca834905da00a401683f7068232e419f893f041e09141658423083a0e74839836512760ecc70b8948a0e705ec4c283f7001e0034005904512e625bc49b837301f60c0470e907197a620b2837c34905da0824836c3f7067d41ae02f834920d3003c006800b208a419e3e98940a0cb017c1a4800f001a002c82289410fa61fcc4c28753206f250c5ca8c5c937326342f48988934326645d78bf5001e003400589a10e1618e43f38e190b4a22d23f9c00f001a002c82289410f9a00bc01580290b7226342f485ed0bbe24f44bc89570af213940de81270ba218c202fc00f001a002c3e6905d001a002c007805f12761fcc4dc894b167a25145fa87cb005200b481b86c705d21b4c35d899904822624494820908ee18dc66d868d0cc224fc3a987010dee0af410d5037a06e1fca831cfd912f141860de8446a06f00a401690369373003c006800b208a25044dc87d2a0bf15e427649b9801e00340059045069e25023f9c00f001a002c822894100be24ec4c2835913720e741d989490fe61c043948739134226643e983f7001e0034005863905da1f2c4a2894317ea22d45ca8caf0afe200465c893d12ae1d4c76c899c99cb33943e950598342066c1cb49b9801a002c007805f12762614007800d001641144a083590bda26e44bc4d7790062f4c41349b985da0fdc01580291aed017e007800d001641144a082ed005600a44dc839d20b2017c4c28353205e26342f689791aef04bc09581a501ea35da82ecd8312a140de174824a9207211c48187af8bbe183a02fd059001e00340058301130226e41ce905b206e258c40087530f9a1f2c030805f00c623ec2fd85f9029a022c04481b50332142c13684450c5e1ebc37b5037801e003400587cd10de40dc6db505b801e0034005904512821f346c1898d11f618442ef8990a0b30c041fe8980a06f04c481b50519d2621dc0f75045801e003400590451292203482850558c7618f441150518fae1b548288988a0930dc43ed5045801e0034005904520aa24f436486bd0d9e412282bc4cb00394156822905513324144007800d0016205c00e84cb0d7e2672828d0510fb541563659044a0a71d746df5049a0920072823d047003941163ee90450f9a003c006800b06e223ec30885fb1fda2fda828d02f131a003c006800b06e217ac49b504f86e21f72822c00f001a002c4c8902f131a412c822504d834a18aa825c371001600ac014812f025606cc0884bff90362ffa824c999208f132c49450458bc224da821c6a50d5a410635e84bea07f1c5400e503d88f211cc585503b8e021c543408998a073214c4a950378bf623ea81ac54f0bfd40ce006800b20630f541e2830aa05f1f346c1502d83da3382815c7330e6201aa814c0e7065d409e03380650e9d409625184a515dd408e1ed83dd00d5408645887c6a03f36cc3fa901d8fe20f341e7852f00d5406e0a185fea03325643f450178af213aa80ac459098d404e2bc8632a02325646bc8660a01f1d4c3db500d86822ca659488aaa0170e54146839aa0131e44803cb8f0fa540160c7862aa0070aa40e58254a0032f3c1cc82bf1c4d3ffe101867c9ffb18d43e48fcb0cc135d61fb82ef1aea2bda0d4c3b7035210927fdc51b11f93fe63f487e7076e0ed428d8b7e9fef35e44518ff38cc61f0c18b49af8b1a3a7c78d89af0bfd3e7e3f887f505363e7c035852d0c5218cc2188195832a06fa7cfc17102e63e7a23dc51308f53e0e7c186609d3b080c3998731065a0cc40b9806a9a5318f41798854961307ac584492d8ca23a72468c3b90e421fa2266c63d05e622d2265c7150c6e1d7426684cb0d163124694891319ee009c28f8bf5175e24c45b687e91e6e1e440b3828300ae300447784d10ac5132e3ae84cd0ffe18dc38a84cb0a8224b4498892f1af22ebc33087e70896234446b85c3094d234628f88d10b5611ea7f8c0391fe524b63ae84cd0ffe1504265803910023fc40c586370e2a3cdc3c8884d11d224b4330883912b61f9c7fac51b0ac524b62a085190ac513363ae86370e2a25944b189671af233dc5d78d4916da19845c58c0f0fce1fa479b87930506070c28f82a302ce2c5c70d889510fa0b4457b81ee89971d7431b8715099a1ffc4b289671af235242658660899b1d7431b8715125a3cdc4988d79099a1982496c75d0e2a24b42678790925b00e43ae86370e2a24c4497892d1af22ebc5ca8b6d0cc22e2c3f387e910020a0c23a81671fe23fce58b8fe89fe31d7438a82af054a303c69087929fdf0d8461a4fed832e042a7f5c6530caa24fa7f4c5411fcf062c5764fe586820abc1a14fe38d9a01142744b138c7e2c4a7f0c6750cee14c271ac7cb1c693f7e2448f489fbb18243144fdb8026005401e4fd9837a)))) (q (q (q (ReplayFast.packedGroup 6 0xa61578028805707340e1831680530a8c20e401f8c963c42007c2fb0b0622d2006c0a31615002e08b897d00be00ac0168333073a002c006800f00520bdc48290631292366400f87eb12b220dc3e9905f1351007e08b897d00be00ac0168333073a0cc400f83671351007e005800d001e045c4be802905ee241483189491fa626343018605005e26141fb8d9912e625bc00f87d3128a250c4a68baf172a20ec3f4880117a6200c20f841d054e05fc1408b18a0c7017c015802d20970f2c1994029805e26141fb80291b33045c4be805f06923662014c11712fa017c015802d005222c44a687d3209626a2014c00f001a002c01488c7106e417c8334029868203d408b897d005e261402f802b0052003c006800b005a0ccc1ce841f034a049c49b80fb20ee255a82fc11712fa017c015802d20970d9c1985047875e0c5c819c27d0839267643d81f0930315043454979918a2ebc6534117805e2614005800d001e045c4a483b3130225e44ce82ef069625cc4b7802b00520fdc819834101ea049c0d2841f118e230c4518b95063220045e98f930146218a819c3b312e625bc00f88ab19f62ebc5fe88c712ca2bdc6538317196e107c401880117a60a142918161054e05fc58c41178016003c006899d12ae045c30888fa822f00bc4c283f70016003c006899d12ae0bbc1a59033101a25043e98943160e0d0407a8116a06700bc4c283f7130225e4005800f001a0bbc1a5903301ea0d04458894d2092419a819c00b001e00344ce907512ad3ece44282109d630b1c208499d930225e44ce85bf209532de1d9841c933b3f4c4c6800f001a002c2ef894087630ec4758499986960fb465b49918eae20024c4d07110052606005800d001e26044c44117822e17524c0c00b001a003c4c08991005617844cc8950930326044c680d105de00bc4c2834b133a3ecc18c8bfd07ee2e8a7d9c00f001a002c1ce83b312922f4640687f4933b003c006800b022f164c47d402f801e00340058117133a26a40178949078a203c3fa402f801a002c007802f20d1266674f88fa805f26744d4802f132217847d9402f801e002c0069033127a00bc0148f8f1332417c2748bd1096a411a82fc00f001a002c36790458d7a411a819c5eb1f673ecc4bc502f982e1fa23b4c76910993f661e290789f2710141a0818910053dae28f87e69eaf0ee47ab4d83880a03e41a04bd1805e00a482f499d801e0034005899d126e3f4c2f6898c932b16342dd4117822e26544bc899d837a00ac014836b025d2656007800d00162626834800b001a003c2f689409303162c6c141178016003400781171292260417b8995001a002c007903312763dac831880f1f6624dc068898910a6227c5e8831893133dac006800b001e3ecc49b880f1fb224fc7c989990c6e267473085eb13113f6631c863f13322e044ce4fb386de3f624cacf6b101e003c006800b0afe255c47d86111329045e4c0811712fa40bc7d989a8a05f045c4be902f208941ae30187e6a08b2f745ca8dd30c12017c015802d06620ccc82284310c59045e1fe82f712e625bc00f83a920c6045c18c889f11462e5458388b312b220046e98bd3068238ac1bd8f0d1a621fa40c4884d0a46056c420411787520ff417b897312de41ac6988ca312b2254c67d8b9511660d046e98bd306f6028c08b81810b8a218a835c00f001a002c2d690699fa62542831c02b00520d241a69062884f0cc42138332a0b7113427948bf906222fc1de504580be00ac016833108660cca7d9c05f005600b47d9503b8fa6214c4a1503380be00ac01683d5066540be02f8349069e36644be4fb386c60cc24dcc791099e1a2a4d0c3bf072510e62fc88fa82bf1d8c3058806811f108c0af841c80bf416c176800f001a002c7d9906912862c1c02f834101ea1f34839800f001a002c8228941205e177c4c6405f801e0034005805f07ee253c819907880c707ac7694061859a38ac3c9405f8016003c006894920d62414180893b208a25041a7902f131a017c00e906912862e544a28baf207625cc4b7801f0fce1fa40b3860307722c5c03080630c121ffc40187650ec6101457640638016003c006906b120a23ec3e685fb0bf20524282808f001a003c00590451282017c00e903b20d62414180893b069e41a44a28baf15ee253c83d81bd137223ec3e685fb07220e344a18b0705da00ac014812f024e18ac21c80f50ab60d0c80482090ea60b22030c00f001a002c822894100be25248358905060224ec1a79069128a0bb43e58061005e018c016874d0d02268283dc00b001e003483d49b98016003c006906b120a0c0449d904512820d3c81d9069128a2ebc57b89b9129d41be10b82dd059126e64dc862d037a25e2835d06f1f670034007800b20d63ecc4a7507b937224da83cc8150fe926e6007800d001641144a087cd005e00ac2f689b89fb300ac0148fd8a0ef003c006800b20eb2fdc47d50738baa255a837c00f001a002c8348945175e40ec3f387cd1b06263430187e902ce250c5838b9510de017c00e82ed12e625bc00f83fd1e1a374c7bd8bd306822c5c0c48aeca077003c006800b00be00743e5802f005a40ea7d9d045128200ac014834906aa418a02fc00f001a002c02f8fb31022252282ec1ed075e0c5a7d9c7cd001e0034005905d20e641bc4a6883b1286) (ReplayFast.packedGroup 6 0x26c04e862a96a31c2c331409d813a28745048caa8d3f18446c9409d8f92027c04e809900b601748648a010b6616dc22f90cb092631e432a8b510d7a038427582070d3e091263cc05d0f92432450085b308be432c2498a0d219e286404f8099142231e46b7896519ee305424d8d5ca19f205c7b450c99ed2433c8658a0d219243444fe863508ee19844838b95013e026c31586091add435640684cb1441434602e859d2196434c5068c7921a22cf44b38d6ea1a7117c24b50d1813e026427684e50d2a126c60a8a109adf35bc3ff50c9a19628347b487152191432e7b490cb219f205c50c50cb8c9e1934478805d0102192c2858a151ed21f2404f809b00fe01f48658a210e0a18ac40d860913f233a44b18baf0fd20e946c989f5219b052c2ff50cb901a3da2864c80d1441431e22f8492a18b117c21c4d358b6628025c1c8b511562caa599c411072502fe05f8b329413282450885df0bc628044fe8f69170634d45064b838d662e0a861c58f0b1142fe097812d0166044285cc7010f7131e604f809b1c1d28262ef85e3140227f463c8a0d1eb6282263ccc791ed134d62df808100fa026c04f862b0c3e182469a8943172a25145d785df0bce178c50089ed13fa163485c90bf13e2430607385b6a17f27e4040807d0136027c315861f0b1a25145fe8bf5013a02641ac8e9f0b66031c06d846d08fe23c485f81e90d82085412250bf8cca1f0c18d50b98bce27b404e809b102a20745108a190e2a200c3f483eb073a358a69ac5bf0136026403e87d30692177c2f38a0113da04bc09680db022131e663c90b91a6942ee275901509d931e685d8c78a17b0fdc4034c7992862e544fc809f013631e431550bb902a207451084cb143142e604d809900fe01f404087d306923da46ab8a190996179c51089ed102a04bc4fc80e706b23c1a85bc2e90f6d422635a9088a16b0f6457f50b3879637c2858c7030dc53d465738f50a15f006407650ad84d61bf2685c331065a05cc68550ab86020cb41e4c3c7079201aa854c3030c9e429e198832d0cfa19fc0b9852f1a170a6c0354b1b8cb21bac14c8b1b1a1542961348393058e1bda851c3990bea1bf27bcc2a51ef1428635f8b9aa13f1f9c3f5871b075a210284ec64f0d01426e0b4814ca133185c2ac50978fea1fc41e78bf2a12b2bfc1ee87f4a12715e431450918d76423e10b86a499b31c7c66c48fb86060c1447d508d90022f4c4b982a715d9422e1828651060626d41808e350a52116c23086a31a86422635d8750a10f15e440e8632804f009c0128666924b015c492872296871f4c5a18cc098c70ff457d833f0ea6318a81ac58d206a2e7a842c9ed002600540088936a1070bbc1a5833ea10302e4077507f8eaa293283dc3310172323a815c2cf1631407e2c68d928017002c80f501d80164072811c00b20453e2e0058f8a9fb7002c7ed4bb980162ee27cfc00b20553a760058e9c9d5b002c7cf440d8016103272dc00b1cb53a860058eac9c93002c7504e458016391271dc00b1c7538e60058e48810b002c0424e2f801638e2041c00b010500f6005803c810f002c043403f801600fa6cfc00b1c5d01060058040936b002c4da474980161d22685c00b1a1510ee005843a991f002c6cf4bf380162fca5b1c00b191d0f5e00583d68e83002c3a04b4f80162d3a590c00b16c501ae005806a963b002c58e4aff80162bfa4c6c00b164110e629784928647002c21c892306461f3447885b30a5e124c83f8bf315fe41ec3fa880d131a250283fc00b0f9a38bc4ab85b701ca05cc49b87f50bce20344a0443980160c8c3e680870e5e1d0c28584390016021c191872f0e86142c4788bb90f9a020c71785b702d617fc30f507b85361f345f3874a91f7002c83d4323864623ea818c5270a112eae14982ea8647002c3f887f92062253c667801d0f96020c83f8609101a250474f8fe707ee0c8c5d5880686470e7417680c7064624ec1ac8318a0ff1f342fd8b4920fb05b40a65077851609b27f3c00b21013b5e40a8c229b4f0d3c1778da70fa535b61af8d6c962314e47f3498d803a24fc3ab87010062239432e86390e8e2634674880103162c443e99009128a30045fa891d0cc21b8c5ae8519089a0aac76b4b11927e1d5c40083fd07ee0d3c482894f12760c041e28b10931b002c020803b12ca259c6bc8d490cc21e4423684d1131941ce00588f115fe0f7483f894121061ca400e907d129e421401f80410fa641dc839508586920d7419780e3126d41ce83e894f12862e548395083801641fc4a08729003a1f2c180890520fa0ff44a783530fa6250c5ca880121031d4c3ae89b5125141fe00588f115fe0f745e8507d91e2419a83dc7cd1c5d41de3a9875d125241d632886aca0cf002c8335073801623c46a0890506020f2c5888aff07ee201c30488fb02860e6437785fc9623002c0428e2716222002838c1cb042141a630683fb100d2c2623c847316111a9e32887730d4d419e40a8e5aa0c707ac179831aa0bf19443bf87f29fa71e743174f118982176a067c3bb019e0c7a6ebc60b184136663b388009a4311bc31d8664961715c43da4565980215924d4c3fb163126366eb893c930b17e44bec5570de925ce0be817f100525be15c82ea922f20343eb41cd9a421e5a08bc7e900bf2ebc462402f922e1f4a016c1b50c55)) (q (ReplayFast.packedGroup 6 0x29242658a52a2ab15e43155153903a42da8a8c045048122064408876a29f18fc371514d876a0b3c20e514b905e21f28a4c1bd0c613c9e4a6883b12862c1c4a2886f175e0e9417b8bc121c63d64728837b06f2148c0ad8705108200a40e58f26a28f1b4c3df5145834218ba084c1090105450e1b88dd8a283258c57d513f87fa0bdc1a3513d8206020a84dc1970176426a89dc1b50c5944e62658a4e8c47016431181bb08761eea89bc4cb149544d651e91339a82314c8715131842a091a897c477189144b61fe88b512c6202268ccd191af944ae0508822a253154c60441d183a2095a0c3c60d1006061c2e65127894244963b38c48a24728f4890d0e3223f314c7984e1f8c72387a88ec47722371284624511985ee28f2668c34b19a1445e81c87e6938327045275115817605326b3ca4f1486292c6b38a409fb701640088fdaa22718dc330507f949e41fc5255111820e1752770cee11a21443e36a84e296532ca4595510d80b2004c00a80111291442e263910989d213ac2958496a20f01141255105808a0922881c2c51d4301647504c6385ee318a86cc35121b1388e36c8e22a05b1c3c816478380b205ac03547818f0202343c14b09804a2c22812c039204935d61a58d749393117c4e44e8d93363a32862c3751c3942c631c90b09f931cec7e4400988a2002271bc5571c6d337e31f8cdea1231dec8484b11812e2c427f4c0391fd138fe32a8e3ea15b1964856447b889a11ea0e9c27b03a539be3268e6e9d9f0af476740998a9a0262337c66f218941de0eb90769fdb02ec7f64feb8ca23faa880c0590026004400a8928a1ff01640098011002a253a642cc8521fb01640088015002626d2604c05918113a860098ea0a1f707a42368682a1f30ff47284c8f802e07f464750f7876643d61a58d0ea1e70c1c3e750f188ce1422872c01701d5437658b8b10a1b70ea481750d581a20d3418c50a38d96413a7b4c0e71cf30d941984df387521fa26b7c2031aaf0d7c1964d4d87ee420a69ac1e907960cb2602cc0509c9347613586f69a37039c6c84ceb81ce0cca63ec83918f9337600b80f097f70fb466e4adb86ca039c6ec4a21883e109415282d2943b0d9c3ed4a1988fe16ca50ac2ef0685283631e81c30cc528163b78801055e23c2500cbf50cc127f61778df293f3006407549f59a3620024f8c6d10fb927b65fe831e92eb09fc16948f18c6e1a3208cc5931b25027e38586391992198c1ce81e90659027638c88408137092c12481d5040d026623084c081031ca43f8407f8436090203ec0b70f9d016604f809b21ba288404c8a011ed201644fe862b0c1235bc50e881b102e35344fc8a19141a313c4b18baf15f22f5c4f8405b82c2107a02ccceb00b227d404f809b0c56182402d89651e61016e675805b143a01761a98bd880b743745108ceb00b227d41d280991402027c04d862b0c120fc44788a051b22374c17b896512d2228c67d883b00b6355c1a08119083d016e20a807f00fa016c040805d15b60272478c05913ea33ac1f8809b013e0264500862b0c124374510880312ca33ec451808100fa16fc30f8e9f018e0e9403f82f711e239e478348f1882a016c02e8d1d15b643644f6405999d60264500807f00fa02045fd8a1d00b20d444f68d1d013b0d2c783405997f628744ba8ceb00b202742f28a04813b026c04f8099140218ac30490dd144225d4675807f00fa02046c880c70ffe25944518d35013228042c5809d1411016604d809f0c5618243ff90dd1442020403f807d013228044f68d1d1e0e0ecc02c805b082a0fa47b488171432026c04f862b013a25944b188a3175e2be457b8a0d0e021c1450a8d570b7e187c2c68e9f0b66031c06d8487063223c4176826b2145355e040807f00fa026450089ed1a3a3c1c5028d9105de37025fdc97519d6027c04d835317f618aa69acf0719630ecc62dc2ef063125d67b48975142a35bc50e8817196127661a98c5a92eb3da44ec8d570ea627647b48817143a4374510809914024354675809d0fa625145d789750e022bdc4f88a0986021f3a4bac75312ea026450090d50992027437a8f51013234d24bacf6913b2205c50e809914021d4c86a80810e4e28244ba85b2a1ab020402e858d0b22163c2848b5f11e127663a980991402437404e809f013601f4040862b13b2187c2c68e9f0b661f3c05b89c921c9276604d809f0c560264500809d0b1618443e780991402437404e808100ba276418485b311e2272624389c8a1971e1c37b4cef802e0532675c9f900fe01f40408f691036432c50e4ca9876e284630287ea8133436c675859d01320da47b48817143232a45028cef1422177486a89fd193a283204cc3710136026402c812f025a02cc0784cef86d2379c6774ca98136027c654862aa1930d4c1a2502b859a40aa675cceb219143be2cc87cea1db0d4406883b305de2ca486c50eb8eca43a62018800921b166c48650e783fa0cca864c09f013601fc03e808121922812872c30711e1438e1d287e8a1c303b419950df8a72150c3c850dd9ed2203486dcd6f143943661fb8b2aa1af141c2fc50d186a6433e1fb8be0a197364c504c09f013618ac3088a091409432634f862a9adf027c04d807f00fa02043158a090d3e28126aec3310166323a232c465098132ae140841c98f3052c1cc409d813e) (ReplayFast.packedGroup 6 0x2a647c48a9aa4df2a8c5548cc1154d49b693584f7236549ae2fe83830ff149a65228a510bc62902933ca6d0bda289a932c6770c9e0c1c00d84910a4e14ac2fe8559071e130c34d81e6a4c7137c314525da4ba2942930c5f90b1a125c24a852b09ae156292fcad514fa2b445618359168549765278a4d14922b645a1525b89ee006c92c85fb07061fe436a881ea4b3163424b86c92366207a92bc3cf00d5495629584909fd746f47744fe79fce1d743ab8feb1251494e0428083010e3bdc020803d0b1a175c2f18956a4a31e4c3c887e90fce15840b3924f84fe23f2926c24d11ca230404380851c4e09bc49f827300d20a343ab850b0ff217e488686090e0a1ffc4b18baf123a1b9c3f487e702ce145447e524b828605cc1cc524996760cfa82bd057124538be03584ff1c5d457e1e4915ea48f06740cb839aa48b0b0c2085243832e02ec088524180ce01a41f35149903a45225c9c8f117261f4a86bc59921ad48fe101835f066948f63e486490bae17542a984649f8b20747e24ee18c7e3b8291dc2e90d760922825c301209548e62c69035128e17fa8edc06b23aa476a91bc1f5226148d61ac8d1315f148ce2bc8630a4631b1c85342ff85fe214a917c7cf06060c14020522d8f960cc2915c6490d6a1a8a914c1f716c1489e0ff8334a44b041c7ed522381ce3c02910c6490d6a1a928f5c4b523d546d632491b4a43f0ea46f9921d9f460dea90dc89b1441486616e8240a42f141c37a521589760102909c5ed0bd228a2908c3b3083d483e88186a8a41b12ec356520b8af618ca904c3d70ff5481e15c87baa40b155c0d082c70025480e3bf877d1fb5480643d8844a3ff1d243dc51fd8a0e45f28fdc4bb097a004402051f982e206fa8fbc0150022004c4ab42eb8492091c14882eaa3eb01ac24785b2a3e7019c0b791f18af618aa8f7ca85151e332454451ed8caa194c01e51eb8d821aaa8f4cd490f31479e1028d0b0d0145ce30a9172a3cb1ddc8f1c2df0f711a1e0e182a904ee1a1a8f0c36b037a04a28efc1df03b209128eec6fb0dea079413647698ed61da28edc0e3065d47663e985df0bd22a8c542834923b20d4c53951d9808a322c0de810723b20b747ed86170ada18aa8ecc045191604140de8dd901c6476c07a82410412476421e83bf227e297a8edc1ff03ea01ac4918573095a11f427251d9808a322c0838c09058612c42b6841309d6088c7f751d78f661ea414e51d587a60f4403551d38a5e01aa789cf130bf547462c68b9f1e2717e40a184ff00d522061d98029062e411c343c211110207c2006c3f70d0e19040064cb78766231c4ac8965196e107c57b8ca7050242340b08f12a39f1f2437f89a51d9d47362cc859b125121261e68848a3970d541a98a26832b18cc0ca8628801b0ecc1a582ef100225944b18969114633ec5d7883b067e0d046538af7208e0c6401581650a4600328e4c1f70cfd471e3b38d5919b547160fa832ca3871fd43f8873f204539ce3528e730d510dde4b28963123a21541bb86e49e4f0fb479351c184ce004a0fcc7cd03f20f6c199503b8c7e40ea8dcc6ad0d4a1acc25f4e43a3720f6c1ee8e42a37346e48dfcbb90ff146f62c5858d154146ee3d8862ca3731f340748332a36f0f0c1e0806aa36b1acc64251b38ff246c61e791af879a01aa721c7c900d62ee472151ad8f922d7c37b898d053614a43a84cab9022425a5aac63919921c2c5aa492b90022f4c4954287850e32aa819c283206546ae0a7806b03320f348d4c25f0725469e3e98b971a8146963e48af4a16b036c2db405980b242d258dc0591635342e02c8d0aa1570164855509780b2425a854c0592151419e02c906680170164005501d80b24072811c05920453e2e02c8f8a977301645dc4f7380b23dca7cfc0591f3d3dbe02c8f6e92e301644b84e9d80b23a72756c0591d59103602c840c9b6701646d94e4980b23922722c0591c8938ee02c8e3a9c73016471c4e2f80b238ba009c0590025004602c8010802b016400a474980b21d2221dc0590875361e02c8d8697e701645f94b6380b22d8a1ebc05907ad1d0602c8740969f01645a74b2180b22c82023c059008d2b9602c8ae480d701640354b1d80b22c7257fc05915fd263602c898ca34716042c18b3aa3431ae43bc84b30d55467e02c8ea10022005400980410d55467619881f50079466e3e685b6a3332114099885096a318e45a85197852e081a8cac64d0c9e25028c9c29906653bde02c80151ded464629785baa14f016410190a6a31f0fdc53c518d8f860d0a793c3531e4e1f4a8c5c81717dd0f2602c83c8a3130a6c14c833480bf017c871518787da3c9a8c2c05915fe1bda7e9c79b1fa5460e059810a91430684450518199f223c28bfc05900220054839517d8dfa1bd4160826ca2f701640098011002a24128bcc6f50df619648bbc2bf04d9425602c90950fe1396e02c880f1cb5455e1b688d31496210c52787db0b9e203c8ab484386da210a8bac01b0a0609ba8b9c05909fe01ac09e85faa2e31afc3524b7b8d822dea8b7c1f71c8145b61848307127544560cb9114a2d718b43d6862aa2d305bc0df51678e0a29328b2c6af0d49458e31c8cc90e1635f43318cd902ce0a0c47e51618d661a928afc143073145763b38a4ca20b1b4c882515b94a229142f181bd1482456602290bea2af))) (q (q (ReplayFast.packedGroup 6 0x27f467e8808a4f74434491893f0c721c2c93d53198c3600540088d9ea62f1d5c6ce531594ca436c5275313a61e16da988d26b24714c3e9739238a61b116425f530b95a24c063b38acaa5ff4b9c2db52f9950a2a8c2f28a30a5cb0d9419752afa08a48e40cc926ba5ce3a7a822d2af07c64114972840f08da4c04935860925564bfa822d2e5255e0f8c955840f25f24c0482293072613184c00a53078daa1252982c011003941161f1890d0bf2166424a8949208a248a980c40f255e4b9497c83e30d9e12542cc845f0bfe4bee1c687cea5f30f8c955846d25f64c0497c52fba5f6184c00a93038da61252980c60925ff184c00a801125fb24fc4918f8900394bee1f192f9921a17e42cc859325de25444a085df23ed4b9695783e3081e4b842ff814b071a4b9404252f795b20d2c53d52f599f632f2979c6090c2249c465f880312ca35e493785df1e494a4e2ef85e915012f265e4880312ca20dc3e99292a55f4abc1f192ab08254bc62fc92ef8b32166c04349bd802a00444de8496a5d310a431952af87c6103c97085ff255e022496792e90d7a030c976d07d0ff14ba604483e3081e4b842ff92af0bf24b3c30482b9058e4aa41f5846d25d249c436086111b1632fe40189651af249bc2ef8ac1159e32fc56952eb82da4452974c8110f754abe04483e3081e4b842ff92cf0bf2102c36a8089259e138415c82c325520fac236861125be4ba495781e904814ba604486c1259d4b7e21692dea5cf02d45a252e588be1f3a971c0bb1fda2d1409752e18b32166c04252df885618ca96ecac315a232fc56a52db93c21fa296cc4cb15a54b5e54f92d58bbe2ab2969ca890bd22a62967c495093200644de52a989be14ac24c52a78a561eea93cd1d915293cbe2ef8a9887cb019c03483e4979b135c22c8494881f103c79792c500264a9c93c92a9179949e6327867725712f36953840f1e5e4b14009923907061fe42c689470bf21824183840707d611b45e68b472512362c36892cf15862b4456a88030e0649e2967c9e1100625944b18d79175e19843f492c994e60ecc5244bcda54e3cbc91c83830ff2163420789470bf218249628013080e0fac23692c924fa2f3486092cea5a30d4c5ef52cf88da49f43048803259b259441b92cb95b21f4a964d2a71e5e16349484bcd979a4aea953c40f1e5e4b149538012a58f2a3c2f18aaca58b06840cc8b9ea5870d3c5a152c18e0a37ca95bc9e1256e2b0a953d2a72553196495852a781123cbc2c68017254e48e2797c40f00363cbc954864f0cee4ae40098149034217f44a384ff04d6124437b86b30d8a1e1a95cc30705864ab613281e6a5533cbc207801b08da125c1f1849500ce14ac27084d72552068490280131c7e1b5495652b795a21c0c56a52ad8342004c2038265181218248568307002e0fac9568c2901e24adc0f381e904721b4c3088111025649c495c92bb257f2aac95ec5e114714aee8e587d2a573362c4a2894317ea2e543329265100d4ade3e487f9070617fa956d0ad0c120fac93e86d324e2200c4b28d790bbe184493752a9a4d617f40a48013080e1b54369881f0c513cbe00d801725521f24335849707c6019c79785f8a553103c95686cd25514ad65338a590bda2892958c2c7057e1bda954c40f255a135c00d846d092e0f8c95580672552005c009814d058e17f437a85ff0b2638fc36a92b10ff21fc440a81f51b494ac60f483eb255f362c95892aea56720743dd52b18c122f2433252af952a2a8c2ef927c97932f2448352ad80361254248864f0cee019c29392a9a5524aae0d081990bf94aa600b80131812053415f85ff0f9a079a953c5b7168b05ac0a6440f881e2d140458017206a05340b58e9e99832b0c6608ad498670bc46194cc199822b4294cca4b148a29346e68a40881f2d14046808b253215142a7840f0c5210bc3154fab9f562b4a952c12b025a05bc07852a38c7e1a32950ca9b0afe2aa294fca990c7e2a5a94ccb450c264a6294ec3d70ff14a6e52d857f14b14a66045801b002e496c2fe529789ae174a930cad1238e2b2a92dc14d00ce05a424884df0c552d1618392610b1a2d1492d5295957a2a8c55d8a850942337a92dc61324b54a4e5678ac11c3e2b5a948c65521e540a61b09028a4b7496c930858d003617e427b927f8da6124a93ecacf15822b2456b8d99183e388a778cef1159d499655e876715754986309925b24c2006c36284910a5649f493f9264a4c3184c00d925b07c6125c295926124ff1e7c314525b860e49fc2c68b450c26496a944c36723894a1e1b3832ca24b27845638acd157e2aa49449124a4b7496c93f858d003617e427b86d5092549fe92d92870d92184c93f528f951e4a36556928b8bca28ea944cac709422a2a943d25b0036125c1f184950a56135c35e92818c264a026c5cd8b157a18fc55d526d8996292292dc30724da193c696861324b54a165568a9f2507178451d525ba4da49fc26b84df0d66496c940d0ad0f02156293fd27d0cee193c183801b0922499429390ad0bfa1e041c7869903cd49f632783071bd949b600d926d206a49f427b85f50a8a124c92dc6290c5610bc92d527da4da163493b527b900649e660f8660a4db184c00d84970a5649b4314862b085e207a93bc6130bf149d6196833306ca03b2939cad515a23e245615271952a) (ReplayFast.packedGroup 6 0x1c2c6e98c1f1bf1387e5e487d3275e25145fa8e1ea763184c4a3861524d617fa9d7c3fd14d1387e1fe8e1ea75b172445a4e1f94be387c53153ab8bf24e7c1f153a98bfa18ac0c7931ea73b4e7452f53a79ea617e29d2ca6907e229f29d1ca6307e229da9d0c01102994e7e2fc8f510116251a476c06711d94e761f68a72a7374e6c3ae875715894e6e563876715994e663098558a72f1b0c3678492a72b0afc15c829ca72717745555391952a2a8c9c7c5df15814e361a78a48a4ff1b1c93f538b9a722e1430d8fdaa7131f3c18483071b3d3af675e8aa2a70f19ac3e753859fda17629c1caad14a627f451d531986024c629c0c5050f0d4dfe0ce8fdaa58b481c9628d30a6fb299c6988a50a6f71f3c6b4830501054de626b8de8a6ef203c5b15375953e15fc556537386060c146cf536fa6de2a629b8ca9d15561774546536f9b322a5a4dec08b13794db694c8a4ea6d72b445478aad1596373456a5369a3aa48fa215c42b085a18c29acc1e701094cbe2f685df14594afe95f8a9ca58b3e8c1bc520787520e9451f4f41a3aa0cba683c2c7240d26f6046841291db030c0a644279bea2922207ca9f155a177c56b438b881e109c4768f410cd64ac44de84870b1a4b142468d0726c2021c49e8e370d861ac43c3838b0ded341e2c68b9f071a30fa4dec4271e8219ac95888ed081e26f40d093611a0e1acc36486c50902021c3c3932f26be17c49b74d07937a068447684271e8219ac9589361081e4d3c9978557002a24f46838e36937b109c7a0866b256219dc476840f21ae24344de917912a2021c01e804109fe3cec77b85d926b10e2e1c58c3ea6330f241994f4191da4da42c693190ff20f341e783831e8201aa98cd369258a23b49b5931926c21634213840f07d64db4270847f1246021c4a4936f12ae4dc436786bd003a132c8805371807a021c304858d1dee200c4b288370fa6179c1a48937218204b478381bd06b243fa9b7d3611b3d4db696293610c1216341f58f53265e17fc3a98557071e005437e893d0c6a1944880880912ca33dc6208d9f23ed4c669b4858d11da109c20782c7080e0afc9589319265e1f2c0a584ff1ea60e6426f90b50b6e037c03583cd032a1b54369881ea6d74da4962858d11da109c20790d7121a47445cf85f9010a248c043826307063d4c3fc84df221a4dac37b86512202132c369801ca6d7021404393670c5618a4217879f103d4da64768427081e0f8c95590cd137a4c649978557002a125404393670c224d7a9b3c6cf0d7a1e1a997c6f50df61f241c785fea6330b1c5738084937b17e42fe87c9071e1bf2476c9bd11da4b14213866b2562104a71bc01126c9341e3618d0691db109c4de866b2562103c47681a11c6e005482286c90342004400a931926bd23b621389bd0cd64ac420790d7208a135c364917911da00f42ec935e91db166c4768010a2f30664041859b0bf541169a790450921393e0b4862a937b393c2078427137a4b142094f518b1a4bfc2fd4e4f881e109c4de92c50b1a11b416392b11c9e2b9c7a886350ca213fc04284e109be42d42db92e7173e182436a9179253a102a97dca6714f6294479882f125bf3d1c4b2517985720b0c16383eb08164acc96f824103d245e496ccac115ae4b645645179a2f2259440151799af220dc33287d321a70d5451849bd87c64aac72789bd25de17e471b855721a601a48bc49bd87c626f400a85ff092e1f24822c06922f9393e1638e4f22f1109e82284270cd64cbc2c692fb24714d9604389410bc618448fb532fa08a1b2c997534799f23662997c40f208a19dc2139347265e4d949b3936126124d7a9b3d365121a4d8c2cc935ea6cb164c3089363921a4c942fc5347811a0afc15c92e1128e43342ff80850706050c2429346a6c300442a790cd8b3643329a8d35112ad4d7e4a0935b92a24d662ef8956910300ac4404427a65e4c4421352c194ce2b3c56b8ad325822942213d0450d96109a99dd2a10afe4cea93dcdfb153535b6178921e884f4cbc20982c3058e0234822840f07d649ec304842726b2184436693391006259441b87d3252637aa213c40f208a102c9978413011a251c9708677084e137c24591d525be4d6a213d2e105720b0c33b835f1ada4d6c02391d5090a021418280d9084d4d765468aab0bca28e29adc33525ce17fa9acc66b0d661ab422c84bf0ba22fda93dd32f08264b84335927aa6af177c4a853558f0a43f29a9c95712824d462f1893ca633164c98c4c25a52630929a7c52708b612429a6ca610eba29929a5d1d506654d265338a5105e20dea9a3c29d00d54d169498a6ca6872a7c9a0caad267f1774547533d95121774553533b8e0a2a9a99ccacf151a2aac5648d9909424cde67c8cdea66b2a4453f85e514554cce52d85e714494cc65378a6b14ea373453c532f8116251c955532d85e20e7c1bd532b8c7e4ca672b8d9897132e244bf52af94ee366453a527b8f9e17ec2fc80c12649411620783eb208a163496292af2472052c1c187f9264a17e499484070c1211b493d5329a08a4abc207923902960e349628411010a117c69653278ece202293dc613002a49ea992c94708b6021a991c965264335e467b866125294c7e2c692ff0bf945768ae8a4aa63b2b045678ad7151a2aac56491278e16449a98dcad114a62ab45658a3b0ece)) (q (ReplayFast.packedGroup 6 0x4dc63828792a623207c3088628a49f4c44927527ba3aa355a92dd36b252649ea927c6cd26e21b3492d8609279e258c4b38baf1a924a4c96989ff13162a7c9278a9aa79f374c9e78a62a4b71b349a785fd24b6505e2cd85f8a82b031c1995413a7262a7226bc59309be135c308862b0bb206eca08d1150bf545a68b4862ca81b2fe41ac8f5d9eba29ba927c7051bf634dc3ab87930f22059c28d924ea69b02ec01e5167a7e216da802d167149d32fe0f1807d0116251c65f86c5269a4012a02ca67280a4ce2802c08b128e12442958615200a17f2a02c3f114f54ffe53083f114e932fe0f1808b128e32fc9a6c58d1e3d49ae53383fd267132fe0458947197e49ac2484cbf89be4d3465f53f7a7d21ffa65fc4df0116251c65f53cf99d229920f1c07d0d8e078a71bce3712794eee30a8b9f2776063c9b2c79f0f4218ba0f1c07d0d6a078a95fc6091c3949ae295934d197f207c1f2c6150bfa063c31741e387ca01f433b866b07164f3c822848f0b1a078ca06926b173e1f3c9ff858d0c221f3c3048985197e0c2c9e480130ea60aec12e806b0376501421e80e506922fe49ae4cbf9ad224f4042936483c750342c692770f9e4fdc9ff858d061632fc0f181df27920aec14e92bf281f3c74035540d8b1a4ed24c2c5051309097612e940b85b20a72a04d1c126b1501e8e081e692fb14144be4ec39d8629e2a02d3f30bea05d4035825d05ae0a72a01d0ff1e6245ea1f2c07d0d6a0f928adc29307cd0f961f2807d0cd64f3c822848f22b550063a987fea2b747542c69277276a130497587cf22b64ffe05b85b6a2b74fec5cf86090b1a49dc2ce839d06164f243a9915b134e286c5338a8d15ae2b4c3ff83fd1946258c4b38baf10de35247ac92512692148c7a2515ba2320e742db80c702e603ac1b5915b27fb0d3c77c53e59e2a23f2822d34f0922411437a86fd27e6019c00b93e501161e1a9fdc16d1ad54bae30892eaa7ef0c0c182937b27ed4fe607485b687cb0f841f2807d0cd64f3c248858d1a5a0c0c182937b010e4fde0428cbea5d7164c2fd92eb0bb14f662c9808b27b218742fd53cf8d9a01f29dad2770c2a4f642fd538f8c2237a293bc50524ed4d6637b910326b21e1a9a6c61500594bee1bc8183026d4afe023837304810a063cb82810f21377e95f932f1bbd43f61bf837b0556095a85ac3b314a932fe77b801322f6443487f801d1182239479348ed970e25ea193d20103dd03061f68a7880fb23b42cd858d25520f8c24b8067276a23b42c6849700d2019c1f1859b0f9201f437a86fd27ca45f203ec07d11da16341f1859b092e019c0a685fd0c12125427087f1179a1fe42c980c108da189440a861324e236941938d8b197d0c9e2c986090b3616343e687c916824d549708e41064e42fc9fa4b41a1fa38fc4da48eda79e01f406088ed27ee1fe47a89067073a18243098e9f018e4ef40b984ff1ea601ac81184e105260a5c9c792fb279244645a08a6714a2431497b92de968344645a090b523962fe45f183fd26994bee3a9910304820d245fc92faa71f4e3c47653f791da01f424b849507c6019c27085f90bfe4ef488a86090c221fc48338625024e4fd695f93f512864aea9facb95218a4cca5a0c94f127634bc1a98b40a7e302cc01e53ef87da29b2476d3ab0c26251c2ff93b9092e030c4764cbf997e0ff452f8a631f122992061c6c1092901f6061807d0f9216342cd849725520f8c03380690dea1bf48be93e5276b18549da53eb86be0cc29f2c14d2382155c2fe407d80fa4f3e30a93a70bf6137c802407d8182030c1c593ef0c12184c30893f10dae4b6482b84e109be01f432c8085279e16dc85a80e127d61f4c1a78a450bce288a9e7c609092e0f8c03385ff277a44549f587d3069204ac997826d952a4f3c54f407da0ae4fcc1f1905727e613fc96c85b704da1d4c16282bb27ca1f4c1a4824127ea01ac0f9807d01094fd60b781730c6610f440f426da7e613fc9e486f704ba09b29f9c6f505821bf29f8d38f01854fbe2fc8f5107c54fb657d8a5ea7d7250c9f28b9527d34f9c3ae8dd314c94f9e6e98a60a7cb250c5ca87fea0af004488691010026415a9f1c25d010a4f8610981e6a7bf4f6c52453dd949e4f6e1a783189a67004488691010026248c699801ca7b302243c393baa7af02243c34147828e020a9d0c7151be54e3e3608e010ca23d4c24993a70dea17fc033877f03364e82061c0c108da4adc061858d0b26166c24b849525520f8c03386c11b164ed4304938e81874e7c06153d583fe0cb29e9c4cb14f14f4697b925c8187125c24a83e300ce1b042fc85ff018638929c7d27127361ffc4b28d7924de19849c753cf9536132c54b53b186062d1a9cfd3b1273d4f161468332a78320440404c2d87ee2952060c0c1278a1f242c68497092a0f8c03486f50dfa30b48be8775278247029e6c1b5210d4f2e1d4837ea79319648e086f6a78f196413086fca78b49fc3698527092a4ef42db53c38c2a2e7a9ddc13d028e4eec03553c18c2a498a9dfccf91a8109b6035826d01be02129dec5f9276e17fa9ddceb701054466177911881830304981c58d26054ed62fe9005029903069d593b52772125c1f185ff00ce389435c8cf501821f3a9dcd2391d3e4ede0cd92e6a76b4eac9d88494a76728b42f18a28983f299c5608acf15ae) (ReplayFast.packedGroup 6 0x4a946ef4e0181862d3403e832926c6182475190cd128224ec494893f069e3a22061c07d0716030c700905f25fa0c1c135801328c705241cd5353969a01f49a98f12a5fb030c35a807d0ca22d3419486c11ea64e9c86686f50c12250449d8753069e2fe27f3c3090f9d3ee67f38bf881871aec7dc8b4d00fa030c91c814b25224bf2691cce90eae348aa2ac5530aae1ab297ec46d26c6182497e40c39f72030a9c5c307260719549c54fb9969a01f433586af260648e40a58fb8a6a70f343fc530784be079a981c6b300fa2d3433586af269e43347dcc7cf1dc30c1ca284b4d8b1a2d34983858d169a166c2c9807d0d924d3c77090ad26a53b865a694310f922d342c686771e7614ac03480670b264b0c36484c3269e1b0c03e832907163b843c087cd0f92513c9cc8013255a09946fb839b07d217cc7dc4ee18b36164c2be893b127a47344ab801d127e12841778ee0a5871ac435e8494969b01f49818cab00fa51542c68b4d07c6166c3e4943728aa2d3403e858d179a0f8c954859b06520e2c23692c30f02513c9cc90e10026258411a946184460b22961c9411276248c00e92c3127d4c0e5a6930328aa16345a68bcd07c64aa42cd87c900fa0e2ca1994370f02513c9cc905721c2099410982350591517e4a2945d85de22d2a2ac58d169a030aa28c085010e020c9aa5281903a18a2926c3f714e92d3635a86770b36164c2c68b4d249a4a049a9c951127a17744ab528180fa16349a7944f092214ac03480670b26130c3e687c906520e2c940935307d22074314861328a14d4ea2787cd0f920e546fb85f3255a18a43cf9398a50316349a7807d289e1244295859309864a048705311923a1b9292cc3b31bf549362c68b4d092214ac2c984c3269e19dc2cd87c900fa32aca2794370f024e64892d35321c31f343e49310969b16342c9859b26be1b1424587cd00fa0e2c87086130c2a17cc5a68012a1c3137c3e6807d071618ac3149259086e06ec926493784d60e6a194c9370d7e438449b8e9f01c203a41c5858d218201f4a2e8c2908da51547a98493274e3c7ca0c852b0c260ca436894328653011c6148301215a004c1328393073a0efc1958329032a205c3e7928f256e0784120912505964e6c6df5455860212243679454a8bb0c049c3502986020efc814545994e61c2c53b5457891e4c62929c5e323ed49368d4806a926f0e2c03e90e11852515c2c685b7249a038449b8f53274e3c7c309945924a624f2a2cc3010caa07d49c5c215255924dea2b858d0b6e038407490c1060212241e4806b07262f3c12d825f02924e2c4a089370bce255aa2bc58d0b6e493407090c128ae51647a98047274e3c7ca0c861326a6516e18081f50026099410982df07260ca412054598b1a16dc3699457a49a038407483010dae1224a2ac3c900d60e4c12f9432a49b0384074858d0b3a0c0433b848f21560f24035834907262f3c131825f0292250449f93630c1249345fc801d0ece1abc49453118026084c95650e1a622125436a9311092a1b0487054539c462ba4664545180264ab472082b70f75438698884950da64382992ca0516314bce53d83f724f9438603e838b264a513c988849700ce30a45e692a9219a0c042369433215a07d495b87812732415ca26826504261f241c982c921c217e41ce82cb25e618249cd92731b7e463aa27c1490c2a17f2a26d2ad0426415aa25ca972893177c5525447952a51162ef8aa2a6231b2c35a9310a55b4ab400953118d8e4c42a21ca870bc62a92a1cca7b07ee4ce2870c301077e3fbc870531180fa30a433b866b07164c9486683010d9a12445be80670a5649d41ce9310a86f42b40439440a623207c98886290c12184ca20939b0ffe25944b18cf7175e4daca1c8dfb286d510637a93f30f0d50fe56b943d953e50ee2f48a8ea8732a2c56985e3155150de9698acea64b0c0429383e3079219dc1c98bcf2632052c3c1826304be4c92a19c085010e020c82b54298996297a03ed4331d3e50a42c6807d286b3d4c9de407d8daa01f2a19c07d28524c1aa18c80d0fe133fe1fe8cff15f550be3ae8690a85b16349de9239128e50ae04592e6a63f15ec0458549263d347e9f989851a3d50a6365807ca84f0ccc196836901d950963e685ff1e3e35aaa11d3730f9d447e88f8bc0a8432f046298d40a8371d746a05405a8362962987d207216a28f2822c3051281078e3f587e71b3a1c145328bc114f101f603e86b5208a01f40f187f10d9a508440a94052832251c9a7808b261d5086822807d03c61fc43668811102a50842c6939ea8434d3ca0c939b218a250c5ca934595f630b440050c598de4d12822c07d0d6a01f40f187f90d9a0e7433586c7208a1634247898520460f5c26092eb218a278c5338a8d15922b4c5288a7b15561d7417883f1094235044b28963114623dc67b886f18824d241bc87c1026217ec30485cd1d3e02ac063831d04ee2082862c58d0ff2261426092eb218a507e52b85e314b543162c687f907ae4ed48118ad90fa61f3c4a193fb172a17ec30490c4a83b3cc476187fea837177c52d41e380fa1b1c0f1541781f639ea9d9c6090c594c4e9d98fcf0bce2a020a6c5fd282e0532927c01126a132fe40193a30ece4ffa0f1ccbf03c601f492785932626506a987d30f1b21506e92786cd269e50662c986110bf1))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb5c4c2cacf15822b4c7c38df885af18243098015042e096c16b82c907261d4c5fc830127a1109e1718613002a109c11c8dff087d20664018c6519d2463a213c25b28150e16335807d08b6117c06185990bfe050c78f8609071611b41c286d708fa2064035839d084e0c045a68392884f4b646c592b7084e259414944279af220dc3308426870b01f422d845f018619ac3c085990bfe050c78f838b090a184c035801505ae0e146bd466b80fa116c22f80c30b323c7c2ff866b0d7626125e4c3f714f526163d9879f028618241c5846d130a0e741c383891c5e51ac5e483c908fa120c3098611002a4b4c16491a90412514c9304bc988da0e745e491b708fa38625e4c609179138be2cc9386930b0e2c7178301072609344c28d8b08da397456b8acf15922b04711870b0ece241c48d86e49cbb0c041c9898508da397423e84830c224b4c8d49293153e2a4453f9127152d46a6542916d8bc62a8a72ecb4d00d538be4c287b30f3e0e2c23686d30c2600546bd806b1c33120c304881d0c224c749698e191c5e39743ff940d12ca294c6bc8e229cbb45743b38acb076629d2717ca4924ca503270cce19281a4994a2993009c3329245299453149935ee12d946105392d3612d9308930b19dc242861300d6005412d91d68cd71aec33547bb870e1f3a335c07d08b616642ff8f1f08be030c33581430716261418087bb08fa01ac1e4839304b60a246b880148f770c04304838b08da184c00a82df169a0e4c1ce83c928d614ac24187bb0ea61ffc4b18baf23de4b4c2f48a9528a62a7a6b8c5490aae1eea4c2c07d08b616642ff8f1f0cd618243098611002a1b4c03e845b08be030c2cc85ff02860e2c23682df130a2d341c9839d28d62f2497e852b236d2f26a358ad90fa62f245fc8943249a1d9c5ca8c65989e29da5a6c25b05824a9c035498585be11b41c38391130a0a74035852b0f761d4c98e8bf925fa2b624c2c22304720b2421f875325e62b645fc466b8286166433b848500d6184c00a825b05b60a741c2c387270d0ca655589650c7e078667b8c408187166478f898527e6005203ec0c3169a01f436586d5274d01f6061943100fa2d34061838503c23a8c2ff8387073a19ac5a3860908da0ca49c388199b164e6c3ff896512c635e45d792db25b91e8e55385e114690ca60f0807d06522d3406183851d4617fc0a190cd0d861b3c9cb849500d20fa440c8e5d0de119ae368866a870b07840618b4d00fa0e2c3fc838526c6519c18391a88de303ac2db43859d463c7c36883850cd73a8c866846d127e23044728949003a1d5c38286cb2866386435e92c310722fd449e859d12b624bc9284385860e497a0f0c0c3169a01f437881e1121a17e42fd8f1326a62d240a48389052e149c9cb850500fa0e1432c930328110e1629393970a0a02143d186f70cd635c20f0c0c328620784378838b00fa38bc5a68c65070a43349ac8d718ca250ca1c2cc65071601f471780c3169a153c6b88f530d7a0e143e74c65871601f471780c3169a19ac3588985070a30fa378c0c3169a01f41c58e0b03c21fe4378890d0bf23c4c042808704c630c43d1c78726ce1ac47a946f183c20e2c03e8e0b01862d3437887a3219a17fca1986511af61bf23d1c5f51ea60e5435e830928651bc636580c283c31b44061c1e101862d3403e832907161e8c71786f118ca51a46b890cd0bfe021404383890f0e1bea632c0c30de20e2c03e81e10f4638bc304832918ca35c4866916c98cb07845a6898501861bc41c5807d0f4638bc1948fb88de30e2c03e81e10f4638bc3048b4d06521bc493f8527219a17fc4a0893b07120d3c63286fa9c5f42b42fa89369ae31f2c2fa8d708de31e8c30481e100fa0ca41c58e0b24fe019c03485270a5643344a0893b069e1f4c4a18b951c5e1f2c1c986f1189e253c17492b29c5f50047174e0b860e382aa34d3590a4e38069ac85f5126e261430483850736098c134806b02e645b47009360a2db250449d8929003a0d3c3ae8bf8870b0c241c290cb810a432a7dcc609288217d41ca830922da250400e834f1f7136066c0806aa6b317fc1c486fc926f0c1c49b4e01833e03123d1c1e101862d3403e8329071611b448685f90bf63c4c9a985270a0a052413187a324fe4d641c9830722da2504042834f1c014d661318149121a2d2414b93590cb250ca700cc7d1a651e8e03e81e1169a3c4c131866b0dee19dc2fc85050186380414e87a305761e1a700c1e100fa2d345a48c3e83c3078403e8cab1c01497610982c89c032d3403e925d1d463c7c70083070716497c0f0927f0a5601a4a3486d3065201f45a6925d1d4617fc0a1860901860e2c236839d07d20ba4a35941925fb2074959875317f20d2422281bd262549760f09469169a1b4c9d341e1818651a403e8e01169a0ca41c581e11d463c7c92e87f900fa2d341c58329018651a470081e11d4617fc0a186d71e3e49741e6806b09120e242708781002e184c30880130426490c164823d25f94976304830708da49cc92e92db073a497e1c982650c26004a92ec953172a0a4e9cd87fe83c30c1ca33825f07260e741e6829307824b640f986d709c211b43e781e104820d2492f925ca8d72b3c56b94531581497e95b802f24bd51a603e8b4d0cd643cc70054678bf217ec293814300d551961fb8a76a5fb) (ReplayFast.packedGroup 6 0x247c5558cf71b99380619486732662109c1128da7a52631e62c991ee884f0ca436386cd0e0231e46d386091d122b643e984271285369e63c8e010b1a369c744cad315ae2b3c93f8dfa9c0331e4a1f87e924fe2b646d387d30b26252c9348b3d15ee38626d3c5f909de2b643e98945128620dc48e8b9527364c04a32914f249931e64ac8953106e2e549cd880125962f22288c2e105910e1667d9082865301f428883290c961a043638e01070a3c5c1e7806b09fe4334a1b4385852e3c5a194ce892736369c1c28ac915a62b3c8ca86cd151a24343048611065233a21c2cda70a2201f43f88c29102a1b343e48c79121a182430885b3070931e6327864d12760d3c63c860924a5369e288807d0d02369c36681f704022a343f887f9079e01ac77989410b3624342d986112825369e288807d0d0230a40f481f704021fc43fc839d079e01ac7798da71e230c242cd87ce9de71664a3084fb0c423f82744ccab0a2131e649f8e89125125f61848c788a2301f436385110c96496c779897c9c031664788497d9f7225f4a2084ff0bea141c4a0830926b638041e48394a6b74ac40d08ef6a4b7192c18390ad04d619b427f85050dee07ec035878702864ac449b4fb99f721664927c59b12813ee6788890d12813bce288864b00fa3bcc180868103fa4d6c61f4ef38a22192c3638ef312fa51042838e01256206849b080130d9a38da700c97d2882141c2fa85f109fe24dc7008fb89de7144432586c71de616642cd94370a0a17dca00924e9de71b1c288864b00fa3c4448694370a0a3bcc92d924f8106021492886cd249d500613589370dee4ac43c3525b83f63c4a788c50708d61bd42aa94408cdb42b413581e70a0a1bdc16287868a231b1c03e939b1e2251ac31a94010c120a4c4b2896312ce33dc48e8d490cda269c4f18ac915a62b5c567919525ba471c38280a10dc61b943c885350a22114427981cb1ca919b6304829312c62ebc4b28cf70cda193c32687c906024e6c5fc834906620cb49f8839d0b661b34969923d24b55006a00940c98ab315440054018d9a5002a35cf1100fa080c340535b8b3216342c9859b26b5502e256846a9e231b1c03e86cd1e22502ca00940d921a4652a00c90d24a7193c32687c925da021c0208083010a24f42ed92529e231b34363939b00fa502c78883eb1002258c48e940115922b4c56b8acf267218fc382859327a21b8aa00d4010d0207dc486940d0b3216342c9929312a1503648685fb0bf2050c0a4806b09f613dc9288085249d502e304829312ca33dca049299a6624a62a04cac9151a2b4c5678dcd273f184455552998c120a4c4b28cf7273641f43089299281a4a4c1124f118d9a1b1c03e939f0f9a0c1c1848681040208d41118f1128c22502788c7cd0bf60c2418387cd0f02050c0a4839100d60b24a058f10a73f01f49cf94090d0207dc486894128d31664a30c5fb0bf2050c27d806aa73f50249cf81e903ee51841cd83930296050c1ce806b1b4e1664a054da79b4e24eaa30c26f25c21f3a788c93d010e3c44929540b89f617e2688cad11a222b52a04c07d2803080434053d189de17e2579caf3010d4e7e03e8680a72f2ebc6fd5387878237dc98344378c5210dc31551db86c2476a77bc0111ded493e0098015249d4d9e26085d28fe71ddc3f94f11802a3f6c78853598a0a1dd437a4d7b880e35ea9a9cc25266316342d953238ffe1d9c96953218b1a4c7603e85b2a613140400a5303979e0e6415f826ea6034abc400915d25fa366450789d7133632dc56552fd9426276c4cf8cb715a147be8f79418a5e70a5c1f452ed8c9a193c01e52dd9592337c56752c38b3200540a48600a54f177c54a527f94f60ecc528527394c6298465c8a54a4e34e6c62e52618bbe2a5a92fc70b14e54946020803d0bb147be04c85d2a3af0b9c8db829ca37746dc1cb51af901e1fc2893c121087941f65458f878bd22a6a72eca870bd22a5a138ca5115ae299c1d4946a80fb01f400c859908b6117c72e82710bf139763fc85ff1e3e1f3c1c3907c9c5f362c9904e258aae1e1270fc6130c2a005270cd33114ed307e54d8aa90bc228da138c07d08b6117c06182710c22307c304846d0daa1b2c35f92b71b164c8c1494dff87260ad421f4d7b85c2110a632c5dd145317845144c1f8da209c25a6c7ff0ece3192138c07d08b6166413885f885af46ec315427180fa116c2cc801905ae09c42ff8f1f25d90e2e29187e884e301f422d85990bfe0b5c00c8e2502d2019c22f80c31e3e0e2c1388c1f169a207c6bd84df0c6535ee40f8cbf8c26482a5a6c0191c4a05a483e846d0c12184c00a82dd087a0d245a64c1f8da60e2c03e82d70b32116c22f80c30bfe0064712827100ce4e7c24c4b4d9c3e307a138c01b0032116c2cc85ff1c4a0194138816900ce3c7c83e84810d8e1ad43c08613002a15ec5a6881f0c652d3616e843d045a0b223ddccbf0ffd0b5e16b807d08be116c2cc85ff0f761fe24c2cacf15822b4c38189848cd71fe424191ae870b50e456c92d30fa6250c5ca8bf910061d9c92642d780fa116c22f80c30b3217fc78f860908da19ac1c286b5256e0b5c9388b4d08fa2614a0c9292969b1ad4360849885af1ad4241846d0c1249cc95b82d7073a46dc3f48953084f2e5440c42d78286120c03586b508da4adc1c584270c12)) (q (ReplayFast.packedGroup 6 0x25441ac817ea987026430485d31849530618094a3079252fc035814321ae0e6413582bf22f21042a5fc26303fe0a72a5ec609212552ee3a08a7aa9732b2456787671436269c68c87ff19f24b72a5bc49b25b9485e71c89410cae485aa5ac14b061224345de839b0c3a09a40084e398cb20c1c71c49a992b232dc1fc89a8a9671db4252868a86fb44542ea41d186fa07441bd540b8cae141ca0554b18b1a4fe2a57d35b00d552b60498095084552ae26d8de8a953493440152578a6e1a2a424d4a11092495aa53d0230ff152966108e6b1005528e1e4830129430e541c981432929527e395807d29255276a44880082ff1f4c4a18b9512962cf4502894d107625147b58baf1952526ca448e1b162e2f4c44d8aed05a605fc211549b8e420ed43f449ad8cae26b2a4cc5230cc1525e2f68a3aa92b098c03554938e56523202dc94d107625145d783b700b61faa7b5cbaf17ea1c7c7b59112a92300e401b868ea91318dc4a18b9512962cf450287fd031623c434580372911523e3b790e8a91b13fc298548b8bda28c2a44c541120528461dd8a10a90f25145fa9485a66234162368d0500f9520e0de9086935332a44d4548188f21c7c330547f9022470aa3ec1430bf53a0e29f905a9a331ffc4b1891d175e25946bc8d1916a2388c6648b570a3e0a0c0b3853d1d06416aa3dc7d312862e5465c409f813e1f347e65479928a252c4a18bf5175e2cf45ca8b511c4635f46648cdf140a3664141851f02ce3fc204fcbf5175e027aa3bc52f00f948ce0de9232a8bb063c9e8c169037d4e5e4089092a6a7337c2a08cdb0fa625144a18bf517fa2e54816870d1b32062c1578ff115da034c8318ed328b949ce3d4931ca427177c55351958af245227e6c91d27a22d5a1bbc96306ee4e5a791d2131f9a28aa334c81d0c5a18a40dd857700d50ca6530876714c501fe8dd807f0cd21cbc325868106521b340fb8201047608e48be84ff1e2e01ac0b98171132a50240978dde983b29646a08a6c8cd34d4c9cd832900fe46ec3348ac915a6299c56782f707fa1b3431f8afb151a4ce44b2896312ce33ec67b886f123a352496e868d1c263c8c24e849f041e30748ca870128ed46561018ad31436278c4d38681232a028441488e309e61b8c384919906f60e743fc4c1d94ce286c4d38a5103022eec53d418185ee4cb4668818101562cea334d353065201fc8dd8669040630749398bb8983b080c34087cb28f20d7c60e547984061a04327864d0f964e6c2168965106e4aec73c8c6f01b2253a939c3dd0fea20549cd842d12ca20dc3e992bb069251b2334d35327360ca403f8669177720545b1467595f62992334cad917be10b657d9272865301fc194872f0cd22ee43a1867502860f3c3fa8bbb060242ac5e29001085a4ae4a1cc4111c1b022c30a8d8c977701fc1948bb9079e050c9a9872f0d9a383483c94390b262eea706ce0d20f22b62706ce0d0fa551d649089669c1b250c5ca939b17f2380430483eb1c1a17ea9a9c07f24d71ce466744278c0a180c420407fa6a62b243638ad30eba109c5338ad71436269c8dd83fd15f625944b1896719ee2ebc4378d491c261b345469475040649ac32586810e023e7c6d6879302a615841658f5921c61fa470d8a7b073a226c1af923f05a23a74071829f0606011c03f526b94ce2b243ae8afb12c6247456b8acf24d618fc38294778dc613bca0c547594ce2b5c5698a1b134e4b04528937d1eb21b643258df318664a64291870102b6093437b86fd1c3614144488787053e095aa39c5930bad3a76101864b1d3a1a02a38cf6515513cbe7978aa6a8df177c52c546d81c60cd2a35c6410d1550fe86f8541126233dc66f541394ae17a452c540d84fe3fc29a9c6cd23764d4ca04c61118f150063e993610bd216cc6f55361869e29029afc5ed14454d6e2c680e90b754d460a085faa60322dc4b28379100235961268d64a5330ea41788378a5272904934c5e31489496e2f78a22a4a72aac7e785dd1472479c54e51ef91723c2a8f3c58d218146ee339807c9c6f0ea465144278652109c3988f9f1c6e050c8a7c30107920e64377914e9c6f0ca42138f9f0e661cc436386cd1c6d41660b8862c9de70fdc53e4e3782861c0471b8ac915a62b5c528875d1de646dc892914f0dde14148dd9059080e3bda779ca7b17922e7457b4e3782863bcc8db9125229e1bbc282850723760e644be9059080e0c1c71b514fa19a17fc3e685990b1a164c1cc826b26bd449678985fd0f9a1bbc1cc50c5869e294a779cad90fa6250c5ca881f02863bcc37785050af63a2430481431e261f341cc8fb982e218ba779c5fd0c123a2640187ff231e1d7492644278d9a109a2acc7d3172e3802213c4270d8e0ca433a86730cd22df4744874d0a5214b49988559283250e22acc7810ab2182440c8b970c2243122acd0cd0bfa17e40a485990b26130c2ac90e126a13a26180806900ca479c1e3828f26320d944be933101d938069cd8800884f1b3436384271c020ca433992989c0318245698acf19d2259467b9408884f1b1c3c083290cea109c3a685290a5a43342fe85f9029216642c984c30ab24492213c6c7084e0ca438083c1051e38045648acf0c7e2b4c3aa8e8907d64ce46cc941912c613bc48e86e29d132b2431f8ad30eaa2a341c987cd0bf213bc04c86e30ba6) (ReplayFast.packedGroup 6 0x159623b863717ea2ebc5b7948111a228440f58841108a237c74984f5116a0bd4414849d08ad0c4656b8637153a0c4453386d3151a17ac51c8dd305ee258c45a8baf0b3e447c6788a7b037a4eea188c6d3151a1c3c2b2896310060faca51872b0621159638786d3151a18dc23b8bf50cc21c04188c5dd155618443d942d7994e0fec47e807b02c2486a138c2e906be20748ea843e82ff1844612413380fe1b4c0bf89e314362b245608a8d15ae18dc0998acf0e161d9c16b8a9d062229442b28a6704e237cc23a846f12b2256c4a98cf712422e5496e86e3100215048f784f28acb2b3c3cf8ac90ece18dc5468a1b13c6269c1ba86691226258c96e8cdb10021504157818b00f6213444885648f3f40b457488d08acb1c2c8018b550dca0eec48f88411af23362188cac90ece2b5c38586090622299c8998a7b06be027c8a043118b1a2b243b38ad7151a1824334891312c6310c4008aab07d624341888b9f28c2519c2fc8995029225049118783008e13dca2d4311860201a40ff927b17910b5e5648acf0ece2b0456b870b1436278c23b912f24fa388c88d85410316241c4168b71055e336a099c17f15ae01fc5608ac90c6e1824099858d0622294416b8a6705e215945cf90d70bf204c427f850500d604f40a08ef712821ddc16f826724ba4d441f58701243d1596304856485af294456b8a1b13c6269c30491d10e5a0b9403e87b105ae0e741e082ef14f62f2497b8cb725ea228c42a85c906322aac0638f00862304cc2c686090da601fc18885f9274e13fca5743118c1204cc18885658e5a4bfa188c70f23a104ce0bf8ad700fe2b0456486370da62a343c58a9d08ee0c443cf8a510266234439090108267269c4f18a1b14ce0bc41d484770db218dc453895912a635e446d8855172a22cc66c8b6f0b0615fc2c081eb104a20bc414883f11d6240444888450aca43f409985eb0c1e008424f84d2914f299c17883a908ee18dc3f5860319761994483890f10a6229c2d3831c9977286c50889a71082222417883a90db218dc4f1860903d63a4c42a88b721fa04c42fd859327251e7e0bf879e969302642ec479f8da618245468c7924a50c460bf860906221e7c3d9c7b100fa524c0358f13121a050c3e48941126e09ac9a8819326ca1bda3cfc7b105ca0b5c3d8890d1692250475b93510f3e1e840a4862f0326402a387c72d0f650b5e131897d2986250213bc9451296250c5fa891d167a2e5466d8cdf1b320abc2a08fe9093a222c45c8cbb07fa400c38782770cc505fe16b817f0b1a01fc30486d3266201f421c8f530f56006c9b193a8a91306cc9735163949a0ea453143ab8e420eac3f44669975e2fd42c6859d0c121c2c7e680270ece283c8b18a8685af01fc3698f7f0c120b5c188c7a90f5618a216bc07f02fe1824369807d05ae19a4188943c8cd319a4637940194d64d4e2f48a6c8623362ca65894517ea0c443858027195e27eca3c8a86862317a454442d7862250f46c582d7280225144a594c717ea2ebc59e94c90cc6009c6f987e90626298c52c89bb13e64d4c53042d785ca01a4139860929121f4ca098f23069231bc1fe82d712c64abc40e91d520c10b5e9698bf505ae027ca608767152d52261868d8b128a0b5ca4494cb952e2a644ff898b28f152264a28bf52912009c65789fb150e51e454454898c0a25145fa948112862e544a58b3d10de1c2c3f28a13133e2b145448a6310822114a448a0516de222443d8fbb03de0bf41bc54c1a5a616ac7114311a87a09cc6c594c1280225145fa8baf05ae531ca6487e90cc6009c33081670622147c45a85a513fe23f2a64c70b25a5531e4a18b951496293452189ef29123662a00cc250b265002a60c0650c120c041e381ff121a49d216bcbaf1afa4b4a0bfc17f0f561ea47ee417f82fe01f430482d70b1a2e7c2fc84ff0f062652a4fc8d110814d4632c9359298e004a8fec01b0cae47f216bc17f00fa1824a49806b05ae166c9a842d78c12435c03e949300d61b4ca4f94c10cb24d649e481af05ad531e3bb93c8a777207461c417f82fe1824a5f92ff8b1a01a45cf90d727764bfaa62ca410bd2290aa61c1f304c20a72a60c79f0f4218a2830c36b20c152fe36994091849475e928937301b239e27dcc185105905fe304817f0f521eac396843b02863ee4892417f8c1201fc0bf91d723a201a42c687b12776243493b94bf1245475e03f817f0da63dfa378c4ff215905fe0bf858d0b3a18243d886d3173e49dc4868f130286052413987b3297e24a401888c1127624f447289490de2253c1ac8d1329811bc62c687b305ca098c03e9493103a0f048eb8239088e06f437854c18c6e2bdc1ac8ca70e3e1f4c47e894b00b62cf43fe818b07f21a2c62085411059457e1f5839a8f63195c28393590fe64b0a11ec30122be01aa0bfc6d31cba01f430486d30f6208f40bf8f130b263092a4fc93d0bd225420bfd4930c121e2c13182e5161e527c486817f0cb207cc1838eb703ce1d4c1048ad9172552fe32c87f30025527e8db8225053a25f40f985e9127908f603e94930f660f24035823d037630e2a49c577292508f6a608235047a42aa3d9c3c705ca52fa3d8c6090da61e2c3d8879f0f662074a4f94c12986435c4868f130f921bdc135817ea987098c37b86fb0f92530a0bfc93b006223044728949129e))) (q (q (ReplayFast.packedGroup 6 0x446c3e994710bda0d242c98611146e06f4022812f025a03d40838105069e293c80889d519961ffc483896512c6341404f49d58b2618448088105020e03d43a9939b13aa45b49f88b4503ea33ec8f7896527d1446e31b894512862fd45ca8d050ffe0a4c40183eb22361d4c2c9940b27d234ce71c94b52865240e0318eaf099618dc16b807f25b21b5c304912f0fa6177ca3885ed0692164c51b81bd008a322c09780f5020e04141a78a4f2022240c66589071a0a487c4b28963013f33ec67b809f11e21a2c566833709362754a05885509ca4fc45a285a10ada07d47208d32a43f18244ef8a17100219d41f5818b08060efc21e882d05c60b74299946120ad332e5ca8b7110020ce4478490389963abc2f68a370fa60d2402281bd025e51c41a78a4f0b2618248088c8b020a041c07a89df1346285c31b875327361db43b789d5120606148b693f1168a07040fa88ab23de2ebc4378f6b14ca0eac6db82f7075a332c45a516d8b264a5ca05512f80c63abc26589df1346285c31b82d700fe4b6436b89451296250ca3c8bf5167a2e545838acd1a0a28148b6876d0ffa44bc52789032437062490bc34f197945b64a18b95293944be26587530eda1ff4897860913be285c2df85932022502c4168177031245b45a28bbd86aa28da5a2c35f037a0114645812f020a4fc44ea81f523de29945a2913f177a0824a0351ef96be1414a26516d831245b48ebc5ed146d45b61af81bd008a322c097810527e239ec1a289d503ea29941048e2384d6079a16bc063103e01fc96c86d71c46475c30491ef22da0b5c55f8a7314921d741ac8bf885af167431b82d714fa294ca438d2e85af132c50b89a313be29e452783590fa62fe44a2894d106e1db43b78baf1ed620ec65b949b05ad47be2c691e71d3e16cc07484df0329475e93193309c47018c03f92d91c461844a259447223744bc7574e2380c601fc96c8e23223645b65638abb1596292c91a8a74a237018c40f807f25b21b5c88d92a7212e2a8a88dceaf225e01fc03186d7103e425ea5586289c47018c40f807f25b21b5c711944b212e243418085931f9a17ec7808143079249d2711c063103e01fc96c86d71c46446c95390971545453e56a8a7d283629a288dc0631d5e01fc96c911b225f177c71e511b80c6388c40f807f0dae425e2c9862d0c52136ca39909b0bf540466dd93729d6f07fc2c9940b26e6475c68580170cb24f1c75b93e32701388e031881f00fe4b6436b8e23152a4a9c55185931f9a3c0485583652915388e03f806325b21b5c40f8e229fd3050c0764e239d5e177c7118e3d0fa6164c1a48f0121563f360ff81f528c23dfe48694329e0315cc3144eaf9536132c54f4e238bbe388c71ecaa909962ab2711c637128a2fd4682894b167a388c9cd868b093637a2711c5932816243431685fb1e2649dca19818f078e07fc82b86592572382a6c3cd870fe10bfe74982ff1045369e183930687df001417e81c506f20dfc1f781369ae70c1c1cc4d5983423aba68cc2bf072933d6178885299e313bc2fe4cbb909e46da5aac2e10eee188a574c25b072528863fa80810fe22fcc6c3816d247226524f6cbf51a09261e48d8906921f27b44a247b1a36e101c22145a997ea2ff42d488b482ff005c076413386be07fc120406382661ec4031817f130e1fde9dc93308f3f33d47f3417f95d2018e3d8817f159e2b243b386d3151a01fc6c580630c1238444b28cf718824e7a031c07f0da604cc3d8817f1582362c4878a67151a2a7423b8acf1592286c4f189a7102251fc52882f10f3e25944b18d7919ee215443780631bf24b742be8701093e3c2c3fb479f8ece3504a5d42779112400a0bfc07f0f6204cc36982770c1205fc55d8abd1c22259467b8611252905fe3048d8b0da628840bf858d0e821e7c3dd4a218da605fc4c3c58d24e6425a13bc7b102661b4c03f8277195628847bf427780fe1b4c3d8890f04ee288472e42778f62243c03f81331b16261c5aa8a2104ee1f4c2f4947f1bd509de3b38943172a384413b8b6f8bd227fa5aac7b1121e01fc3698a2125a5261e369898715d31ec4487807f144316349d59330930f369c53f490f995604ca031cbf5116a018c33247b1a78204ca2b2c39f06b21072188ca5b05e22912099c07f02660c442b28ac129722b5a3cfc9651af234142d945658da604cc188807f0aca4b1c3cf92651ab24a523cfd4430f62178c3cf48a782c228823cfcaa7131e280c3cf47b1930e27ec544879f8ece1ffc68c93368acb0c4409986d300fe229c7bf943d1cba164c991896325a618443b38fcc862315940998ac900fe2b0431b83110f3e299c3878dd28acb0c4403f86d30aca2a14453916c8acb0c44369856512ca35e403f88a7288618dca4245658f3e04cc3d88564914f50643d9cf5326611ec636985e32812374c52d479f862201fc369858d266201f47a9901b0875159618881330aca1b4c54386370f3e1c3e38789648f3f1b4c6e98a568e1f35e4a424565862215943698a870c6e4d84a4387d28cd346dca5042d787660b5a2b2c58d0e1e1594395931c8acb528c11e806b071e4d6c8a7807c86231b64099807f0da652fc4d389e314362b245608a8d15ae2a7431b8d73062229442b289630ffe200c3a98e3d153a2a341f585eb0bba28e455594b50c222f2490b87ab2291) (ReplayFast.packedGroup 6 0x14dc0f7905b11c221f206ec22d14f60b5c564806315a61d7431b809f00fe1b5c70380671092529ca588a670e0235044b28d791a0a198c48181e901b90b5e04f8ed700fe018c36b804506ca08b45648ad30eba18dc04f8a7b05ae2b3c381830f0796299c6a0896512ce35e467b8d491bdd0c3e5698acf0e0601141b28ac90c6e1fe46da91e7153a0c3c555857f07ba0cb45e482ed26510f76564863703d207fc331806b120e15cc2978b71296e1392187c59328321844294901127aa1d2a16bceb71c0d08b604f8ed7013e01fc03186d7045a479c74f933101d2381c6c58d051072252c95d422d813e0b5c03f80630dae0c3c6ef40dd80ce529c9fa860921ae0374182830320e5037686b8067294e0f741968333045a03740b590730bfa196437781e69093019ca5383dd00ca0c040a18849047a449415f826b0c2618548bf430f86ca011475b8e071b160c3c8119477204615cc1e58eb7008a139421685310e021fbc74a8f011c5a1664a1293bd1cf110b627b84fb098d0c3e3fc8701061e07fc8e98e94861f4e6c196830f0602509421684ef12c624748588f2e9d2b07a40ff866300d6241c2b98b7109ca51c474a944a9c0f2bfc03e8e070ff13ade1b280e303723762703d09520461fbc6fac573291934ce3fc92e501c62bfa16bc09f00fe018c16b86d699972b1c53c8a37159a135e1ae947a85af0b5c308937926610b5e2c986110bf650641f182d70b6a135c481c5930c2240442fd9419281613fc81194a70e6e2bfc3c18141066607d492845b5a3ae2a6a16bc5930c2217eca0c82d7061e135e9cd84ef09ae42c44908967100210b41f590b31852050c5a744d794ee51949688e00861f2b1c53c8acd06a651ea16bc3650b26184480885fb283213fc8118eb70f064b9204fc2d700c601fc96c86d7013e2afc55d875d061e2a8c26b8bf90bbe179c54a8a3123ce4e3226bc09f00fe018c36b92d905ae0c3c5518ac315762afc3ae89d31416265c30484d71492332c518835b0fa625144a58943175e35245ca92a70b1a17ec78d85b500fa1c043f389030fd1332e0de86091546177c5a28a9489af027c03f80630dae4b6416b830f1546135c2f38a3089af479c953430f95762afc3ae830f0ffe2fe44b28cfb106e4e3430884d724f21c3ea458a94861f18442c985bf15862aec55f875d13a6282c4cb830f14921c3c518835b0fa625144a58943175e2ff46a48b3d172a3d5c400818b05de43ac703882d1996437c54a8701173e01f47a74ccb8eba20040c5835b05de384c8758d03105a07c486f887d0e36386a387ca490b7e274c505836b037a0114097812d271a031c08382ef0fa63be44a1839d172a2c1c40090eb1f260fac416843d0a660b747ed430f8c22135c54a830f12ca33ec41b91d929150c3e55d8abf0eba20041f5830f27da0d7c3088593077e3f345e7890d1fd20cd2187c80103160fac1af85bf13a6282c0de8045025a4fb408390eb077e2f3c416830f0a663f6a04fc2d700c601fc96c86d7013e2b1c56587150e1e332c6998a4b1bea292c5658ac70e2a25144a18baf172a1fa46f987ff1f22200c1ce8a610ea60fac71c8de906d606f4022812f025a10f49f882dd1c3e435a699c07f00c60b5c04f86d725b22b2c56387150e1e332c5528d331bd328cc2f38aa49a67479c9304ccb8c22332c5258df515962b1c4a28943175e2e546f987ff1f22200c530875321ae0fac6994ccb8c222b1c1af84d7152e17b451981bd1bd244bc3ff470f8c121c3c552944b0bce332c519470f95962b1c38a870f0fa60d24862834f149543162df8609158e135c54b85ed146606f4022812d020e37a4862912f92ce352488dc79121bb156c31550c593ae283c875880115f60fac0c58a61105a0efc2998afd061e44026f4c045037a04b408387531bd24e6a26bd11b09ad37a62c99011037a0114097812d01c645b42c993f103ea19648f794108e1f16fc5658ac70e2a266c4eb8a0f128a252c4a18baf1a922e5458387e70fd2437c48187650ffa1c3c416921b1495240e0b387930f22200413f8f790a364372387c35f15962b1c38a8945175e1fa41ce894b1a92437c2c985bf0c12275c507939b0eca49dc41694190bf605dc27f910109ae2a5c18785ed14650c3e16e81bd008a04bc21e840725cd027e16b806300fe4b6436b809f12061f4c1878e3d25ae179c2c68a3b21824312187c611061e28ec2f6835b153e1c3c529430f8c220d2456a875d0c6e0c3a481cad512962cf460a849b271e38f42ef8903153d332e0de8b458c56137c998470fa236479c26b8a3b0bce38f2187c1bd008a04bc09680b3020e0d3c529870f12ca259c6bc8cf71a92341460a8c0f09360824187470f8b262bec6f48a69096212b40208fcd1fb619a61099218861f0d7c0de8045025e1394071855b0ae61e5c03582cb0265027e31b82d700c601fc96c86d70996027c18789030fa619a438787fe8cd30d2466586110c2a38f42f38a37037a4562187c4cb0c6e182448187d31996446c5a28e3d0b8617042f3868b146e244c8f38baf116a293c17682f1061e36ac53292db07d619a288dc4892661332e1a4858d27362e7c2fc84ff168a38f42f38a37037a0114921812c968b135c4eac34f149d135e2c6901124f64cc47e684d6920718dca43409f899618dc16b806300fe4b6436b8eaf1206)) (q (ReplayFast.packedGroup 6 0x14d482d883991c2226a270c09f09b6205418786091bbe164c20644db861e013c031807f089613846da8ad3159e2b243ae84db1bbd14de4648d9889b729eca0c84db09de299c85894751a811386031804f15a6112c18780dd14a2027c03f86d700fa2b3c3818ac90eba18dc4f189a726622a7427088150ff60f5c1e285730a62299c27782f12162247c490891d1af2215475d8967125e2db42c18f7b0ffe20043c881eb104a2c42270ca3926622a740688ac90eba29ec1ab84e114ce0bc41cf92df1a8113865678ac90eba37bc2c9861128fa136e38185932832184427785fb2162052448e81bf125e446a226c98d0fe9112e0278ac900c62b4c3ae80dd061e027c03f86d709b61c0457f87370896377c74f933120ce3c6c06f84e108fe29ec5cf8941107218246a0880714ce0fac49b444b8db229442c986111e262d6c5338a7b073e114a027c30f01ba018c03f844d0e02013c4eb8ac7149628cc1ad87d3128a252c4a18bf5123a35245ca844b1b164e6c562866120121e4c8588ce9100214646008f7920b622e4588444b813e013c031844d00fe1b5c06e830f15fe292c519835b0fa625145fa87010bda2a5c2c68e9f2662419c7fe817302de037c23f8e9521e624a2027c06300fe1b5c04f80dd061e13242268849273634143808ccb009e1f4c697835b144e20542258e551bbd112e3089096809f18dc4a2894b12862dfc5fa8d49167a2c1c0288049009e014c5b691130f261e44a488c15181e07ac15185370ac6112c47488ef11aa208c426889d094e0bd4168835307ea34f2665cccb0b6a205472ace9f26622c0ca164d059e022e2e74f93311e3648e2424c06300fe1b5c04f80dd061e11343808aff02a621242648d0516fe1f4c697835b144e2d6c40a86111ede377a5bfc75d128a252c5fa8d49167a2e2c5b691131e6e1e4460a81ed0a322dfa682c637146e0d6c3e9894517ea34149988f629093293c51185ed14864cc483384e1147e21241ae87d296ff14dc5bf48279cea28ca226c30f01ba027c03f806300fa136c6c5939b1d96275c4cd8ac7149628cc562835b0e061f4c5a1900919ca2fe44a288270a3214e40f5891d0afa42c445a905b089a0bd472a4ecba6623c047658f4f902a1fc2780d35f14853b2e765835b0bda29b4a3d8a989d97289c59f8a349ceb17b454b44db861e01f426d8defa662377a26dc07d061e027c03f80630dae164c6f7929d09fe52342ff84db1fda175a6f7c07f00c61b5c187807d0b26502c6fa8611276a17ec9e894ab0c550c3e04f807f00c61b5c1ee830e9aef0af40ee821a99ab397c73a4827928a250c48e8b95216233a42778cd487bb0dac0228815037a18b47728615217d0c3e03183dd15a60c3c567870315924e6c03f86d7008a20e45e48d9887bb018c03f86d7099203741878d8b1aee4e6c1ee8a7514962b141ac87031e010f7603f80630dae209c06e830f1aee4e6c022809f1bde1c0c53b8a4d1a5e25144a5894317ea2cf45ca83dd1a8215cc8d88a62904f018c03f86d7099203741878d8b1aee4e6c41387011d9629d45258ac506b23c065a187d320122fe44a285190a7224742b186e311d2237c82d4ecb8e02018c06e830f1bde35de5638a79149e2b3459fc35928f50c3e06e809f00fe018c36b830f15922b4c5288a7b1aee2cfa229c75d0c6e29444f189a714ce0fc41788d4112ca258c4518cf710aa21bc6078c1508a64d241bc80af03960aa441788911f7643d26bbc75d1aee1c043f78aff131a06e453386330ab636b26bbc75d0c6e01f46fa933123622a7453382f11a82259467b8855182a15fc24d92eb15552cfe1878a7b00c62b4c564875d00fe1b5c022809f104e1c0457f8737167e299c6a0883992ca259c6bc8cf71a9220e259fc1b9028644940ba86130c2a035c77b826907321f3418385ff0a0e0212413c7f9013d0c3e413830f073a037404f8b3f0e022bfc4c68c051bde35da59fc07f00c61b5c413830f073a037404f807d1bea46c49988b3f1aef283c4eb8a7514962a5c9ff8a6106b20bc43e98ef9128a250c0698bfd10de2e546bb8d40967f4b2c3ae8637128a252c4a18bf51a922cf45ca8b0717163cdc6078c1509364bac57d8a55147a296ca5984a307ee2cfc90b4827861e037404f807f00c61b5c5638a79149e18dc1ac87d3128a250c41b8bf510de2e5468288269d8f13fc8d84827904e1fbc57f898d0372299431686092839209e53c839d1bea46c4532822d07e20bc4a0e837b0f921824765430f81ba027c03f80630dae0c3c16b81b90ff21c044138def1d2b29d452593ff14c20d641cf82f10fa63be44a280c710de3b1c0ba4def80fe018c36b804501ba21249654c0581ca3a7a5b8ca431207177c52248498eba25144a58bf51a922cf441cc7910ab60f72413c1b900ca01140a1912502ea184430a80e50fea188485f83490fa625144a58bf5167a512c1eec6370eba3414602430f942e277c53c8a4f06b21f4c4a2894317fa21bc5ca82d702a61fe41878a6507e20e7c1788d41283a2f4c1bd88270c1204c45cf8a9a861f06e40328143224a05d430880e528e10b5e57f87f8845b0fc41cf82f12601037604f8ed700c60c341168ad305ae28e406e8acf0e0629ec564875d0c6e2f241a88d9912ca258c4b389691af233dc48e8d491076198433192dd1c261b8c3c885192066) (ReplayFast.packedGroup 6 0x413c9d3507f949e41fc9da8a4ca7a32b14563939b27694f1e54b8a9b153243149dac70522654e9e9da93a71336275c5078a4b273e28ca9dfd1191522296c4c78a03139629bc522920707da4c147578a2ca76b4ef49da539f87e24e7a9ded35906a2288a9dad119276a296451e93b9a1da28929dad207274e0fb42bf93b519a622ac5fe8f67194a29329daca2312ee26cc4f58a351247248c65b53a7931627fc4e38a4327de28ac07d931ca43f192c90f53819ece258a9bcc64b0e4e4dce33d867d269e08040fb917ca67f4d3c33d521f8406435c5b04fb9a7e641dc37e4eaf86e21f62491c63f10a907461b88c9c8183063c06081d1175a164c2e9849b15862b2c534818f16ea232653e8ad524f64efc60a41d1831e2eb40608a9f155a15fc5658ac30c6e29a40c781d1229e258c72f8b9b14a507465569373267d03060c78bad26f24d942c993a70182265c55d8abf14162a5453983a524f24e74a1091331a821814301870113c21c1438e896321ae49dc90f8e1b10de4f6449185fb11220a7c09881d081834de463c93790b7e4d940608ac714ea1c548718953172a22cc9ff8ac7141e275c74488c91ef62f4c7dc40c1a6f2164c2ea80f526ca063c75784cb1346277c50b8a7901824e0451b931d1896293a98ec2f706964c729c0ca1713be268c9cf8bd7149d39f640d8e7ca6f34de45dac81b031e2ed29bcd37927022a8c2bf8abb14be29cc1d29365157e282c4cb9279273a2004899942112ca258c38d871d0c0a21bc9d5c8311c3621b444893a999f60bdc6db885506f23bfc0e9820f227d4e069b29381274f48745305381a702063c8275381a6ca4e045638a75154a28cc38a83a50fd2256467d8cd2a73f0e94178930499a70bdc1a88cd2a727132c9505381a6ca38f431b937926ca063c5cd857f223221544ac86d70e2a29e451b90ed149d4de69b2826c837f06440df5373902e424a9b2c8171b194d6e31b88ab115e33ec45a8b3d12ca16142c394b3182236c459d535986960d345134f459e1a3d141bd533794de178451353299d5e2a52991cfed0ba94c7e42a8cb6a63b32dc983ccfb19a14c161ab80d11e8f3d1c65b52ff85ee22d445590d8a5eb0d2c5d152eb8afe4b7679892cb9cbe258a8e1c0b502d603b26c6c18f0fad32360b681711b1a17f42a2862e87cb1fd464b9022831f013c0c791c3101a1fd43f8829b029a41641ef414d8fea32341eb8b4b0a5a0f940a65209873e2d9a8e1c18f009e261640687f50fe2408c294852d07ca26127a8c80b2385063e7a888f124123d44998818f1ea601f4297931f27514a9e2f08a32a52f39ac4004f519ea2013c36a929718f22a9294bcf51152e013c36a916ca4473f6c00892a49ea3013c3659223031e3d44911418187da06027a8c58d26623d447a98f1ea437486c542527d8586086a93dc75d15a949e63ae8abea4e7022c9eb4d679ace292264ac64f192949860099304a4bb18a4929c545244b14942bd4c8f8606323a911d223009e1b5463c5223a4462a7c556804f0bba1b545475223a4462a54551804f0daa17745425223a412013c36a84cb15522a6c2ee8a8aa43f019c03484ff1d3a05327c0cf810fcd4876a148a64a437177455152098da2013a8f7c1d5007d47662ee8a56a3af07a45a851d3953e29b452c8a99152a43143859132a38f0ff452c517f8ece2a9a8b6c5dd150d446e3b38a88a18b1d9c54c50b384020a72678c2f10f8e212c42c8921265a37d40988cf0861f034c187500d81fa0334806509b85ee0e9487183ed24393ad675a8aaaa12f0814340507394da28fc6818a26a07f1544285503386a629da7f4cf170bf60a5c7e6c16d00d538a61268e28911f107420f82a102f2223a7b1c03d0ba93d0628f94989e03292431b8a4a9d9721cc0d54e9da2e617e274acf9f0dd604f42fe4e55837218aa724c0bb0bf538a609883809c0f0d7c74e4df58c7e38a26f7c627217d34f66378f5c9a0b42fc665c193033a04b25bfc99714162afc52f8f2714e52d6e2fd909b0c5520e641c82d0968b48942ea49238022004c81f8922967f0d7c0fa833496130d7c7a0418f973e3d440c78b44935b0b8c21e499594ca438c53c498580ce05324a0c64b26b1232653a8a61074a2322478d1bb2661232617b837a909306ec317470f86d6111236bd2070fd1138613184e08187195c28380c289c31bdc3e5839a89b716644d644d7820a00f2225d251020a17521eecb3d1a921d8447882a30f250c3e0668b0881bb05ec0d5409f9606392203fd3bd1329018e4b28cfb21b1013e04f807f00c61b5c0278ac115762afc3ae89d31416037455e830f14620f74524835b0fa62fe44a58943167a2e5466f8b131b3215040c582af105a171c177903a87bb3b5c26b8a72861f0f74539830f167e2922187c3dd23ce2a54187896519f620dc8ec430f997229ca06ecabb157e1d7406e8a49089628c41ad87d312862e541878a73102a136c22693ec89b7205403e8df524110c3e55d8abf0eba0c3a225cabf15760374524875d07ba29cc6978943172a0c3e6a08a5f061e2bfc39b898d0286449430490bc861f01f46fa91b281bb381c75b94b10e1d013e225830f01ba2e2c031804f15a6112c567870315921d7406e8a5100fe2a7426d841509c226148e38e111a4611e44b2896312ce0a8c6bc891d1a9240b4858879105a2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa49be8a111bae4c043018e6b1e161004142827b10d23b8a1d3c0bd153a299c1788aab0afe21544b2885312a62b244f18a1b134e2b3c1d487e9142236646eb87130e2239aa0a6c22d017a299c1d38815029a1fc21d3c2f115562a742bf8ad70752214c4838953074e2b4c38a86610b561fb21d3ca9d155620742ee8a8d2466377a116c0bd1592063c186822d074e18dc31f8ac1159e1d8478b90d71b4a3fa40fb924e874f08b405e8a7b14ce2aac54e857f15920e9c560926b15a6397c3ae89631a810e9e11680bd14f62aac54e857f15920e9c1f78452898f06cc316445395a6299c1cf830d08a50fbe5698a6715921c0c1f88cf0874f20442ee9093151908b605e8ac907de18fc56786371582190c3208a6715ae29ec5558a9d0afe063c2ee8ddf151a08b45698941098e054c069860519523e7c4ac88f3114616bc87d83a6928318dc56082730e3a0b3c7ac895b1a9201143cc855b0c5613b40dc848b00d5131e56b839f05e2278c4d384c70c06329c4ac8953114633ec4598bc1128233425e0c87b178220a24a0c86b111a3bfc87e44c7873e0bc44f18a1b134e37f44188841113e21b44448b07116643f477f8cd0845b02f456483ef0c7e2b3c31b8ac10c86190431a8ad714ce29ec1cf82f1153a278c50d89a70e4e131c11688a31282180c3028dfc92830fc4a108d652355131e39380bd14ce063c54e8a1b134e278c9cf8a39128209cc8fe84c726f22c362bc8b0c9bfb2104422882310f62f0606681f106390fbe05e8a6715ae29ec1cf82f115562a742bf8ac91436269c0c788530f8e212c4a9889f10b22cf46528a390fd22f0465485230b5a177418c831d151a0d240f4828510622114022886d10f6091c1f7820903e21c54569868f0af237f2983c75d19a94c1638c81ed16d94c0e56b8c8d15814bde1fe93a8a58b0ecc98243778e0a0dda84fcf59213d46ae18691aa82a3005c0a84ead901a3ab2594c2ef1651352e2ca8d4a9dc30c247704b1b860e2c6a944c78b251149261a080ff01fa49227fcc0971ff1003601b800ca11b025484651ab85e24b120a8d1ab02a124d60138934a0a300948284ee18f963b826ffc4071bfd4b8e1809302a55b0c1c9c34197832e4b8a82bc01520ad46b613591ac8c4718943114b1b84d62c6a800c3012001082e321820a96ab18945aa4e958c2a3a52579d2ef15e545e60d09178a5170c1c95650db85e2436a668c2ef19a140463e6901082670b8c09952898d0a4e6a90fc2f1279548261819288a2c319248b0516f8c9e45ba8bac58d0bfd10be2178c229ee720547b94e3b8cb238ea895c41527793a0e2898e82a20f0c3497b507f8fa24c4a82dc08d22e940c6289905a9f9319247e44971902a25c2768c38727f53a6622d90309b1b0dac8834cfd8126025421247618e5e3b42105c76104161a324a0c727128133d605290fc991b192c3979372817b02f44068d8c96b70fc46a08e9926592c7e3e4859916c1196e3f78b1f204511a6234865a930b2a445368cd314550c2e294874a83c726143fa87f1053605346d28c8d07bd076640587d681830c6467a889e817b063c3ee836703c6164c2ea80f50182063c3eb88170fba2eb42e98cfd0c9631e43e780bd0616076433f84d516b533f61a4837119fa29a45658a7d14a64e9451d9209229d33f688c8cfd14aa28f45328a630e0a35d267ed39b19fa2bec83f930712c933f61fe92af19fa39ea854cbb50406092c12382dd04354036294867a99af0d8c3ee4cc38b0e335a5dac1fd2151078e5da81e299472a5c5218a9b238e28ac3ae8cc313f92ca6068834d1651248e3ae83fd1002258c4378baf12ca0ea465186050c064c720f1c18f1736078a410d28b151d078e0f18aad26ca29f45348a53073e0bc454f857f1596279c1f6834b201a453c4b289691146215441d8d7f208e20820f1c0c112464d940c7912b14c2296452d929b243e29541fb8a650eba20044b18baf195224744b28cf7137627cc4bf81e314c6180c3828dfb1ece18fc37283b505f60be470d88411122208c80184a317d144ae0c780c112464d948958a7514da29bc761857f05ee2bec4b18f67243e29da895c18f0182248c9b2912b243f2f5c90f512ba78e4f4489592a126761d74899512ba736350489989650e020bdc42a86351ffd403e1f883a5118e25644b2841d21c620041658701201d248e9b280c12232248c895897f13e629844dd929b14aa28f41fb93a6a257481c8958a7514f229b44c189f714de28fc761857f07fa2bec651896512c618143018baf10de4c767ab93ab1be544ae903864b031e4c74895898f1552280c4e58a450eba0fb41a59133196e1c04451867d03d243d298ed2070c9644644cd89d7141e2a5c525939f27fe0d2c519931d196e0dc407a88a321ea0c640f480c70cfa04a40dc8f9ea257192c88c818f270215fc9da8a4f12f626dc4f7875d1a8244cca1089650e021c6c38e860510aa19f486b88410c82190c0fb912b12754ed69c0857f2232063c2f083f1209e25de4bb89b313d64e9e1a58cb719f621540069082a703481c4c589ff138e290c9f78a9b0eba328c1a58cb72266148c451871d27c9248e88c938112fe27cc53089bb2536295451e8a6307ee0d2c4915381a2324d949d38a7514da29bc7618a770afe4e0457d53a7a6ca4f449d38aa922fe4ed455353a7831e) (ReplayFast.packedGroup 6 0x80c5da8cd58496091c15b821a9947298473293e68fdb3bfc6db443186ce173a0a6c14d04622a7455589a714362b24533857f0c2a184c77b804f08621fb431b863f15822b3c7b98ad71946248c5694ca3903a0b8439387770f6d1fb602782f1155615fc56489e31436182472f8eb510a6244c4b1891f12b2241c3f68bbb15821d04569875d182a52cc40484a31e1622e46519067159d328e858870d09e51fb630a86131dee15fc3048ad70fda4c1c56947ed875215fc72f85dd151a258c48989e31436269c40e82e10af2371c3df87530eee1c044048acf0fda1b943018605049e52cc7354431846205340278a67153a2aac2bf8ac90c1210c431b863f0c82190c5608acf19461f8c397930301861fc4716862109d6011495e4ca394f60fc41cf82f113c6286c4d38ad72242447c79885230c0a25944b188a3175e21bc7868dfc88634b7453d4231829a182430a861308621f0c1188a5b14c229648bd86370c7e19043218ca3103617741f78a569947297c53189c514d229644f9897f137629542298a650eba1ffc4b2896311462ebc4bb49c5901a3a124bbc3b315ee32a46538f570a4637f2229c45312ed08c630986090462271454b8aa50fbe45b24e2cd650c6a0c3431b863f19461f7c4e28c7526820ea43658e7d183e1e8c3ae87ff12c62ebc3f48701267e510263ac63724352716678921b0d864de43d147df90360fbe1b687de84631f0c3098609061a08c440687f50fe20e7414d8da507be05c41f789c5152e29d4a0e8965114632945198dc52415271640687c30c6e18fc4e28c7524150fbe1f780811b1531d6406901318ea1cbc6e287a298eb49e4539880512ca228c6e28e66938b4a7c3978a9484631f0c30986150c123744118899b141e440453a8acb053e4ffc88f91211006180c3028963175e21bc78692991c3622440e942318c1237443e186350c6e18fc118897724361b2c9a0941d12c62ebc4b288a3061a0ea469886d70e0219f40f485ad063925de90d86c326f24cf2118c6091ba20c341f087c30f8218d43098615046250744b289630daa228c5d7886f12ee189431089c518ea29f41cf8ca514760dc48ac4c75861a0ea436b87010cf619f42459015090207a410081f709d60c74035803b018e05040ba49c58c86190431b87c3061a2b0c9ce8a0b13a6265c55f89c50752284478686031bf925de36a830d1b8a0ff44bb93bf155925de94185e112ee289a118c63f0c6a205c36787e118ea08c4380872715a2448453b4231902e1b3c3f085790f7e08c433e4c75869218dc3e18ac314e6282c4cb900f19f6202e006906c88a71c9c63a4431829a18242298a97154a29842bf8e5f12c6202c40d8cd508622b2a66aca97154a15fc66a8cf1254d335653083a905e2214c4a98e5f12c6283c4cd89d7158e37cc66a87eb14223d5c40185230ec639aa405cf3114e9114e0a686130c2a18242298a5b253645ec693880a886346bc21890789a4f4a6c4218a650eba1ffc620c96516570bbc42a480b94b20c34405880d0fe21fd414d83df02e24764380880d202618cc532855b0eba349a405d1d9061a2cac532875d0ffe202c4b24b2b94aa29a41868c750e022bdc4ac880ba2322152229c14d0c261824229880d0fe21fd4405843187ae14b431984310fb5202e40687f10fea0a6c1ce830d1b4a0f7c0b881731016482c59582f1188215fc9508a6f0eba20144b29143114632945164c4185e222d44b1914307fa307c3ae8808965729b45488a9b07e21d74404896519f633dc5958c4114fd2cae8a18984901720343fa830d0fe20a6c1ef817102a60e7438082f107de1ca44059013165629bc5408aa322fe0fc423b88091c5e2592595c57f116a258c2ee8a6b22362012405c2f114da2a444c589c7152a43141f8880912ca228c67d885506962cac2c285871015114e178814d0c261854304830d08a6328c7718aad0afe22d44b1884324f64ebc4044ee3861a1854309860908a6328c40d8ee31e8a2eb47f48dc521f61b2c55150fb8afe17749838a8a9fd33d1436586d518ca2a8a7a2c2f12726214c45a895312c634c45088df311a2180c38a89df1346285ca524ee39086114a651ca9110864ca43658e7d194533c63688e7c88a70bc46e884531406263c4e58a6f155a447c1f8839f0c061814798896512c6228c42a8baf10de160c2c085a71e1a0de418e8845038a20a2229c57f05e20c342298853116a254c4b185dd0dae500c3808ee319e231d640b86cf0af231d2771cf3114d5399e5398ca51461063e16f818e9ba30bc453689ff13162a7c1cf911f07e24484798852312c62ebc4378f449acb4ddc72d8d8a9783004400a8bc099e34b2ca0e4cd180220054009893c9783004c4a8480b869643d418c81eb1ccd114e53e92eb15590fbe4058d94874f1b44757422d86e237420c7c6d10f6d053605e818f159208b40a683a715a6299c31b8ac10c7e3dcc56b8aab153a15fc50d89a712450e9e31b8ac10c7e2b3c40e8aab153a178451c923326f1053611680bd029a2b045dd80bd029a2b0453382f115562a742bf8ac915ae0ea442987c710aa254c44f8859074e114c32587e90e020fba4a0c2e304023632229c30d25810e9e05e8a9d14ce0bc4555857f0f8e2164429889f12a621540a68ac115920e9c325872707df259453383a905e2278c50d89a7061a)) (q (ReplayFast.packedGroup 6 0x3ac449b41dba54224a413681db1f6e3194402493d808e092a49dd2a70cf614a40354929a436076a402c8051549138617790d4898728cc51b84cb1461124686b890d0c9650dc80985fc88d324fc70c43e9803a1244700918f28ca4af469b401d955a2b2c5478a7d164a2b42006c93b12a2252449e801d118200c44948957129e23943ae84a10afe0fdc651800d1b51076e27092a107d209b49a0900b256e4af496d839d121a3cec6d581db2412130a0edc301121a17ec2fc8143284e1f3c0ed8468a01709b49a0900b0f921f342cc859b286609ac8658eb108221bfc8d685f71a31432e2cd85990f9224dc71c8e0b0bee1d4c1ce94370e021fa44a98b9510023cee926918f07ee3cea805cf21121a3d1686b9432938b271453a4f3b899629ca248c96512c633dc5d78e1926d6329c9b643e989221384486910f0f920fa41f584c3082207dc95c4daba73620044b2896319ee2ebc70c936b127f2bdc9b644c38b3215f48e6893f127a00744ab92891b550fa6887859909861f3448684910f02138495090cb2016050c2fb83e90726097c132806b002615a49cc43e98b321f247a283e925e641140348f3a9e8b1f343e48f44a01717f4805839b269e09940eb8013213a13dc3a6510f892243cc9b1890d21961934a3486cb254d432e49f893d1252255c4a78b258942443a248c64b121a435c8658491028617dc7cf94368923432c3e68f4d21ae124432584e10bfa14142bd8b2508224ac468c8f9f02e218aa965c973083d2c96325839b0dde2c92865d0d7121a192c93b85fb1e2643cc61f83910e66432a953c67f053219ea270d2a1029213841369341254e362c9cd92bd25b60e74486944f0bf6383427d857d0f9a019c04183950732075c1f59427100225946bc885505de359a95ec95912a633dc5ca92711c314aae0a492bd289d4a9e270808b01121e1c8068e3d0292243495585fb22f226143e691ad07313d7e0c9808b25563d7c315500d9c7a05244868937010538f6044808b1c79138627086cb0292513c2fd8e0d269e1f2480644e1811602243c381491e9a4a9c0d781931f3e138403552bd8c56149470652a781163d348f852a1901a1fd43f891b10a5a18a289cca4b14a644e4524529b80ce01943a85283858a1bfa862d0c5152d2c664cf89db14262c62935c99713a6282c58c524fa32e0e4a919ca5305de294c51d8d03869a340a90dc36d0b9d482e368904ea1e7193c8794d199a320e628fec5d50ba6041425692ed21e6367a67cc80119f2336a8e9c70b149946be16f82489e430c1c7904b4d969a52a28d5c3b316cd446e2c9911b0ba945fe17792c4a2f7126c877516d868239ec61651598b460c628a1c6cb06ce33c288fcea105d5446e7f685faa21f0fdc87751018d162aea87dc4e908be4422877d34719bd32f61a58cbc81e705cc0794807900e49344038e1128c9414615d8248a08b0a6c1f450158a5e1262226c44d0fe1347e3258d1f202617fa60bcc170fd5403e28292ef0bfd3d368078f4ca027050c7cf4f4d8c961cc427f8f4d25de5102807c7310de13fa617d8828900f4e6c40349f186ce27c27c8c06700ca1d327b9c64b060207f47114f5180ca08145904dab894236ac9954f4d8c961cc427f8d1e9e8b1b2c1b390a68cdb0c041e490ab065e0814071806a847b192c18081fd04d619b4399873104793b8e1e58c2917721d0c3a28143047a2f14800826528713a16340807d0cf939ae805826e87e70fcc16684229ccf128ca35480b85de0d2c4058ca29ccb1fd464b91b09cbf0bbc1fb834b2491396616687929ca71b548274e3d8a0e4b0a717c5070dfd371640187ff07d61d4c71c4ca385de0fdc1a5931e98b3195c87749858a0e09ac04148059c7a2a8a229ca43148a063c40d85dd07de29020c7c0bd0c2a063c51e8a5914aa114c52d85dd14ae1b242f08a2506d23164312915888a702f452c8a6114b6182452f84531ea220343f88a650fea1c043ae902307ee4474297852d1ab6295c24d910e88a7298452d8a69243a47643678804831f114c218818e900b205c673418f88a602f4304818f152e2a9453a857f100a2b2c40690951b163742402ca97157602f4552857f0c2a184c8808a0f1336275c304911f2242180c30287010e2a1c2c3908841158e2b149a880c3010a028482a8ca2831f114c05e8609100a063c7a8880d0fe242543808d8b27360ff44c28809139629bc5518aa9154e259417b8d7919ee39dc6918b6d1c260b3c82849858afe0ff47328808831f02f430986150c1226145378aad154647dc8908e3d0e021c2c40b8aa70eee063a4c2c0bd100a18242bf89850f8618dc5398ac31416265c1d2911f22420fc479886030c0a25944b18baf10de3c34420886711124bda4e2d3d314e5261640280bd0c1238b2402c0bd0c1229b45488a9507e220147a8880d153642547c88d5b12ca128467d8a7f1b8a2612402c0bd0c2a184c5e08a6d0c122a7c8e993292242205c3bb8701031d114e05e86130c2a18244bd89ef1496290c51f8f07053e0fc471787c30c6e18fc3218f01149a27142298a53149e3b741d2911f2242201438e86030c0a258c420886f11123d32717c0bd148a18245218e2d8afe374617b8e589acb080c366867f176a429c24090449a4f0fc454e857f1592286c4d382f70bc2492451c8349008a33c47298ac099e3) (ReplayFast.packedGroup 6 0x1e1e00680bd0de21af47af879e8de3003495080bd0f3e09ac18387870b2637bc0a48399073a3b843a98f131382322437883c8938300346f78193033a0fac7af87dd06922702687cbaf1b9d270610a8d6103ce4a140f4880112ca258c4518baf0fd2343c4e04f13801a1e7c6f781930b26006c00b81e51d2a19f433d81d50c5613543544ee184d60c1c3cf8def02920e640c9859300361a8c35291ad097e07546488e3d89aa18aa3cfd00d0f3d1e1e77080bd801a1afc950800d1c1a02f47898e3d1bde24343c38c410e66141c00a877f136138f60068e0d1c7a3f9c0414f458d421ee248ac06712293a762828e9c9dc30c1c5a3800c9d3b1df45af4e1984be0e62706c5990b3631026f7c49518122b943524dab858e1e126d4c7570e0618e4695c6e328ea2002620c03f00821aa260fc5f90bf6052424a846100812bc625c8af095e712f42e949858ca619547b1497d85de29223c3c90d201a417c00a801300821e1a49fc6a90d460b143c249298d7e085c354479f9c721dfc0094787a41e2d022a6ca9b0eae2a6226dc6a504320774a31919e89571ab45a081dd28c5125635491030d45063e35f84bf0086063a248c4af0902136a0f2c649097e07945b0442d8aa2153435143ef8d4a155435443e99dc21f3a0f2d1ef0d51063e25f803f0d5103ce21692c8817b01a4789400d801a02f4308918b18f102f60068611017a4a842c985d50ba603cc0c784ad07d21e7c02083070f9e07949238e5302150fa62c98f211efd063ea04800c81e7164c308940923fa446a006c7d1031e03cc40d83ef001908c62618a3a81e700348c580f2821f18fc37240f381e62f5c00640f3801a08c424a80f3001a1244942893f259210b41d99137149d03ce494800d0d9208c424a84ab130a104408782bf0f0e0fa4184814b12fa03cc06249858c2a064c95544ab84620fac494800d092a4a1432584ab058e0afc95886ff0e023e7c28381430f0e17ec3048c751a3225f418380848f0f022404692e103ee4382255cf4d0c9608c41f58929001a12549428411011618540a48e3d0f0e12ac38087331d3a513c8bc91250f9a1bbc0fb839d03ce08243f4895912a633ec5ca88011dba420c76144ab8c2a261224ac04506e2332c208808d095510b69e98a74846308c40068c1f092209b4402857f085a362c24a8a7d14a63104938442d8462307c006849104da24fc1ce8805085a09a457986091c1625f4744943312c62c3c5d787010bc2114c51d4af3801a307c248890d046224fc1ce8af2927f2014136893f09863cec5948a4f24da292a60fc42d01120234255800c95e7382c7a244ab8daa011475783711bde42ea216c00d0daa003457984910462307c3c0842d20ae184c2b6890d095650cc1838d2b072a51743154d2ba3f218aa49fca7d07ee24fa255c56d09564c249cc442d811618540a4890d021a068c3eb86270bfa38344a3842c983f00345798491046236a482b86130a0a243469594331c1624dc60f90ac9a57184c86b4af39ca60032248c80d0fea0f3c8d88573032908c66958929001a1b241188089021e12441f4859b0612052c06280f31a310fa61f4864d0c9e02121f4c089011a0fa4042821303ee4a2a1f4c4810cf64a9c38094690e9a18242878e8907d2258c5d787e90fce059c229898b13fe29b41da88fc88a74cdc57b8452892309a424892e115e6347e613808495e7141c68f4491860e45bc71c4231801a34ac49486c9092236ac1188613121a402c5798fb703ee3e4470c867f1bee122c6d3806aa017193432780869f6f365c5794e199f224112579caf30902021a6d5c6c90c2a0524486810d03461f5c3138e0d289e122c216c42d09c512466d482310c2612426d4c615201934ae695800c984f0c2461344918a0a12426b3c75d198934ae36480451d5e0dc46958089217e18944868111254934ae175821b03ee37dc5d5824a99130f241c185290bf931d61ce8c659912200a60fc14320892f062ee8a44930b0524486944f1c1a17ec4c287c90ded2c96a3283f724bd28a62f58a3a92af0a64103494f81120234160910307360e4c122814325e50036361800c927f2ab454f8a530f472ca451d46c3902e34aa229ca230bc229121f4ca7d07ee4c6a118d0ff221a47dc5e0908521da3c1a0edc6c316e900363e8800d031f08c40c78bff08a5007652f8a6114ca132c534400d83b6184c30a800d10362c0c00e905704da101c9a0880507d212562f084c287d3206c73e836f037a42fc11f8444847b06f485f401da43600360ed86130c2a182400684950f46415c13692b7003a201411e83e906020e7468c85e10286052c261942706d231343ee8625047642fa3d1c1db0c121254006880d20924be43d18965100d1e8e99a8d790f46307c7bb8a29150112560ed8609001a11a41369341127e20142f084c306d20c0430a8c59092a313431086250fba42fc11d928721560e74a46870107d124fe1368e89100a25944b1857f1af22ebc6b382ef10aa31d453a8abb15f22b1a234c80d08990fa67448963175e1fa49a1400d9252076c30a86092146011c00691430526258c5d7928f266a0fa411e87e5183e37ec3d1423d852625944b18cf7175e11a2006cf4d001a0c0411e94a3187e4b842084929901a3992006c929187e3c8468f83090a0e0032494c5990b3617cc2f8800d16be))) (q (q (ReplayFast.packedGroup 6 0x177c3088aa8859f1824979860900ba18449c882cf09a22a745678a67155618e471644d19e5e182431c8703279e1d5c7c48d2312ca258c4b38bf91af224746a491070cc61b8c372879104fa144c0e284d10a6a21fe2b181ef10fe23ba167c609059e2b0476092f914e50b3e02e86110c1234d44d389e3153a2b3c53d8aab0c721c0c6748f890afe348c4b28963001e22d423982cf1af224d269ac05d0c223cbc30486390e0633a43ab896517f235e41a48ad90cc60c0469a52f7a5122a724ecd2f315a90176304805d15a6276453c405d8b1a18242d9846d25ee4c046748f8912ca2b0402e8a72a6032b3c53b92f998de2e5c85e52f79d7e1d5c4ec8acea5e72b5c5688a7d25a233a21a8c3511471273639689cd0f6d37262b68dc8a4c3005493052f18d6a3ffa776c17902aa3bb28a5c7110e262112835c71b20d524d649a82f922954bbe2b182d1113a23ba903d207147948be324922ea5db262c4ff8a5914da3c9c54d470f83621c3a975c6bf19cd4b7623084bea13f03d41a3473d8e7a1ee2213cf59084e427a95ecd8d03aa086a958c34f14894aae09b837ea54b07f4706426f851609ba950c2cf0e121e4a947c5df1395270632a89c0a5132a3423b8ac0a2cb19248b25287873a3be2942cb21040201aa1d0d4ad20562c5c1d0841ca4e30e8458b51b98c9246e2936c4bf0d59497e32886bf1c7d492621f8445236e475414d817107cd2cee2c387c506a62cec9244f138d823c4a7cec7f51f3a1fc2927c217248f01141224fb792fa3eda907c045217548265618c13159547f61b98242a3f3441c56c8a50a3931b348e451cd869e0d5451151ad860a0cba8c9cad115aa37d456551798402090a6eec36b1bb942760fe909ca2df156c1a79008919f2b5452783a914c911ee23d88cf2061456ea539023232544de568863915854496257846aa23f194c32a8084a23729345278dfb14a5443e83b93c4a1db330c45a50e18b1a3a7ca1685b296770fd459d50d585ca07fc12550cd8c9e07ec33e50cb977201ac3fc82970cf9423e1c48b4f0ff141460738334a08b0d9485350438882456c2224f9d9b6a3e7280ed01d0fe94106324842d128e19ec7c8893aa0270b8c21e821f0539403632986550105402e183832285b30f0416c843c9ffb0eec47e4d638362358a7f3cacf15821c2c56b4fb795864b249ef4f7f87663be27b1c21724413d7e8db83929e9b12bc2714f13842e1aaa1e3c30126320f1c14583989e2311844f44ee1897e1a8a768c6530f9d3abe5fa8ffc9d3b447c88190509cd72f5c02391429ca33d4c37d866f9ea619bc37f4be586822f94908400b80164cc271fc77f211d37be25f849496830fbc259856d1681347e51e8a5927722952644c7572679078e40681e2984f10b42308494983f1dfc37f469d808200fc0428c410d5619443c245f39ca2299215ec3691bcd099600680bd04ca194c32a8651057a05240d08452857b00345bb82bd09b71e7c00644ab99f632f2234d4750dd10af600686bf001a099432886550ca602f4308861308d212fc15e8c091b561aaa15ec4ab233e1aac04282bd184d12ae71282c11a3d11a600680bd04ca307c30986490ca2195432987cb0fae1f7440684690d3a01048cf814b219a34642858367122911a627584e300760f8c86644538112020c184845287d332640094265801a1afc5d680bd001a099435b82bb07d2326430a801287d3003413280bd0c2a1adc15d8def07d231040088985184d0fa635b82bb002a1dec15b8817183e1ef215dc5530aae1a8a132c0bd001a0fa478882bb00360c1c5a38ded0be6099404481a1126e1e1426d904109550aee00682bb1e2232242cc846928a1322615d80bd0c2a32226b0c75716b93226234800d1e221f3ca28880d0fea46c476884fb0bfd0aee1f480bd001a0aec3e685990b2617cc6448265011206841cd893703ba1e148214265802609941cd8def058e1af425f8e3e99130aec00686bf1c190aee0069291001a1afc15d47878fd61c5496444539cd60e6a15dc00d14120fa405e86110c2a12546f782bb191226143c38c2700821f3c22c82ed0cfe19ec0f4870108a6428c94244538c12173c851834908a532263bf82690dfe309c28380408577185470f801118810ade15d82b70d49307e31087d6930b0af416086a48f0f02f43088747256e003430a83e926aa37bc24a8a090c12085c8b882bb0582309c0208459095e11843c382ed0bfe050c1c38c1f0fb23abc1a48047250a26141224c1f8c22182431087dd0a620d241b8806b250a0a744c2c1e908a720644b2896311462ebc839845315ee290a3c3c2c1249e1e1a1f4c0bd001a154c2ab86bf0d4502f60068b77001a02f432886550ca61f241f4890d130a0214041895123ee1e148cf86bd0bba33421f4c90d010d02f605e83e9102e15c431443e9801a1afc1f4800d017a270610a83ee87d3003405e92ef13824a8460f86b10e8e01f457883e8983f003405e92ef085a17e25a0c4eb04561f724e0ce9d0a0a4bc205ec00d16ee02f24a7c2630e5a1bda05ec00d017a1e7e40d8bb6817b003435f800d0f3e02f43ee92a106ce0c1c10a91710f0a0aec7208dab046e253a3cfc00d0d7e0034706890d183d1e1e15d894f04860dc402346f195161d5c54440bd801a02f400b801b0de21af49488593097e1e1c009877f1681) (ReplayFast.packedGroup 6 0x85473950fb8afe4bfa85ac3990726066475850ab8ea64d12616c3fd185942665578ab90e162aca847c9dd1541404e8478a929fa323ec5b2808b23053ae61778eb89f13436c85a902e9e8f313c1fb84ab12c93d160cf85d2979b20345e64e8f91862e544638cfb1c3a3a3c8b647d98b16081e2eb85d3033e1f62075c06700d203ac00b82069d730e7c75c899891533d2445488fa9d43463c53c8cbd149d38664008d7d87ee29c266ac3071c31308e9ea806a91f7162c47d4bcd8b162ce43eb90490d7e3d2445488fb9fa22da2454c58b0fb2022c0cf8b651a891f668c185b6813b1c5c04e47ad83d20c7a3c0d1bd0b651c3e32388b48aeb0ecc7a345678d7e1f62286c42d0a150a2e7679282824b01141b58f8905d248ec6c68ea10362049414c828b052e332c8094125808a040c174836b2476363410a850d036201ac103856723de12bc24084e70aea1c3c223819d02e604922bac7ad1655159e1b580d71845143603380690aea081c24587491e8a139a272c7cb0f9a11aa11ec36b008a4af412441038206378a08dcab915622abc2658ab4820708f468d81052156046c6be803d095a16542e98103047a346c855811b020a35f401e84ad07aa041c02284e51fb60b7440a906089cb02342a4821b09ca04cc23e806a8237046c286823d020e04140818cd50daa013c855814f06d601142b3878105ba0b0c120813303ea01ac01e847d09fa12b447d846a8f033f6c20984b1077e0c041cc826304d601ac01e847d1151159e083810506d6165401e81f50cd23fbc209450d82363354081823d0d9a346c08381050da60dac02287470a1a00f42b381f525522f341f186691fb61e0484c450da15608f468d810319aa1b5402786cd008a006c256859511f61434272847d23aa01ac0ff8133272a086a855c36b01c636ee0db8dd88a1b4aa423585250a8a143247dc23d0b2a12b408380450f96117c6dd84e50a923024099857323b5046e11e8107020a0dac02290ab0ace12b4272857306d6046c6ec81b71a79046e1b580e302363ff22b3c8fb007a07d43348fdb096213942b391d5065942ae11e8107020a040c1b580452156046c0db90fb1fb634f423e803d03ea19a287dc08d21f6006c23e821b221704cc03550fb91f64672855c23d020e0dac0228dd901c63ff423e93f103ea19a47ed86171c05402e1b5900a847b0dac022823d06d606c46ec80e3033a3ff40cf8e02a11f15fc5504d7d83ea0c0c1ea927499ab040c1b580451afa022c08381b121522b6c66a801b221533561b58d7d0362376407181070206011404590bb19aa07fc2b9806a9afb0dac6be900b837a37626bec10306d6011407380d901c6046c71693f11afa13a425681109c5b006c0fa8bb518da004c08884b1221135f69f8847d23aa01ac1718e2c82070dac02286c1246e3e240818fdb096635f427584e901ce03649f8854b090243ec605811082071b041b58045246e040c0ce81b10106376425780e309d613a42958ffda3aa26b40354f89842e0b741244ee3843a1aa2716ce150436092270ac08d01120b741248c09087935f61b580451bb213ac27481b70a5634f68ea922700d5349e00c81109847040c0d88e1496672fd48168baf0c7235f46648f411ff92cae32486b30cf527660f48fb90c6a199249ac7f10a5a18ca403c54b0aae18c23d9c8d300191a1e180832f215603a414c806a8a27192435883ef237113460068a5c87cb1f342c442cf86ae0fdc86c81df99f632da0bec1df0f9a1f2c1f786a50efe1bac78f801280bb16342ce805d02fa2b4456a92b715861d5c8688a7d059e13441f28a3b06aa17bc5a187d320122a3c4a2853915ea247423d919289a32ab42f38a3b07cb06f48f3862b22de294a0bec58d00ba2e7c2fc809f0f664cc474f89470a4e11fca16816b016a022c04691b12016423c599405d80ba0f940be8bbb15ad05f61f2805d0c2205f45dd92d682fb3d6c04f92c682f705f40bd834087cb017430483e5159e2b5c5698ac119d218e44b28611102a027c5558c23153a15fc5958a5087cb017420a860907ca2b4456a82cf15850f9602e8611013e51c402e809f0c221824a23809f082a0b3c797409f902a027a167c75719d23e2431c870312ca258c4b38d231af224746a4866321622d743c8827d0a6a40c4150883880bb0b3c02e83e515ae1824403896519ee33ec4b18acf159218fc53d8bc91436269c02790ef0c224ce45558f5b2966128c72f8a511dc6349c53343e5859e1844304880712ca20dc95d87d315b2479c69e42cf80ba19241f28ad315aa0b3c26843e58c12276402e85130c920b3c34286091c5a269c4f18a9d159e2f2453d8a67279e0bdc4b28963114633ec43783e50c4a1844309861515563bdc86c829f147224d42bf8cfb05ee374475d86470d0d24d63248349220e42fc52886b5008a350c98684948d0f41b449a834087cb0bdc53d8bc90cba1fd41f2839d14a20de488383170d0e420a716c649059e182430893cf12ca20dc69e4d3586a63d72289c05d0c920b3c30886130c2a3b8c34286090a26269c4f18a9d159e2f2453d8aab1dee294467487570afe0a7c88382ef12ca258c45a8cc51d7633ec3238cbd126b03f441787f7910e0842289cf2f15b21f4c4a18b950c1233a2167c58d0b661fdc24792392376050c865405d80ba0b3c56984d19536)) (q (ReplayFast.packedGroup 6 0xcb43e684e526f508ee0d8865106be31c421e823b0d520884665423b8476332a638c2351dc53106204839298471df4584c77f002126d60de835f1dae24f469e8529066a3e7c8c48059020640544da8233025d26d61af91ad1369088e35182230d5926d61af843d167e26d41974ae5a2ee0afc4e4c409002126d60428651060213948bb86ff15ca0674094493d80ce01941e980e3247e1d42114c2170452358c00846cf8f9a0c0c90a85d68ceb166c2cc80848cdf1e4c33a43d58342363a191c649214d01661af8059010614bc367832307aa0cb40fa866e897f20540da9145088110be3ab8ad286470164041852f0d9e350c296835f085e0c8c00d821503ea19540f3879b0e8e1bb42d9858b0d4a1ab436084bf28aa10da3cdc6bb05d2090a367c0e10b2216ea337c0850b1e16ca217c05906be0cbc19680e103ea0c8e04280590b1e020c099c52f0b65020e1af8e4723aa308a02cc35f0f960c0c18280591882020c099842f090e14bc8138d3d01ce0c94191442f82660164041830506061f2c62087cd06be350c3a382e9085e14a489285bb01ce0c9449e442f826601640418d430e8e0ba4813830506061f2c62087cd06be475469e806b01ce435402384af224a1a8c613879b0cdd04ce02c8083060a0c0c3e58c410e821a1c1af84870a5e36d43a58d3d0532039c191405986020d7c35d86c10d7e1ad4343852f1f3604cc02c8db51a7a50b407387d9085d1a664a18b95279d0166367805882671b0435a852f09261aec3a390891392016434c80e7008e04ca34dc6b50d761d1c1af869b0d2e090416e908a8d0f1f342d9466f888e064c924442fa0fe2ada041c059064a0c0c3e680e915fe039c070865106be3104191808300d60b8c1258047095e449437586a2864714bc23f806b008e31c2041c6511c7e1f340348529211611ac89286a1008e091a02cc651010610bc71f805923220c8a217c7cd0b22163c9f581f518810c8e1af918926d22c243a8877321150166041835f0ca21cbc57f80590e6a321c19a8b3f0d0e1f34182832320ee16ec23f84590cde1aa43be821d220606b40ba81990879020e1af901f085e020c57f80590e6a0cd40ba8687046a10f40cc84128107407c35a86bb06be46243288751136a14bc3be85bb002227443e6858f27d607d4041501f8d6a1b0435d835f23121944046877f042e407c3a8852f0b76163c2c5926ca03f194439a8c870f9a1ab47cd85ba885f407c1af80110efa26d457f8059085e321c0b48b3f179e0c1419185031c6926d635a86bb06be46243288751211614bc9f585bb03ea16442c789b4a03f0d7c0d68d3d0a5e16f280bc7730ca21cac3dc8fdb8a4a1bd279fd0f91e7e438a7eac13d0bfd3dfe39585770f693dc68db840908853c1e3bd877900213bde40a83d7088138ce2598e329cff19447ea4e63a48e47f2716c45f003601a4297917c9c4f0bdc52d4e21972a2c1c6e985c91cf500ee022803a9b973dc40ca4d9f836618aa668c4ad1c59322e0f5800520c60c5c0b18e6298370d9402286cd040641145da8cf119220c142408c40978f00d401b8a1485671ffc159880296f30dac5e349518d9a306a212c78f0849239646088e5122d25262f58a8291cb16742f586bf001a2a0a460c80d16711f5604684108d9f03a457f40878b6616dc2978782810b021c042808300211a9e2f58a6c8d3f39cc23186a88d3b388454a461f8e260ee43f442cf8c061c443f342bda0d62c5a020c359196d00ee2bc86d309d500c635d86a6802b0bbc167401180224214018926124160462008c03124c20044009801502320af434f91f7008200ec2f286cf19a100c60088013002a046415e869f23ee187c668869d0faa1794842880d1036443487f82bd002a004c00888e5007623040188fdb0256039c0638f07120b0fdc1a582ef0ae91f5634e87db02311a7630f8cd1057a005400980110d3e47dc2f2869d21091a7e2c58d9e8d3b0dc408c461f8f160af408c8013002a0044020803b0d3e187c3ea84e9122e123434e90568c3f1e2c08c80150026004473f8e6128660af408c800b0f161a7c00a801300221f5c7ed804116f2187c31692630b7a048c756469f9b96046215ec11900260054008803b12a21a7c8fb85dd0bc23344842894924460af448249498026004400a811912a21a7c8fb85e106e24212482c00d1b251b3e36790168d3f005400880130d3d04664828119120a004c00880151dee47dc2ef901f12a124160098011002a367c77b8013002200548fb85df0bce254484289491e0e322c4824949a3ce364a482d0ff1dee47dc2f390850026005400885df12a2467417785b7018e039477c8f7f073a0e7c4a4890506461fe42088aff1c4e0e4a8cec013002a0044020803b1fb60d248ce90ff06b20d7478390850bae04ac8fb80e726ad46760098015002201047ed85d719170054009801100763f6c8fb85e71916421234fc69f24a1464e2f18780a307019413191849c2f204c70b4f478b0a191445a4f4581ea18247a34e2d808a0d9408381051c5a010201ec107020a0fa401e45d18ba2067c24a4e4b86062d6490a8f4480bf017c7254c95a37a16da570c58f15c10f962c589d1192a1f3c1f28d9ea0333fdc80c4a098ca228221d1c3a324e13b86788900d085a3b82806c655201a447c043919ea2df1f242cc859b1882) (ReplayFast.packedGroup 6 0x79651f8edb226903b6076859b0c2239245fb418f985a314c0f240ed801a1afc0c780ed201a14348b882171c3e16642fc450d801a063c286826503c644648068043256e1afc3a9880f1252085c15b84af008e0924122834906da07a4616934512ca258c4518cfb175e41cc9c192db15ee481a407c00d0d7e03b42cc900d04ca387c3c2808b15e22d0496785fc8a1b006c80686bf242a40fc494896c831f00348068043256e078c35f80851382085435287850112063c0858bf6831f003435f900d010a08543528753138209940c787df185a20044b2896319f62ebc9c186d703cb347c52d41e3a1420032076c4fb184d010e0ec9177001a0994021880d17021f6c626836f1f39010e40680ed003245dc00687f103c61ac43248c971772143402141e383b245dc00681e304ca4bac7ce41e3a2ee078c00640eda2ee003407681e3901e2eda076d177001a4034788826501da1ac40f18bb9284a432c3fc867d0f9e4a946d241e3a2ee003407686b1201a09940f282bb03c507968bb800d1e2203b45e8801b001a1ac4a0c880d1cc207925e8c6b1201a2f42021c1d922ee0034358804317a338342ff816d17a1010e358801b225607dc4e08215008647248b884d90f0a0adc12240ed83b245dc13280ed101a3e72806c6530caa0212076c1d901da3b460338db5294d03b67889177001a0994a1280ed010a166476840eda2ee03b40068f1104ca50945a381f900d650c4406852d03293c46a1881d922ee00342948c270d621d2c14d8bd0984f309c788900d0a1940fe25d89e8984f15443c2903f0112447c613518982e60a5c19583dea2ef43848a7c80d2213002c132456786e2159a476d1091f6a45dc884858b0b2a165c2be88ed241641248a78a4f14f2268c4ef8a17157e203431b8ca315a923b688488ed198f203482449778eba331a476d1770afa165c2ca858b0f161a140e0914f227209b4177878b0d0a45343ae834b07ee2004662896512c6259c01b88a310aa2ebc6a488ed0c6e190479b8977158545de88485931bb62ac28a7c6cb225545364e28a7ca28b453c56551098b26162c884512b8c9e48a2893d12b26b228fa735c6cb209e39aa712c00d15252dee10a8b7a92db38943c2808b12d9443636589169d5b076475687da83b31b440ec4d878fea361c2db40c5818a021276fcedf149144265498949929228ba87fc3fd264d174635e84b515ea155c2e848e184aa22444708e82a11706f440e8446a10b121c340507b8eae36b280fc303203d41de1b2946ca0af12ec9175045890a01aa673c6cb19cd34ee3248d3a860b0c0c182808489ab135492a406380c6200280fc301060a45f422d808488cf006c233917c86130c240424e73803619547394fd78eea1ddc008475f8ebe495c3c84f238c6e18f410842bd918e25648a68ca90579373e4008963175e2ad46e78aae8fab022c3ea4f1f93ba35d45384471904a11c458b4f0386020e62629c80118a61b5a771c6f70aa21bf2484c77d12113a7637b86ff0a5214222cbc5970b2a0212725c1a10021391e5458a8f150a132c5434e4187320e4c0cc84109bb70dc44694d8f84ca2a4a6b9d1f50b6e16246b1c0df0109340e1778d02921b435c486808481e70ecc0794d5784d635ca66bc76f07fe2002424c81d10910bae17580891d39321e2c8858f010a1f2424691c898e312bc23f84e295cb28dc2f38aa88593004410c91c10efe0b22016c61900592a0632a82191c821a9234dc65309761a662e986170ba3175c2e885d2845741fc9ae42218166088451c822b0b22163c2c580851f9e07f454686b31e0508ae1108a3901663ba4546822b1f9d088605982210d6641fc2c5822a8cdf0644315422181660884774822b20fd08de33e867b040a123c035422b8c9233cc4e8869a844316442c7858b010a41fc0fe8f028167377c33784e50166165c2ca80850f921b0457140bb8eae28d2059cddf0cde175c2e9819f0c22042c27286c10cde377c27285d30bae067c00c80b3150202ec18289b50c121b3c8848651045608dc110832f23d60e742ab80111b560b041cd8ab70d3247548118c2d256e31c45724699873a15cc6ed846d0d32321c9e7896512c635e45d792db198108ae00c866f1bbe13942e985d7033e26d488486cf0ca202cc54080bb060a18246ae93eb045647ac2ab80111b560b041cd869898e317b49768a9e95cb319451d46998d324aec55b4a81936a1ae478386cf22121aac1158221245926d632486b30d9f0aec24a43238d6a0c8a34dce4b0d9d1a5e3e6907a8cdf377c25a84e59e4628e47eb8a9c8973252c4a18d49172a19ba231d215097a00441df8409028a2f3a192c6bf19ad08ee11d8a9d1bc25064548423b847637842f49419150108ee54685dd28322aaa117c027132d08a62f48a82807f0d7c4da80d9007e021418191c4807f00fc4da846304520c945934229807e12e423084630976040c02c82290efe1a5c0088b9b1e3e309455b422986be00fc4da865104521a9419684610972006c3288ed706be0c0437f89a51c6a2b9434d82dd224d08a601f84610036085c6ab83011c6900fe4da80d900b2040c76b893d1f3e4054328835f04521df411186ad042a00fc28184e5065908a6328835f04761a8c3568217045e08a46658010847701640818ed7127a3e7c80a86eb0efe0044328835f0476)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x430c06d48eb8af6151c30b8d448ebf03843e741df8696077a377c58516751a6e1778be48c4b18dc3af45f186963ae22cdc0e11ae5166600d912a8b23164c8b74453828a114a289c67526c50536181814c829f165434d40ef9cb6010a070c58f01dd02160708084827f04fc0424145828a021206bc0d70109036e06d808481b30364042414b8296021205bc0b7010902e605c808481df164404240b5816a0212050c0a10109006600c80ee81e30064078410b8032053a00bc0170215043600b810c8223005c08844a581ca31821f0c309187d0d8e9198a9e810f428c1f084dd0862004c3998f9f0e621cbc3938701094a35cc2db8087018e05cc6ab912706c62ae21f0c5cf06da428c2c5843100261cbc39387011572144c5228aa914de0fdc1f045139e3e291a26ecc871dd105a60b881691aad12e64b68a36894b206c248c1bb1f290f8657b8c5112a50da64d189df142e2b544b68a4f146e463c53c917f15350d8e52390db14b902fe05f810c8433031c2de414d83fa079a071c9d11662021206fc75d156102f671f8c0a80273e7c1b180df00263d6c602822a8027037c1b1872707c2038c1a480df06c6004c027872f0e4e02f47cf87010c96086456b8a67159205343ae8a51226629ec49e8d65008e33c210cc0df06c6004c3978727017a3e7ca25870106d2086496b43698eba256c4a98d49172a1e443ff8ddf0ab6182472a4219a80a1c043f3875d22663d646f982190a3636b210cc153043231cc1b485df13fd0da62ef88fc84332a445378a45127a4cba071c0df06c6004c3978727017a3e7c0a98701043200dc1f0836901c62ab44c78a0315562a9452d87d30eba25144a5894317f22ebc6a48b9521be41ac7ac929686d32a7452c8a9f131627fc1b48a9681c71c04393872f1f3e054c05e83630026037c10c803707c215fc2ef8ad7134e286c5338ac9029a1d74528913314f606ec10784910ffe25944b1896711ee2ebc6a485dd20d63d6458b88eb0f22158c25285cd1bbe03d407183610251124650d89a70c1a182c4268ca1084d086606f83630e4e08641f0cfab153505060a080848433004c1b1821915922a5c2ef80df154908663978363017a3e7c0a9870104322a7452c8a9f131627fc1b4c7d30eba25148048baf0fce3d647fd42198e021c9c3978f9f02a602f41b1821905ee0ff46b3423b8eba3df210cc97f13e6299c53487d30eba25144a5894317f212e45d78b3d172a3de43f4906b0d22503440040df86c6004c05e8f9f0e5e1c9c2c986110bf605a431680df103d05f60fb93e081bf164c30885fb0baa3fb463c85d30c5613741b5819680ff16b468a40138e4e3e7c398807f02fa141437580df0026164c3088af50bf615ec7274013802608641f040df82fa1bac28280df00fe006c3998f9f0e621c9c32581af0c2a45cc2c991b903aa08ec5b08c911c7a1a8a11dc6b323e105f606f807f06c61ccc05e864b283205f41b486ff1d9e0f8404591b504750f8600d91b886d301fc3be8e95002505f61338c1e81bf01fc7cf864b0b1a49dc06f8fd51a3d037e399858d24ee01fc8b986ef002608642d9864b237619e40be81e680ff02f47cf836900fe021406f8e9e80ff1634283848700fd0da61b18369010a141c248823a86d3166c93b8f9f028217fc37581410b3617ec30a8f6300210d8e39980bd1f3e1cbc3258363002e00642cd81410bf649dc6b986110c2a00343588d471bde1f3c73080b7103618941f0817486c71ccc3258363010a166486b85071c3e35cc00686b1130a307a1b1c0bd1f3e1cc463a8513060607f4685836906c6102c2f894b1001917c60fe83030c961f3c3588a811bda16342f88b1f021a302c0d781a298eb1ccc05e8f9f0e62192c3c1813d1d3e0034358817d0f9e17dc68f877d239e0fba289cf9f0c9631d42c68593001a1ac42f885fd0a0a1bac7708d4f1ce2144c0ea8013192206bc71e45f18c2a184c2f88d1f8022470460f4c758e663e7c2ff85fb24ee45cc37586090c220044289800d180a31d474f4513803608642894c759f3e05bc0639277017a1cc439787270e0203bc77493310af64c343198e71103631d45299123147d31d69fb82ef185a449c4b28f8919f64e0a05ec0bd1a3e099205ec0bd0c2a184c7cf814300223834283830904d2492c308872f0c1231d456b8aad0bbe3a7c54f4e0d9c1a4b842ff4e0d926e48145af4c758e02141c377830907360e641f58c749a3f3e7c0a1858d0bfe141c3778309249616da05ecf9f028624346ab872f0e4e2e7c05e8731236e207c82c4c97a8ba18b2184c30706111eb61ce87ac990b12047a64c0b80221df464245a58f821f9c2d2866092db376c4b68c0b149e3ed453c8ab518a7285c4ef89a31d3e031c4828ad5184f20340054c0ba3ce2ad20efc1df21052f468f3800c820b04148f64b41996e0ecc61b4af19dde24124b6c00d1569203e49486d1102e1f8440780ec925303b40218747264203b43ee880f86e20d9c5c540f39e7603cc63247b38c22413c5cd8f2a8ba33bd4333450d9e0e1aaa0f2c3f7147d03b607683710f65063e2e88c0a81db03b45bb800c81db078c132804309b603b495b850d03ca063c40741e5a26e29a49ba8aad25fe29f20c7d11903ca063c0688ebf06ae3e22286ca370a1a28ea407ca6d14b215341f88c528a1b02ec5129133144d) (ReplayFast.packedGroup 6 0x3bbc0c0858b029e0c146c88b47010906062c585b30b16037c7cd84590a560c140c0861708ca1f3a0c0c58b27f22ffc5b481bf0c55037e0c08d1b2146060462586bf01be09940c08c4d11da2abc132896d1193132c55840df80c623240c08c4d101a00347da896d229a037c476c80d1571037e1f883a501be373a464c1810d7e312a0c0ccc72146413c7da86bf227223b4177914d06960fdc5d18fb52146413c35f914d11da06041fb9139069625b45d788c90ba6175424d809901ea041c65e88af19f62cf44b2899125fa3c8426b8657096e004413493f30dfe1c043a98af7241123268a6834b17fa0bbc5c38baf07ee25b43048e8912ca25a46808cfb119220ec01b8af9295a2aec653880b15e224142d3826c919333dc67d914d15862b2c60a849b0bae03d47798cbc8303428c8278fb50d7e44e44b680631d2a2b0c53e89ab143e2a3c5659145119225944b1849f093a33ec67b886f0302303a74ad0a3209e3ed435f913911da4c3c4b68c2d229a0d2c73887151416274c4cb8abb15e249e40068dce9ce30bbc1fb8f3915ed396e0a78e4f8ca24e22724c2c726fd390e38a90e299a306d40084935a36216f4091893499234c346484c6d993615ea62fcb29145d2fbe51780d115252c961ce8e4093c317ac52144ad8bd22902158c8170fc104b64f087e300ea3f9c40b87e300ea3f9c4f08e4317de393a03ace5b1c9204b44a18b9512962cf403a8d8b0eda12b47248d7128b204b44a18b951816253441d8c5f1f4627843c594ad00b60a1c58b8eb9112a25cc15844ad9ae22c92096ce5b0fa5046625684b1008a3344095812d01b206cc0fa8c6d0231396e6b8835328b1390e6b894590fc63c447f38c6f0fc63c447f385e91cb617bc7218d7128b2317c41b8e9500da01cc1fd80411ce13a567248d7128b2250c5ca8c0b00ea362c4a58b3d171a524474a85bf1f463ae4024882d16993eae1fd92ca9d2b1f8c7888e951fcd3c463f18f1121313e76033857703293c4603a89e10e0200349908b749ae31f8c6b88f111fcd0cf619e88b49ae31c044f08d711deb20741748ef49e571c4c7088d991fe2337a6b8cd711c9d3bd62bc91469ae335c477a4e4980ea3caa6b8c9e1103a3e1438089e1103a06f430482e916f235c483083eb0342200c00889651a0e20dc2bb87d323aa0d3c7244bbf85de2efc27040758fc601d47ce8fe680eb3eaca2c8353164a01d402d8c6e80eb3eaca2c92d100e939c68398e4885630b4c21140759f562c947d18bd300ea01b40378eb880eb3eac59288010ea65164627860917a60d4c7d189e100ea3ae46308973031239c434d8ed91c92393c2f485ef1cb6346c72140759f562c94400875328b21f8c627860918be278414f80750ed60ac40ef8e4920b2393c76c8e710bbe179c72d8e4320e7479c84c4ed9a34a3b6282cc7d1099241642f192d3023239c47ead1bd15e53eae4f08fd51f561c0440e82e90f7e15e472790598bc617a42f78e711cb6390c30c91bd222140363178ff3836a20743d385771ee13f5638089e116163eae35d89e09f471c7c3888abc9f3b2ddc4f04f958c2e18640084f4d9e0e3024355456f8ade13aa79dc7b716461e22795cabb0e162b12788c84313c13bbe7a48fd11b212c2e40e8f0716163bba77ac5ef1c853bbe783801105c21eda387c2f90e1d3b8657185d6820b2b8c2eb85d3020e04143674ae38f922b8c2cb403d897612f401e4eb99d722af43908b189d731c4c385926a9d2b178c738caa70e162a8a72dca990e162a52727ca890e162a12724d1d31491390e51a870b1461308640e91d5088210fc0dd898185ce01aa04ec841013a07b4333476d98421db44c04e3d8d6a013a70fca3d00c6299c88c93fc9c1b0d3c1778f92971b1db45c6495f85de0d3c1dd895f1a2937be35d91529bdb0fdc0204daf837a20745bc4d678d7e245a641c1e919052c9e2c58b2689a32034756406389a229644bf89f31376359c406881b14d229540318a3d120a031c74f8a5c80c742840314d739ad202126b3c0630d7e1f5a475c52b11d5134603190a109a1353e18287ce89a3018c35f8a3d12fe27cc4dd84d114b6245c5348a5d17ee03d45d68a55185a0d2c2558cb69a3f06ec88a44d1a3b2018c2688a5510363982268c91709a229a25e5c60b17952b7e25a938e89a3105451e897f13e626ec61691190696077c5a092c5041207a4512837115bd018e03184d087cb192c1f2406380c61b0c53240639a3e0d9c51e806314b62f34534836d261e0dc45128a6114aa30b43ae8b671001018e68f8367223228f41b88a2506da29545308d4f14ca30b43ae80629a9f289452a897f13e626ec0ec801514d1347e2e78d1e9a8b19340424d1f9a8a296c68f81d914d225fc4f989bb102e1b44421920b0fc229545128367002a28f26a3c58d1d3e50d49984d4594ba134468f86d10f65347e530921d14d22974268880d1b65342e7dc8e8499e31b2c33e45498af6022c2a491688b5307ac2d484cc98bb1d7462e4ca18a860a9c4264c87860a0cca63cd0c118eb390c0fe80e098171dbc60547199ed64c921d7c719075e07b47f94c6187f636ba628c76518170fe440045a98f821f142d444719daa198c33081eb08e1119634a8464980b37cc7d1929897cb01647ff4b3b8b6e03948618bb923ea433406d4b1f833e480a540c5b713a3)) (q (ReplayFast.packedGroup 6 0x21b442f8891136a34c487e41d387fe0dd45d784db1be61c0438a83a903a616745fe82f1156e2b0471e865f1dd5074e5d782b109b60ffc4d38a9d084e22244338a1107521fac6f9886f17fa0bc443e81d306390ffe5d78df30e2a3d5c1d48dfb0fd621bc1ff887d02b6487c74a81c5133a223243ec025175e37cc38a83a90fd6148c7ab8dfb056221bc17888311c360724436887d112222d40f88e95015e071497d4d31975e28441d487eb1be621bc17885a7019a22d409b81831a610ffe5d783a90fd637cc2918f571bf60ac44378bfd05e235fc18e835b004605944188e1b10da217c44889b503a7169c06688b51a620ffc20081d3255534c694c8c331a62074a7d6cfbb25313a561d482f106f6487c1558fba9d23177c5504dc195361c5454a4d2d8b4e23f2577c9e3134e2bba678c6c7216d1ade06386b696e7178c55046b78afa16da0e4c285240207222f8c37906fe060c75544db9b7a136c2f88bfd175e0ea453c8df31bf61c543808a7714e6192c35b83490b9d1ade6788b7289b7136c2f8884317fa0ea4178830d2416449c18c80c71d3e29c226dc6b709b634b235bcd2d001a17c45fe8baf07520bc45368dc1274229e435b88170fc20d2418c80d11bb6289a6e0c00d0d0a2ff45d783a906ea29cc748864916ee29e46f98dfb0e0229dc67a867d03d23ee46bf934f06923272696c5f117fa2a4c5388fb51a5a28ba629c7dd0b6e0d246e045f18d8617c2505c65118a517c65d78ca710de0fc4619815b15ee148c94c82f11e1a0ac45fe83a90be2008c0528e1b108a210443e889110ba219c5058e9515f23eb46bf835701aa169c09b807703a622d27d6c1c503e13a5654d8ca5097134c603b813694172ebc57b8ca70a4621bc1f88c3302b60bc478682b107522ff494c85f10046211442e8e1b10fa210405280c70b3a364406a835716e607140f881c90e2a277c8768aa88be30c6418e8357004a071425c8e1b15f23a52158cbfd175e0ea417885f113fe34c450d8fad13ee2bdc1588701142e2be492c8a0b14263f4432580c7063a33c60f48cf0856317c44ff8d3114362ff41d482f10da23f44063831906920ac27e8ce9f140d3eb66988a1b1086285c6988a1b17fa2ebc1d48df31bf61c0438a8a131416192c7d68b7303d23a145034fad869a428c4f54fa38996173c5054d3197fa0ea41788d31018e4f6a698cd31140d3e6e35d90b69a6317c474f89fe8cbf031c18e81e91d0a1a0c325942c8be32ebc698859d17fa281c32f8a1b001a17c40688f6f9bb627aa2f8c59d001a024c69689eb0d7e39f42f889f68cbf2ff41d482f10cbe169c9ed465f85e20ea45fe865f019a4f6a32fc2f1116a2ebc6f9806f00da0124437865f10d6223409b81d3243d197e17888b500962ff41d4887b03920d3c6bf41c98cbe072279cc8151edd3cae1d28d149e231ec40084eefa0be0042766c6750a263a8c2ff4ec79a722e140cf8016971f2e3c3cc4eb98c96004c7424ea181d22ee217ec2fd10a53a5643e81f0966f1f2c1768b369d1716cc2be88529d1305249e14e878e223caa14bc29702e601aa736c675029617fc7638b2c840f29f451d8ef3155a20044b28cfb1572334c1034c89801a32226b0c4cb1571322655c8ab5001a2abc00688c8975328dc53c8cd315512e762b9848b09d919ae18487ce831f1af42c5818e83f707ec035458f8b1e16dc2d980e515fe19aa5a3c0db0b6d25be0da8f708aa31bdc37e85510a110b0e1c990b51c820b0c352400b80160032467c3f7173a4962378c6491ffd1096042832e835306a41908d6115a90c86190854d03521bc476d8acd084a12e41a682ef01a21f8c03188cf262a34b41fe88a31f591bc6190854d03522f5c37885eb09710c866448321175a3afa190cdcf273632243ee8b471db63a7c19090e10f1e25ba5a3c415035232243ee8b471752373a0d4d39b1bb64e6c85081a8884b09946e741a9884a15343ab80bb1ac22b443b187651db62acc132806322c606a475f921b125106a617880d106ae329486d8bfd118a06a2212cc890fba0d9c212478f8ca6195404244259716373a0d4c78f0e361c7421281a9034e2c626b0c0431b9d24d640687db203a1fd449a8eac991332240218ab31912010c7434c899b9e32243ab939b1ac22a2c25c86b10e8e4c842f5854c99134e6c3588dcf0e8e358456693210a9a39b451a80df191139b62f58a889b9f2ad43ab8ab29ac31af49cd4d45a4f62b2a696c3a909c111de23b8df899eb1ac47364c538ee61bda596cb2d1a3217ec2ff854f00212cb60a48b2c98970234109928a981f1d5c8584ba994f2314c1324b4780c60bc41868a79142e268c4ef84b906920fc49cf8cb70aea2a6c67d8ea1282e04545548e8f13312b862f18a6a922b245419849b581aa001467a496f9a5a099248acae1060923ee3278d448daf123ca5346958f96421418244659d9a041c4da85d2840f0994031418184020912075c181040e203440d858b01be011c7a48d91018e3c6c23284590926019c03480eb122a43949f88b6911f62ea430491fb0d7e497c10b9127256e09144b78933072e018c88c881912ca258c4518baf0dae294c7458a7c88cb037c3ec42078b16037c1038d910fae06042c580df1e9211647cd8fd100ce1a5423248ed95aa35845684465a1ca06fe05b87ce8303162c06f820701be) (ReplayFast.packedGroup 6 0x17c1d989f313de080c0749318870b2dbc4fb86c700e201bc036804d0092012c1c28d7f13de230c7ff86f1172a192c7468cb916312dbe3638b6f0e9206ec8438e3d13f52e464a28943175e2e543f48cad10012dbe40e82e9012208247e890b716461efc3a991031fe627cc17b8cfe961b1ce41eb8ccc8c631b1c04885df140617a42f689fb13d62c3425a863121050e1604882091afe0fdc1c288c68c630ba460682c5047907563e4859703aa19f2048cfd1012a01c4037806d009a012404b804b17222e8c5b780910d761ad450b926b1f521f4c3ab894b1426352479c8d0c812335c44a588dd17223f745018e9513d6041424d8b6f237a18c44fd8091012e3f2c2694b6f8c622dbc4fd4e958c623a525d1c63113f627dc5d185ef13d52e8e7ee863113f62dbc50191bd07ee3f4404a80930846231c67d8ba301ea485c1a089ef05da30ea5d1d0590ba92e465c89043172218c44fd85ef13d630d4036806f009601c4024804d1d1a3f745d18a029f5b15c40084ba386d606f47e88fad142e0ba48458fc507ae46dc8ea8a1f13e627bc88c807317452e4631889fb0bde27ac036806f009601c4024804d1d1a3f4404a809717220fac6d783f713ed41663088a069fbb18c482c469f8f921a7a643c5bb091e121c8118c869cff177c26e89fe8c6318c450b8e7f0ea63ea67e88fa89d031c0c8044e7f9fba283c3608fd1012a01c4037806d009a012404b804b22c21a9493586510fa62c644a5870323d118c67ee8a0f0d8246842bc863107d23c1c00891610d4a47ac16f87c914061ee42f389eb0bbe491c4ff90c112ad18c67ee8a0f0d8239fc318881d102227dc50f8e811afe1d4c46291610d4a47ac5d780750f96280c2ef8af70bce27fc4f78c3b13d518c62bc90990ea63a044fb901d036a18c44f550d781ea2fb2318c5e70c6218645014e819fa20fdca568e81100142667ee8a0f0af247ac50185e713d606cc3194fdd9fba420e4fb83f717b535fe7e88d7e9fbb3f4404a80971fba2e465c88a169fbb3f443e98943172a207460685790ea63f743ff501d85d2407263bc6cd04060cb43e58c77060941ce022836b037a378c85f819f1f0941662f189faa08727dc5edcfd117b540761b591049f5b3f447d64bdb98de2f6ca564b918eba2e443e95007872a04fe09f806a9ed303948fa4d719fa21f4a61dcf692181308640e82e9128a250c5d78b9510020fac61d8c21087e06d41ce8fd70fd235c47e9c6c718313da67b481f501c13f467e8835313ed3f467e889fb186a17bc2f489eb13fe0d3c86089ee9fa30d3c1aa89ef020627aa7d8c5ed13d53eb63ae8fa9a00e3cda7d3c3b319f93bae0068a069d2b17bc4fd4e3d8bde27ac2f48c35015227fa08bc11719f935fe1fb94ac971f2e3c3e94a0b8e4e282a698c2091cfd34b60778a069a1b3ec450f4b1f8bce46f22dcc47f0b711ab632884bb0d5a174c58f85d6986b17a42f191bd13fd30ce40087ff03162de44e78a0715d92de63058aa093b33de416849b5a616482243ec5bb08da276242fc6150bf5217604285b68fe70c1404146f386c2422a32fc14b0bfd166e282859b0fe600422f8c35f1869166e32b865902961f2c37984ff236e0e621ffc2e300d50dfe5f3806a862b19f4158c1f70402166a0e4c44d1b65060e283830881533c743a44073975e0ea426d80730fd62ff405491071e2902a65d78df307521fac29180a9050a0094158886f05e220c40e4886d062901ce03985f1015221bc5d783a90fd60dfc1fe9299038a2ebc6f983a90fd6148c054802505620bc40e4818311690dfe26d81d315a621bc5fe83a90fc60bc4186837502a6056c78a837b069220740de83eb208501ce5fe8baf07521fac039834f1e290c5645a8183000a07141ff8378830702a45d78df3050a0ea43f585230562009470d8891108a21ec418886d10de0bc40f88cc921fa02bc09b807703063eb2039c0a9004a2ebc6f983a90fd6148c14282b1106221b442083150be221bc178881d037a072445a8b7907d64a6461981c5015e23f409b80731d250c565d783a90152074c5fe82f1061a197c508837f062a4f7232fc1d3061a2ebc6f983a90fd6148c0548285004a0ac45fe82f111fa05949ee45f189b617c451c834d07520bc426d85f117fa28e418c80d1153a031c7d345f197fa2ebc1d487eb069e3c541bfc2f1056202a40128baf07521fac6f98523039222d41428bfd1a5a0c6213dc0e10b6d03260de857116461ef46868fd281532ff417883a9063a008c0e982b110de2ebc6f987eb0a460594064865d015209ec418892510da22d436f85f084f72ebc178886f07fa3c32054cbfd05e20ea418e8baf0fd605946f980c71afe136c158886f0b4e02a432f827b1e1a0dfc0c1813710d6217406a835b1f51197e05485a70afa059429180c7004620c442f80d506b616dc54e40c997fa0bc41d4831d175e1fac0b28df30a46008c6bf84db056203242d380a90cbe03541ad8ac111a223f232fcbaf07521fac6f98523056221bc178885b10be219c418827b1e1a0ffe1bf8401026d03265fe82f107520c745d787eb02ca37cc29180231afe136c15888b507fe0d6c06489e315824154a4f43ff85e22ebc6f9812d0db22ff41d4831d1afe136c18683ff271a2b021ffcbaf07521fac0b28df30a46008c158886f05e2234426688311c36))) (q (q (ReplayFast.packedGroup 6 0x205426589e68c6318c421a412184060d7c17486c7176a092c12186f1247e31dc93e80470242215a378c35f0d8e080c174824b176a47541e9873b16421a0c326922d091603640234435937e10d44f18353086a278c350c037006a1f4c4a58943167a2c1c8c694908d3717bc4d94463886a278c1a784628c6320744ef45cf806e00e4a17446388c6166e4a18b07178d119601b80390eba3c3c3e94463886a114e3e989e288a3278c1ac8bc7116225346374435886a274c40b89df099620344f344358d0a10d473589b6886b013c4e58685074e00344e743a7a21a279c36587dd0b16486c1a48bc7137e0bbc45583b317fa314a027c9cf074e278c02789e70b7e00dc01c843513be1d74348928f167a271c4a5809f18de26fa21ac3a713c6013c4f3881114423e92027c3a713c6178c4e18fa50b1a11443b389db24ee10d44ef83a713c6013c2df86850af242ec2f38045136511462c6843513be0e9c4f180370072178c4e18f5b0af2274c6098da1167a259c3ff85e70c1226cc8a490c1137e0d644db4435874e278c2df84cb251e274c4e38f5b0bc6270a1d3c04f0d0a00342c68b7513be10d44d9800b13ce132c4e98ee9074d002e406800a886b013c01b90c11cfa26dc4df834b05de25da1d3c5e51385013e1d3804f13c61b244e185dd138e23c44e743a7809e278c34289d30da2277c26589e7101a002c4e7404f8d0a1f4402789ce8257039c56d8c3b008a0d940d983051a4e04aa1a1c2f91fd10bae3b390ef08a234aa08bc13b05ad02561358263028a04ec27e806a812702247204091836244f46ee4071886a09241258215232d01be3c387e680db3864132934480bf1a84175404d92c2255c37b404b8cfe11645b0404980960124026806d00de01c402f8a1b01223a3408b8a1f140e003404989fb0daa3d6c1d3809481270d0c04985e514050e9e02f8b7514350d0e048805f143627ac775805f14360dc408b8a1f00da01bc0258071009201340488e8d06861f841d386cb01290d0e02f8a1b1036024402f8a1b140e2f444f7858d13ee3a9408b8a1f07660d2c67e8c031961045e02f8a1b140e309c1a140938122017c50d8093143e2f34775409380be286c08b836713de0bbc1b889eb0692024c4fb83b31f4e231c4518319194a031c6c889fe8687024402f8eeb1435045e08b805f143601b4037804b00e2012402680911d1a203440b8a1f142e173c265926a822f017c3ed8a1a812b49ac2658a168127024c50f805f14360db404a8843142d025602f8a1b00da01bc0258071009201340488fa31d19024e02f8d2d1435024602f8a1b0d7e02445cd89ee8123017c50d8095022e280c0488a1f00be286c04983f7012e03ec7b741178122287c02f8a1b0d7e2e6c4f782ef022e27fc6ed8b77175a162c8938a1713ee39c47d38e8f0e0a396c509411780be286c35f8b9b13de024450f80930b3a281c5fb826501ea2eb461689f7012f0d2c34d40958f3e27da048c05f1ace286a02fc09104123f44025804d00da01bc03880490fa6252c59e80971632336c5078215042e025450b894d107635fc4fb82e912862c1c08b8b9500be0fac19f834510060bbc07a860913de0efc1a18a0301f61bcc4f543438b2e118c2ed405f812a285c7e887d3129a20ec6bf89f712862c1c08b805f1216287a02fc09104123f44025804d00da01bc038804900be49ac3e9894b167a025c58c8cdb141e085410b894d107635fc4fb894512862c1c04a8a17022e2e5448e8baf06861d4c3bc8f070ffe2d5c229860909de4b0c503434380960134036806f00e2012402f926b19920e7435d8091042e0ba40e6c81d08861ef40da8fac822f02441048fd1022d025e7e887d312862c1c0488209022e07344fb804b009a01b403780710092017c9358fd10122082404b8e8d17261d4c6bb8095142e1f4c4a18b0706860fac93e833f1c760bbc1e189ef1e0605ac59f4343839a27dc04a8a1708ca0d0c50f4465878a385a1a1c04b009a01b403780710092017c9358fd10122082404b8e8d17261d4c71c821b011207344fb8d77012a285c1a191b70e561bec2cd8a068687012c026806d00de01c4024805f24d63f440488209012e3a345c987530c6e35dc04a8a170fa625145d78bf5072e0e4c61887cb0f9a0bb418487010e561cb437f88b508b61e0c2d285bb13fd0736025804d00da01bc038804900be49ac7e880910412025c7468b930ea635dc04a8a170fa6253441d8943160e366c67e8bdb13e60e741f5839318620c0439489ef1f4e287a04bc095142e3f443e9894d1076250c58380971afe27da04bc09104123f4404b8117a1f227ca04bc6bb05d2405c3b986510122085c4a7806b103a06ec3de8f711f5902567e8804b009a01b403780710092017c93587d3129a20ec4a58d49012a025c3cc87030e2a284c50f8d7f20ce27da02fc0911fa2017c50b811706860734509864b0fa6252c6a48f370ea635dc37b41cd80be285c036806f009601c4024804d06863a340488209012a025c3aa81cd16250d0e08b809104123f4410b82150c924bc44f782ef08ca27ec3e98943160e0d0c07a8c350bc6280c7c585d488cb045c78289ff1f62024410a84651cfe280a232c597070b12d423241178e02017c50b8fd1012a025c5c7405f9fa2025431889ff16de27dc1c287010e721cec3a48a1f022e) (ReplayFast.packedGroup 6 0x24744ad892f0fce3fd43c84003854610640c586a111ce1e043ae8df5021e000c4ac8cf7106e336c19c87d280071fa43f3816704f214542cd800309e523564b18967175e24746a487e71bea1e4428a8562913b1064151875d11d223bc46a86f1113a1ffc69183fb12c62ebc48e82d10fd209e40874419854618fc3ae880118aa43bc5f88d2b12c6259c28a853d175e24746a487e9021e1e4c3c882790832133c97748d58c7e2354378818b0c1a43bc17584a6854718fc3ae82a312ce26447bc82ab14264dc2151c75d1a922cf43c982a319b52c7e3ae894b128635245ca8b199ef21e4a58bc14b1d9910be0d4842e962b193432780d896271cec3414b1183ea17c2584ca310bce2a8a578c3c91a312bbe28f8ada95db0a0c56dc16710552886567834f1499287e09687e6885f10bc5674a1d8b1a121c1f092388cbf19d432f4a1b88a2214a50bc7130e22159a509d311125d283e47383ad00ad281e0088c09057e0532501c58d165927fe0fe8fee9223244454b49fb869623f467d880a93ef1e1c2b349f387ee317c52349ef8de2159a1a1c98f155a2414522403380660d0a024c04915dd2496024892493d700cc0248dec93cf01247fd49e380923a1a04ec049013926260198049131111c6024803308e1277e024803319411c6602480330e31077e019804903bd276e02480331681275e019804915e10e8e02483a293a7012464542bd80920af2020c049006601024e7c033009240f2482c033009224122bac033009215d24e5c0491665005602480330029271e01980491dd90c9e02483268ddf012437743a180660e82213c049084d270e024914a937f01249ad49bb8066330a4dbc033009237f24d9c04916291c9602487249353012472f49238092248a4bbc0490066328a405c0330092202a4b5c033009240aa4abc03300924e7a17fc03305fd0c3e0248033061d22fe02488be925700cc02489a8905b0124019882c92330124019892a91fb01240198cb691e300cc82a4769806601243b448dd80923c9a458c04900664662431c049230d215e02491a290a300cc846484d80662c42423c049204921160248ff0908300cc769483380663a4a418c0331da920be01980491e1520ae02488fc905300cc0248862904b00cc4174823806620aa3f0c03310491e7e01988288f0f00cc41147818066012457647298066012442846f1809200cc42646a180660124419469b80660124423407b8066012403d4631809220c22e7c0491c35015e02480568b730124422459b80922c5a2b3c0491081138e67b85e51a7e28c2232c1a10c59114e2d98f9d0925114617b8a66886b1b4c27143a794ce2b2456086371ba102f6360865101790ad64848b0883630d7c63b40ad8362041c09440ab809200cc43782f715f6374c1fe8e7b20ca3e4c2a1886300f602b40558891116a36dc1c082791dcd058655085df1525027e7138f9280730de41c081591dfd00de6f882b5087900d618287cd01ce16e2019c0330072278c01a834f136d00d601c89e3006e272c2f389b3074e00d408189be806f00cc0b0803913c6027c4db8d1b06aa26ca019c3a708a6251401b89e7006a26fc01c89e30066275c360846513be159c4e98715086a26dc08189b308a2166c2f389ca8b3705841d3803313ae12d475786988acf0e9c26e816088cb0e9c01a89bf0066275c231cc0d279a3c1a229c03908a510d601c843513c50e9e4e1803913c60e9c4e181610b16118c4db81610072278c860869a88c700e44f1809f086b166c3e9409f80720d3c4f14037806a26fc0b0809f139d00d621a89b30072278c01989d7006e00d41fb90c919f6259462785e70c1217bc4e58097138511460b08039163e278a21ac16108a226dc21a90c088a300e4228443582c216344e743a78bc6272a0b0c03913c6271c0b085ed136505864e3803913c600cc4eb85e91386013c9474097896a1b045718af4809f1b0425a81048073013c583803313ae00e44e186bd006e00d46f38bad069233b44df404f8066275c01c89c30d7a013c5d689be809f00cc4eb803913861af448b89e7009e2f5c4db404f80920fdc44f88c312a600d44b58ca715ee0bbc1a583b3012e05841438523063216b447e40398072272c01989d70bca376c4d940398066275c0278e6113860e9c4d984350066275c0278e610072301c07544358bd6271a1d3c03313ae159c027c03913a6205c406881b13be279c4df87150066275c01a90a11aea26da01cc9cf00720d9c01989d70d62245c4f38039069226dc5e388ab09b6018c1d38264807300cc79a89d6806700cc21a80370072013c31b89d308c61a443ae8d9513bd013e232804f292111960198435143a26da231c033086a013c67389b6809f24644588033086a1f6c1a48bc68067278c01b80350066277c2e7846512320d3c1a98355116226dc4df89b3227e040c4dd89c3205217a44e34033806626cc1aa86a0806700cc21a8037006a013c457894b227e26ec3e98349069e0d4c4db89bf077e2e82027c435006e00e459e8be918221a444ed89d30ea61c9c36387b4806710d42ad85770af2270c0198037006a22bc4a5913f137631bc3e989bf069e06f48db8c39136d00ce02780330072237426985e908da1e044e34435806e00d423189b7086a18c437889d30b9e24644588b7d227e26ea378c631086a)) (q (ReplayFast.packedGroup 6 0x263a268c9a312da28dc4ab8a7889730bbc1fb92f4881b167436440ef801a1924077436f826e0766434878083231b2403140ef84ca004c5b7934f19e9002e075880d03220dbc0058ead01dd07266e5852b0a9103be40681c901de29020e4c36f0392278451141c9901a03be84a8042801703ac88680ef0d4e03ac0c8880d0972002c0e480f88017010c03184d10bd6018c1cf830d082a0dbc4729127145a076400589f283b3076440687f505e20c3420a836f008e1afc92f89b91756465c12282091a02182407c8591081917ae268836f266913461b7891709a228ac1cf83f116ce1afc6ea8d4089a30dbc48b839f05e2134465286bf001628ba268c80d0fb60d241cf83f117fa231420f81a51dca03e225cc0eb03220dbc0ec84b9151613442f58a9a8087010c07c46a781d6203435340ef81d6203407786a7a21203e2077c0eb03221a9c07780f88d4f0dbc4068a6b144e03e46d986a686df03e440687db06de31340ec8043229e1fd4a188da515fe06e465f862c83232304075418f8f3e2232075c18f032203ac24ac20701f1064607c8aad01d609949d7818f00c62a7c3ef8bd714fa394c529839f0f4505160a28394831f063c6ed819083a31d7c0d5418f831e28ea0c8c0eb056d063e54780eb0bd62a7a075c18f231603aa0c7ca8f032212540c788a883231254946418f96ee03ae24a81910da2074435f814f01d63b1c0c78b8527e22ce23afc69b10e9074655686d1092a28ec0c886bf21422eb45298ef314fa0bbc4fe88ab17fa2ae42c6892918a6074450146d18da203e236ac56300ae23ba368c1910da2391c6a28e9f092a2f5c3ef86d51e3629f477987b3173e4e0c3048cfb12ca42f2368c191092a28ec26480eb0bca2ab224ac1911586376c5658637209e1b446a28e53151e037c5568ab91a7e4cc44f6891283a31944998858d1d1249dc3358459092906468518191155a074441046c984ca03e20c8c1db03222a7c0e88a8f01be28a215bc00d01f106460e880df03221ac445441918ebe074406f86c9056e2da400b808b032231b431542b7808e185c30c88a90022261415b91df02f91d7e0e880df0d92364486180b70ebd1b260e88649115107460e88f4b03a23e3c53e8949040f2b7c00641d191aa081c36481d1175a28ec54f8aad14fa3bcc8508a5315722ca41328a03873e018a103ce531f1e076c6a288d5040d27de489892f1826384c31287e11e6526fe326845b0cf50c0e18190e6921f222c3c047f7819a034c4fb47d1904a1fda2d8c35314f10c461b090508307163416b81432036060c50141518ac226ca086c0e5137d017618887d10ff2017411580e505ae2fcc3e9894517ea0434236933123262a0a086d26f0bc62a245428b431515017618887010fea2054408805d266216cc8de810d02a105aea2f87d282a32abc264859d156a1f4c4a2894317ea24745ca881916f2373c55990b108f637e2086c5e717022bfa02ec7f5102a11fc02e8aff01ca358c0b5816f0cb2355c3e98943172a102c0868e1d268a18243a9862b173e068c2b691c11d39017623f852f08da1fd44088815062236d41ed874b00ba50b43e98943172a373c70c405d81b61f8c3e88cd5061201740a843db96122b945a18aa70bce28d2188c0c70fa22fbc1ce81730b623ba42d991f504560f6c1e68b3b23763dd41888ef9148916c65dc858d18ea16c44878a4697df1fe45dc80e509ba41fa5c0c0e5145d243e2de80c70f921a043fc81e9073a243c3e94b398f9216da4dfc36b1b751dde3a98c128437086c6bb87770ded25be2e7889a8adf12cc2b74291848e0a4412447d7836a3f121b6d2b30ae215dc4b7801086cf1d8c3c040f981f22e0454940f9845a2abc07c8a2f2092376c8278ab10da22ad44068d6081f3044c1168aaf06ce205c406881b156a2ae4538871509962ac48508a471afa0ecc78f8d7516ce03e4628898886cf08b4557899316721f6c3eb8a8306da0d9c36886bf14e2291c0758ab105de2a8486c84a1137d2e065c08a2f198e2e04517920b156a0dc41168aaf1572132c4698ab097032fbc5c08a4697ef46044004b818bd62e025f7c99301a217ac54186d50fbe245c538890515712f6e2308bda845b08b44a4881b14e12e065eb8a829293428c5c08a9317de25225c0cbef2146011c5c08ab917ee291c850914297ef28bc4c9801513ae2a825f7cb81157210544c98e53145e10c452383571afa0bbc48289db018e320c5f74b81901a08b68868bf71b1229c455c8b81156208b451783f70eba200467391ab148d2fde6ca8ab497b712dca2049a1860226825e8c1b3227a049a5e3ce07091e020a5dac9df0acd1cfe39f87fa9747022c04484c10036086a5d0c1a122512e6e46f8566971f1c0c5394b6f8026342a0e4c1c900852d861b2922696b319443be86fe96af3c7457f42c3858609ac147874a95d34e545744b41890e0c22599c65322492cb645c87809643039c1b2820312292c4e4dc80e09427123c58942958baa47cc7e14181852a06024dcc2151ce5247e032873d05222c8246acd851dd1227626b81268a7b03a447d909700d510663788f8c821f067c5ac4003854618fc3ae810f083233a4001891f123a33dc49789b8883325944b38cf71a9226e2151c63f0eba50fc3ff896512c633dc48e868b0a7a37d2087c75d113a235467480031242) (ReplayFast.packedGroup 6 0x25b46d88fd5154125b607c8ab70fbe1f4c4a18b9521d6179c4c4494981f22adc47787df0fa6250c5838b95128a2ebc4c9837507fa0bdc73d836917a63e4c07a8361037a31ec4698a9281c7297420a830d11de04dc55889490ca20efc705830101c605e24a4c0f9156e1f7c3e9894b1a9225145d7878b13262acc6e787051bf634dc9b8900902ce09fc28d88be922f437c416413781f22adc47787df0fa6250c5ca84cb155e3a5c09b8a5c91df3b5c55c48e597ba0da652e8b07172a03e455b836905ee4192454c5ef15051f7e45487df152603e455b8355145e238e073919b187523560708b010da1231e0de8fc523aa4eea3efc8a90fbe231a469cf7b0de2109a464c7531841231e4068a70918318dc3b687189153208452348998cc6223e18987e8852306f402286c1021a380c148806a904303e41a78ab68abb0ba4845441784060c8460d43f581f23e821b8c4cb00c303e455b871518de252c6a4837107ea3ebc1a98aeb0a3601821fac0f9156e31bc4a18b07128a2fd41a98a0d05f241b21b8c7630ab901864c980f9156e31bc4a28baf0e2a2bdc3f483b506a62bac0b3894b1a92250c583882100c22fd42cd8883064e2db4108833f082e0fd43c983710f31208607c8ab718de25145d78bf506a61c543e18aeb0fd2198c0b388208abb03e455b8c6f12862c1c5ca894517ea0d4c20a87150aba0edc6288d7d10ca223c3e188210cc5223e1a9833f1f2621d67d9872890cb283417c833e90bb2834108482181f22adc3e9894517ea0a0c38a89930f86071c17d8aeb0cc2273c3accf4115b515766878944826f04dc517902902f31f7c549413781f22adc2f385ef0bda2a0c7f58a9281030fb41cf80f9156e0d6442e894d1076107c178894517fa0c640ae8081083a411c65a886f13260de499681c502f20294150888f026e21ac436887b0c621a6c0f8855d0eb23a021b7c39f05e2231c46288a310de0c641bc932d055a0614052815706dd206e1ac8bde81032ad41cf82f106ea03e455b835910420fb442e894512862534040817b17fa2c1c41d83191b362fec823841d0052028c08a881a90bb03e46978ab6904701cc633482181f22adc1ac87d3129a20ec4cc408194ba25140398ab901f22adc1ac82f1073e2ff418c8cb5129a20ec4a18b07132620440408ab31e8e366c5fd899919a6070c07e815d01ba208c43a481b82020b4c44c8864898729c44a18b9501f22adc5838e0d05de41942ef898907d617b451781bd0bd22a0c5588945175e28445fe899306d6378c6d78dd901ea2ad40638a1520d623247ab831b041a130a405c9eb114633ec65885a31015203607c8353156d1f7e07c8ab70bd217b45418103145d1f7607c8c6f156d1f6e5dd8ab8860f0c1c71147b396f612d42cb85da8f473c1c8b2432586be0c923c6c1f70d6a44c2337c19f0cdd1d7e07085b30b6e12246b1806a8da3038442e46cb808a091492782150022036c5e840c3889a030c1848e6c8d7f19245f28b2123951af6174843f187242dc0c98f068d6f0c1407146b196822cda353cd730b6d060e3c787ce8187060c3f780c28bd7264c54986030b3505ee4a6883b12862c1c1fa817b083d14ee2dc81c3133913466238790898726742dc44958bda2a4a22dc5710aee207413891d51872064c0dd8c09221510362cd8eca86e31e3429d87e90de20ed42b341d3928a074c5234369945e29741aa941707fa0bdc6c18988864b2df41018fff214e19fc29787cd05da0c149b48481090e116c22c91c3008e42a412385ff13d208243a98325156e28bc52e83fd06aa3312190cb152459046e08d800a862b0bbc7f242b780f6226a116c36b1b7106a61749060810f046c17781a9061a1f8c3618a79229a428c043912714ee1c141168e9f043e031c7c4411b8352046c4cd8905018e3a7c558411b856e0ecc0d487e30d86046c72984c307ee2d9c400875d134600544eb8804823706a4361811b056e0c3407c89af040e25b4265899682370adc3f186c3101e046a15bc1a9056e021e36580870c960c5215bd0a303b60ecc1908a37231e0ada190c3b303b6428c1b48321119d0da6a328a35056f2d9c7004265845a087e998858d143a430c879814a840f0fdc48286b713f5078e1fb81de8353003471241918f3e238a077c42d25b90036006859d01db078c07c40df81460d02036c26922bd004e07884d6801b003440d859d176e0ada006c0ef00da03b4009800d0fc616741b888d3191100362ce912701f20034132865100c6446461684db1156258c19f80df15f5004e076806d0fc616745248a3f01de0da489c87150ca2004c893819122663cfc06fc753041245c2009c0ef0026290406f8bc081df16745bb82b681db01b42ce80ed01f101b607c859d001a1ac45ba859d04ca486c9878063002603bc0d4806d12c64d12036c7e3175e136c88d40138b3a103464e81db1f1e394c5eb80f9001a09941038063002601b44b2896319f6136c51f8a4519a6288a009c6490ea60c849108013043e3a12206d18b0b3a12543f18bd7081a018c3ef84d1227229245278a3f0d7a1c5472187dd226625641a48753064233ec32886a50b23082487c44d197ae10343ef930f00c6394c26884db12c623142c88a31144e1c541f891271ef6426c5e989c72421164626882f101a215245398715224e40ba2a4c9570bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1db44164137826e1f6a09fc2e91fa504de09f8ab3103a042c3a980f9156e02c452387df02f22ac43578b0b036a04da11ac2ef20c905e63ef80f9156e1f4c31f87df02161d4c07c8ab71296250c59e8b9518864a8c345849f17f220040abc18b055e20b209fc81d02161d4c07c8ab70162291c4b88fd7157206d43ef81378fa62fe44a2860900e6403452e411f826e2aca085c10b156a055c07c8ab71b5e30344548a2e8217047c55c8fd9027e047c55c8815021602c452380f9156e0d6c4568a2e827f04fc0588a4714ba0bc40bc811f157220540ab83ff047208d41ce83fd06d108e608f87da846b2acc07c8ab7155e18e43818b430fa63be4672846d12860c3c7458a9282f3047c8338ab8827f03e455b834906d6239208fc1570162291c08f81d9128a074c5d78bfd14ba38e40bc8f57027d05e63ef83bb0fd22844380871515262abc07086b1187d04fe08f810b02ae02c452381d9128a252c4a181d3175e35245ca8b0714ba38e40bc87010e2a2abc32586f50dee09a421f82b30fd60e7404a8395061226fc2818ae700221a040da8239046a10f204ac26904c6025400884f920b604fa159c9930e36159c47f859b01f22adc415844500f21ebc15944458f0214cc3b18011005a30ca21fc0f91c1a2ada0bccbaf01f22adc0588a47082a1f9c09d87630eca05e428d8e0d00f6226c79e417981f22adc0588a471326159c0b0ce0d0de104ee07c8ab70fbe264c3ff88011c122c6409d411f81f22adc3ef878b0162291c4c98ab30e0a07646e789451296250c5d7891d1a922e547ab8dfb1a6e264467483bb023e0aac704813b8b362134804411f8dca1b9c32285150a7e2e6c279410b8f16156c0bc8ab903b2252c6a486f30162291c0bc8ab903b2074c52e843f098625145d786210f16055c22287e9073a047c328813b01f22adc035810b134a098c04590f11d320e4c2bd8af50d0e058209dc52d1fb5047e2ad80f9156e02c45238179157207644a58d4902ae074c52e843f098611143cc82cb0fbe40243b28763128a2ebc3f483bb073a1f9c3288f570c4e18843c58067023e15142a3922b1361047e033843d0ca215ec05e817702761e040ba81a30bd6047c69c80be898703e455b81d90fbe156c20a8ab109961d7455790090e021c14559864b0dea151429285092186130c549443f82f22ae42ad878b1296352421f86f39566373c6d1443f887e2ac40bc8ab90162074c52e8945175e055c32884450fd20e7437981bb036a042c2b4852d1ddd042e03589a504c61514284810b072d1bce0bc8ab9128a2ebc3f4839d129635242ad81571d511116328878b0e021c5437a8aaf0a8a149474c8b2b0af510fe0bc8ab90162074c52e894b1a92156c0ab84cb0eba2abc3c887970e021c141658ab30c961bd437b852504c646dc49c806a83b31f7c1fa41798162291c07c8ab7069e055c21f8a2f02f211140ec83d6888b03e455b88150ab61e2c3798443037601ac3fd87370e8a2acc6e78e81155d05e63c5855b01f22adc0588a47069e20542228b6302f1111621f8a2f10ce0f5a21fc0f9156e02c4523834f102a055c0de836b088a0ffc22082dd05c614b429283c514ba477455987d3172e3a6a1ffc81507ae3bdc21f81bb07fd219e07c8ab703b315cc454415781f22adc0588a47069e0fac0588a4701f22adc0ab8ab903b222ec55a85710af20db45418a5d05de01cc45589631c1a419443348bb83b203e455b815715720fac0588a4707ea250c0e98b95160e2974400836d0eca15b41778f931506219e2f1898883b3076407c8ab707d602c4523881d156a0fd44a18b95160e2004401876505de3e4c90b85c51311076607c8ab707d602c452387d312862e5458388011006182431782ef1f26485c71581bd13ba26220abc15703b241e21b4c0f9156e019c3fd8aff15662f7c4c841d9902a4ba20abc3eb01f22adc0588a4706d20bbc1b68a5d20f20e741eb8577156a3be43e98945128621bc5ca8b071b6e3e4c7bd8bd3242e055c0ec8efe8de714b43fd436d880e27221b4c8150ad20f5c3fa4179955e0b2c07c8ab7156a1f4c4a58d490f321c0438a87fb157104e66558ab8826f18e407c8ab70fbe1f4c4a28bf5155e33645d78993156604b450f8cc902f22d42058c7df01f22adc5ef80b081c70ba41af843e816302c407c8ab711de038c55a87df0fa60d7c46440b1826e038c55a88ef0fbe03e455b87d3128a2ebc1b6896d0de628bc0588579115102c607c8ab711de1f7c3e9894301c62ad44a28baf12da1bcc1b4830106ea28bc40e84150f7a4acc3808d170fd202c45be8aae8163059c5fa830d132626740f48283117e0ef47a088bb0f821f0c31e863b10ce1e1c09c80f7282a02c24cecb6d0d762ac24b6c39d23aa1fa42bb8701256525262f78a2e8a231c7c2cd436d81c60ba455a413781f22adc47780e3156a1014401818910021d4c6d88aa102ee1f7c3e98943160e3e4c73d83450f862974104836d026e004420382690a210db607c8ab70fbe1f4c4a28baf17ea200c30488010ea6264c5598d9915623b648b28a83155e04b450f8b511e8233240bcccaf15d904de0718ab5080a200c04681890fbe39ec52e83bf10021d4c40e82e927760db40dd843a81c705e407c8ab70fbe04dc55887d312862e544a480e307d6200c3048a5d080e10240089029145e) (ReplayFast.packedGroup 6 0x13454180f9156e264c56d850f00d606be0748d9116e505a607c8ab7016229c41fb8353132605a44a2894d03a62ebc41d82870fd104ee07c8ab7016229c41fb83531326297409d82f7074a1f4c4a281d3175e21bc786412b816229c409583a5035e2972095c12b04e603e455b80b114e20fdc1a989930fa6074e4a2805b175e0e2c41541af825609cc07c8ab7016229c41a9804d15062a4c4c9839d07662b6c5238301035e2abc3e98061128a1cb41318bf5216a1bdc31a8cd8825703e455b80b114e20d4c549813b02d20e741d98a47060206bc030812b04c642d20d7c06500d21d241029319032723ec622416981f22adc1a98d14827703e455b80b114e20d4c7958a5c82571cb40348263129e1bec3e586570a1202345928d14809b2a4c08580b114e203e455b8993009a2ac41a9812b156a4e5c55c8d7d07ea250c4a68837172a20ec0208cb91002291c55987530162042c9cb8ab90af229c4187862b034a107c1d28a5d02d238ea095c0b1022f03e455b8a7106a635f45f8407581c228643af40618fbe03e455b8aaf016229c43e9894517ea2ebca4d80f9156e2abc4c98ab300ea287c6648aef1bf101363608a93009a045c55a812b01f22adc0588a7109ba2abc1a987d312862e54342806115720fac085840b13222acc3fc905f236210440c98e02825703e455b80b114e213745578353156a1f4c4a18b07172a1a140308ab907d6042c69c8aa11322102c5598651131a1cd457f812b27f22d5c52389fd145d04ae3e682c301c1045e549810b272e04ac55c404d952603e455b80b114e20d4c26e8aaf021634e4342813b0af22ad403087d31572250c5838d7d009a03d49218bfb197a29745e28a46809b03e455b80b114e213745578353027615e455a87d312862e5434280611572042c69c8d7d13222acc026844d03a5013607c8ab7016229c409d8579156a35f426e8aaf06a61f4c4a18b9513222acc328868500c22ae44a6883b128a21bc2b9856d0ab6042c69c8627035e107416581171b260b2410b877f061e01347314117834604c46db8a5d2362045a0d7c65101f22adc0588a7106a60e743fc870120121d4c0d78d5501c106be07c8ab7016229c41a9805d0b6d04ee07c8ab7016229c41a9810b02562ae49cb862b156a06943e98943129a35f45ca883b1322107c559839d05ae06bc05e412b816235f409d80f901622adc538810b1a722a844c985e70b8a28bc0958a47095627aa09dc0b114e203e409d8ab6821702c4085430f81c22864368410b94e2203408542b38b1e036a157c2df0e02077e3db86210f71042e05886091afa042a0ecd47f148d074e07c8ab7016229c452e8081148e0bdc1a98aa106e21f4c55c894512862c1c6698a2f212a04ac55990131cd104ee1a9810b81f22f8c55b40cf8766077c1778880816303e455b810b019e18243a980b1148e1ffc4b2883710421f4a09bc5871169047e3e9894517ea4c144a58b3d1a9224743818b430dc61e4c31283dd107240c2067c11f156a042c3a980f9156e02c45238993055e2ae43ef81370e3a1c6c159813b0b36033c5f0413b87763452067c0b10216047c1578ab9156a04dc3828ab303a603e455b87df061e04ec067871d0e360acc0ec91b708522ac43bf8e0b0fa6250c5ca831a88531f7c08f8ab501f22adc08587530162291c20a899317e21f4c5fc8d151296250c1dd8d49172a166c44a8403109a0da64ec879686371d4c3be801108060da20ecc0b1148e042c08f8ab5055e2ae43ef81370e0a2acc3a98715155e192c0e9830f056604ec06781bd06362a4c0ec8945175e1fac1ce8e0b13261c7438d8a110b36250c5ca894b1a9218ac2ad854b0a4a4fcc00887971ef20da6619859722210c6e034806706d218aa159c13b055e2ae409b80cf037a02c408f8ab50e2a2abc3828ab30c96074c38d871d13260acc2ce882b0c56430c0a9831b00d20da629291f5215a038218dd4950aa10ace54980f9156e0abc55c81370fca1f7c0588a4705de16b477c40cf81f22adc0588a47023e2ad43ef870515661c54557864b03a61c6c38e8993145e0acc1ce91b7063612542ce848f10561a040f48835019d0c6e3ef80f91a2a2ada159c0f9156e02c4085811f156a1f7c3828ab30e2a2abc0e9830f145e125407c8ab70162291c41a82b2861f03e455b83eb06da2fc43be8ab08567192c70580e105660c3c24385510612098c803430f8d0216ec0f480c71e362fac18d42b381c2019c24785bb13f23c6c05b839483a71f7c55a80f9156e29740e987d2855f3d3c09dc0f9156e02c45238701026e2ae440a813b07ea0d6c7c28a2e82771c0409b8ab9023e2ad408587530162291c20a89451296250c09d8bf51a922e540dd8aff17722acc5578ce9132240b43c990df03160a9415b89d882771c0409b8ab9102a047c55a810b0ea6252c6a484d0826f047c55a810b0ea602c452387df01f22adc68b87d3128a252c4a18baf1a922e547ab87e9077604ea08fc10b103a047c3ce86290c12042c3ef875301f22fe455b411f823e3bd4541411f81f22adc08f8daf1291047e09b811f157220743fd83c502160b1c15782390342104a157c137023e2ae440e84290ff508e640e884f2539047e07c8ab7155e042c3a987df0fa62fe44a58943167a2e5411c8ab10ee6047a11cc801031618dc69f8a0502f3)) (q (ReplayFast.packedGroup 6 0x142600592f68a07002c94444fd80163f9a27cc00b1ac9139e0058eb489b7002c5e444d1801649fa267c00b220d130e00592d88957002c9a4449580164b0222fc00b1bbd114e00592b4889b002c40f44458016269a21fc00b14f510c60058ace86e7002c1b9442980162b4a20dc00b15ad10460058a8c881f002c555440d80162a721fac00b14a10f860058a38871b002c564435780162b021a8c24506d6011a1a5c1f527c103be07786a285631b4c90742778016472c1a88a7a84df135c2ed426580162b5c5678ac124fe514a10fc57309cd07262368a00828b0c240a240958dee025437a411b9476179c55641158016103a087c00b14ea29e453d914d17e20d248e58ad9082e2c84a0040ed9d3e013203ec00b103e0722031c2f720422fea021cfcf001736f4005400d8ba6043c2eb400b8016003403e804301da290a021c00b001a01f44c58a6d0236010c6ed8a2a8087002c021806309b6231445583a507e20d5c20f83571cf60454482407d8d86010c03e8bd70862021a03ec21f00fa01346ed858d1d3e203c78d89af10be02f210fc04d00863a7c99882b11d7250b2043cd47009901f600587e3010e44e2021c04300fa002c6de808683b72e2c02640438086002c00681db147e29b41808c3b009a002c006804303b629b451f83010fc601f42c69331043e1f3c22f914d102e462c22941db97fe455a075c1d704dd010e36180428187243c12a4043808619741fa40438186010c1fb827712ca25a4451883b01d60e3413281db05de0d2c5c38207019d076e061812d03b64012132c0eb018610c409640eb801a363c06183f704ee258c5d78af712ca33dc075807d04ca29245eb929484ef01f40618e011002076c932414b84ee2fa2075c14b01860f84206807d02961b240618bcd01d604b42c58d8b1086482c4f88a4d22ba0794695804d09de3cb42ff440d8d922f34075807d081a210c043440d82960fd606183e1925201320a5c14b0d910e360068d8e8297052c2c585888297162c879858b22ce162c03e8b690bae154c77484c08087010c075407d809a1b245bb893501861634998821f2522144c58b87470c26194c22c807d127d030e06186c881e703f441840c387163c8407983dd018503ce0798f21071903ce2d9870116620c0424383e115fe10ec2db89f91f6a0c040758f2102960134744890d24ee0044304877f01e50f860a586eb0723406c02640c38296030c1c883e10dda0e5c14d85b3090636021f0cf210186052c1c8838d809a0e3458743af8aae152c315439186123424335414b818638e40a5838d009903ce079913886870d0c537438d84d2098c74491d10022153c81a865f072231620a5c0c31c7201340a587cb1c5e0c220a5cb3102960e6a061c0c3071a0ebc59883dd829601321d7cf210717163402640c3809a16347448f210716104406182bf1e060f2427f91748717403c1b640c38b1a3c8406180eb0bfe141c1f0866b0ca2021c361913886e303845a343078cb20c1a18dc4cf0b990bd60118025063d035606a831c8587018c53342b391f6074a13dc2b31929007e0f4801e84530d6482e41d98eb639620e9c5bb190e123c33c94a6835f196468e4137908e0bd409b40df8a421c92053c0a701bd02ae1f88851083621a42cd82751e1100165e982f701560014414419391f619c4a2b416981ea2fea095c64d2109045e17a879e821741c401c40f9877e0c041af832e81631da457d40618e5e07f4a53848f003d01360588061009a045c558404d825603e455b804d0216025c114413987f620b2095c0f9156e3a440264081825a438a030cab500c2291c02680f9156e17a454185df154202c453885ed145e1f744a6883b12862c1c5ca835302160fdc4008c4f0ea63b645588c0b131225cc0c4842321920b2c1048365220901860588a71156a020452e8139016229c407c8ab706a6013408589930bbe17a45508a8307ee27ac4058cfb1562435c65e404d816229c407c8ab713260d4c1fb806102562abc3e98371128a250c4a68ab910de2e54583883b13222acc0b48a47009a2bfc16b8c29294e0e7452e850f083e10746db82f717a63e4c0aa896a809b05a452380f9156e013454181af152505a60588a7101f22adc1fb806106a604ac55787d312862e544c88ab315260dc455c8b07128a2ff45fa878b009a042c4c98081075e32f452e80f502d20b5c0bd908f18ba36442ec8ab1097a47ca0bdc06701ca16f42c7849282d3250c5838cbd05de253441d894517fa0e748d8841f063205ec287811502ba1032095c0f9156e01840588a7107ee0d4c54989930256291c04082ef0fa629744a28943106e2ff45ca804113222ae4559864b0e5e3c5c1ce91b1062e123c59a412b81f22adc030878b016229c41fb8353152604ac3e98bf102d2250c558839d172a20046e7813b1f3e03a413d413b8c924bc2095c04d150603e455b8a93157231e44a44061816229c455a8061157232ac52e808103b101860588a7101f22adc549804d15060d4c55a812b02760fd44a28baf07ee016c5fa8943160e2e544c988370082291c4008753060205a40e987e70e020ed41ce8bd303262abc030871f0ace16e41618d9106662a840f48db11a421bc40198e2a858703a40358e3b0aee021427e8ae70a61064e3808ab5032609ee181827a83a702c453883b51526) (ReplayFast.packedGroup 6 0x2c60bb84450f8e215442c89650dba0ff41c0837902b202c450b46dd90aa259436e8afa8f5b444427246ad86fa0b0c1fe843108a24cac1c64693a3aa15dc8a4437d82aa103424e81c10afe103c308857d0bf615fc20786110afa2074649837c88c311842e9453b869a0f82230c4611e5112a60e0849d103a12a224ec1c110a2129c5dd841a87db191c35641c188a20b0c0aa840d0862111421f83ed03820fd42a3839f093a2144214865d0e121c1c2178991198a25944518ebb1d66127e01589b6893b07042a383f5058610fc1f68431093a13f420d865d00e623144b1841b087e111447e8d991146033a24ec701199d07060e084fd28fe21420e0c2c308a205542068701040607047538c4528fe1f2421f841b074a10c41c6863f07da36644b2896309ce21bc308837b058b04c42fd41c1858610fc1f6845102aa10342188701094e10a420d899112ca258c437813b071a18fc45a84e70afa18443fc8ec90bf50556380898502aa14ec0e086af1d4e25040fe86d0838314ec0aa89850e0207044868450838310c41c6863f0a761c044c282c502aa333c20d87110e2610fc4a88411088a243416183a507da1b1c6228b2104062504509896b11f60f8402382770382028424e8209048a0b940358d9102a6103c50b89bb170512761f6863f1b3622ac457886f167a0dec1bc86dd04a21a4c24f849d11ad07061f681c1041a094c0428379122a22dc1a48cfb1b3514ee2188701130a0b140aa8ccf083610fc1fa84d10a8e0bbc389865d088a1c041fb81e3120a276c0f481c31d4e0e3429b815d03e221ec4e14155858a26142188701094e10a420d84db132225944518671091e529c4c28701058a129c20d84310852136c4c88965114610fc67d8671091e25a441d896310de1c1c384865d07ea151c6a6838b0b6e031c3fc83f5088a0e748d8841f09560c7c0aa853a8ce316f42d980c70f9231d434087f907ea151c3d642c58e020b142538f4f08350b164c282c500ce01a41c591f4858b1c044c282c512a219c449c86c70d0524e614b85bc8ce3207433881a907c119c621b8f49081d10de2f28410858b26144a88701086e264c338881d03521b1c1748cf1008e3cec16282448ce3123c40e86770ce20ba467887f71e760b1c49c49938d5e2c2c0da881d0c5a0ba46ac4437930a1c042478b0d083647541fa91b7058601cc4b1881d08620e2c2db82971d4e0e3487f8609086e3e142b88f1b131b251c2c449858e0226124a8c70112a2261627e8ccf10a125463808ee90f922542484c39f05851e6e101833287d30c2400883e9130a24223bdc6750b190d4617483510f35135635a86490ef6085c16f86ab0f72135433d49718d8e25aa4b6c6c70f7e3cec3db82c705820e5c1c981430f96326c3fb473d85ca1cf24b5c64f1b2d252612689a081870aac06149418c9a121c33d49358c921ad45b5490d8d8e2432494c39d07661fe420d490d840631140c9868292130f741cd48ff8b2633ca477c17f06052396277858c91b319343e740eb9e063464075481390261fc246bc79f116122a61c588a891930e2c07688a9917622a42d948bb8b1a4edc02648a99d46251ca1585fa91030fd42a38c5a90cf19549c4485f94f22e3c53b4851886210a438183568e0b2a9c3818aa28d431a7454d44a788621c14214420b894e235c46c87e104161a82427c6cd0d051e8e366867a8d9736bc8e6444786d6111c0b981288a3b30243d140c185e20302259c7930a3a1e5a0f9c03b096601142bc8c7105ca1b2c14c81f30f72036c5e88f06906b0e2c41a48438716163216ac9d905a90006179800088e31aec2384433897610ca41ccfb706ad1afe35a86be8fbf01a48ad4095835e02520e9cc7503a5000e38280028bff185c3ef404d8bfe01322fdc5fb0099051e0a3804c8283050402645018a0201322fac5f5009904f609e804c8287050c0264149829201322fbc5f7009913ee27d804c8c3b187402646158c2a0132309c61300991846308804c8a0b1414026461b8c36013227bc4f70099141e283804c89ff13fc02646758cea01322c9c59300991af61fb89fa82330d9408c40018002274a11ac34f046911c61af86bc8867195c5ed4071886601c2013c02708e1032640e80c88923019c24848359022361a410cb7f06ad1fde36392848d5b008c3fb45958b2a1ab2049cc410125119e3e48466824b1b04092481f86be3ff2193c025064d0f1e03483c6902f162c589456f8d7215ba407c64f140d2036329920c856b194415a480b8112312a3efc58b15e51f763598c8482fb193c0be47db8f96407a3bcc7791c651ebe32889088f3b149c716475f8d9a25023adc35f1a791d1632791c885b3101c16c47358ca238fa392c651183d105e1b284168b6316c421446f39bd20e320a6c64f02991b2632a8b7a8d8716d421446b1a562103a343cf5d087d19e681984308cbf4d84208462798e61112312d38d06ad18866f5840c8c03504c16145fda5a610c22fcd4430719135622c84d48bd7177c22245d789023f8a2c6c5f9009916262fe804c8aa3180402641bf8da61b3489c40c5837e03122a7cdd300e6258a005c00b1de1152e0058a208a8f002c8fc45218016286a228c00b08a101260058048874f002c1d3451380163c9208cc00b023108ae005822a8167002c05944e580161392110c00b0441))) (q (q (ReplayFast.packedGroup 6 0x103c0a78448845b1ad41fa834d07c201ac294852f1b9208b430986b50b1a16662cc8674867715fc17780fd067620044b289631d762ebc387878704673d5c2b3422d8d6a205c2d941518a8e0fd41a683e1037a0324214808b0e020d24033806502a20b2c5dd874d083608b485f82cb047e08cc1138691071a414c1d482c3060e1c42348c64b07dd08b62a383f5069a0f840de8617045a0e343ae869107d60ff416191b71c161c42348c80112ce3524315855b0f2908b635a84bd020905461fa834d07c2151c0a8881507b208b20a8c3490a8e019c1fa834d07c206f43f2806502a60bbc0648429088a1c0420a874d08360544366908908220e343ae880112ca258c4b38cfb19ee2ebc6a48f570f261e442b089b3041e1a441a3849b094203d4640840e82a30d242a3806707ea0d341f081bd0fca054c222808d082a203c20787b1047a0e34208875d094220044b2896312ce33dc5d78d490d223d5c3c98791041e05423d8c6130efa192c2a383f5069a0f840de808b069242fc02287b0901f185c407877d0e25203e0de838d0eba44bc40040c98a8e0ba4363880f07ea0d3406483e0901f151c17480c923991f961f583fd087a46dc16147c980d6050c2fd47b181de26e43bd47138d6a40fc91082150b2e112a388c6750e131414383c6130b191b7e315857b0a8a0ebc37d46dda3ea03946c846db87820f0c8fa46ad9f2a17fc5a2464784320c722b5c4ff0b190f160c28988847320741eb83d9078a2fcc2bb89bd1a0e392c11c45338bd21882009ccdd002513f628286f4812306f4022804f042a12bc04890be89e3205431944a9a39a151c365919500762e8480e449f8d8e0b7c3db449d92d61122234cb47045511261ee85fa85fb0bf417f44418036194c25d859708d50e3e2f083e08383177420741598c2a04fe309801081ef185458540a5903a04fa049c0a5012626145be80f682ab0efc40e81bd06c207741b6844081ef0fd404980a5130a2eec20d81c108621c4c253837502aa1034222870101ee0fac0ac838f07c213844528b3d12420ec43638b0b071a18fc5df857d0afe103c30885fb029a3fb47028be887db4d3c49d43b1903a0e6630a913a871f20740de81dd071e004430a8cbb03850e3e0de881d05c23f143d841dd8ae2184c317415981ee101420183f5012602944c28bbb0836129c0aa8431088a1c041ce83bb142e1bc429981588387052430a818f872a1f342fd4159903a063c0ac8010831f0b8426a896c81ef1c040528093130a2eec20d84a705120fd417781c108621c4c0aa840d088a063c0ee839d077620046628a1712ca33ec75d8341071e0f8468180f703861e1a1c7c81d03510a261fa881d069a1b1c17483e116460db46d741dd85de20745dd841b0e221c4c380818f09c20c641f081bd03ba0a242bf840f07031844316428985de3e620eec64507d9063e1ba8445114a227c4908b95160e202419f83410c1203d40a688530c7e0e343578b0b029206d420481a2829b15f43e085830b02163427786e92006072c0c74093814a024c27e8cab10a1024e04983f505de151c26d843f086202940aa840d088a1c0432e814d083632ac4948429085e26443848707198a25944518ebb0762127a0a6c3f505de10fc22287130e22134447e81e3120a228c75d802b01a626da049c701014a30a427e841b0602136c21f843102aa103422280930afa33cc1c6800b1b3225944b18cf7175e32a450b8e131065024e38080a51852106c25384fd0602053404980c706660c0c102838101d505362188701014a30a420d8713094e13f418084db06ea05542068445073a0f242bb81dd029a34ec84e853105120e34005867509f64cac4fa83dd05f218141cd85fb142e2f5416dc889053e09520a6c4db0862149c24282db07ba07f40a68ea704120e340058cf885b70c041cd804d0b121f2433a8bd503fa4ae20eec3c90aee09341c482890a4e01342c487c90cea185430981fd03ba4a2a144c4311a7614c41c6800b09de18fc2348d9881271c040528c290836129c27e84db086205542068445051218144e18093049a0b6c69d909d071a002c33a863f265636640198963089224741c786e909de013216dc43101260c0416d838f1a322f3c3ea8bd513190e3e180838f02860f740a4864f03fa0c0c0bf8df704be4a2c196812300d615ac309862a85b7193462240938602136c222839301260e643ea880f07ba1124019932b071a1abc69d84591e990a2638080a51852106c25384fd06020a2416d839301260e643ea880f0703050c1ee806b09f615dc242853085b70a2438080a51852106c25384fd0602093416d8ea71a76075c0758143208a0f7216dc41b09b610fc2188155081a111416d42898e020294614841b094e13f418084db087e10c40aa840d088a0a24102829d1d4e093416dc38d001618fc9958d9913ea0be417d896512c60edc479891d142e16bc37488df0f0e13c4818428985120b6c720437d9af600420e0c4a7103a04b421884450e021d4c00586af16161edc3da817705ce15dc3b4806b02a6285a0acc6c7103a0ba40da8c191ee102c62ee8410814b12a420d84fd093a070422882c302aa10c4380837d0d5a1abc58580b10c8a191c36d86df0c921abc1fe8afb081a1114380896512c623cc437838106f205643f2867b142e11b43c380a50b5d) (ReplayFast.packedGroup 6 0x256c6df8d490f320c6c42a85850b0e012218dc7c1106203f41a387fd0635032e2148bcb0de2224c3c0841b0822111438080cb0ba2199c1dc83bb17ea0b542cd892f0ac21e62065c6f111f2106c208870108da1424281847508de032c028860707fd032e37884450ace0eec3f489591af2228c331831d0c7a111437880490196159a1ffc70108361f9c4ac88a30772191a1ecc90712a623443f387e90626199c1c2cec508ea2b6a1a6c0af0112151c1a481b720ce08f426141b7837a06dc3a34191899211142bf85830b02103c027838d054627dc5fa891d2226198c60781eb032240c219bc2ef116a214c4258f83125e258c48389210f2633a457d8663205a1b946078f7903d6238215acbf5175e2262057c0890a8e0d241a780af033244e411ec04f008a06f46f190bf1996067c360862d0c5601c42b989ad0ea106660448547033206f40dbc81507de1d2c29684f08333419c2a340d78286355c0ba867501ae04be283804c815f02bc2a381bd102a0fbc064c81509e21244296806a815f0d242a3808913aa0d3c0de80c922721d1c05787ff10022bec30483eb147a18ac2968751236e26b2057c5470e02022432f89671a92178c2f487910d6218842ad85ff015e00b488182b48193151c1a780890cbe44e43a985e30bd21ac431085ff096202be2ff802d0022085c40684391e9102262a38089239a0d3c05780c90e4e3e7c76e86b5025e039408688170b6d04be044834f015e03243938edd1f3e18842a391cd036e0d241168129808a37646ee878d27e212bc2eb40c9815e02241a791cd0192151c76d915d02521b2c09286c70a3a06640d085990bf504a63a481250d8e205c78e40af815e188409484dd0cbd04a60578621011247342a3834902521d240db86cb103a11943484129899202241a7812f0a9602bc31091cd0192151c1a489d5037a04a43a1857b09e104a60de8a531f22000c52586b50c92205c8fa82e3053645e4953843d042a121c604819d01b604a2097c0af0c4202248e680c90a8e0d2439387311f3e06dc08680e50af61a443378128815f02241a791cd0192151c1a4859d015e3e7c0db85e90cbe1b3406a8902815f02241a791cd0a8e0d242a5823d015e04bc4ea87c3066e26444b28cf70d1a17a4525825384a6197a11ec34d0cbe1b3411e434d8bd2022211ec089069e0ff451e91cd0192151c1a4834d008a0ba43a48125047a06dc1e18e14869b02242a391cd0ebe01145ce8bbb0e9904be044834f0a9647343808547069202bc4ea899112ca259c6a485e90cbe04bc31f8a4b04a7013c481412f93aa0d3c2f4865f0d9a47340228cf7069221542be857f0d620e146af8a4a81ab01146ee8569025e004400981731c2902be38082e90e72294c4008963175e1fa41ce908a8113032432e854706920fd4177834d07c2022417487390e921cec393841b036e1f942a5815307c211143808daf06da0b0c03983a91be635b4602896318ca25640c2824f04a609444008bd311461bc43c086e110b621dc42a81f1108202bc06a413d8b2617ea044c3d9083610a41fa834d07c203243808547069206f4044801105ba0ffc4b185db087a0fac09e45db8692151c38083f507b2106c1a683e1037a0324044801105ba0ffc4b184290bb60b0c1fe813c8bb70f64380841b0692151c1fa834d07c206f4064808900220b741ff896308520f0c8db8f9f0a5a152c7078ce887ff2ebc03987e905860e74203843c827b20043a9875d1ec60e32044c3f5069a0f842a381bd07b2106c21482ef01921c040bb83ff01120e743f4895912a633ec5ca813d0e623e7c8db816d05860ff460288031ef63a5c5e986090e52068c44280f520e20d1a09ec3d90e02106c044839d0fd2254c5ca829b07ea0d341f08547037a10a42a5874d19d214b470740898a8e03241fa842907b2106c1ff80891f3e152c09e8963175e070c24a413d9d360872044c54706920fd41a683e1037a032421483d908360ffc21e80891f2212fc4b1813d1f2a15a48f980ac827b04f457d821c897f12fc1fa413d8eba0e3409e8963097f01cc10ec1c3058504f635a87530c9604f41fe87fd058637140a289e9244212bc986821d0cfd04f64018609027a17ec0ba81a30cea04743c643ff82ee0bbc38083eb06da0b0c03983a91be635b4602896312b226445e98f7b114610c434d87811f3e21b444581531f763aac18e43d987ea0d341f080c90a8e0d245dc874307b20ffc40a906105ba004425f819d1bc615ea1ffc5470e860d241ff4569820e3772275c0450d9a13b2258c52d0af50fbe171829b20c10aee02284b11bb213ac72689550a8a16220a8c4bd07de0aec5718209213e176a064c0c90116151c1a48151239a0d3c4ea81bd1776294c2b486911f3e152c26e80030cbe292c3d8c5ff24d11a460728d910b6e04a408880e08ad3151c0a891cd037a1884116833b808a1b342b68e4d0c5508b62f4865e82a303242a3834907ea0bbc1a683e1037a05447cf854b085e08b41c68613067601ac2b4862a867718fc380806905c61f949958d2b0afa2392116c0c91f3e10bc2a58bb90836151c1fa834d07c206f41778429011a022c38083490d6a08b4034875f05c645e414d87e50412085421e880118aa104c4b2896319f62ebc1a38dfb07760cec40b8a8086771ad41fa84450c42184c301833b0b32)) (q (ReplayFast.packedGroup 6 0x142213ac0910852157c04883f5083638dc16180c90a8e022420a83490522152c0498d370d1231544ac895b0c12100c2028cf71a92248403d882d113637341c686b526e20b2c16883c104ea19d447286e6868f02441fa841b0192151c214808906920d1a1e0c1f7042a090a1b8c29105850d9e0fb8215060d0d3e7ca8597029e112a1a3ce3705863e04049871505220d5a131c2e30782098c85942918c9606f4113836d047e0f044d6423f837a08b427f91b701ae01aa116d3f3215a004433a86150b19089e28290ad0e2101de44a890105a201dc03c860e837f417c32881af0dea141428384ff06da00448db814482571d941b341078ca21df427e40918122197c1a78107147a04ac0df839d0192151c1a481bd045a1884148843d05ba089c35891bd0d59089e1a48547019206fc1ce822d0c4206f41a7812b020e28f4048865f052210f416e81c3002216fc04583af217e08fc11388170d563e5c2a9858c85231ec41b6422d812208b2139c5930c22174c2c6862b097a4892123c3710de902461a78107147a04ac0df839d0192151c1a480450d82013c0de8de30252094c85f9243033e0e5c4b08247042a024489e84e908ba17ea129c045009e3412083c1070c420d3c09580c904e6094a094c1bd025109ce2998107893a0bdc1a783fd0256022406482731002374c3a98edb0c1219440838291116e0e2c2fd8e290ded041e2c5804f0bfe1c4c2e985d50976041c26b91c108c909ce064834f0a8e06f44ea81bf04e6294c1d6812b073a0d244b28d790522162c02785ff0cbe111c16e8217087a0b1c7b1880d0c4a1c548c9846d0926143c088429199f603241a78547037a0bdc1fe812b069229142f1865f008a378c85f80f5033e0d1c10482908953022440942738a8e02240df839d067504ae1a7849d02560d3489c412b8192151c09584a900d609cc08680e50cbe178c64a427389e2127413944f189e2152c0df839d1e2d13c6254834f093a275452580890a8e000c94e8a52895313c4254854a89e306fc1ce8f17093a13c4139c6210bd2197c366827289e3137424791930cbd04ae0df839d011203242a3834905c61d7c100865f053a12a42a594c304c617a4310812b01b606f421e82bf082606748f044a9869e12744ea8a4b00060d34529449d837e0e741a480c90aba151a19cc33910010f6671d83c50cae112a1e2c6f5129e0dc627f806a837f0f141b883d90ea606fc1a780890192151c1a481bd22a63b7424e8045021a378c027849fa17e067c0ce8e0300d641cc03889ac893b0d3c2a3808907b21d4c1e29153037e3b6c76e80c90cbe205c2f186b10bfe1cd422343c5878a1b4c32f85e3037e032435891bd07b20d3c1e286bb22ba1b4c2a382e906e21d4c0448349037a422c7e28f1d00d60a34232c6fb1ea63d221e2c3710c4a0f640df834f011203242a389d51db63b743b286c10cbe3ce452987150fd2254c5ca88b30bc61ac48de85ff088e417c51e83fd1b6e0f146e944479f2a2d121b8c3d9069e0dc436386b51db90dc60df8089019225044b5837087cf0e2c4a0849c87b30f644ea81bf069a0d3c52980c90a8e0d240de83e70cbe01146f184dd0c4a44e438a804f0df242fc2ad866e87cf0d3c0df834d14a60f644ea84c90bc61ac48de844707ce3e52223c0c90a8e06f4044862b0ab61be438a90050c4a1b748618d9100d2036c13086de87cf06fc1a7834d14a6178c8de86b1099203242a381bd07b227541f380690dba189438a87e907ff1be44a9855b07df2e545d9862a87cf02342bd83fe87b306fc1a6834f14a60224064854706920ba425486cb103a06f4845865f07d63f148db85e310021ac48de89631e3a464c3168baf07ce3e543f4828d058e127c0968f530df50d360448f4f0a8d06fe1a780890192151c1a48621037e294c2f4865f0bbe1ac40de8de31bb2004c033929c867720543fd42738192151c1a78621069217a432f8903037a013c06a833b227106fe0648547069e06f43f182730c420d242f4865f0bbe1ac40279139037e0b2619d80d484e71884254822c82231984333863d05060c9a057c1dd06d9022606483490a8e022405782e9211620741f78daf037a3f148b5863300d606842b887ab088e302412191970c220442065c105007a175204dc0450da6026c14c824a8193473429d83f4815f02242a381b70a8e0d340658089015e0fd431283d908da142479c84c308361c041a480c904e61f0425882b512c60b221ecc089015e18941ec863708ca0e32237cbf508dd12464b289631af211be5d7888f0ccd1196065834d0a8e06f413984b107ff184431542738c2e12f43d785d3042a165a064c0c9083606f436c827308510f6604480af07ea0bbc312870107b23e0a064c1bd019206da164c5ff037a00b431585bd0022182416e8217100616541f582c901b50f660658547037a15f41a686110c5616342a284b086370c6c00842738b1617fc13981330ea10c6e8e0872484e71c04139806905c60a6c21e87e506da0b0c03983a9274235b4602896318ca25648758bd3030a34a4487825681931cdc06440ff81fe03f402441998abe1d8c6928bca8197151c0578415011218941fa834d081e066420882ef08521114380841b09960f645ca8b0711ea36c45e590eb0de21ca43c08893110a032c18981eb03da1fa410882d512b2) (ReplayFast.packedGroup 6 0xc3c2db85bd03f21224a3f8ce2801303a40308009061e3d247ef806b0b1618444548cd50b1a3fb4635894685f731d4774400980120fbc02e41d39e623afc3ff40e78a021c1a030c2fb0ff2074c11580e7218201842de432b975229920e9cea103a50bee68d82fb0b1616cc3fc843908b21f6217dcd9101d246fa159c2d701d203b20d3c8d500d506360a18f0281f70f2c464406188ba10e2004c00901da03a416b83cb20460e2c27f88ba801310c40308357087e0fbc1fb947f085210bc4c88da912ca258c4b48d7919f623dc48e8b5d11c6093427783f707c20acc20790d901f61f1422882fb05f20d141e58f03055204c400480438c12210a004c40f01f611142e680430012211c0d3818c8567024c21883570b160acc2d942eda64617ea159c46d1bf101861598f1700c2235481142b388620acc2148c75087e0fdc4c8896519f633dc7748c7908220f84195840f21b237341768cf307190cae63a8d9101d216cc5dc86d685671ce463a94a703a60acc3fc806700d20cac72243ef91c609da1f3c00b1a7e0e321ecc1bd1f890e5e1c580ed1e36013429385b2870b1f4c4a2894b17ea2cf4330910086e301ac2db81730ff10d36161845122590ce620883570ece1b64049863f174a3e0c207846d1e92142209fc8a1027d0cd623f8b32863b01345a7839686370e2c189cf550b190aee3f887f5053616342fd8b4b1f990ad6282858c852f1044121c5dd08190606074813b0d6a350c247848700d6021410a81808473090412186d3008d067e18291c50109066e3e586590cae10920cbcfb911760cd20c8c4ff0df903261018695178d02be026858d033635aa048cdab0f0a0b044d0408982860a8471d83dc80e302442a38071069203242ae81bd1b5e08e420d83f5015e46dc1618073122626f40448ef508222074056840f03223e6c678838d0c4a34fc00582a109261774316840d0c2a16f49e480da832302442a38071069203242ae81bd1b5e08e420d83f5015e46dc161807312c60fac40e875327662022057c81d015e4902056c1910a8e01c4174808901920d240cb8741033e02b49598571054218442c99366815b36bc2ae82e91fae1dd47248619081202b42ec914924820a5c5d187a104850a8628386570de9083e201876f041e2fda144c59307b1087632a8d54832f151c064808900e2065c0cfc6bb037a20748a98f070c3218b20cbc09107ea002c0cb82c301aa024403885470952106a0cbc09100e2151c0cb890b0835065e048800b071a01c42a380930a960fd4044819705120d5a0cbc63f056a244c4b18339254506462a380712906032206ac073228101c60488313054203242a3834901aa130c038840d021b043402786c1008a06f424f8de280e3024406482a106260354261804f0d82065c2898625085e024c2a58429008a0fd417785470692064418d88550c1225640de82530c5a125485f8071038503560488313083610a406482a10a8e0d2426e86210d9a1d7c02283f5088a0354207857f037a2e740948dd9217e01ac1c68ccb02e6248c10e40d5837a0aec06a41978122032415080450112151c1a4819f0c120d3414881bd1bc60c740cb813d081d0d360cf860901220c4c20d80c90542011404485470692130c360804f0ca206f46f182530c5a376485f924300e217ec4d681c308ce02e41618215097e0ff435289631aa50cee27f9440833f0244189841b08520a841fa80890192151c1a4819f009e130c1c6875d0ffe258c0398370833f0244189841b01920a8402285470692103c0de8de3217e06740cf84c70c5615cc18e84c30d8201c44d6806b097e258c6e980d705850c7615080c901220c4c20d842907ea11140448547069204a426e838d0c4215fc491837083230644214431b81220fd4177854b0a26395c67443138a8e032404482a1102a0cec456857307ad0a861a6802084fb041c27f917d009a16340cd831a84eb14141b64021812210a41fa80890192151c0108753085e1d741c682750c4a106c32884290e2a1bdc12681bf05860ff460242758ca21ad437a827d04ea4d3a13ec6510cf509d640b85b7126a3da204ec64907ce166499f858c804302740648547037a024420d841108520fd413a802107723d5c38e83fe804303242a3809108360fd404483490042258c4b380731a920b0c13e83130f2109f6048841b07ea00844b180730586259c6a4891d12ca03242a380890692157c2b0827d0122111402b88e708360fd417780890192151c20a8349052220ac2a580931d764dc427989b305421b9a13ec41507760c4c13e40218192151c0de809108360fd4044834921d61ffc4008afb0c120b0c86e8609070a11140898415063a00821c2c603081a0d1e861838b21e6112218ec3bb0df20c4e1488092804326cc422859b0f2e20fc498802111b6134c2d5882a84eb02740648547037a024420d841108520fd422284150c4a1c5413a86f90f220c4c1dc8931125e35e41c2846e84eb106c38a8411088a156c2af856104ea09f41dd859b05a2124428189e685a343ac3ff884d100109f63f48dbf12a62e54875880105aa101415b427588363d5c1f78952813b024420d841108520fd417784450a8e10541a3855f0ac209d431287150fce31544ac895b080610146bc88a31a9201ec378879311360b4402883b904fa027418e846d0432))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112c1fa85930c2217ec098932d10de12e2225c243011a164c0c7861107124ec42fd850702822bfa1e7c08d0896090e002824286f718ec31e82c3172a2c1c6308c510e5203fc4428f23227d0d16328837b068a18543099183048e00441e7814304d2346437f850706110e261c4818e889718441bd4005800a0024a00400587ee00121a2c77f0efa0d14224c615002110962f48a868747192c39782a1048e19d40a085fa800b00145cc8c6e87431b543cb437b8ca20d148c1825e868b1dfc3be80110292162427f86eb236500161a28009011a00141598c6f12862e541bd8943172a05f40c7850709fe2c1c70e8189074217a473d8a56874309dc0389023060a34ca1bdc7650b7e262204fc3530bbe027a123caff048d04d61d183a1026a0dea002ca7f06a631bc4a28943172a2c1c61285bf084a296417b8f930bde0012212c75d152e19443a991830c22097e12f84ff0a0e46c403582a90286355a1c4c4ff294d097e5af877a82ff192c39782270ff208b427f91b082fb18442c9818f0bf613fc0a191b105ad0236004808d0bf9054617b8f931311023612f808d02fe05f43ab8009071210fc1618d4107e225944b188a319f60b0c049845107fe0e340a881e904060fd40568cb287ff24741c18df482a3192435a8151009624fa1c4c757071200249a9875721a10f7e304877a82ff00240be83df012610340bf850306ae10bc6fc890712360e0c85843df8eae0e1c2f48389a1a229aa1c3d0d114d905f6004907d0851023612f817d011a002420684290862024c12f850306ae37e4483891b181e0e0e277818f8c22164c2c6408d80124b4c12f808d02fb18442c9817d0bf60e0c0a191be82fb39942c9818f0ff216342fd91b1070e0e240a484f709f600440be82a8811b00241ba8345011a0dc43ab825f0c22164c2c684ef0bd22a142a390b1165e1f4a1b8c69d152a290c31c80c38a8e1f4c67289451296250c0f681eb123a35245ca80c2811b0c041e5825f0c22164c614858d0bf614a403a874b0fbe0a64046832c868b2a2c0048f86866b062c41642438822103c0048242831f2ee43f78143031d0ace0048c2480eb01d4614425f801230940bf40c399d226443ab90df0316030a0bfc4110486103a091c17f23864002046ced107961fe418080090566048c315852d0af615143a5808d0ef6097c72042b3a15e05fc154c675089109ee35a89b8822f0bcc08b426189361dda014c0290fa1076e283833483b3133409b41998ba6175425d886709ad057e27f804d011302240a48fd681db1aec10a86aa810f496c520407582862ee202ec5bb1ea60132004c075010e002440885790c6606e45f987f08013021c03a80090b1636447ef8f4901ca11fc06d805d1b223d2423f80db01ca3f7c035858b03322bfc32c82610dee184469c85fb24e64b9a02ec8c900d60c248d8825f072618443ea850b0b1900260af805d071600241fa843f010e01d42db85b30332031c072847f05860b5c1bf80db073e0a3432c8881230a03b444f415f801201741fa82ef081e10a426d843f010e01d40388431085e26446628965114633ec65e80fd02be12342528bb90ce1057e218899112c63d1c48e8965088a0d5c2898b5d10aa0aa40e585cb0b92356c3e8405d810e01d4004807100ba057c0ec9119071616dc06380e5250e0b5a0ecc38b03332f9c5ab91b282bf01d4043805d022600240388a3f149e079452287d3128a250c4a6886f172a20ec0af838b0b6e2f9c06380e505ae0e748d8841f1c3e446462889c706f50176464838b0012021c03885b717ce46c402e41959db6434451f4087906a021a076cb952155021e004819507ea10fc03a84db00e2066407682c3010e0e2c0048f171b4a1cbc32590c3073e0bbc03885b706e2031c06d82610dee1d4c96f934481db0d14076419985de23242148431132225946bc80930332162c7a481db08da37e41ab4199885210c44c8896519f60d0467b842f198a08244b180930822103c7a38dcd071a06640ed86b50d3d0666214899112ce35244b28cfb1af210441ab819903b2219407f419580ea002415985bf0b1636447a480e5032a0b5c57f827b1b4a0f7c14683ff0c963b8c2bd86110c5652242fd43ff9ea6431c37e43cd8c220c6a159c075032a0acc1a2838b00123c5c88c839d00e216dc0638ef925250ace00480710fa6250c5ca819500ea03b40bdce1d0c120c6a076c17b0b1e0b5c57f80ed236109ee8de8f2104f503b627f80ed215a036a0cac075056606521a2c38b03b50ace1c588c903b716cc59d848f0ce646ca0cac00900e21f4c4a18b95071616cc7a9858d0c12206203ac3ff00ea20442bc81950c6605c47df407587fe002403881db087e136c21480750566103a03ac3f505de0f8486c88ab19f62ff44b2899108620e2c2db80c700ea242418c41dba576076c4a140759e360d140b983cd21ca01d21a2c2d71aae019403a41db972a076c1ff8009071616cc2db847f1e3601342fd85050c1218540088e1d068a0c2468c41db8012076a204c56120110ffe00482b304550e5e1c5817302da0bec2dd4345872e46c2159c38b1b22184478d85fa8187030c5ae41f995c229ba07dc3f114c9002607d800920460f2c1c584ff117603b207dc0fb00130acc004406198fa199a004c8e300c200240fc42fb809a3a8c2fd41f985f6) (ReplayFast.packedGroup 6 0x4d62a3813515fe0e2204bc097011a014c3e98943172a05f457d813e82fb025c002808d00a61f4c4a18b07172a3b0c25a865118c604fe0be8a54823f126c07fc5930c22174a06ec49b0c221762061cbed01861dfc7ca40c3896a41d204bc09f000a014c06187d312862e546168e1d0c122fc43e98943172a314458385bf012e054453040c38b622afc53c8005011a014c3e9809f128603ec5ca8bd314ca002454d87d3128a250c5ca8b0701862b1c31b805f94ca268c2f982f71f26017a061c4b50ca2318a04fc05302fa0232047c42312ea107a02fc8571169014e04680050012030c04f843f081a103c161857f00a635044b2808f06920d5c004845100e209dc42a8135008a18d431b8aff071a1b0406e86f70dfa0f8c2748ee300bd03764998249049607fc767408f813e10a40618053081e0024206857f06ae10fc1618d4112d220ec4b28cfb07e211142288cc510aa45b486c81cf0c6e18ec07e883110e61f44031c2cd07e6023c06e4053813e103c1ab84290186023400287530eba1d8c3b2838d00a625940318651099e0fd41a48cfb001210342bf82c308a209dc09a8855008a1b048c2863d0c7624cc07f8249041244fa031c40f001210342bf835719f6114442a916d0c7a018a029c08d08521d741c686510ea6001402984cf07ea047c09aceb704ed014e1ab84290eca1d8c21f8c610de20b0c0958f310012014c20640638c7603fa029c45110e221e416183f10afe111409f8907118617842e28e7b00c622ac31e883110de04d402a805308f21c5c0d58667133207ba09fc45106f6214a04fc0c30012027c3438009027e296c9688d40827f4b442ef8c1c813f002404f944681e7073c108409f80121a1c061800901e62aa454883530fa62e5c52d83f10eca1f4c4a18b07013e2622079d2d100123d942ef80f2823f2bfc1238069294d03ce630812b001229641a986270fa625144a18b0705ee38845fd80f31169030e08f8445087e0d5c207813f01860fd40e9896519f633dc12f838d0c6e063212fc3450119074e1fa8009081a0d5c214843f011a1b64222834503a60e32121c4b30741074e83487ff18a22f2c0e989130b86304a0e9c78111721ca431b857f17ea133445a8137022e11cc22b86610a2e13d209fc11f085202343ae83450719047e00486870186074c08f9037027d076627f853083a7047c046800913162a440618a430a8e1f4c4a58943167a2c1c1a28911152e0636a598e671351048e2e381d8823f007c046875d0246047a09fc5df0fa60d6452241238eba0d14a24411f80120d1454b40c3811a0f2c61480c305ae1bb40c640c387960c0461482d70e6e050c12f8d19027d02360028009011a030c08f843f086210a41ab82c307e20e0c6d4411f8246047c55f8a95273a151c2f68bf11462013c55d411f8992047c4c18a6d1d7e29dc53c885f0a8e28fc52a863919ca40243e98bf9168607ac29c89430a3211cc2b182ff11d1047e08f82c10486074c531424384860b0426492cd0e060cda160c7532736093e25a8f131f2a025a121ca650582074e2a391a68247048c5398ec121a1048e264812314da3afc53b8a7910be29549a2896512c6259c6bc891d1a921c346078b5d0f221e4c29a8251049e4bba091c4c9023e0e1c1cd8a632746090c4a18b9503a6048c700439b861a1d5c381839b12ca258c4b38d79123a35243868ce1181e2d743c892a10a6a071443f439b8eae4d121c3d0d105830b044b288370b621f4a160d39b14ca074c091c609012d047e2a683868187023400480c3087e10342178513081e0b0c2bf8d4112ca114442a40c38012007c797875721a21a1a046c005011a0a64061885f043e024a061c009000a0234061829906ea1324160811f08620e34091813987fe258a091c431071a0a8c21f939b0b7e20046748c510271047e091811f14ee2b145268d2f06e3250c5ca8c5c823f4e6c6c5811f14e62aec52485471a5e40245fc8bf1128a252c58f884d123a352459e888b0dca4a84801868c823f4e6c08f92cd27360cde4008c5107f6151c8048b43180211e420c42c1a73610a48688a78853312d404b86c90d8218647ca814f1dc23c4c184934d05823ac41cd42438cf21f4a061cc29011a00246da83cf05320c2c0c7408d8012023406182430e0a2aa2121c08d0012030c35085df0125047e53a8547023e28fa061c375018610c421783570a260fd4207840d0afe0cdc21440c384862a9c5548aa31d7a030c52242439eca177c091c37115310236004808d0486024c1ab838d185236d4091830b079e07a40fa8b6d120e2e541ef8292879f0f2c18083ce82470f2c180829902461f7a1e7d04b02470cb41b28122848702340048687043f4e6c868408d9852001400483cb08be1b04180836525ca0114196923701d60a6406c8783095e11f410f401f801251c2002c009011a001421f842904861cbc32583cf071a1d7422582c307e235044b28963114621bc23283f505e20e7c1bc824d0dfa4d3c00f90f488cb00141218009011a0a5c207845d8e5e0e22225c08d02fe090a1e7c08d048600240bf86b51919090e00284db04860014214843f011a0f3c1c6875d08960fd42c986110bf604c45ad817d0585112e0028357079e0e34214875d048600242068503011a20044b28d7922261c041c443cf8486001421f83cf0586)) (q (ReplayFast.packedGroup 6 0x303440382b08567001408a4289835a01fc03882890fa625144a5894317ea2ebc59e8b95160e30bc4688a111c1a17b44608a3285130014a4b420f8af2424c3198b551f2906b62568a4900fe292c48180710fa6083c4a28943172a2c1c9af81ad00e215e42df8611232a39540f2843b100226243a98f93051244620d6c005175e2fd45298f01149204b450f85ab0cc1049640e8ef505d23034380843b0ea63f5c0d68b9080ff0844160807e812f20740de838080ff01fc20683f50422103c2bf85dd08221ae42bc8125000a106c222851312ee520c21f407f800a084403f898b14862a5454f8071012e1f4c4a289cb06162a6204bc07f1486084461286b90af2025c092c6510ee60b5a04bc0051522309454f898b012e04b4022856f024a1a1c1d983f712ee1704632407f84220b3418580050bbe0acc03882cd0ee6309408a8c0d0d0e0d0c1d9807e86171dcc35d8735043a0d3a17fc9eb14e50b5e022803b09da12bc1f18dc3092d0b3610882b3058200142ef8c251e5e0454551870b008a15bc092868715ee25644a98cfb172a383411a83f713110b0635d82bb820a00f601e82b58c22164c2ea42b38422177c2f48a45009e290214cc58d052b141c154428d8a0e1102108c45f00ea13920cec3c3051905c640e87730ca21ae42bc8dc71efe2734170806b037621240ee844882d300145398ac3025a2bda06ec83d0cc6261c108400581ba1d0400240dd81ba2eec00240dd81ba05c40ce40dd81ba05a422f428d86da110a06ec005102a037212fc4870281082e328820b0d8212d430e86ce84a328ac1ad8a428497194c1ee42478b263e540ec421f8b2619443e7800d060908464c8875707d625245ae41838b16060a085ce9721f239ec17b83fd0215082e2c986c90ca21ecc05e8fed0212076e283855083b30ad42fd81490021075e3608c5683ab297c52c8caf14ad074e2c98507086611aa0e7c5930b1a17ec04c9384836f02642c641ab8356165c70582150f5e0db20d5c6511c9e1f3c006c4bb0019068e1c581da833b001440a81b70fe10636a38817f95361b0c2f4804f151504a61b5812881e703cc87c417d99d2303c30488e482e3419c002416d8bfe162c69c829482d3001440a8b031e720e2c3f88bbb0fea0a6c18583d711764642080c8610f02040418a414d9fda4fc41e392e2827f1dcc8b241398412459209ac30501b20cc207ec857067902fe2f5898e8057136c400401f85e20e7c7de8cb4801f2ff48ac88b48013184c3c44005800a4f0400288111f8e007c2188009081a0014289802b071a002c00780bf08a220442bf834d297a0ce205fc0fd081d00ae00f85130862136c004840d087e0014342800f005602fc207402b88a20b0c2bf88b510a61f1c455889f10b251fc1fa8071073e32f46a68eb3265a0de40158eff04a23ecc4354127a0ca246200fc01f000a03f640880dd8b26184415d40bf902251fc2c98611031e11846d2873e815b0d248538070803f0acc00f8004812f2a6431c8a9480c718bc029d45d0bf5007e2bc88110fea1fc45f981710c65005e0a486150bf5003e6558005801e10a400f8053000a136c00b838d0eba018c1fa807105de1b3404b872f10021d843fc896503d20e7461b4097812610c409c8990802f007c03a8004801f025c038800f000a014c00f801700ea192c39780090d9a25ac3fc87610cf636948c48481219605c405684530b6a08ec41340ad808a227204bc053003e117400b4075896a03fa00bc00f185a007c0298005002e018c038855880c70014029801f0406105c36680090b2618442fd82bb2022470c32d879a802f3c6435984b50c921aa434c893f0b2e07540458c6b002e2ee40dc83ae801f014c0bf8005003e014c04b800f00c602b2007c075012e007c2df8005099200249cd80bf01ba260c5368a7714ea28fc5f8863f0fa60bbc20289451296250c81d800f167a2e542c0876d04161a2a06ec097043d030e1b887d2817f025c9cd807506ea007c0048a7913462b3454d918f158e293c31f880105de25944b18969198a228c42a891d1076411c308814c812f001414c801e80eb01d4029406386020f2c00486cd082e080c3cd91c3178a3c0c68c87d517aa24cc6bb8011048a06742ec84d90e8a4004341401f80a6001400f8071082e09da00fc053000a002400f843f0852103420784db012e0b0c031843100a6192c3978009081a10fc00287f9073a027c81183f516521b344b583e10ec2432c33a8045231205c40b681271e8a17ea04fc57309160762031c4451322018c4b283f519f6334c20b83e0812f014c0bf84db00121034214843f088a014c218806300ea0fd2031c99112d220ec2bf89630e1e259467d82ef197a35344fe8f4710aa03f43c388250c7e21c444380630421007e5ef80970816014c00f8005268a38743a986090c961cbc37b86f50ff213fc282828d00d60e8c3d1817102da4f240eb81a30ec202fc26f8e54812f014c0bf801f8012007c7ae407586020f2c03a8c29072a346404b9000803f007c00490cf0a9a1d5c90940978e862f543ea801b011b142c2c44053812e014c04681350009025e04b8357085210fc0028053011a136c04f82c301860e3474b896519f633dc5fd8c1501ea0372061c451058604fc4008cc512ca082467d8169018504fe3a9824e812f00140468053012e) (ReplayFast.packedGroup 6 0x10e40a9417f800a4b1a0b9c701028a04b20b5c6291f0a18b425d85770376124c0a9cfc30b7905160df905f184618540ec410d801e0dac0864127903a1fa41ce8463035208aa08fc6bb029e1dcc4968735043a47ec7ca81090ba9045635d8701025a1dcc8a940f1828a004204dc6bb0af231c4364809b049d025600282e90d7620748a987bf0ea63c1c7f987d3193e29a2044c16502ce0c7a03cc005001e1674529897b149202243c587150fa625144a18baf172a1fa41c58079082a0fdc6278195261e200430486510ea616342fd81d909fe141c0a183dd012a2c6c035407995d61c543e98945175e01e43f440b98af20e2c35d804503e613b4244940e81372e140848f0680f3250c5ca90eb160e252c6a4886f17ea059c38a80610f8618e431e8f9300f221a444588bd1196181c02a8257077a0ff401c8e7a8113001452487d312862e544a28baf17ea25ec529800f0b3a293c1c58089147e0794a4d8c4f10022f4c02d86090ea6026c68b87e9261e17ec0a180610c6a3b7c21d80948137003c1c58b07172a1a14096870b0e3e159c4938771053e41940ec911881131f4c4a18089000a294c52487d3128a2ebc3f4839d1a2e293c4a18b07172a2fd44bd8685001e167440e80610f863b7c31c8f9320ca1dcc48c83eb07fa28f40df8e0b038610ec3888011037635ea044c005149e2c1c5ca8a4914a61a14380812d0e161dcc0df8a3d22320ff47c9812680c3059c3318f41050620aa010c2e10021003e002800f0042130c038806080ff31447d5807880c300140308963125e22ac01083570836003c2148715081a0fd4222807f12b235e4479808905de3e4c87580d300f2166c013860308f2160c06685ae80ff001420d8445142201fc1778f9321d601e2044c3b903da3fda03fc8d120d6166a03cc781025630047d74061800a00841ab841b001e10a438a840d07ea2fd45d780730b4a2be43f482c3087e0e7417788b50a2601842c98611033206aa030c40d081e117c2ee81bd06d610441298dd901ae377470580f127e100860108a95001e2a6c0388005153e290c91a8a6d0fa62514039822514b1008601080611492151c0028a731586265c03bc7d3106e27aa030c00f0042018400291390a8e1f4c4a2894b128620dc5fa8b3d172a30bc03b8079246a453203ccbaf11a229e45638f6b0c6e1db449540778a8e026a030c00f004201fc03085e900ee48d453580750d0d01de2ef817f15510186002802100fe151c342800f15aa29f43e98945128616a45ca8b0718a23bcc6a68e0d17a621d2010c0771eda001403b80610112003c01080b880ef001400780610112105426480710fa602e44a2894b1286265c5618abf15762ebc6a48b9514223d5c835927917e2166c3ff8079109a177c03b879680f301e47bc8242817310543e9894517ea30bc04d82ef0fa625145d78a1111a2250c5838b9512962cf46a48e0d20ca2304563871520d6166c4d9812b0f25026e00287d3128a2fd46178943172a252c59e8d4515962e4c40092090ffe18dc0c5854101f901860078061184a13940de827280c301c403085df00ea2a8a030c075000a177c044800f022a117ca3887150fa62bac4a285ab17ea01cc030866124de1b041b58a5b03d218d46c6823d020e0b8c11f4089800a003c89c807f895a01d44814013800a4b52007c07101120d5c03f838d0c6e10341fa809b001e0bbc08f400f881a10442ee840f071a139431b83f5103a0bbc6d781a907d60e7400788ab01ea25540b9801301e2337405c86111692154207ad1e101ea0d0208fc00507ea106c21f84d1023e0c6460b889f0b3e214a08fc5ad0b4640e4653409b800a054c2bc808900fe0d5c1c68637081a0fd420d809b08da16842d588b510a6244c4a98ca7087e30341308434813700140a9857900fe02241ab838d0c6e10341fa841b023e1b4c022803b013613b424d84d107c61164132800f092e244c034852f0d1647943a991dd035e19d40af409b81363bd208fc00502a6022403f8357071a10341fa841b088a117c1f080d1023e10fc26d8574823f3bd460687010ea6047c624415381120bbc1fa409b85d20dac04d40d3877618140698c1682030ee40f69018811301fc0808a95122205ac54b8a43184a01c40028a9f13161f4c4a2894b12862ebc03989cb167a2e5458388d114b22a643b6831502a610ec3088593011217ea0b5c101148601fc4888251152a2a5c0028a9f13161f4c4a2894b12862ebc59e8b95160e23443b6816b0f8a06b418a40018bce00044dd425185ae09420d6c3bb1df63452080c101035a3db2185c5fb05ff050c21d8088835b04040d680051586265c2ef8aa30bda28c416b87d3106e18448ca82fe859b164c3088579212618ac2fd881d28b9040603f81ad02020a2421282cd00e21f4a166c9451296250c59e8b95160e2ebc50888d117ea30bc19b4289800a50ea080c07f035a0a24166810105ae01fc3e989451296250c41b8bf5175e2cf45ca8b07185e2344508830b066f18dc3b683159c1a1c62185c9eb290629d2080c0051596001431b89ab0b7e0b5c08987d3128a252c4a185a9167a2e54583876d05de22d42c188411c1a0402166c1ad05120b5c03f82cd05650b5ea418546859b15e43e989451296250c41b8bf5175e2cf45ca8c2f11a2512431b8f6b0eda24ac343881d037a))) (q (q (ReplayFast.packedGroup 6 0x48e00286d90002047c539878b14922b0c4cb8baf17fa329c57b8523107243dc0b282851249047e000801f1492003c0868005103a2b0c3e98945129601cc59e8a5f022e499494a94bd17f1045e1c582ff017a09d4026410d903a03fc308862d0c523e1484981bb0ae22d9426089f90b7902f605c82ff236e0e54097830881731cac0af406d8a0a1542000c005003e003c2ce80b900da44e43e9894517ea30bc05e810d011e00044e2410d8c6e1f4c4a28baf11a22fd438a8aeb0eb21fa2000c005017a16743e9894517ea30bc4e58073003a132c566838b00021844123858d04d2101c28384ff01bf0c247af4001800a1f4c4a28bf5185e2ff4402895f0fa625147b58637175e23444a188f5172a252c59e8bfd1182159c2dc8001116a061c2518116817b00142ce87d3128a2fd461789cb00e600745d788d112862e544a58d49158e2b1491a871515d627143f48167105601844f3850f0c6a3ebc3cc875305aa26c444985070a0a23c41b68e39014101b605c801f001e02f406f87d3128a2fd461787d312862e544a2878b0b3a0e2c0478a3f00e6272c52a8a77002e0bfc2fd804d0c12184c283880300220c24036408f8fa6250c5ca894b167a28144a28f6b0c6e2fd45d7811b129a20ec086897307f6016c4b7808e821b18dc3b68a05118201ec1db889b114e345206fc0bd0172319c00f8a4b14ea266c007859d175e234457b8ca70e3e20ac0b28904817b037c174881d0172007c00787d3128a04941c580bd023e01cc086941e823f1f4c092929282371c843f482830cc5043600b82ff1fae17ec02686230c2613fc78840ef903a06a41ec91b681bf02e4096801f1b16003c2ce80df1a2e1f4c4a28bf5175e30bc5b68f4115da1fa206fc0b9003e003c2ce899b14962b143e989cb128902f62c58611036e03fa05cc005003e2b2c31b8a53001e1f4c4a58943167a2e5450280bd017229f406f80c315a9037e0028a7d0db21f4c4a28bfd17ea294c4d5878b01be03bc55691bd0c220c2c02a40ef8c6e1f4c4a18b9512962cf43b68a0518c203ba06fc0050c6e26ac17981eb20c608a418b8b6d0cca058c06f40ef8fa6250c58389450c6e04dc6d082ef0dde22d205cc005159618dc3e98943172a252c59e8a05017a1db407785bf01722b546a28bf1066a2fe2077c005159618dc3e98943172a252c59e8a05017a25144d58aad01de2b546a28c1517e22fe40c5812281df00145568f61181a4f347eb40bd800a2b2c3e98943172a252c59e876d128a26ac98589b517f220040c5882d1c2604da010c81d1fae1ed43db8571004102e640e820f079902ae40e820e805f16142c387e1212620bc5d3401f817a265c05c800f003e0e2c01780790b3a1f4c4a2894b12862ebc0398d49172a2c1c7ab8a5f002e02543808d1715ee1fa41dd89e712fa02ac80440bd803e00bc03c800f0b3a48d438a8aeb0fa625144a5894317ea2ebc6a48b95160e08bc7ab87e90776279c7d787990eca1d8c16a8161112502e600f802f0f1601e4007859d0172265c76080050f164adc3e98d172012251428d8baf1eae2b6c96d40b9800a1e2c95b923515d61f4c4a2894b12862fd45d78d49172a2c1c1178f5725b6018456d87c30a363ebc055c7990eca1d8c16a8f93056d007e007801f0992178c002838b155a1844189408d800a2b0c3c58ad1198223b46078ce913220aac29f8e8303162cb200fc005001e00bc3e98943160e2e544a2891d10de2ff45fa838b00f216745478075155a2f2c04686d9015629f46288c6100f62244051800514fa29a49d2801e815700140078075071604349c193af0147005c05e408d800a2b0c3c58ad1198211ec607402f811a00bc55f800515864b240518a850d76178c2f78aa3057628c2051c00f0172046a017c02f000a2b5403c808d14f20ecc007838b0fa625145d780730fd24b6c5328701002e02560838eee805f023405586bb001e0e2c03c802f002e3c1c05c80a30ca2025408f843b01de0e42051c00f025a0f3411582ef022607e41d98af71aea40bc4ac8953014633ec0a2cb9507ee313c4008bd30312171441440b9801e0e2c00b8f070d7602e42bc80530c26004410b82df1e260dcc12484d90b6500be35d800f261e046c0178773185a0c6c30486150c2631941578010805f04b4017411b8d7602e42bc8c2d00a6182430a861318ca004438091e50259014e1c580530c5502ae03c808d001e02ac3e9894512862e5458383cd000a29f43428aad028a31847798639046a2462055c0050172026c08d4055800a29f44d58a69274a0bc41cf881b1a823cc45e9836f0aca3eac20f82a713be224c169805100aa411c77e80aa828b001453e81451559033e1fb80ce82e701d41e641459de60bbc62793ad242d02563b981070542417c0d784490551023604a8abf0d76003c1c5881d011a118c8d44095812a01e2093c3fd21f22f4c4328874812b049c04a800f071616743e9894512862e5458382ef20ca38340028baf11a2268c0398a6502e61f9c3f48adb0a1e0e745fa86851396018456689190c6a05141f5929b0ea2070c705831d051e308c1ee81538a0e1bfa093c095001e0e2c35d881d022a049c046c6110bfe047c0a782b5019618a47f685770119049e3e98945175e049a04ac005001e0e2c56a86bb08c602540bf8611023e053c06585d5204e) (ReplayFast.packedGroup 6 0xecc0978a7f0fa62fe44a58943129a2cf45ca883b171a302c7d5882c825f18442bc83f7025d04f60078021005201fc02082b30e4e089c09e8a9108be049c6f0413d8fa620dc05f89eb0d0d049e2bc82b080ff0bfc308813c8053003c010807f0c961c9c17f822706da00a449b8fd70cea005a060c06d012f025c272405584020b94104924680430104007805507ea0e3420682c30182008420881c101df16fc1fa82c303520346039896311560bc41fe80d51f2638ac4c440c1835201cc4b188c507520bc4222843f01a6255c1f88d411f56107c5e9876f03a100860d483a9071a01b4010840f086215fc31f80c101a2520c1f040558082015461280550082003c2bc86c5014a03bc086c01302d103be5b8930f001e501403988c512c6117c34383f11e62350420e86090ea60b2c72a91fe804320743628579004206d430a862e814b520c22f405580821e2c0778055021a53143c5804101de015408680a480ab01540c4410d8af203bc3088041261e04345218a4b147e28f41f88127149a04be8268536824f003c32585790c2217b451184eb1caa122c3fb410d81de1f4c4a2883717fa01cc5c489eb14a903be020806d298a01b402080ef02030a240b440ef80da02963e9894500e61802036c81d0c22424a020c00f09ba010403681a9071a10442688101014a03bc20784310126002c31f87e903c22562080c1a9087e0fd4222838b05860bc41f88ea50ae901b6007806d09ba02941c5822b01e343cc54040ef8716005c32587271fae0a8433540a78c22073a036c041001e13742ce865d0f16029c3e9929302fe01b436c894500e62954530812f14b5029e00780a589ba364430880a512e21d240b7916a814b18441c58a81039d0106086800f0716010203fc2e9014a20748db896d0e9206ec0ee819c80831b1c26e822b0082430c8fa80a9219a11a2036c945129601cc59e8a6114ae296c1948c4314c5010678e822a80431c9c010402f906608345f4402985fe24dc37b86f5078a0a841348505078603c2013ca4d28ca010453b400f80020fd41ab81a9005e10fc268800f08521c5457c810112b2256c4a9895d1af2228c67d8d49172a20ec03f84db1102029c908815d004d003e01780010352134421f83f506ae1114007859d00da1a1426d82ef03c6241447e89db1af233ec35d81eb014e03bc04984310a2619844e58977118a113c01440ef888a06a469881e280db00041c683f5005e003c21f81a9088a081a017c41500020fd41ab81a9088a003c2ce806d081e00bc04984310202272c497896301de10a42178ce917961e4c3068f7905090456483891b02f903be40e800f0b3a00041fa844506ae06a421889cb12c6244c45580930a260e2c08a81270586005c783881d00020fd407782e90d763e6c1f08de5024627f48db828f07d641bc0e6412787ea06a41788df312b2254c7108854822b10c41c683e71c2252f4208402f800201b4007802f03e6045408bc6510716005c38482ab0021045600081a906ae0fd4036802f08521c5426582c305e24e8403989591156258c6bc8f7b1f26049a017c02f00020fd41ab81a9001e05c408b82c300e60ea44558115203207a435d859106a1045608a81a8805f207436c8001081e0fd41ab800f071a05ac0178117058500be0d481010c6e11141788073075237cc4898963203225644a994b3140a07ac6bc8855116600bc33085850b0e104423a879f111a22c487e416b80020e34207800106ae06a41fa800f022e0b0c039891312c6281431b94b307520bc438f87210e0216741748ef5082234fc25087530d1e0a849598577092605ac10c8c1682d706a41fa82c307520bc4222882b1e2a056c44f88b310a6487c25585850b0e072c200804880db105400083f506ae06a4222800f0b3a01b404984310202272c497896302d610a42178ce913221e4c7d7853903160a94142416b801e043440e800f0c2201d407f816b056901b6007800100da05cc0f9406d801e20742c5861100da18b42fd8d1f0ba90abe3b2812b10ba101419f42ab84d21c94283866a850b0adc16a401d8ed243a43784005800a0072087c005021d01f6002807c84eb00146a24231800a08c2139c00506c509b60028ef284cb00148a64261800a391a129c005127909460028804849f00146884243800a492211fc005208108f60028f9084530014136420f800a4c2a0f9c005098507b600293ae837f00149d241b7800a26aa0d7c005089906ae0028ad08353001420d4195800a29f20c4c00514a5061e0028a3a82d3001454f4163800a2b520b0c0051595057e0028a8e826f00145564123800a1d3a08fc0050ea102f60028ac2811300143a3406f800a29a2036c58b017a0bfc1b6861b00d9010e3908510800300140008ac31492007c55d8043157e1f4c4a2807314be2ebc7ab8943172a2ff44cb800f0b3a49e400187ff157a182408f8a7300de2bdc38d838b108620ac0ec85fb0a0e02241ee81e90cb2202a08fc00515762afc93c8ac30fa6250c5ca87ff0c12000c55e8bf107d625140398a5f0716037e42181d90a0e13fc13480de8087001400f800115762924561800f023e048c9328d8b157a04b40b4895b12a624845ca86e31c2213bc02141238246319a097cbaf194e2bdc2918943172a375c6308c0b0f02232c466872300a2181a092c53f1059)) (q (ReplayFast.packedGroup 6 0x62c000865d002a058c0b4827309c20a0c41681f1180221ec44b806481bf17b40b440c78bce04da05fc0bf018e0054010816302c206240db827501be04dc03887d317e22fe4177894b0316100c3058b3d0e5203947338e130f3e06ac2c3903a81bf008400a8275017e031c0b181610b7e01c43e98bf117f2252c0c58403167a03944168541049d031e010801502c6058403881ed17e102fe038800080cb0a041b4402180e2008201ec71d0f2609fc3f44021807a292c03280151dba000c5268021000202fc2df85e31482039405240bf97e20fac0018a4d17f21824522859301be290c00080e526bd00f60328001007a0bbc0d680bf154a008400a813917f218343058125027a3a3438e83b9205e17e437980c7201504f6000871b0bbe2a5c1c58ee908122a1a092d0eb0806259467d812482734e6c07286f2804b141c737402380460094615412f8c4e263a01ec0650fa625145d78f5712862e544a58d4917fa10543ae82ef291e257c5c3803d0e3641ac68b810d93ce1e42060c58b037a0dac4d686dc817f04bc00080bf0219021e8358087025600f205fc12f004200041b580c1152e02fc21241138fa625145d78f5712862e544a58d4917fa044a097c065004200043e98945175e3d5c4a18b95129635245fe8415025e03c41128113a0d628441778b87022504be0018f57082a0dac07280c1133e08944af906b0225043651980f11ce9021e7ab906b1422166a010c021021a019420a808714c22a9403983fd0a9e22ac092c5c5242d021e88c87d3010e06b44a2894b12862ebc5fe8d49172a2c1c7ab8b891bae3e4c089875d21d60a1425941138eba43ac01e410d8b7e019420a808701a22982043d119002a1f4c0d689451296250c5d78bfd1a922e545838f57171243ac9fb8e0d0eba021a07bc0170e120042078c58b1dd2029a077c38b01e103961b581bd05223e7c1e180d6817f0dac0de80e480cb01c4032409d8c1a10044014065802a00040328aa928e2178c04e4065802a000405f836b037a293c077858b0dba208c034806505c61f4c53291b7087a250c1f58b951c023e7c13140ef802a02fc1b581bd20fa039636682c88183164c30881bd0dba005c315858d05b2151400840bf946e1b0c2f7809d89ba2a2a043c03d0e36245a03fc5930ad501064e88d90807b166c4d982d10f2d00a60b0802797e2058a010c071002a292c527823b14790056038800f0042009c0d4844507ea00f4014804100fe103c21f801507c100f6010802703520fd41618073010e03bc007803d0116258c17884450d5e19241d8843f07e235044ed875303d23244351403d8586137420680750c2a06a401e83e10a9210fc40e913a810f009c16180211e0e009c0d483f500e622ac007813921f100f62bc81a900e6258c4629483087e0fc479892110c124132013c00f0042009c03f803d010e027400b4087801e00a4052403d80fe00f4043809d8d5e0e2c2cc4087807a011c78380410d5e021c0088373042e46ba043c6af0c9215c4309809d0bf63f240a1891f00d501fe357807f010e02fc2cc8016817f06cc30a9154810f01fc01e8086813b19242fd858d02860fb2043c0290d5e16640438011042e135428687491f2e0e42043c6130d5e02742fd81430e9100f62bc87dd0c921de401e4041876220743578f07008206ec0434041903a1abc7838041010f1d243da87b70aee2602020c81d078607741be403d8d5e192428e83e880531abc3248c690b26424400b8010804f0084007802700522dc426e807f045500a600786af0c9201d40148086804f0084007803d004e04dc02080a98bce061a020c07f0565009e01e8021004e003c98780410456003c052c4dd08bd01060208c2500ff3f241c580a90b6e3a9c54080e503f5010608986af0af213740208727020e135400886151b3d0106a028073118a258c3438f2f07e2159420f8d410ed62f4c16589c70ea642e46b6403d8042003c32486af0052164c30882ec8053164c0144027804e00f40528c24807b009c00784dd04560e2c40e86af1f0a02a407b4027801e1924357881d004e164c03a84e5005300f434c40278c223e146c8814f056a18b49f881bb21c900860208027035211141fa838d081a00a421f8021081e15fc35e4021804e06a401484d1087e0e341fa80210b7e18442c9807f0862024c005863f15ee00bc4ad88c512c624847d588010ffe1b8c1fc812480ab1034060840f01621034060840f29060e3a017c91d11ca1b8a013c041004e290c48180270082290c010802f00fe45743e98943172a0794400402f80da12b2013c041001e00a409e80272896043401786870fa625144a58943175e2cf45ca80bf14222bdc60589e31e5d00be548845f1bc215e43628127007601143098555173a395439e806a804f00a4020800f0cba009c54b8a7502c2266c92688fd120a228c2d68979019d009e09e80290082009c0b4820f0512184400785790d8a17b40c38e55008a09b45ce82ef00d6015466240278fa601040108029027a04bc2df8375128a2ebc508894d1076250c5ca894b167a24745fe8837169a00bc1d98af718163eac17a8989105a009c3fe853f0a8218fc30f8a1702961ba2017c943172a2d344a28baf14222c1c4a58b3d130629dc95782ef046a0b3c30f8f67108a00bc2b3412f8b7e29b4862929f1532) (ReplayFast.packedGroup 6 0xe2c86080a8803f0004002801f1576297c55183fd17e22afc2f388c71461007e04b8073012e18dc3e989451296250c5fa8baf10de2cf45ca8c2f02361db400f8070812f0004002838b218237a404ac38b0c6e1f4c4a2894b12862fd45d7886f167a2e54617811b0eda025400fc029013a1c641d6801f0fd5025600090c1000a4cca043c30f000101e656d87e880ef00041c584ff117621f419840138c0a0eb43f5400580ee001400985bf0081004e0098a5480ef16fc020806e800b16fc0028a5f00831f4c4a1802987fa0bdc5ca8b070052374a002c005008201ce0008a971cba17b40818a3280bf29841fe82f7172a2c1c9f38029a0ca2f4c0144041800a16fc31b84cb0fa625144a58943167a2e545838a050eda01dc03c804107fa017a020c7d3128a2fd46178f6b008201cc04b4079a38e054203bc00500e101ce055812c80e3000452c86010bda040c5124065874a1f4c79589451286253402d8603175e2e5441d83ab1e6235047d58bb5083901063e9894517ea18dc5d7811b1286345c3f49113075a2b6c23985670b4a0bf2002c00502c202f431b806f0b7e1f4c4a58943167a2e545838cd70eda0bdc6e980299f2620b2011c00103fe07d40d34005800a1f4c4a28943129a2fd45ca883b0b1616cc23685bf0052008c1d28f311f5635041f8841d0a860a9c4164029825a362c330926515f5008e000858b0b664304308884300fe3d4c28387f3059a2712002c58b0b661844002801314aa207463f80ff21262d9200fc15b1b6d006668d8000802b00041af819b05d21f3c6b483050436141c7dc83110471004e0028a6112fe297c3c5808e801f0c34000c071002a00042148019087e0fd422281a9003e1a1426d800f05de241447e865d114633ec06788c511862ebc5ca8af7194e3d5c6288bd31f261c6c0b289ee800301c400a8001149e006451f87d312862e546288837003e01e40c4897b002629146308bcb0f0207944008803057a218c76d8609148628f41b382951085004e00f8001002a006403c86b5149e28fc3e98943172a31442df81e510022f4c40187531ec648ac10e91fb02ee20b2000c023005205a40098023003206541fb801f005205a42a380010fa6250c5ca88010ea63c641444029804600642a3800109ba1f4c4a18b95002a00640ca8c4f035e182404a4023805200642a380010cba007c34287d3128a25345fe883b0046033a014c0190a8e00543e98945175e29e44c1802914da250c5838b951296352417781ad21d6383403240298032151c000801f09ba1f4c4a2807314aa01040fc401f802a006401481a9088a0fd421f84d108520e340f9875d0a8e136c17786bd120a078c46780d5100227d44ed85a7041210c41618b6703d210341f08307003d012692e858c805300642a38087005201dc02480a5009201dc00c85470052021c000865d016e266c54b924d05de27ac48285ed114633ec06680cf197a051446140a58032151c53a811314d901de02480190a8e00a404380a5016e266c03b40b78032151c06140498032151c0148087002a268c5ec8048814b00642a38001002a06bc7618bf90c12137404ad25d108500a600c801504da00a2043c019002a292c0f28bf1149d012600c8015231e23f453c401980e2006200fc0e11501006600f8019081e01240078087081a02c4094845e810f1374092822a80330124007801f002a006421780a5012901062c98041010d029630885930c921ad405289c1085a352c1ee8550814b1ad42c98649127e12ec2fd814907ba00440fb880a812b007c0524019801e012405f8117016e46dc00c8227012a0db40e14019816e46dc7cf81bb028605d406b8018817f007c05f840f00921a1400a842907ea06a416182f100e622ac4b1809d1ef62f2c03d869b110e21b42a78e7b01e6042c2e48855116d02fe007801f07ea06a42df80ef01a20b0a024c01f017e1034078840f009202c205bc64b0e6213fc113822c8093007c1fa8015085202fc20680f1035201242538431071a18fc207857f088a06a417780d31ece139c88b8e7712c62564301860d0c1600741194049803e0fd400a8429017e10340788049058607cc07280db013e46dc03581bb028605d400ccd572102006405b8d1901ed027e398809e8093103c1c6844503520bc403983a912c602747bd8bcb11a6256445184e70632190432180cd009103c609c85bf003e0054214838d0eba07cc0d480ef094e10c431f82a30b26184401789630ffe2004875833481df036c060c5930c2201fc3e440bf803e00540f980c1081e02fc07783e109ba10da060c139003e00540f98429071a1d741fa84dd05de030407840db8e66098a060c58b0db606f41b586dd01820b8c10082d907d60db47ca8801198a25941048cfb048203d408e923d0bb2369c25b80da8273007c05fc01508520e343ae80a587ea06a406a82c2804317a40b4401f80e204e405f822b0042029400f4139817e008400f8129184a049609486b5102e09ec54040bf80e2049405f8020824b008400f859301fe0ad425d84bd09ae111c1b586b505ba0f0205fc07509ca021e308801502da3642020d0f3008101967ab80868043008405f8187018e00540108161031202fc0c3835b0fa6250c5838b9512962cf46a4894517fa000420a85bf04ea08d470980f1100206240c3835b17f2)))) (q (q (q (ReplayFast.packedGroup 6 0x415c07f402980020024002838b21820882006c6af019e282c767813e801300340968035008202a43e98d1702ce25144a58bf5175e352411780091b3a02f44ca87570b3a00f40864009801a018c01a87d3128a2ebc4a18bf5082a002461285bf0051018e01a806500c50106006803500fa010405e8c66810b021461240bd825a2fd45d787e91b3a02f41d28a6b14e611dc53640bd94be18e40ea4041806a0104031c0010716430411540418b7e167403e800d025a1f4c68b894517ea2ebc11787e91b3a01040318a5e810b164c35d84e50c22032a03ec03500ca0004463822a80cb344c2df8415001a1f4c4a28bf500820022031c63900c10026096822f143e1fa40b38a6314be18e47a08008809300042c58d1b1b2201f42d9402d8002162c9fc80230bfe0d7c68d85b3008e23ac0168011042e4862006c03500ca1f4c4a18b95001a0124031817b1849018e0d785930c221c2425886288093019401a87d3001a250c5ca8005009230940008107035e0e2c06a857b218238743048062809306bc2c98611009100360008035010a00340028059184902160068035010a309204ec001060a141c05e83d3015d0216000800501aa47541c5865106be02f43f9400d800200d400286510b26003404e80011a36087a006c001000a164c03280350ca200340428d4e818b00042c98651284502160e9879d0931003600085930ca2006406a87cf001a1fca032c03500ca30940008005006a01943b986510b26021404ed015051a353a042c00101ae0012032c0c50fa6250c5ca92bf013900c600087730716019421d872d01d216ec21c8e5108b23b3c0184065800201943b986510dea1bdc1508f97060a03b40188085042e443c76740c5806a00140628c2500021dcc02c8dee818b031400240d78ca20a846a740c58002164c3b986510d76424410e892d207e47ec1828109028e0312032c0010b261dcc3288d690d6e1aec81f40358002001401a8417044100d60708065025a03bc0788001016e038403280ef01ae00d441087d3015225141ce8d9d17ea475c67540d7a57625144a18baf172a2c1c96d9345262e0caa032c0d701de02dc070812f01e6208438a806481e7035c07780f281eb013c10540f381c203c63e98945175e03c2032c0b700ca2992078c68721c65012032c0b701c22afc53c80fb00c903be03a800481cb23bc00040e18002001407080d301650386070800509ba034c05b838b01ca16cc23683da81cb0004763830e81c30004069800501ae02ca06dc0010cea07d434b40d780020014328838b0346353a06ac38b0ca201a413e40d382060002067c0010c923d42066c14105f502de00080b7000a1ae406680cf016603460008579082e0d9402290d509da14bc09140cf8002033405b800508763adc05940cd800202dc00280b3019300042bc86b906ca011401d92370ade12bc06480d917a102de00280b700a5032678391e30021014e00085790d7231c41828c3b0716014c2db93f9010e18543c7802306fe085478381e705ca0a3c0ef40bf8d721dcc10e8086816f000400281030166000402c8ef481570f9400040a98fa62ec496d40979786000202fd231000100260078a5f023622fa002c00900be05840df80270002017c0048195000a30f410790d080bf017c0048c2d021e025c4cd8a6111ba2b1a04bc05f001230b408780050cba2fc453289a3012d017e05480ab152e512400480ab14ea29841d280a9152e30b42df861100be230c20f85e9034a455454340ab815602a40048005016e1d4c5ef9344816f0004393864b05421bd418287cf0cea07f484e867d0d8a4d3a055c7d312862e544a58b3d0012001432e80b701561eec2e18cde816f0024002865d0fa6252c4a18b3d172a1eec055863f19b636643b6815681574e8c5318a77133e025a054c001000a0e2c26e90c1014e08aa012d0c10bde061a00fc5931175002600480ab003e00140128c25016e0002033c0670151009626e802527363df205ec0010a0e065a054c64b015213fc05e8f9f288102f6045861319de162204ac0010406213a004c005015602f46128001103a00940648749012a42740fe864f091e39148ea82e7053a0964004857107320042004c81d1f820024314409580020e2c06480bf0e9202542dd88fb01990256000848f090e19dc04a40cd80020e2c34085bb0a7a02142bb84fb1fc10326000838b03760f4c07481750b760c0c12f40bf80021d2411b89410c9e1b42012c0010716192c6b487090d6e131401240bd800202ac00284dd016f040c22f40ab8fa6250c2df8029003d02a6034864b1f3e13fc8be40a580020d7c101891501d23e7c064401f800a007c52d946f09ba507a00fc071003e001204ac305010a4d2a00fc0010b164fe48fa820507a20c4451285ef09ba295a002c005003e025403781950fa6250c5ca8f311a82182410782b3013b00041c588430a0e1a9a04ac01f012a2aec5398a5f132e4e7404bcbf10fa63cac4a28943129a02945d78b951076438c6cc82870a46249204ac01f012a266c5308a7527fe01963e98f2b00ca25140528baf0756438c38f882a812b007c00286370fa625144a58943129a2fd45d78b3d172a20ec617811b140a0254a028097013a23040098a6d014b0fc402d409794de0e941f88fab1311007e00f800505660004002801f026e) (ReplayFast.packedGroup 6 0x2004441800f0b7200cc15740b382fa060401a8005012a01a40ab80d700fe00dc536898b15222a5402f835318de345c4a2894317ea2ebc5ca8b0710ca1fa4a4d880118c22b6c095851f10f202cc333403388e600ca0c0c035000a0254034815701ae01fc0168dc102fa1c54a22417f952e000c54c417d800a025409d807f005a51c201ac03500fe05440b58c24806b01fc01680d7006a094203fc02d006e06bc2c98611000a02540c780170c5a18a40dc92530a4a1514074806b0022096c1c99245057201a403f915080bb0e2c02e414d812a0e2c3e74001829a000206ec0dd000104460c18000801f003c088409181220002075c0eb000105ee0cd800082ef067c0004175869600020b9c6d1000105c661e800082df064c000416d91aa0002071c0e3000105ae20b800081f303e4000416988e200020b2ca090001057656e800082b735440004157864600020aacb1100010546590800082971e3c0004149a76200020a3cb61000105164d0800082830c0c000413f8362000209ec66d000104860908000827730ec00041398be2000209bc8fb0001036606c8000826b0c140004133846e000202cc059000104be09d800082530884000408381060002092c2530001048e3ad8000823b003c193411989f20002089cf730001043e8088000821b3adc0004109801e22fa083d3bb0001041673c8000820740a400040fba6d20002079d237000103c68ea800081df323c00040e987920002062cd5d000103066b48000817b2df400040bb81d2000205bcafd000102d619680008167003c0f740af8666000204ac301000102161df800080ff07fc000407384060002038c1f5000101b61af800080d30d94000403986c20002016c001000a0c0401c802c80bf0fdc536403980020d94101832100bd00b60008005060200b461d804b02d206ac1448037019200ec136917b02c100b601c8001000a0c0461d808500020014025812d060230ec01b8d8b184a18442c9802d1cba17f43e98767005e2512025c00106020bfc0258675009a03dc27f8af08073001401c812d000203246c586d3008a15e4276846d0076126c0028301187600dc0578d351e5e512c3b38384807300043698365008a435475b806b0192030417f8039024d012e00082ff04d6355c32c83c90e56064201bc00106c2001418083bf00960cbc4ff80d90cea06f400b80e706da00dc008404b8002001481482250206012c61285e90c22164c0cc8260809700040aa8004805b02f469a4005800a00b40258276809f09941ae82308097035c002802d1a6a035c0258005005a013c05b404b800a00b4616804b06a6043a01cc61309ee162201ac5df045100b60008039005a00d405940218c92008201ac001005a040c6128001020600b40808001020600b401c80690c921ad401a40698002012c0818039005a00141a4806912c62ebc308859301fe0ad402087ad097612f496d801109ae0e740fa8669023a2cfa020c611008101a60008039005a012c0c68071020601a474d85fc80d300e401680711ba61824020c001020601fc062402d8072012c06b8041005a41fa020c001000a035c036804b177a00e435f90d30e2a0d240348953172a0102034c0010fd20e740438b3f0036067a020c00501ae01041fe83550072012c5de880101c202ea01cc00501de03c404a810100721392020c041000900e600280ef01e20254612804b000a03bc0788095069200e4025807320fa000c2fe40398002080c19081bd007201a439886810a5612143ed862b026a3e54133834a807300048ea80390f9a35ba01cc001040647546b79077060a3e7c035881f086609741ea8412803f0004308859300ce47549b489e50072007a04ac00104060d2408186cd0362323c34b832523aa1934916848b016a0254294804c81e30004077804b000a032c11481030bd20982077c04b000a0d2406b80cb09ba41fc0008203122a03a42c591f500d2430c3f940ed8bda08a206ac00100b2194406a809d010503860008059034603543f940c589320a3406240cb86aa08c2025c0050096032a06bc8e30001032600086bb1d6e032421d80d080970004025800506921aec174881d01ae118c023845b0f7a3c1c3eb806e81af000440e82e90d7636bc2ae91d50aee379478381a12501012e002804b0197032c06b8d350009035e1f780008197001413b8019017b09dc05780b786a65002057c00100761b4c08c407d86a60652036c355030d012e025806300da019422f406f8002475413893bb137a0b1c668406587160192036c063009641fa032c0011dea021c099801b0fe5018e4638000809700141a486110096014403684e480a3164c308881d01fe424c63f8b650b65012e00086930ab901061aa8a248073164c283809904dd009600083050a0e1f2c1748e3502a61bd44d2828b057e1cac12187a90491008600086b506490016002802102c601bc3e98945128621bc5ca8b071ef607b417b8e9b21f239ec7c98bd30d3601ec436889105ee00e40e5825704f201443f64021800a02dc0af8021016e00140af8001000a0e2c012403f800204ec6a18b21047a14bc243804700d60c140c0829b0f3500f69fc8000806b0414101804a8053000435a85991ade08fc057400980023e7c1e986490d6a00fc19240058012001401e8029006a309201ec0010b26)) (q (ReplayFast.packedGroup 6 0x26c0238022802b002c35d82e900b220748a987bf0aee01ba005c003071a010c207803b002a10342bf8027009610c4049800b007b000c027805f0c7e10fc206809506ea136c0158c552656258c301860505f22ebc48e87e90dca0e741da824d0ace0b6c7204015802a00f401d404380060e34013803b009610c431f84db008500ee0018027087e0b0c01281710029009e0908015809a014422f8003071a005421f802700a2012c049804d081e0d5c206800b223a10443698579012a01a4093803b008a372406884db0056022c309855508b21ee44b490bf05520b2c41d81a500e210841ce80b480a3000c027805f0b3a009c00a843f071a0d5c31b804b0862024c00584db0056315469589630a2a2ebca4d8078809b000c2df8027002a10fc1c683570c6e18442c9804b008610c4049800b07f60fe4017891312c605e4708404380060e343088593009610c4049800b1b3200bc4b1402780060b0c00a843f071a0d5c31b8027081a010c1f0804d21f6103a026c043059a029a021c003009e017c013840d002a10fc16183f1074a0e341ab8637009a103c2bf84510a420e9c27389530c1a182c45b896521c632a41bc934500860ab43c0404d804e164c308804d031e026407f404d8af21b4c02284ed07c61632013c003002a10fc161802501ae0e2c01380c1010d009e008822a804b000c0278093001644ca00ac00300aa2074013800300a2103c031881d071a0b0c00a84310016009487f896509c6019420840258c12424c115401580c60e2c0608087008e01b400a87cb004a0274395806e802b000c036838b05860d5c04184ff0e56013400a807702620e7448388b31b6d017e0018444809f000c0d4401991d23d0a003c0bb026e1d2409940038032000c0c380df0006006400381870bde13740af40038006001c027801904ed000e0038003003204a2016c367000b19d40ad40038fa6250c5ca80070032001404a802d00be380414983eb0006182404280b702860d1c072867511b20f72001d24d28ca000c8c7405f800e001404a8c3f00bb025433a811304d6084c02e80bd01d2390202ec64b0e620642016c05f00ba00b43e98943172a01842f68019146632e451a406192862e544a58b3d128a29d44c18a77255e18fc66d876d080a03f202fc05d0fa6250c5ca802d00be00b402e87d312862e540038005169a18241a3405f80be4dba02ec007009f02f4002403d871605340b781370b75001e00c8007030e00f406f40338066013c07b403d800e00f40b18019030e01fc0ca835d0fa6250c5ca805d035609b44c8405d800e017400c8187000a025459380c680bb001c01e807f0032061c0ca835d0fa6250c5ca8275035e1ffc3048019000a0e2c00b91690b6d00f602e8007005a00640c3803d018d0176003802d041e01fc8688194804f02141c5805b02aa038c1ee80e706d9001e00c8007004e084202dc0951a3205642fd404f810a19d41358d571c1617dc5ac836c806f194404a8071042a388a013c037004e001402d81af00324aec4a18b95071620643048c970bf500f61c58005003200d40a4814d170a3f7c32980e9000100de0028117000d009e00c8007004e0842011c6bb102e053c01e81730046085410e8c99048a3e543d287a70c51009e00380270032001402980350455009e00c80070422009c00340358b1602540a681110292194c1ee805c804f00140428059103a05a2008c2cd0799001e0038019002200d40968d8b004e1e2c0bf804f011a09943e980a91a2e33941db83b5128a250c301811d17ea2ebc0e385a510a5009e0088007003209dc95d894517ea30bc0134035803200b4118800701d9009e013801924ce17b4518808f1465009e00c8a2b14da2a5401b8a968023001c00c845f000a001c1128019004e001c2c9800500da021400c8095103a041c308818f076237fc0dd85fb0022470c27b81228067101c1348144804f17b4118400780fe00cc0038d8b0b3a006413b92bb1a2e25144a18bf5175e2e5461787e900c200d2003c007003200b411885e704a1001e2c580330032009c0038d8b00fe013c03e808d957e2aec0018abc80ff016c0024007804e006400280cb00b6001c55f8abb018629ca003c0050066006401380cb1a2e1f4c4a2805b17ea30bc2c5859d175e1fa41ce80050b7e025412380071a3209a431a90b50dfe05d42fa829880b702540aa816d0105009e013805a80fb1f4c4a281c90b65016e6c580510b7e00cc2ce8019257609dc4a289431a2e2fd45ca8c2f000e00d655d8a7319722af2003cbaf0fd2059c5fa866302363d0408e8631000e071c45a4027804e0012019c0350e2a2aec3c5812d0e02006400280cb17e20fdc0198a72806f0d740474035825a1c0400c8005005a2b1c55f8033009e268c0478a7880670e2c04a808500da020c07c817b02ee0cec85281d9090638c2016c04b0009009e1c5809501720bfc0748d19048d00660198019000a0254013816111fe00d2013c033006e09b403e802d004d00660198005012a006409d82b2803300b401b803300fa1f4c4a2891d02c6250c5ca8bf5011a09b45f8816110021d4c0eb8019020100d606b82b2806700d4002809500d2055c0c0817d0166177c01a868500fe00dc5518a6f131e0d4c1fb8c6f1a2e016c4a28943106e180c5fa8baf172a2c1c15e87e92936) (ReplayFast.packedGroup 5 0x3e004800308610026002800f005a001c0028003009e002c007812f001210fc16183a508a2136c35a800d0ca21fa4899909b224225644a987530eca1d8c0c28cfb172a22cc34d807b06f221b4443824d0216054c09a80ac801f001400780370cea0592007c00b0006013c009800d058600542068509001e1d943b1801b003e10fc890909b030a20b2007c003009e0ff41ab800d18aa2bec301860512ca258c6bc8baf001e1fa200fc0050006006c207804109c9006e0018296802b013c00182c3001a0e2c00a843f2242426c30482c4802b00141c5806d01a9004e001801309b6005400280370cea028a00ac00b009e000c0028007002610fc07a840f0d820d5c00686510586114472183a5226625644a9875319f622cc86c837907c209340228069021a1bfc0a98b1d0dee03cc27f80d9028e047a009c0050066001406980e104210036005804f000a000c3808715025e0d5a002c0250016013c00180150026003421f838d003e1d74899801b000a0b0a00ac0070006013c00a802700261c04253864b00e61a049a786f5288249cc2ab84e5004e00549a7801300e616342c487cd00ba4b9c0824027804e0096003800b009e000c1c684310eaa18fc2538015081a003421f84db004a00ac69582c312ca13bc0c7803d0f8a139a013c0130c961b3404b815d0e02120400fc00b009e000c009864b001a10fc1c6875d22660b0c02e866a802b000c003838d002a10c400984dd0822003426d90ef0942012420740158006004c0a883e109ba104405585e5081d004e003800303e5003600380030016013c02f838d001a10440098431094e0a8c31f875d03e602f4161907b1d2e0ff42b0896305d634ac5d784f31bf63d645074013800e000c006841103e6029420681c1009e017c0058003000e07cc05e800d014a1034228838d05863a5c4b1875d12ca33dc7098baf084e20cc03380fb1eb241ac00985b9116a19043cf806d0b26007c30880ef2386076c0504011800601b408c400d800e000c1c681f309ba1034008840f0afe00342188015017a0b0a00ac04f001618fc3ae83771d2d00360038003001a07ca008c4dd0c22043c039816b00da031415a400d813e03c409f400b800e000c2144007800e002c1088003000e1034006840f01620324005400d8582002a003c00b00223f2435780cf00d6001c1c585bb090e0034066839702810036005801100960032008c01501ae002c0088053045500560058015004702141c5805b071605340a4824a8003162c0b28035029a05245c2865300010056001804f0586035c1f0800b002a10fc011840f19a622ac5d78081017e00c2011c00b01ae))) (q (q (ReplayFast.packedGroup 4 0x1c00480050006013c02f800f00160034009840d0002004404a88ff081e0dd420a842f1bf634dc8358167021209e413f80150dce1b94322801712ce35243ca8535160a158a00bc00b21d62f2c6d88b2d09e5005600380090006003c005800d085e248448e8967125e2f2c6d8801d0031004e00280230023000c027800b001e00041618e9b12c62ebc6fd839d0026001400480070c920044010812f024a00a2009c0070012013c001800f00be002c006842f07fa3a6c4b18baf1bf60eb47ac8c550b3a279c6d6400180060024003804f00be003c006800b085e0d5c289801305860254000843f09b600ac62a8da912c614545d7891d29364b6c5ae839d076e09342e78e4111220a7c12a81c5107900060018015081e004c1618001081a02c40028007001201b4042809501a6036c09c807101d60f7432980e7095e02441114015801200140038003001a003c005842f0a26000420683570b2601d43088411005e3ddc4b1811480030014003800b00060034004800f00260b0c042851301120d5c081800101ba07a411580050716005c04a8085015e02ec0a580b506fe021c574938b255a05642b6842a80270024027805f001a002c001800f000e144c1ab842f1d360ff44b1837718aa36a45d784550a2a4b6c1d583ad00ae239c27985351b59) (ReplayFast.packedGroup 2 0x25447f840f0afe1c3c4b38d49123a4dc43c88b531ff214d4373401380120014003800109ba00fa008c00500060004008809511fe103c009840d0bba001c004800d001e000c00280010022025447f840f00260214217801512b6254c4908b9510020fac1c9824d0dce1b9432280170a1e084401c813c802b)) (q (ReplayFast.packedGroup 1 0x4c20680b10992001400380090006002c027805f001e0034008843f085e136c0158963175e37ec1db83b518aa004c20686030ace222400091330586) (ReplayFast.packedGroup 0 0x38009009e003400180050002004421f842f22660b0c04a88ff081e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473544 : (runProg 6 (evenMask 217) (s2473544,get4 s2473544 0) p2473544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h84 h91 h110 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473544 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z884 84),Z3994,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u63 Z1550 63),(R Z2328 u125 125)⟩,⟨⟨(R u71 Z303 71),Z3498,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4103,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,(R Z2592 u122 122)⟩,⟨⟨Z496,Z3752,Z496,Z496⟩,(R u121 Z1249 121),Z1889,Z2753⟩,⟨⟨(R u7 Z697 7),Z3912,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R u57 Z2072 57),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z980 84),Z4012,(R u84 Z980 84),(R u84 Z980 84)⟩,(R Z1611 u64 64),(R u112 Z2469 112)⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨(R u7 Z1113 7),(R Z4123 u45 45),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2639⟩,⟨⟨Z564,Z3806,Z564,Z564⟩,Z1298,(R u6 Z1924 6),Z2771⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1483,(R u44 Z2119 44),Z2891⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),Z4051,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1636,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),Z4150,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1795,(R u84 Z2683 84)⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1976 7),Z2794⟩,⟨⟨Z792,Z3954,Z792,Z792⟩,Z1509,(R u44 Z2171 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4084,Z1037,Z1037⟩,(R u65 Z1679 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,Z1198,Z1841,Z2713⟩,⟨⟨(R u6 Z648 6),Z3881,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1413,Z2023,Z2813⟩,⟨⟨(R u65 Z834 65),Z3972,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1529,(R u44 Z2227 44),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,(R Z3998 u45 45),Z898,Z898⟩,Z1563,Z2382⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4108,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,Z2610⟩,⟨⟨Z513,Z3776,Z513,Z513⟩,(R u121 Z1261 121),(R Z1900 u69 69),Z2757⟩,⟨⟨(R u7 Z704 7),Z3916,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R Z2086 u45 45),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z984 84),Z4020,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1616,(R u112 (R (R Z2482 u108 108) u110 110) 112)⟩,⟨⟨(R u1 Z377 1),Z3572,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,(R Z2644 u123 123)⟩,⟨⟨(R Z576 u108 108),Z3823,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1307,(R u70 Z1941 70),Z2781⟩,⟨⟨Z751,Z3934,Z751,Z751⟩,Z1488,Z2126,Z2896⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3378,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z1002 84),Z4056,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1640,(R u121 Z2516 121)⟩,⟨⟨Z424,Z3619,Z424,Z424⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,Z1799,Z2687⟩,⟨⟨Z622,Z3861,Z622,Z622⟩,Z1375,(R u71 Z1993 71),Z2801⟩,⟨⟨(R u1 Z802 1),Z3958,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2183,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4088,Z1045,Z1045⟩,(R u65 Z1685 65),Z2568⟩,⟨⟨Z466,Z3689,Z466,Z466⟩,(R u84 Z1207 84),(R Z1849 u108 108),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R u112 Z2039 112),(R u63 Z2820 63)⟩,⟨⟨Z845,Z3976,Z845,Z845⟩,Z1533,(R u44 Z2237 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3304 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z921 u20 20),Z4004,(R Z921 u20 20),(R Z921 u20 20)⟩,(R (R Z1585 u91 91) u127 127),(R u112 Z2409 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3524,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4113,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1741,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z526 u91 91),Z3784,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1274,(R u6 Z1909 6),Z2761⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R u121 Z2100 121),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z88,Z3327,Z88,Z88⟩,⟨(R u84 Z988 84),Z4025,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1625,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨(R u7 Z1129 7),(R Z4134 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1777,Z2675⟩,⟨⟨Z580,Z3828,Z580,Z580⟩,(R Z1319 u122 122),(R Z1952 u110 110),Z2785⟩,⟨⟨Z771,Z3942,Z771,Z771⟩,Z1493,Z2152,Z2902⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4060,Z1019,Z1019⟩,(R u1 Z1653 1),(R u121 Z2525 121)⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨(R Z1184 u20 20),Z4160,(R Z1184 u20 20),(R Z1184 u20 20)⟩,(R u44 Z1810 44),(R u84 Z2691 84)⟩,⟨⟨(R Z631 u69 69),Z3868,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1381 27),(R u71 Z2000 71),Z2805⟩,⟨⟨(R u1 Z809 1),(R Z3962 u45 45),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1518,Z2214,Z3052⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),(R Z4093 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1699,Z2577⟩,⟨⟨Z472,Z3703,Z472,Z472⟩,(R u57 Z1223 57),Z1864,Z2739⟩,⟨⟨(R u70 Z673 70),Z3898,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u84 Z1421 84),(R u112 Z2045 112),Z2829⟩,⟨⟨(R Z868 u20 20),Z3984,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u63 Z1538 63),Z2313,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z4008,Z937,Z937⟩,Z1598,(R u112 Z2415 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3548,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1745,Z2627⟩,⟨⟨(R u44 Z534 44),Z3792,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1292 u58 58),(R u6 Z1918 6),Z2766⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R u121 Z2107 121),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3335,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z992 84),Z4029,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1631,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z403 65),Z3596,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1144 71),(R Z4138 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1784,Z2679⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3835,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R u27 Z1327 27),(R u7 Z1967 7),Z2790⟩,⟨⟨(R u112 Z778 112),Z3948,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1499,(R (R Z2167 u108 108) u122 122),Z2908⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3403,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z4079,Z1031,Z1031⟩,(R u65 Z1670 65),(R u121 Z2532 121)⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,Z1191,Z1829,Z2700⟩,⟨⟨(R u6 Z641 6),Z3876,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1388,Z2005,Z2809⟩,⟨⟨(R u65 Z826 65),Z3968,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1523,(R (R Z2221 u108 108) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),Z4098,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,Z2586⟩,⟨⟨(R u27 Z480 27),Z3742,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1231 27) 57),Z1881,Z2749⟩,⟨⟨(R u7 Z688 7),Z3904,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R u112 Z2054 112),Z2838⟩,⟨⟨Z876,Z3990,Z876,Z876⟩,(R u63 Z1543 63),(R (R Z2323 u110 110) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z886 84),Z3995,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u63 (R u27 Z1552 27) 63),Z2346⟩,⟨⟨(R u71 Z308 71),Z3500,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),(R Z4104 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,(R Z2593 u122 122)⟩,⟨⟨Z501,Z3754,Z501,Z501⟩,(R u121 Z1251 121),Z1890,Z2754⟩,⟨⟨(R u7 Z700 7),Z3913,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R u57 Z2074 57),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z981 84),Z4016,(R u84 Z981 84),(R u84 Z981 84)⟩,(R Z1612 u64 64),(R u112 Z2470 112)⟩,⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4125,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,(R Z2641 u123 123)⟩,⟨⟨Z565,Z3811,Z565,Z565⟩,Z1301,(R u6 Z1925 6),Z2776⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,Z1484,(R u44 Z2121 44),Z2892⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3373,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z4052,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1637,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z412 65),Z3614,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),Z4151,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1796,Z2684⟩,⟨⟨Z616,Z3858,Z616,Z616⟩,(R (R u27 Z1346 27) u59 59),(R u7 Z1978 7),Z2796⟩,⟨⟨(R u1 Z795 1),Z3955,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R u44 Z2175 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3425,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z4085,Z1039,Z1039⟩,(R u65 Z1681 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,(R u84 Z1200 84),(R Z1846 u108 108),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,(R Z2033 u48 48),(R u63 Z2814 63)⟩,⟨⟨(R u65 Z835 65),Z3973,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1530,(R u44 Z2231 44),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z4001,Z911,Z911⟩,(R (R Z1582 u91 91) u127 127),(R u63 Z2399 63)⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4109,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z521 u91 91),Z3778,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1263 u91 91),(R Z1901 u69 69),Z2758⟩,⟨⟨(R u7 Z706 7),Z3917,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,(R u121 Z2093 121),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z985 84),Z4021,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1619,(R u112 (R (R Z2483 u108 108) u110 110) 112)⟩,⟨⟨(R u1 Z379 1),Z3574,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4129,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,(R Z2645 u123 123)⟩,⟨⟨(R Z577 u108 108),Z3824,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1312,(R u70 Z1944 70),Z2782⟩,⟨⟨(R Z761 u48 48),Z3935,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1490,(R u44 Z2128 44),Z2897⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3380,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z1003 84),Z4057,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u1 Z1644 1),(R u121 Z2519 121)⟩,⟨⟨Z427,Z3620,Z427,Z427⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,Z1800,(R u84 Z2688 84)⟩,⟨⟨Z625,Z3862,Z625,Z625⟩,(R u27 Z1376 27),(R u71 Z1994 71),Z2802⟩,⟨⟨(R u1 Z804 1),Z3959,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2185,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3445,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4090,Z1048,Z1048⟩,Z1687,Z2570⟩,⟨⟨Z468,Z3690,Z468,Z468⟩,Z1213,(R Z1850 u108 108),Z2729⟩,⟨⟨(R u70 Z664 70),Z3895,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u84 Z1418 84),Z2040,(R u63 Z2821 63)⟩,⟨⟨Z854,Z3979,Z854,Z854⟩,Z1534,(R u44 Z2238 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z925 84),Z4005,(R u84 Z925 84),(R u84 Z925 84)⟩,(R (R Z1586 u91 91) u127 127),(R u112 Z2410 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),(R Z4114 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1742,(R Z2620 u59 59)⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,Z1280,(R u6 Z1912 6),Z2762⟩,⟨⟨(R u71 Z720 71),(R Z3921 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),(R u121 Z2102 121),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3328,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z989 84),Z4026,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1626,(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),(R Z4135 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2676⟩,⟨⟨Z583,Z3829,Z583,Z583⟩,(R Z1320 u122 122),Z1958,Z2786⟩,⟨⟨(R u112 Z772 112),Z3943,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1494,(R (R (R Z2164 u108 108) u110 110) u122 122),Z2903⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4061,Z1022,Z1022⟩,(R u1 Z1655 1),(R u121 Z2528 121)⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,⟨(R Z1186 u20 20),Z4162,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R Z1822 u52 52),(R u84 Z2692 84)⟩,⟨⟨Z633,Z3873,Z633,Z633⟩,(R u27 Z1382 27),(R u71 Z2002 71),Z2806⟩,⟨⟨(R u1 Z811 1),Z3965,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,(R (R Z2217 u108 108) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3470,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,Z1701,Z2579⟩,⟨⟨Z473,Z3710,Z473,Z473⟩,(R u57 Z1225 57),(R (R Z1874 u5 5) u45 45),Z2745⟩,⟨⟨(R u70 Z676 70),Z3901,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1424 u91 91),(R u112 Z2048 112),Z2833⟩,⟨⟨(R u84 Z872 84),Z3987,(R u84 Z872 84),(R u84 Z872 84)⟩,(R u27 Z1539 27),Z2315,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u112 Z3309 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u91 91),Z4009,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1601,Z2419⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2630⟩,⟨⟨Z554,Z3801,Z554,Z554⟩,(R Z1293 u58 58),(R u6 Z1920 6),Z2767⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R u121 Z2109 121),Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z993 84),Z4030,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1633,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3598,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4147,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1786,(R u84 Z2680 84)⟩,⟨⟨Z609,Z3837,Z609,Z609⟩,(R u27 Z1328 27),(R u7 Z1968 7),Z2791⟩,⟨⟨(R u112 Z781 112),Z3951,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1500,(R (R Z2168 u110 110) u122 122),Z2909⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3412,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4080,Z1032,Z1032⟩,(R u65 Z1673 65),Z2537⟩,⟨⟨Z451,Z3654,Z451,Z451⟩,Z1193,Z1831,Z2701⟩,⟨⟨(R u6 Z642 6),Z3877,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1391,Z2011,Z2810⟩,⟨⟨(R u65 Z828 65),Z3969,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,(R Z2222 u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4099,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1715,(R Z2588 u122 122)⟩,⟨⟨(R u27 Z484 27),Z3743,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1232 27) 57),Z1883,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3907,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),Z2060,Z2839⟩,⟨⟨Z878,Z3991,Z878,Z878⟩,(R u63 Z1544 63),(R (R Z2325 u110 110) u125 125),(R (R Z3210 u110 110) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z889,Z3996,Z889,Z889⟩,(R u63 (R u27 Z1553 27) 63),Z2348⟩,⟨⟨(R u71 Z309 71),Z3501,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4106,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2594⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,(R u121 Z1252 121),Z1892,Z2755⟩,⟨⟨(R u7 Z701 7),Z3914,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R u57 Z2078 57),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u84 Z982 84),Z4018,(R u84 Z982 84),(R u84 Z982 84)⟩,(R Z1613 u64 64),(R u112 Z2471 112)⟩,⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4126,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,(R Z2642 u123 123)⟩,⟨⟨Z574,Z3817,Z574,Z574⟩,Z1303,(R u70 Z1935 70),Z2777⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,Z1485,Z2122,Z2894⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3375,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1000 84),Z4053,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1638,(R u57 Z2505 57)⟩,⟨⟨Z417,Z3615,Z417,Z417⟩,⟨(R u71 Z1155 71),Z4153,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1797,Z2685⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z1988 71),Z2797⟩,⟨⟨(R u1 Z798 1),Z3956,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R u44 Z2177 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4086,Z1041,Z1041⟩,(R u65 Z1682 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z460,Z3668,Z460,Z460⟩,(R u84 Z1202 84),(R Z1847 u108 108),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u84 Z1415 84),(R Z2035 u48 48),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z837 65),Z3974,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1531,(R u44 Z2232 44),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3302 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z913 27),Z4002,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1583 u91 91) u127 127),(R u63 Z2401 63)⟩,⟨⟨(R u71 Z313 71),Z3521,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4110,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z524 u91 91),Z3780,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1269,(R Z1902 u69 69),Z2759⟩,⟨⟨Z709,Z3918,Z709,Z709⟩,Z1466,(R u121 Z2096 121),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3324,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z986 84),Z4022,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1620,(R u112 (R (R Z2484 u108 108) u110 110) 112)⟩,⟨⟨(R u1 Z383 1),Z3575,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),Z4130,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,(R Z2646 u123 123)⟩,⟨⟨(R Z578 u108 108),Z3826,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2783⟩,⟨⟨Z768,Z3936,Z768,Z768⟩,Z1491,(R u44 Z2130 44),Z2899⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4058,Z1004,Z1004⟩,(R u1 Z1647 1),(R u121 Z2522 121)⟩,⟨⟨Z431,Z3623,Z431,Z431⟩,⟨Z1172,Z4158,Z1172,Z1172⟩,(R u44 Z1801 44),(R u84 Z2689 84)⟩,⟨⟨(R Z627 u69 69),Z3864,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1378 27),(R u71 Z1997 71),Z2803⟩,⟨⟨(R u1 Z806 1),Z3960,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R Z2196 u59 59),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z4091,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1693,Z2571⟩,⟨⟨Z469,Z3691,Z469,Z469⟩,Z1216,(R Z1851 u108 108),Z2730⟩,⟨⟨(R u70 Z667 70),Z3896,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u84 Z1419 84),(R u112 Z2042 112),(R u63 Z2823 63)⟩,⟨⟨Z863,Z3980,Z863,Z863⟩,(R u27 Z1535 27),(R u44 Z2239 44),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z3306 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z928 84),Z4006,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1587,(R u112 Z2412 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4116,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1743,Z2623⟩,⟨⟨Z528,Z3787,Z528,Z528⟩,Z1283,(R u6 Z1914 6),Z2764⟩,⟨⟨(R u71 Z721 71),(R Z3922 u45 45),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),(R u121 Z2104 121),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3331,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z990 84),Z4027,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1628,Z2488⟩,⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),(R Z4136 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,(R u84 Z2677 84)⟩,⟨⟨Z586,Z3830,Z586,Z586⟩,(R Z1321 u122 122),(R u7 Z1962 7),Z2787⟩,⟨⟨(R u112 Z775 112),Z3944,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1496,(R (R Z2165 u108 108) u110 110),Z2906⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4077,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1658 1),(R u121 Z2529 121)⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨(R Z1189 u20 20),Z4163,(R Z1189 u20 20),(R Z1189 u20 20)⟩,Z1826,(R u84 Z2693 84)⟩,⟨⟨(R u6 Z635 6),Z3874,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1385 27),(R u71 Z2003 71),Z2807⟩,⟨⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,(R (R Z2219 u108 108) u123 123),Z3096⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3472,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1060 6),Z4096,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,Z2580⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,(R u57 Z1226 57),(R (R Z1876 u5 5) u45 45),(R Z2747 u125 125)⟩,⟨⟨(R Z682 u110 110),Z3902,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1428,Z2049,Z2835⟩,⟨⟨(R u84 Z873 84),Z3988,(R u84 Z873 84),(R u84 Z873 84)⟩,(R u27 Z1540 27),Z2317,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u112 Z3310 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z978 84),Z4010,(R u84 Z978 84),(R u84 Z978 84)⟩,(R Z1609 u64 64),Z2421⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3551,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,Z1749,Z2632⟩,⟨⟨Z555,Z3803,Z555,Z555⟩,(R Z1294 u58 58),(R u6 Z1921 6),Z2768⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2117,Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z995 84),Z4049,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1634,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z408 65),Z3599,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1148 71),Z4148,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1789,Z2681⟩,⟨⟨Z610,Z3839,Z610,Z610⟩,(R u27 Z1333 27),(R u7 Z1971 7),Z2792⟩,⟨⟨(R u112 Z784 112),Z3952,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1502,(R (R (R Z2169 u108 108) u110 110) u122 122),Z2910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3415,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,(R Z4081 u45 45),Z1034,Z1034⟩,(R u65 Z1675 65),Z2541⟩,⟨⟨Z453,Z3656,Z453,Z453⟩,(R u84 Z1194 84),Z1832,Z2704⟩,⟨⟨(R u6 Z644 6),Z3879,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1394,Z2014,(R u63 Z2811 63)⟩,⟨⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R u44 Z2225 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,(R Z2589 u122 122)⟩,⟨⟨(R u27 Z490 27),Z3746,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1234 57),Z1884,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3908,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),Z2064,Z2844⟩,⟨⟨Z880,Z3992,Z880,Z880⟩,(R u63 (R u27 Z1547 27) 63),(R (R Z2326 u110 110) u125 125),(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z896,(R Z3997 u45 45),Z896,Z896⟩,Z1562,(R (R Z2351 u45 45) u48 48)⟩,⟨⟨(R u71 Z310 71),Z3505,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4107,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2607⟩,⟨⟨Z507,Z3775,Z507,Z507⟩,(R u121 Z1260 121),Z1895,Z2756⟩,⟨⟨(R u7 Z703 7),Z3915,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R u57 Z2080 57),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z983 84),Z4019,(R u84 Z983 84),(R u84 Z983 84)⟩,Z1614,(R u112 Z2481 112)⟩,⟨⟨(R u1 Z376 1),Z3570,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1768,Z2643⟩,⟨⟨(R Z575 u108 108),Z3818,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1306,(R u70 Z1938 70),Z2780⟩,⟨⟨Z745,Z3933,Z745,Z745⟩,Z1487,Z2124,Z2895⟩⟩,⟨⟨⟨Z189,Z3376,Z189,Z189⟩,⟨(R u84 Z1001 84),(R Z4054 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1639,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3616,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1798,(R u84 Z2686 84)⟩,⟨⟨Z619,Z3860,Z619,Z619⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z1991 71),Z2800⟩,⟨⟨(R u1 Z800 1),Z3957,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2181,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4087,Z1043,Z1043⟩,(R u65 Z1684 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,Z1204,Z1848,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u84 Z1416 84),Z2038,(R u63 Z2817 63)⟩,⟨⟨Z840,Z3975,Z840,Z840⟩,Z1532,(R u44 Z2233 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z916 27),Z4003,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1584 u127 127),(R (R Z2404 u45 45) u48 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3522,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4111,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z525 u91 91),Z3783,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1270,Z1905,Z2760⟩,⟨⟨(R u71 Z714 71),Z3919,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u121 Z2098 121),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3325,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z987 84),(R Z4023 u45 45),(R u84 Z987 84),(R u84 Z987 84)⟩,Z1623,(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨(R u1 Z386 1),Z3577,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),(R Z4133 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2674⟩,⟨⟨(R Z579 u108 108),Z3827,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1318 u122 122),(R u70 Z1950 70),Z2784⟩,⟨⟨(R u112 Z769 112),Z3941,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1492,(R Z2142 u58 58),Z2901⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3384,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1013,Z4059,Z1013,Z1013⟩,(R u1 Z1649 1),(R u121 Z2523 121)⟩,⟨⟨Z433,Z3632,Z433,Z433⟩,⟨Z1178,Z4159,Z1178,Z1178⟩,(R u44 Z1804 44),Z2690⟩,⟨⟨(R Z628 u69 69),Z3866,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1379 27),(R u71 Z1999 71),Z2804⟩,⟨⟨(R u1 Z808 1),(R Z3961 u45 45),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2209,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3467,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z4092,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2573⟩,⟨⟨Z471,Z3696,Z471,Z471⟩,(R u57 (R u27 Z1220 27) 57),Z1852,Z2736⟩,⟨⟨(R u70 Z670 70),Z3897,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,Z2043,(R u63 Z2824 63)⟩,⟨⟨(R Z866 u20 20),Z3983,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1537,(R u44 Z2243 44),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3307 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z931 84),Z4007,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1589,(R u112 Z2413 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3547,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4117,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1744,Z2626⟩,⟨⟨(R u44 Z531 44),Z3789,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1291 u58 58),(R u6 Z1915 6),Z2765⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R u121 Z2106 121),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3333,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z991 84),Z4028,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1629,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),(R Z4137 u45 45),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,Z2678⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3833,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1324 27),(R u7 Z1965 7),Z2788⟩,⟨⟨Z777,Z3947,Z777,Z777⟩,Z1497,(R (R (R Z2166 u108 108) u110 110) u122 122),Z2907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3390,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4078,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1661,(R u121 Z2531 121)⟩,⟨⟨Z448,Z3644,Z448,Z448⟩,⟨(R u84 Z1190 84),Z4165,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1828,Z2694⟩,⟨⟨(R u6 Z638 6),Z3875,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u71 Z2004 71),(R u63 Z2808 63)⟩,⟨⟨(R u65 Z824 65),Z3967,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,(R (R Z2220 u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3488,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4097,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,Z2583⟩,⟨⟨(R u27 Z477 27),Z3719,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1229 27) 57),Z1880,(R Z2748 u125 125)⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,Z1433,(R u112 Z2051 112),Z2836⟩,⟨⟨(R u84 Z875 84),Z3989,(R u84 Z875 84),(R u84 Z875 84)⟩,(R u63 (R u27 Z1541 27) 63),Z2320,(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3312 u127 127),Z35,Z35⟩,⟨(R u84 Z979 84),Z4011,(R u84 Z979 84),(R u84 Z979 84)⟩,(R Z1610 u64 64),(R Z2434 u127 127)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,Z1752,Z2636⟩,⟨⟨Z556,Z3805,Z556,Z556⟩,(R Z1295 u58 58),(R u6 Z1923 6),Z2770⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1482,(R u44 Z2118 44),Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z996 84),Z4050,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1635,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z409 65),Z3602,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1150 71),Z4149,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1794,(R u84 Z2682 84)⟩,⟨⟨Z612,Z3841,Z612,Z612⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1973 7),Z2793⟩,⟨⟨Z786,Z3953,Z786,Z786⟩,Z1508,Z2170,Z2911⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3417,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4083,Z1035,Z1035⟩,(R u65 Z1676 65),Z2548⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,(R u84 Z1196 84),Z1837,Z2707⟩,⟨⟨(R u6 Z647 6),Z3880,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u84 Z1412 84),Z2017,Z2812⟩,⟨⟨(R u65 Z832 65),Z3971,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1528,(R u44 Z2226 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3496,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4102,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1721,(R Z2591 u122 122)⟩,⟨⟨(R u27 Z493 27),Z3750,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1235 57),Z1886,(R Z2752 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3911,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R u57 Z2067 57),Z2845⟩,⟨⟨(R u84 Z882 84),Z3993,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u63 Z1549 63),(R (R Z2327 u110 110) u125 125),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473544 ok2473544)
