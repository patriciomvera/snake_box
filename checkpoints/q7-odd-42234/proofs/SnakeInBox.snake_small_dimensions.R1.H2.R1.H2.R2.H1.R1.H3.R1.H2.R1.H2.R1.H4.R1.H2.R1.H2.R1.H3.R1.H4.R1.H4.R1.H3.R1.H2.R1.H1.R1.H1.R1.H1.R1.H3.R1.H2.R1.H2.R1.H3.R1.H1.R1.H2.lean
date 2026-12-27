import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (lf 12819226795) (lf 7315497035) (lf 1062978719843958954)) (node (node (lf 46730922074131) (lf 12080021509) (lf 46730922074131) (lf 46730922074131)) (lf 855784546461073558) (lf 120960776315076) (lf 1908945)) (node (node (lf 14832378013) (lf 15301640216) (lf 14832378013) (lf 14832378013)) (lf 1135011022429913260) (lf 8523604055) (lf 3227913)) (node (node (lf 127005875364007) (lf 126458467762266) (lf 127005875364007) (lf 127005875364007)) (lf 15369609413) (lf 1892455) (lf 3408183))) (node (node (node (lf 237585) (lf 3309929) (lf 237585) (lf 237585)) (lf 3557187603) (lf 5436465227) (lf 15906726061)) (node (node (lf 30238650343447) (lf 12080021511) (lf 30238650343447) (lf 30238650343447)) (lf 136351858475188) (lf 122609976533143) (lf 16712016089)) (node (node (lf 12819112095) (lf 138550545711156) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 140202699612319) (lf 3195157)) (node (node (lf 58827026554915) (lf 139653681234026) (lf 58827026554915) (lf 58827026554915)) (lf 118211393167559) (lf 1071984270166769830) (lf 3522881))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (lf 11363464596172608782372) (lf 14966972615) (lf 61030076833871)) (node (node (lf 10330428900450345598996) (lf 12080783412) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105015911211163) (lf 52232909905947) (lf 210015244632158)) (node (node (lf 10805821584) (lf 119859250413626) (lf 10805821584) (lf 10805821584)) (lf 1144019321196232862) (lf 7181475939) (lf 3244315)) (node (lf 7315234859) (lf 12101532526851584983048) (lf 16712016103) (lf 3244363))) (node (node (node (lf 401425) (lf 3391869) (lf 401425) (lf 401425)) (lf 34638307680279) (lf 5704933395) (lf 17114718415)) (node (node (lf 120409073901723) (lf 15436226662) (lf 120409073901723) (lf 120409073901723)) (lf 4094074925) (lf 121510733455565) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 117661971955796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1859781) (lf 59930162274341) (lf 3195179)) (node (lf 8707709976289488486564) (lf 58829979639883) (lf 59930565173323) (lf 3490133)))) (node (node (node (node (lf 73733) (lf 3391845) (lf 73733) (lf 73733)) (lf 16040583343) (lf 12249124497688531386436) (lf 59930565189709)) (node (node (lf 46731190542357) (lf 14227767301) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136309) (lf 1761367) (lf 811091)) (node (node (lf 8117414157133615939732) (lf 16912449560) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 52232909938767) (lf 3195149)) (node (node (lf 12416589991) (lf 139652607492186) (lf 12416589991) (lf 12416589991)) (lf 125908377215173) (lf 61029808136231) (lf 3391803))) (node (node (node (lf 630813) (lf 3457387) (lf 630813) (lf 630813)) (lf 3959840803) (lf 5302214727) (lf 139104127639757)) (node (node (lf 47832447049751) (lf 14227767303) (lf 47832447049751) (lf 47832447049751)) (lf 34638576115739) (lf 122060220711062) (lf 25502392428)) (node (node (lf 12819095703) (lf 116560447045686) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 1004422578034032798) (lf 3162391)) (node (lf 10994736874783114616866) (lf 15503843527) (lf 57731273498697) (lf 3227973))) (node (node (node (lf 647199) (lf 3506547) (lf 647199) (lf 647199)) (lf 11363464596172608667668) (lf 1712209) (lf 69826438291535)) (node (node (lf 1269787) (lf 12483436602) (lf 1269787) (lf 1269787)) (lf 855787295844155546) (lf 1558297154224209946) (lf 1720444884026638398)) (node (node (lf 3422855203) (lf 136351925076026) (lf 3422855203) (lf 3422855203)) (lf 4228325409) (lf 7181459491) (lf 3522845)) (node (lf 4094009381) (lf 119311039013063) (lf 1908965) (lf 3178833))) (node (node (node (lf 1450129) (lf 3506557) (lf 1450129) (lf 1450129)) (lf 11437233557518980268054) (lf 12470404365078758055954) (lf 140203773485263)) (node (node (lf 1286173) (lf 16644186232) (lf 1286173) (lf 1286173)) (lf 8389107741) (lf 139103053766813) (lf 3252619)) (node (node (lf 15369412773) (lf 128657088397396) (lf 15369412773) (lf 15369412773)) (lf 124258371551428) (lf 13134568224772871192612) (lf 3178801)) (node (lf 4228259887) (lf 120410416455883) (lf 13355938164705535475754) (lf 3424599)))) (node (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 11879702701) (lf 14027432133) (lf 68726792429645)) (node (node (lf 83418980732527781374738436) (lf 15435874309) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825639449) (lf 52232641372183) (lf 1859763)) (node (node (lf 4228128799) (lf 109963242962996) (lf 4228128799) (lf 4228128799)) (lf 8523341883) (lf 69825364451359) (lf 3326221)) (node (node (lf 1044931881714614408) (lf 138553766936676) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 56630151028807) (lf 13208364209916567142438) (lf 3522875))) (node (node (node (lf 1417361) (lf 3309933) (lf 1417361) (lf 1417361)) (lf 12550840499) (lf 7449731143) (lf 15906676909)) (node (node (lf 118209782210711) (lf 15435874311) (lf 118209782210711) (lf 118209782210711)) (lf 11584834534455803985946) (lf 136903762026697) (lf 208915598770236)) (node (node (lf 1318945) (lf 126456051843126) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 6376005665) (lf 3375385)) (node (lf 129205167055019) (lf 1646665) (lf 1621361843598295112) (lf 3227975))) (node (node (node (lf 1695889) (lf 3424633) (lf 1695889) (lf 1695889)) (lf 103915996881045) (lf 12396576851988690042896) (lf 13503584176538181550126)) (node (node (lf 50031738740763) (lf 14228267092) (lf 50031738740763) (lf 50031738740763)) (lf 4094124085) (lf 122610379350171) (lf 17114587327)) (node (node (lf 3422904355) (lf 117661166649416) (lf 3422904355) (lf 3422904355)) (lf 11806195463340117327904) (lf 15772475619) (lf 3178789)) (node (lf 11611234469) (lf 8560262142083443769540) (lf 16712016073) (lf 3342673))) (node (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (lf 105015642841255) (lf 186922681647124) (lf 9372022478413690945710)) (node (node (lf 2214830101) (lf 17046839422) (lf 2214830101) (lf 2214830101)) (lf 103916399665325) (lf 1135028616763637916) (lf 3416479)) (node (node (lf 56628003266595) (lf 119861129461846) (lf 56628003266595) (lf 56628003266595)) (lf 55531042054213) (lf 125909316706469) (lf 3227955)) (node (lf 7449468971) (lf 14698537163) (lf 131407546245291) (lf 3391835)))) (node (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 15906480325) (lf 13429788191944442740780)) (node (node (lf 14228357269) (lf 17046683653) (lf 14228357269) (lf 14228357269)) (lf 12416639157) (lf 1540282755446259734) (lf 206716307046456)) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (lf 8523341871) (lf 122610245099727) (lf 3260687)) (node (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 12027736546106405347334) (lf 131407143297191) (lf 3375425))) (node (node (node (lf 1679533) (lf 3244399) (lf 1679533) (lf 1679533)) (lf 31339638579237) (lf 14966989007) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 17046683655) (lf 18143619768341) (lf 18143619768341)) (lf 103916399648939) (lf 136354006221000) (lf 16980353213)) (node (node (lf 2214830105) (lf 139650191573046) (lf 2214830105) (lf 2214830105)) (lf 140200551833759) (lf 193520355377184) (lf 3490073)) (node (lf 1417261) (lf 44535120453641) (lf 16712016103) (lf 3457353))) (node (node (node (lf 113261375897744) (lf 3539321) (lf 113261375897744) (lf 113261375897744)) (lf 846776247694688404) (lf 14027432137) (lf 16040943791)) (node (node (lf 10404369013426501148690) (lf 14630920282) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064504349) (lf 122060556427418) (lf 2089209)) (node (node (lf 55528357404707) (lf 128656283091016) (lf 55528357404707) (lf 55528357404707)) (lf 1441185969377509408) (lf 59930162520133) (lf 3211559)) (node (lf 15906250925) (lf 8560262142083443753096) (lf 1925227) (lf 3375445))) (node (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (lf 855785096552530086) (lf 121510599237829) (lf 1958065)) (node (node (lf 10537361557) (lf 13422362648) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 6376087631) (lf 3547567)) (node (node (lf 10847144907794593103878) (lf 136353804124246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13758963909) (lf 1062977070778040484) (lf 3424565)) (node (lf 11879702699) (lf 1053962173398221003) (lf 129207851638955) (lf 3318163))))) (node (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (lf 16040452267) (lf 5436448837) (lf 1071985919098699946)) (node (node (lf 46731190509587) (lf 12214255621) (lf 46731190509587) (lf 46731190509587)) (lf 1515577) (lf 120960776315028) (lf 1908913)) (node (node (lf 12684861589) (lf 15435874328) (lf 12684861589) (lf 12684861589)) (lf 1135011022429913244) (lf 6376054815) (lf 3293449)) (node (node (lf 126456052433063) (lf 128657491050586) (lf 126456052433063) (lf 126456052433063)) (lf 15369674949) (lf 57731273482311) (lf 3424567))) (node (node (node (lf 368657) (lf 3359083) (lf 368657) (lf 368657)) (lf 3959873587) (lf 5436465223) (lf 139104127639781)) (node (node (lf 47830836387863) (lf 12214255623) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 122060287959238) (lf 16711884985)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 69823216705583) (lf 140202699579599) (lf 3227925)) (node (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 1071983720075411622) (lf 3547567))) (node (node (node (lf 385031) (lf 3359091) (lf 385031) (lf 385031)) (lf 11363464596172608782356) (lf 16040714439) (lf 61030076833839)) (node (node (lf 10330428896601853558792) (lf 12214255633) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 102816351084699) (lf 50033349713947) (lf 210015244632126)) (node (node (lf 10805805200) (lf 125356808634426) (lf 10805805200) (lf 10805805200)) (lf 1144019320927797406) (lf 6778806307) (lf 3277083)) (node (lf 3288703013) (lf 12101532530700077023240) (lf 15638257865) (lf 3260747))) (node (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (lf 30239992635415) (lf 6107619411) (lf 17114718383)) (node (node (lf 102265185861787) (lf 15704342545) (lf 102265185861787) (lf 102265185861787)) (lf 4094074909) (lf 139103053766869) (lf 3195139)) (node (node (lf 10773348927599370608644) (lf 119860995244116) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 1663175) (lf 13134568226422340206660) (lf 3244331)) (node (lf 1433647) (lf 1486237360290627659) (lf 59930564976683) (lf 3539285)))) (node (node (node (node (lf 172037) (lf 3424613) (lf 172037) (lf 172037)) (lf 8781505959783715651750) (lf 13758980293) (lf 59930565189677)) (node (node (lf 46732801155093) (lf 14362001413) (lf 46732801155093) (lf 46732801155093)) (lf 3825655833) (lf 52232641470535) (lf 811059)) (node (node (lf 1302559) (lf 17046683672) (lf 1302559) (lf 1302559)) (lf 4228341815) (lf 69825364451415) (lf 3244301)) (node (node (lf 15637880999) (lf 126459138850916) (lf 15637880999) (lf 15637880999)) (lf 125908377247941) (lf 13208364209916567371846) (lf 3440955))) (node (node (node (lf 630829) (lf 3539307) (lf 630829) (lf 630829)) (lf 3959840787) (lf 6375989323) (lf 139104127639725)) (node (node (lf 84022336846697872777953286) (lf 14362001415) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94902964506261946789871642) (lf 119311441764553) (lf 208915598770236)) (node (node (lf 14966579351) (lf 117659958689846) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 1144036915530088606) (lf 3211543)) (node (lf 102816082665643) (lf 15503909063) (lf 66527500755017) (lf 3342661))) (node (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915996995733) (lf 5436465229) (lf 69826438291503)) (node (node (lf 32437673631771) (lf 13422362641) (lf 32437673631771) (lf 32437673631771)) (lf 846779546229620890) (lf 1558295504352788506) (lf 1720444884026638398)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 4228259873) (lf 15504023779) (lf 3359011)) (node (lf 7315234853) (lf 114912455614601) (lf 136904835899593) (lf 3211601))) (node (node (node (lf 1712273) (lf 3539325) (lf 1712273) (lf 1712273)) (lf 11437260579666835849238) (lf 1744981) (lf 140203773485231)) (node (node (lf 2214830107) (lf 16912449553) (lf 2214830107) (lf 2214830107)) (lf 68723570810925) (lf 139103053717709) (lf 3260675)) (node (node (lf 125906229502117) (lf 136353669906516) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 13134568226422339960868) (lf 3211569)) (node (lf 7449485359) (lf 14698520779) (lf 13355929156955920744490) (lf 3473751)))) (node (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 11879702701) (lf 14832771277) (lf 68726792429613)) (node (node (lf 83418980840616371454885892) (lf 15704342533) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 8120639541) (lf 1540282755446358086) (lf 1851570)) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (lf 4228309039) (lf 69825364418639) (lf 3162383)) (node (node (lf 1044936279761125512) (lf 139653278580836) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 56630687899719) (lf 13208364209366475784230) (lf 3277117))) (node (node (node (lf 1679505) (lf 3342701) (lf 1679505) (lf 1679505)) (lf 12550856883) (lf 7449862223) (lf 16980484301)) (node (node (lf 12215107735) (lf 15704342535) (lf 12215107735) (lf 12215107735)) (lf 11584825526706189451290) (lf 1117012018962530504) (lf 208915598770236)) (node (node (lf 2214846489) (lf 128655075131446) (lf 2214846489) (lf 2214846489)) (lf 140200551866543) (lf 23623090256) (lf 3408153)) (node (lf 102266259734699) (lf 44535120453701) (lf 15638257893) (lf 3342663))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 846777897163571364) (lf 114912858317001) (lf 16040943847)) (node (node (lf 50031738707987) (lf 14362001425) (lf 50031738707987) (lf 50031738707987)) (lf 4094124077) (lf 121510733373595) (lf 140203706269886)) (node (node (lf 6644129827) (lf 119860189937736) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010416) (lf 1892579) (lf 3195173)) (node (lf 12684992683) (lf 7969930299079227113608) (lf 2040041) (lf 3195219))) (node (node (node (lf 5570207763) (lf 3441023) (lf 5570207763) (lf 5570207763)) (lf 105015642841239) (lf 1531270608053633044) (lf 1958125)) (node (node (lf 4093911069) (lf 12080021528) (lf 4093911069) (lf 4093911069)) (lf 103916399665309) (lf 1135028616360984732) (lf 3449251)) (node (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 55531042086981) (lf 130307766132933) (lf 3277107)) (node (lf 4228243495) (lf 15772278987) (lf 130307900137643) (lf 3440987)))) (node (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3691421747) (lf 15906611405) (lf 15906726117)) (node (node (lf 1237015) (lf 139271) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 12617996332616565440534) (lf 25233924152)) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (lf 8523341855) (lf 140202699612375) (lf 3293455)) (node (node (lf 32438747504683) (lf 139653412798566) (lf 32438747504683) (lf 32438747504683)) (lf 98531217821735768226848774) (lf 1071984270166999238) (lf 3408193))) (node (node (node (lf 112161730035856) (lf 3285391) (lf 112161730035856) (lf 112161730035856)) (lf 33538661834789) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 31338296188951) (lf 196625) (lf 31338296188951) (lf 31338296188951)) (lf 103916399648923) (lf 136354006204616) (lf 139104060407996)) (node (node (lf 2214830105) (lf 109963645616186) (lf 2214830105) (lf 2214830105)) (lf 860289795624386718) (lf 23622975520) (lf 3522841)) (node (lf 3288703019) (lf 57729796874309) (lf 15638257865) (lf 3490121))) (node (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 846777897163456660) (lf 941365585509941392) (lf 17114718439)) (node (node (lf 102815008792731) (lf 15301640209) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 999920078253801626) (lf 2072825)) (node (node (lf 55528894275619) (lf 136352864600136) (lf 55528894275619) (lf 55528894275619)) (lf 1441184869865881632) (lf 55531981545509) (lf 3227943)) (node (lf 12684992677) (lf 1663051) (lf 61030211084387) (lf 3391829))) (node (node (node (lf 3422773267) (lf 57349) (lf 3422773267) (lf 3422773267)) (lf 855785096552530070) (lf 121510599237781) (lf 1941737)) (node (node (lf 12684861595) (lf 14227767320) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 8523604059) (lf 3383707)) (node (node (lf 12282355879) (lf 138552827412566) (lf 12282355879) (lf 12282355879)) (lf 14295834821) (lf 1044961022799544484) (lf 3506485)) (node (lf 11879702695) (lf 1679437) (lf 1071986469458690250) (lf 3342687))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 12819226791) (lf 7315529805) (lf 1941613)) (node (node (lf 46732801122323) (lf 12482723845) (lf 46732801122323) (lf 46732801122323)) (lf 3825655861) (lf 118761551593620) (lf 1712305)) (node (node (lf 14832345237) (lf 15704342552) (lf 14832345237) (lf 14832345237)) (lf 1135011022429847708) (lf 8523604047) (lf 3326217)) (node (node (lf 11879637157) (lf 136354072559706) (lf 11879637157) (lf 11879637157)) (lf 117111747322053) (lf 61029942616135) (lf 3506487))) (node (node (node (lf 630801) (lf 3391851) (lf 630801) (lf 630801)) (lf 3691405347) (lf 6376005711) (lf 130307900350669)) (node (node (lf 47832447000599) (lf 12482723847) (lf 47832447000599) (lf 47832447000599)) (lf 33539064487963) (lf 122060287959190) (lf 136904768684216)) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (lf 69823216705567) (lf 140202699579551) (lf 3277077)) (node (node (lf 58827831861283) (lf 139654620758136) (lf 58827831861283) (lf 58827831861283)) (lf 127008023060679) (lf 1908841) (lf 3178821))) (node (node (node (lf 647175) (lf 3391859) (lf 647175) (lf 647175)) (lf 11363446580124630417428) (lf 16040845519) (lf 69826438324303)) (node (node (lf 10330428900450345598984) (lf 12215001142) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844221098) (lf 1558297154224275530) (lf 210015244501054)) (node (node (lf 2617548835) (lf 126456320278586) (lf 2617548835) (lf 2617548835)) (lf 4228358201) (lf 7181492323) (lf 3391773)) (node (lf 4094042157) (lf 12101532530700077006856) (lf 16712016101) (lf 3342667))) (node (node (node (lf 1187977) (lf 3441021) (lf 1187977) (lf 1187977)) (lf 11437260579666835947558) (lf 5839151123) (lf 140203773485287)) (node (node (lf 119857371906203) (lf 15704662122) (lf 119857371906203) (lf 119857371906203)) (lf 8389107765) (lf 121510733455517) (lf 3219847)) (node (node (lf 12148121765) (lf 125358553464916) (lf 12148121765) (lf 12148121765)) (lf 1859783) (lf 13134568226422340206628) (lf 3260715)) (node (lf 3288719403) (lf 1486246156383649867) (lf 61030076801067) (lf 3359063)))) (node (node (node (node (lf 303109) (lf 3457381) (lf 303109) (lf 303109)) (lf 1450033) (lf 14832738507) (lf 68726792478797)) (node (node (lf 46732801187861) (lf 14630469637) (lf 46732801187861) (lf 46732801187861)) (lf 8120639543) (lf 52232641470487) (lf 679987)) (node (node (lf 2214846491) (lf 100067638165556) (lf 2214846491) (lf 2214846491)) (lf 4228341807) (lf 52232909938719) (lf 3260685)) (node (node (lf 828759099600830600) (lf 128658162139236) (lf 828759099600830600) (lf 828759099600830600)) (lf 1026937276964864197) (lf 13208364209916567371814) (lf 3473723))) (node (node (node (lf 9887797121271134814212) (lf 3178861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 92484965266054652776169490) (lf 7449731147) (lf 16980484325)) (node (node (lf 84023517438318590189256710) (lf 14630469639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11584834534455804051498) (lf 136903762043093) (lf 25502392380)) (node (node (lf 14966841503) (lf 119858981978166) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 1144036915530023070) (lf 3227927)) (node (lf 129204361732267) (lf 127008023109831) (lf 66527500738633) (lf 3162439))) (node (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (lf 99517816152213) (lf 5436465225) (lf 13503516619794991923246)) (node (node (lf 32437539397651) (lf 13422960712) (lf 32437539397651) (lf 32437539397651)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 17114718431)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 4094107681) (lf 15772459235) (lf 3457315)) (node (lf 7315365933) (lf 119310502125705) (lf 16712016101) (lf 3244369))) (node (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 11437260579116744491030) (lf 46734814781461) (lf 140203773452495)) (node (node (lf 1946378261) (lf 16912621692) (lf 1946378261) (lf 1946378261)) (lf 68723570810909) (lf 139103053717661) (lf 3326211)) (node (node (lf 125356406571173) (lf 138552693194836) (lf 125356406571173) (lf 125356406571173)) (lf 46734412161093) (lf 128108474425541) (lf 3244337)) (node (lf 3154468903) (lf 15772262603) (lf 13355938164155175485482) (lf 3490135)))) (node (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 1450159) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 117110136348821) (lf 16643981317) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (lf 4228309023) (lf 69825364418591) (lf 3211535)) (node (node (lf 1044936280432230536) (lf 128658296356966) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 56630687948871) (lf 131407277777095) (lf 3309887))) (node (node (node (lf 1417373) (lf 3162479) (lf 1417373) (lf 1417373)) (lf 102266796671155) (lf 14027448523) (lf 16980484269)) (node (node (lf 14362591383) (lf 16643981319) (lf 14362591383) (lf 14362591383)) (lf 11584834533905444192282) (lf 119311374647496) (lf 16980484317)) (node (node (lf 2214846489) (lf 136351656640566) (lf 2214846489) (lf 2214846489)) (lf 140200551866527) (lf 23623090208) (lf 3424537)) (node (lf 128654538801323) (lf 57729259987013) (lf 136904835916005) (lf 3375433))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 846777897163571348) (lf 14027448525) (lf 17114718443)) (node (node (lf 10404224882845128286226) (lf 14362484822) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124061) (lf 122610245001371) (lf 17114833145)) (node (node (lf 87650737709102135901454371) (lf 125357748158536) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969646010400) (lf 1925347) (lf 3227941)) (node (lf 15906218155) (lf 8560226109437932765320) (lf 1908937) (lf 3227987))) (node (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (lf 100617327796375) (lf 1531270608053633044) (lf 1958121)) (node (node (lf 4093878293) (lf 12214255640) (lf 4093878293) (lf 4093878293)) (lf 139100906021045) (lf 1826911) (lf 3482023)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 11953868503918762827780) (lf 128108474179749) (lf 3375413)) (node (lf 7449468967) (lf 129207314800843) (lf 131407411962059) (lf 3490139)))) (node (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959857203) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 30238247673875) (lf 1187847) (lf 30238247673875) (lf 30238247673875)) (lf 16711622839) (lf 122610110881991) (lf 206716307046456)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (lf 34638576148527) (lf 122610245099679) (lf 3326223)) (node (node (lf 58827026571307) (lf 136355146301546) (lf 58827026571307) (lf 58827026571307)) (lf 14430052551) (lf 1071984270166999206) (lf 3440961))) (node (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (lf 29140480991253) (lf 14966972619) (lf 1957999)) (node (node (lf 18143619751945) (lf 1187864) (lf 18143619751945) (lf 18143619751945)) (lf 105015911276715) (lf 1794139) (lf 2089087)) (node (node (lf 270365) (lf 116560715481146) (lf 270365) (lf 270365)) (lf 1144019321196298414) (lf 1859683) (lf 3162395)) (node (lf 3020251173) (lf 44535120437257) (lf 1908967) (lf 3162443))) (node (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (lf 1499191) (lf 5839167571) (lf 16040911055)) (node (node (lf 120407194837147) (lf 15302008932) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860077) (lf 120960977551514) (lf 17047716088)) (node (node (lf 55528894341157) (lf 138551887888456) (lf 55528894341157) (lf 55528894341157)) (lf 1630405) (lf 59930430971941) (lf 3309863)) (node (lf 15906218149) (lf 50033081294923) (lf 61030211084363) (lf 3424597))) (node (node (node (lf 1220629) (lf 1187845) (lf 1220629) (lf 1220629)) (lf 828762948696850582) (lf 119311307415701) (lf 1941713)) (node (node (lf 14832345243) (lf 14362001432) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 6376087583) (lf 3178761)) (node (node (lf 15503581351) (lf 139652339056726) (lf 15503581351) (lf 15503581351)) (lf 15369576645) (lf 1062975421309026468) (lf 3522869)) (node (lf 12819243183) (lf 5436448843) (lf 1071986469458690218) (lf 3375457))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3375461) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 16040452263) (lf 7315497029) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 13422362629) (lf 29139004497941) (lf 29139004497941)) (lf 31339772813337) (lf 120960574849172) (lf 1071986469257216176)) (node (node (lf 14832607389) (lf 16643981336) (lf 14832607389) (lf 14832607389)) (lf 1135011022027194524) (lf 8523603999) (lf 3178765)) (node (node (lf 15637733541) (lf 138553095848026) (lf 15637733541) (lf 15637733541)) (lf 125907840344261) (lf 61029808365639) (lf 3359035))) (node (node (node (lf 368669) (lf 3441003) (lf 368669) (lf 368669)) (lf 3691405331) (lf 7449747535) (lf 130307900350637)) (node (node (lf 47832446984211) (lf 13422362631) (lf 47832446984211) (lf 47832446984211)) (lf 34638576115755) (lf 118761685827734) (lf 2072701)) (node (node (lf 14966579355) (lf 109963377180726) (lf 14966579355) (lf 14966579355)) (lf 69823216672815) (lf 1144036915530088654) (lf 3326229)) (node (node (lf 10994520702001000833058) (lf 139654889193596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14430101703) (lf 66527500755045) (lf 3195205))) (node (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 69826438324271)) (node (node (lf 10330428900450345582600) (lf 12482723857) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855787295844221082) (lf 1558297154224275482) (lf 1720444884026638398)) (node (node (lf 2885984291) (lf 128655343566906) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 6913024035) (lf 3490077)) (node (lf 7315267629) (lf 114912455614661) (lf 15638241481) (lf 3490125))) (node (node (node (lf 1319057) (lf 3473789) (lf 1319057) (lf 1319057)) (lf 11437260579666835947542) (lf 6107586579) (lf 131407411994799)) (node (node (lf 119859250954395) (lf 16643981329) (lf 119859250954395) (lf 119859250954395)) (lf 8389107757) (lf 139103053766861) (lf 3227907)) (node (node (lf 15369347237) (lf 126458065109076) (lf 15369347237) (lf 15369347237)) (lf 1859787) (lf 13134550210374361710628) (lf 3309867)) (node (lf 3288719399) (lf 13893214411) (lf 13355938164705535475786) (lf 3408215)))) (node (node (node (node (lf 565253) (lf 3506533) (lf 565253) (lf 565253)) (lf 1369121227842879504) (lf 15906480331) (lf 68726792478765)) (node (node (lf 83417800140907063963435012) (lf 15301640197) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279136281) (lf 47834326425623) (lf 203416228479026)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (lf 4228341791) (lf 69825364451407) (lf 3293453)) (node (node (lf 1044936280432230564) (lf 136354743648356) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1630279) (lf 13208337187768711561254) (lf 3506491))) (node (node (node (lf 1286289) (lf 3195245) (lf 1286289) (lf 1286289)) (lf 12282405043) (lf 6375989319) (lf 15906676941)) (node (node (lf 84023517546408279781031942) (lf 15301640199) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11584834534455804051482) (lf 136903762043081) (lf 208915598770236)) (node (node (lf 8191210140627843104918) (lf 125356540198966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 1144036915261587614) (lf 3277079)) (node (lf 129205167038635) (lf 1035945575865450695) (lf 1621361843598311496) (lf 3211591))) (node (node (node (lf 1433745) (lf 3408249) (lf 1433745) (lf 1433745)) (lf 103916265447573) (lf 5436448841) (lf 13503584176538449985582)) (node (node (lf 50031738724379) (lf 14227767313) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 122610379350219) (lf 17114718399)) (node (node (lf 6644097059) (lf 116561655005256) (lf 6644097059) (lf 6644097059)) (lf 4094042145) (lf 1876195) (lf 3522851)) (node (lf 11879686315) (lf 128107668906181) (lf 15638241481) (lf 3260753))) (node (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 105015777091735) (lf 186922681647172) (lf 140203773452463)) (node (node (lf 4093878299) (lf 17046683665) (lf 4093878299) (lf 4093878299)) (lf 95509714816837451367415836) (lf 995415378645057692) (lf 3350935)) (node (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 130307497681061) (lf 3309873)) (node (lf 4228243499) (lf 129207314784459) (lf 131407546245323) (lf 3359067)))) (node (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 1450157) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 12080873621) (lf 16912449541) (lf 12080873621) (lf 12080873621)) (lf 8120639513) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (lf 8523341879) (lf 105785658223678075989245982) (lf 3244303)) (node (node (lf 1044936280432214152) (lf 136354877866086) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 12027664488512367419398) (lf 131407143526567) (lf 3350935))) (node (node (node (lf 1679517) (lf 3211631) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 14027448519) (lf 139104127590605)) (node (node (lf 14362787991) (lf 16912449543) (lf 14362787991) (lf 14362787991)) (lf 105016045559963) (lf 136354006221012) (lf 16980484285)) (node (node (lf 270367) (lf 138550679928886) (lf 270367) (lf 270367)) (lf 140200551833775) (lf 193520355377184) (lf 3473689)) (node (lf 128655344107691) (lf 57729796874311) (lf 15638257893) (lf 3424585))) (node (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 828761849185206420) (lf 14027448521) (lf 16040943823)) (node (node (lf 10404368998033204142098) (lf 14630469649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107771) (lf 122060556427466) (lf 2089213)) (node (node (lf 1351717) (lf 126457259802696) (lf 1351717) (lf 1351717)) (lf 1441185969645944864) (lf 1876069) (lf 3162407)) (node (lf 11879686309) (lf 8560262142083443769480) (lf 16712016073) (lf 3342675))) (node (node (node (lf 3422740499) (lf 3506559) (lf 3422740499) (lf 3422740499)) (lf 105015642742935) (lf 186922681532436) (lf 1958097)) (node (node (lf 10478020867438799962132) (lf 12482723864) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100906021037) (lf 6376087639) (lf 3514795)) (node (node (lf 10846928735012479320070) (lf 128657222615126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 11953940561512800755716) (lf 1062977070778040516) (lf 3391797)) (node (lf 7449600047) (lf 15772377291) (lf 131407411765419) (lf 3277151)))) (node (node (node (node (lf 13422952585) (lf 3228009) (lf 13422952585) (lf 13422952585)) (lf 3557187619) (lf 1695823) (lf 15906726093)) (node (node (lf 47830433718291) (lf 196615) (lf 47830433718291) (lf 47830433718291)) (lf 16711622837) (lf 122610110881943) (lf 206716307046456)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 34638576148511) (lf 140202699612367) (lf 3178773)) (node (node (lf 58827831877675) (lf 138554169589866) (lf 58827831877675) (lf 58827831877675)) (lf 15503794375) (lf 1044962122311188646) (lf 3506497))) (node (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (lf 33538661720085) (lf 16040714443) (lf 69826438324327)) (node (node (lf 10330320810210796666888) (lf 12080021521) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015911276699) (lf 52232909905995) (lf 69826438225983)) (node (node (lf 270361) (lf 117660227125306) (lf 270361) (lf 270361)) (lf 1144019321196298398) (lf 6913040483) (lf 3195163)) (node (lf 4094009387) (lf 57729796874249) (lf 136904835915977) (lf 3195211))) (node (node (node (lf 270353) (lf 3375485) (lf 270353) (lf 270353)) (lf 31339772698647) (lf 6107603027) (lf 16040911023)) (node (node (lf 120409073885339) (lf 15435874321) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 122060489179290) (lf 3162371)) (node (node (lf 10773132750418740527108) (lf 139651399532616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1663173) (lf 57731139018789) (lf 3162411)) (node (lf 15906349229) (lf 58829979623499) (lf 61030211084331) (lf 3473749))) (node (node (node (lf 29138736029715) (lf 196613) (lf 29138736029715) (lf 29138736029715)) (lf 855785096552431766) (lf 121510330671253) (lf 1941681)) (node (node (lf 10805813397) (lf 14630469656) (lf 10805813397) (lf 10805813397)) (lf 851282596235411612) (lf 6376054863) (lf 3211529)) (node (node (lf 15503646887) (lf 125358956118106) (lf 15503646887) (lf 15503646887)) (lf 14295867589) (lf 1062977070777794724) (lf 3359031)) (node (lf 11745452199) (lf 5167996997) (lf 1071986469458493610) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c7e29e816f0b392c762a8859a963705bc13e4b198df62c5e3f28492962b1aa4589ca4d10bd2c4657c858e961f14045854b0d85ca1ab2585c3170d892c261c9850115a62c1e5198492960b214c3f44b0393e2124a580c86f0fc92bf62e986a495f3288c4034aeb912229044474adf82d217242bc4ad98726162a563c5df05612aee2a6869294d70034005821b14d52ace0b485c90f77153430d857887830f0455988948f6b109455d471d801e002c23b46ef80961bbc38e43c195f20294441809b158e02ec1e046f785b60aba1e0cafd0f762a3c513816f050605fc4488ad9061208bc350887d15d6221416b86f7111212c400f888707260f0437d886d15a62b7a1e0c00f00121e643da8357078208342d4819702d2223a575c309001e0024198889915a621b443986fb0de61ed43ec881515262224258888707261a4c1e0853d0b522abc575888e8f771eec57ec29111011eee14186a5144e16940078009154a170444387bb11212b1e57c80a501362b1a57bc46309ee131a563c88315ee1a8c09f80090016031c39a86f30f3a1cc437d886d15fa2a3c13d888104662b1c168888495fb0c241aa8ad311321b54198889705ae221257bc13f15ed2bee34885fc95ef002400580c70e6a1bcc3ce87310df621b44418afb11022b1c17282d1112e221436a823311321404362830915ed2bee5478a27045e0a6c18486a506aa0b3c0c3825295f3222c04d8af901760a2c1488afb110622041848a8e95f72bec25688890db22264350828305160a444418881144e08bc57e4ac1958211da57fc7db10c61ffa57ec00f00161b6c44b84770fb21f6c3ee86fb0de21bcc43687ff10ca1b0c29d86ad0d5218f422482cf0c0a1a1c0c2825295f721f41458291110622045478a2702f6129c2528441025a016257cc88b0136003c0058009027e031c39987350de21bcc3ed880115f2287423b888895f313d429a4af7853a09ea57ac6490d812bce37887db08ed2bc614d86a495df04fc0634aed8c5e00ea575c54d11252ba657286ac94bb29745104a41801e00345204ae7871215da55ac63315692b964dd877895bf1b6444c47bb95be0e4c3dd88188def1bdc5494ae393761f72570c53f0b152b7e2d2816f02fe175c2e68891110e223c56ec39315b714fc2c74ad98db6225a56bc17f0b392b561198331058d2b4e28086c4956704fc5594ad1874a166a559c297001600245594acf82fe2982566c53515971b04564ca4d0ff92b1e006800b0012031c1248ac58eee1cca561c20500b12b063ee853b0fc31bcc40046f78fc21ab437b886893d727ac4364abf8eee1e6a55ec5050a722aee21386c095731ce437b88570d351dde4318776956f218c4044ab58c6a00ea559c69b018e215c558c8050e712abe31f8592955b1dfc437879895571bcc4284aa98ed21cf642d873c954f2144429879c954b175c52a4aa3825a0d0a550c6c508661b0a54fc231058d2a7602580d70e2a1cfe42e873e9537124c21886c095331bec54bc86d0d892a5617a82c69527003c0058a9188ba11ca547c22f053609ea546c2d70d592a2e28c83f509bd2a261bf84808c7318e401d4a87875612a2542c6ad1507213c540c86310c129fe37888610d5929f625686a49457003c0058a2a94f713d43624a7989f61b1253bc4f5094929d628e84a894e329c43bf4a7394c61b0a538c6fb14df213434d4a6d87ee137a3bec6f90ef9299e53387da94d70914534c77714cf1bc4532c84f0d35298e527869a94c308bc14c827c94bf1bdc3f04a5d88e6296e40688410fbd29663f088050ef5295e43187da94ab0a7c3524a5382d2063a528c6c3149f2134526c86f10d9291e29f8a469497162c524ca231099291e007800d0ace281c34e4a458a3612a2521c3910b15290629f8566947f212c3ad47878df61e1a51ec5bb0cb6168251dc21d001a002c1224a39874a28a251bc38907b11eee1e086f70f7528d61ca84930866162a519c7e910a621ca518c84b0f6114262318509145f0e542494a2d871e162a515c45f08e528a625584a6940b28143bb4a27845e0a6c13e47658e8620ec3b24a25843a0b6c1204a2390de2042510c3710acd287e29f8564943b12b42524a1b843621b443986fb0de61dd43cc878304860d5405c826694331ef442d87a4942f15ec2bc84190c6200ea506c4431419285632986029427150430385e69423150430389c90bce283e42f882390de208a506c20900b1282e2a085ec941306ac1644a0790122816431884e940702a405389c29403210440b49ff80fa11c24fec24102ae15f24fdc3350a4a1b4a4fcc07d048927de37a880c93eb029413349f386e211ba4f8c9eb0fc927be2a8869293db1b8c00349eb8df61f624efc00702ba277a4f4c4e70075279e38a8709805a1b9438446df8dbe001a4f2c55507ee18024f1c08d13c3001c4efc02d0dbe216c38349dd909a276e437877e93ab275438949d98fca1bec426869693af1ef44eac85b0f91274e3158629007527461fa89cf8a3e135a4e6c6911365272e19086c293930b9435549c7874a128a4e2c3f106d1270e0b981751383001c02586e310ba1c524dfc715009526f635489bb8de621924dcc361136f0d7c2fd49b5874a26ce0bf859e93630a3434d49af871205a42bd49ad935605a4141825313570a34149890c935303e4071804d0075) (q (ReplayFast.packedGroup 6 0x176443686fb109a2f745dcc06900ca1a5c34d85a505062ee446e85a711c206546198b6a977301ac0348051009e18b434386710a960a4c14686931772230261dc8150de621cc3604c398bae30de14e86a4986b18142b14c338d360a3c45e4c318ffa30be37d886d161530b61d285bf095e0f5a615c5d7185312bc3524c27917a309609f85349847022c1224c2190e61e0e4298782983f21cc60ec8531029306e43b8a5f08dd30662a885fa982f00cc01784f2982b0b441574c138fda20143c24c118fce218c4224c0f88ba0e4c1b8849313e211ba606c2971179301660288e909ea302e45e8c09852e04fc34d8c078a6a1f863f08850980b01440268033005e14bc36a84f296072c0c5d34c0387b22332600cb0110992ffe052849497fb0c2454788c497e701ac034803300622fca5fdc63d0d0d2fe622e846e97ef18f42c54bf580d2019414e8b4896b32d642494bf38d8218f45d6cbad0d0d2fc627184d697db0c243624be7853a09f2358c6b111792cf62d68b3d14412f4e2de88e08deb0b3c35d46b180fa157c2ab803300621ac45e9863b17ce23a45f688e50a82157c37a88d50b4a01ac03486870db218f4478813f17e12e9e22e84708deb12b45d386f511a12fc62808acc97df21b437d87fd0a692fb647285410abe23b45f5c565137b26f44054be995b223825f3c8ed11ca15045f085a50b4e23845b68be596e61a6a5f1c6f110c21aa25b6c06900ca0a0c1478b6c97c32cf42b24bdf8b5a23325e9cbd317bb1b6c4744bd397a62024378884f17ab0a5c34d4bd38d62157c472854100d601942b285690b4a169c2d6836b11c223341cf83d48d631ac4472802f0c0a181c47686bb08f60262406c31114f11ac647282cf0d6223a45ea860711da2f5c128824f05ea20344648bd310a21bcc3ce8bc3052e2f6e1888bd9827e0d525ebc02f012d2f5635888e9059e01f42af8bd511820a54534824897ab23942a08251049e20342b288090de2213c5e9c2970d39203603480650b4a065a358c07d0abe23942a086b111aa12b45d388d117a61bd62b4880d0dea1f7c23b4bd3975e23925e8c8790f430d5437cc6f90f411ac616786db0d612f3e31f858a8d6301f42af88e50a82155c0358069006600c4476863b0c0e1ac446884b1119a2edc42f88650df61bcc436880b0aca16942d488e10d0e1d6c31e88f11797140436046b188ba1ac4238455f82ae157c4748bcf17951ac657186b0979f157c35188e8979b088c1334bcb80d201942e98196937726ec4054b6980d2019414e81968abf157c378884f16d12f262d38696978f0e4c2c74bc58c7e16325b4c15700d2019434b85a516d12f0e36b88f097830dbc2b14bbf827e03025dec0a517770c2c1334bb9845e23125dbc6070d552ed623089e093bb27741334bb38a8218241b9856297631dfc4378730975f181c5d54bad8db618ea5d5c6db11d91d66111868e8abf055c03480650abe23843ac88e90b822ea63518196974f12bc25688cd06e223423acc55f11c2055c0348065009e00c42de819102de05fc0da81970aae16f43ad88f1050623140358069009e013401980310d36213437d877f10da0d0c18b82650d860864111863d11921a1c31d86b705891b8e003875910ba1b8a4f6c06b00ca170c1d283d48dcb1b944f64ba5827a279e4f3804a974707245cfc1c306a52e661c78496972b029424b475b80d601a401980310cb61b5c31d86868e2b07240e1835a8dd3086c133455f90c21f6c0ab88e50a82157c5ca86a311d21a5c42686fb102221b45cc88c102b605745cf88f10c7e2114412889d10fa01a4032805b0b1a162c0b781910baa23341c886c10d8607cc08f804b0e2a1c5c37286e90dc61d843df875b000e05dc11083210d1e069c2338ba18bda17a420083e2973f1b5c4768b9d8c0e27225ccc8e5172a1a8c4748697109a1bec4368299118a2e6c47886d7173223b25cdc63f16412e664308b92972f04dc18a8358972b21842a0806900ca06340cb816f0d4223a434b884d0df620442c6863f11e21b5c4768b938c0e1aa25c8c29f032d2e3e04382428abf055c03480650b4a169c2d4855f032e23a4466829f096212bc46088d111aa2e3645e8a9181162a425c5c13f0a712e261688354970f026c2544b85827e03125c1c293043a0b441204b818baa0f525bfc5c30b352df6383802c96f70a2434d4b5b89ea13ec5ad4b7985ca0a4c5bbc6ad16eb2a0c34d4b73937a21425b8c84f16df1bc44308b0c96db06545b5c17f11892da60cb8b6785061a6a5b2c45d16c7022c2384b618b5a0dc42b14b5f909e1a5a5aec2950d352d6e26b88d896b30e3c5abc36b07a91b7e37086de96ab0e4c2494b5390ae297c2384b518116090a5a7c3710ac6296c2374b4d8096193438d87f910791ef60cf81a5098e131406780d307be2782181c85b0f790c06181803506012d2e29f8541132e194c4ce4b4982fe065220ac415082215da599c3ad16652d1e32d88e0968b25f4256896e9687137c26b84e901c527a627489e896830df42bd4b3f85261a6a59eca070d2d2cee4398b3995561a5a59bc1690af219cc2cd47b990821ee259aca510d2d2cce32e859a966318142bb4b2f89ee14d2596c38f0b452cae0bf827c96530c2c0b78264964f224c303888e964b07ac1ac4af38d362bcc4274b2394ae213a590c3170d85) (ReplayFast.packedGroup 6 0x1814354886110c61ffc6134cd182de163a667c9bd0ac5333664e88cc98cf01ac032838f0726319a665c16f0329331e119828097e72fcc2a88c6b0e0e331c3494cc98ca6166a663c55107ee137c65b82c3142928de2588a36998b2b8c2374cc390a61f72660c2c30d252fce2e082750db223c4280886d0db223c42808ad3161e2fcc18888c50a9632fe4648cb584661a4a2cbc6a30b2e0652405c85310151cd64298734989b32d465e427584ea23a436d8c4c8dc31b8443a4cbd86c6137a626cc4d04ea23a446a802f006612b42794cbb862e2d5a626c70711aa12946268c048de31bc419d4b5784362c341428b5699730b940458291161a219442987dd0ef2090c654c68d08e1313646a827511d21c1c017803309e612b425184ad005e0d741b28485195a025a3dbc8530f6d09d646a82751899329625589c6991f03cc29a4c4d84e2312a5abc8650f06099a13ac8d504ea23143838b57180a12a25abc271075623c45ab863d062e29ce1468a7296af31ac61e85a50d2e214442988730d6a23845cd88e5168715543d8c3f70bf509d646a870704ea12a42528c6b09c61a5439cc39d097509d663584e311a2026c45e827517aa0a5c09f8857100a1ce4060808b118208bc65246e19402162a13ac8d518d6138c34a8707094612ec37085530b76167c13a86928dc3235434a8c6b09c61c1c25184bb00d6019447086e10b4a169c1ea837d11b91b8646a88e116861a5463584e30e0e128c25d88d10f621b825a1cc6b04e223c4383804d0c7e2d0c47247b180d601943448c4d16ae321a370cc6b11aa09c447884e311a21a5c428885310e62154420881711c21a5438384a309760ec444e805b0b16163464786e10a0e1414361871783e6012c38b884b0f620e5a647cc6b0e0e01345a1c555168509c636b88ed005e00cc279827117bf1a5c427886310c22a34654427180d601a42d28c8f11c2196c34382710aa2166c30d83a517be2372138c75b0a9609c2647c5a70b56237446684ab191d09c63ad86930e0e013c026865b0b661b4c2ce86f104e20cea2fcc5f9059932de026802f01c52d0e5a18692996b0134017823301c52d0e11983f7168532ce2a58cac99630eac657c0b3095132b6117869299570dc423b4ca98de22322653c69710a2214c4398b20994b0d943494ca3827e14ea650c3930926162c64fca010fd53276035806506f60f6264dca4f0d81326611a8692992f17043524c918d5232444324c9580d601a430286070d0e194c4724c93951a2a0c34c4c8f8b4a16ac6474c9190a61fa42494a378b9628da647ca37119932365278698991705a44604a3780d6019451b4c8984621a4a643c697190b2c8c2374c838712173c2bb486d90da21bc3fe8c269903152c0b485b70af531fe18886c298fb218c0cc8789055931ee052828b17fe0c5c609826698f315042b24c7784ce280c1324c758e2e012a5f4c63d0cb6313c5f44c7396e61a5a638c393092d31be541869698db16cc2bb4c6b91b200bc01984f117ba2f0c45e84fb184a200c402887709f631ac42988510d8218f46298c3c98d7200461247e1827e14d43f0869e8df7201440146f191da1bec19888c5061231ac349823111820b9414286ad10c21bc43cd8355027e22f2635c6fb0662231436c88e9051a1a6c476884f0de221842aa88e50d52181c2a788dc98cf0f4c46646fb8db21bec38388e90dae23b46338c698caa1b4a633cc67058a08cc11888c511820a346314c67809e00c40da4a0f941e17a2632c16904b1318e5ba8b0c98c32a0c3594b67870616562bb859506d11bee018802f0d721bec11883068df71ae4018802f060e1b6437d88c50d7223b416788e910230a345bb46fb8d7223b416787070da61a4c31e86d911d219d432d86ad10be218437d86f11022213c5b388e10a7a01a4032827902de16342d3819702d2237262fc5d70d49317604d849895d32ba41204c5b827e2ffc62ccc510a69315e16d86ac8e0f13d438386d9181623a262ac2cf0d59314e2d2869698a32c043fe4c4f8cb61954470854511c931362dd85c711c214fc46e47078e0e0144026852e980b0134059480990d61df412047078e0e202460284f500a2013429684d111da2314478804f009a0d0c585886d0df6217c35682cf05ca0b5c4608a9f1191312e34a86dc98932c4c3564c4796261b02383c809180a1c1c36e4b7196e21a62601c06b00ca16942d68c02988b2dcc34c4c4396761b02383c707095a2bf440488f1180a23b427a8051009a00c4017829b060e230417286ad10be1bec43686c506120c4446482330a5a13441634c418a6a30fe3568c3395021ffa602c70700a20134271852c97ef15142c54bb98436090254bc38f17ed202601780330a361b5c27847db868e14d2383c033005e3014383851b09dd1c1e60b88d109ea00cc01788f109de133c26886e10e0e169430e804f00621ae433a86db0bfe17ec47486910d2e06cc42682c70df60c2454b470780d2019461e863d0ca6238436d88e90d8221b437d884d0d362f24141829311ba2304379c169032d1b8647288f10bb2227443e805b18661b04362863d03ee191431f88e10db623a45dc884f10a21bc437987db1012200429a811100961c4c3708707187a16942d985bb11ba23342a08bb306e228845b08477039603c40164c3d80d601a435a86869867))) (q (ReplayFast.packedGroup 6 0x24cc303892e9a8f2bb401d838b0af9351669485fa9a87180c3f681b2978b15145e2485b90b6350618886c49a7f268430389929a7b049c0714a478d622372437c83510c7181c2b1485d85ae2eda42dcb0b1249214e2a0856290970c843624849928a24c41118321055914ae029852e8a4f14ac02a8526908f19d433d85fa908b15543494843825602d2420c5530b3520ee41784f1090120be24281050901207e57286aa900b00dc071448f891e09a23fcc4b10b7e1a923fac54d07061fc61fb83688fdf12c42e586a48fdb17ec0ea86028f2f169c523401b80ba006a00ec05d0039006e008801a803b004400e402d8f2e00b2003c797000d1c163cb87048e4f1e5c393404b8ff2012a381c7f90e051c3641d870c8ddb20ec37646eb90761baa3e7c83b0f9d1f0e41d87c28e93212c3a4474790961d1a373c84b0dcd1f5e425881e8eab212c3aa472d90961cb2391c84b0e451c06425870088d3217423447d590ba20ba3dfc85d0f7d1d8642e87608ea721743a9472190ba1c823afc85b0ebd1d5e42d87568e53216c394474f90a61d3a3e9c863108903de43180f68f8f218c3f8478990c61e223a6c86f0e991c6e437871a8f4721bc3f747458f461d1238cc7a30e311e463d187908e771e8c39d4409900a1022388c8050e211dce40287f48ee320143f6415590820552347c8490d1d1d3e423868e8e9b210c34744698fa611a23a5c7d708d11d263ea846888131f1c204422d8ee608b23a3c771045905563a681548e8b1d3c0aa471b8e96055207bc74501ed1c663a480f68e231d1c07b404b8e36012a386c719009500b6388802c8e171c2c01646ed8e1a00b2003c6ed000d1bae37580068dcf1b9c003477f851e1dfa50dc28714352d9e2a98b668fbb14fc3ee4b4f8b522d3a2cac5530b29280e0098a02938700544e14c3d8a7e30f2696c54d1a592abe2a28aae952b08c454a4a6b851229aa056c013015928562a88a14841f0184107409180160242049c00b0125057e006815e82c700340b14161801a0582057c013015d02ae00980aa82f300540bc4177802a05da1cbc017072d0e6e00b839a8733005c1cc4377801e0dda1bac00f06e9006e004801a88a3018c228401d80120072047c00b011d2fd62e58c28973307440b6445b8b822fd20a0c06b08b5019e03381408287019c0a147e58b9a1a923bfc0a50d362134437877f0fca09ac133816f0d1a2e642d04d3b8466338a69cc13f05220d5269bc10709e600e41834d3584ca3084361485190e6214c4288bc89a672b2429c4829908220a23bcc8530ef1209643188249a63214c428869a9a5f0e1c2bf4d2d8c4a17ec205857698c3318434d4d2b824e0b1a694c61f0c4200ea693c1af05891c4e389804a9a4b07540da4bf787262fda691c2ed0d5934860fb81f504c9347e1948d1d8a0e1b1268dc08705da090a387c02d0ff21c3a68cc50b1a2f118c2494d158d12158a689c21b014a0a1c1348c130931344654087e69a1f14fc4b24afb95f60b123d4c84b0f5134363468bfe8f4f1f2c42e87a69a170e3c2cd4d09814a23ea683cb130d5534162808c429a0706d41644d0182e6151c2c64cff89f633f631f86c099f711444eac9d5009533e627d8c4299ef0e742534cf586fa15da679c20d199533c61ce84a299df146c3694ced83320b32675c3f306d133a6231896299cf0e1c2bb4aed8c622bb2672c04b0e261da23d6c85b0f59338e0bf827899c3088c19082ae867f04a40968a1c867b0cfc029833c99bf16ac1c986971802126266ec8651002323c3564cdb865e283266cca050481335e27684eb0075334e27f85390846124a626c12d068130f62d386991492163a60bc25704a6040c04c4c1185ae251a5a7c53f169d2ff61118bf3861609925efc2190d252116422868e93e7117c4f94b598b8a15fa58bc21d0436249252dc4ad090520d629f854113291d663ac8c1117fd1c4e42d87128fbb162c57c85628e0f040c55a46f18de21f7447883d311da200c5ef88e88de323843ee88f107a61c1c027804d0b4a196c3ad86d30aa216740bf86f08fbb0f4c40187dc8fd3216c41a47dd8d7a1b721e9c80311d2237413a8c6b00d6019427188d108ba0f4c52d85a50b5a233436b8c3d11e218f428086c110e6214c3ee87e916b211ba52dc27518d6138c468845d100623a434b8c87109a0dac1b8886f0fca296c2808bc294b72334470806b00ca124c1c785c307a90f4e13a8c6b09c6122440188e90e0e12dc1e94861809602ac38c883b0e5d205e10e8240902b11bc52d856687a72374468881511e214fc2d3845d113a01ac032805b009a00bc43e8bc9190e2154426836b06e221044378c67119a205c3f283d3146a163c24b816f0136280c1b188c509be31340718331050120562d3845d0a022f24643884d06d621bc6338b1690071b6c60b827517e6238440a84b1117a23341c988ed0db223c4280813f0a6a20043ff880310a6218c40287e910c221dc24c8b0d15a62c2c04d8bfd1181333610d89f4902b335c13a8bf3182e20542e288e111da01ac0348501199a1a1c31e886d90da2f2a666c6050c36239431f8b151795205647688dd199a238429f8cd9119a0e4c66988150b1533662e88c9c902b205442988731796335e36c88f099ab18143544ccd91c216942d48ccc99a718f436c88f10a0201ac03485d30d0e) (q (ReplayFast.packedGroup 6 0x3472790c35901e60d4a78fc40317f13c7678d835501e22e9a78dc0f5174d3c660ad8de29e2f0b5c3554f1585b63182789cc6f0d553c460ae82e104810c9e1938d210d853c3e0d885fc9e1b138c2434f0b862e0992783ca811e0e1aa2784c6531bd93c1e52b87d30ab211ba782c12d024e0b22781c13f06aa1e745558bd49e0336b477fc75102bd3bf62a186de9df70b94121481f903e090a77cc61d0bf53ab62e08eac9def04fc5b28c3395fe14d2359c2e50a7630cc3594ef590d23bce37d8c249de30234777c37313c13bb63a6885e9dd710f426e4ee98a02216a773c61318f30b9c359462782ba31e2312c6270c4a00ea772c0a70dcd3b8e01b80350c75327e24b8c9f0b1d3b862e883d89dbf0e544e04edd85f60bf401d4edb81be137276cc4ff1a953b5e052890a9dab0b1c0e982cc83db07b40a581a69da72a7c16582011a493b460b485789d9f202c3bc8ecd8aca1a2c1204ecb8536289c13c832f01693b2619882c49d8f0ffc1ba4ec58a86087c3a749df82b6277a761c4890b1e05bc13c827d067202d2664c55119913b0617586130d553afe2a1821f0fa53af614d82789d77005c3848eb29d730b6c75bc24314b211c275ac12301653ace2178eb1823e26fa757c26703e609a2756c17f053a064a755c07f0442090a754c2e505221de440582490482021c03f868b043e1594308861313c1350e3488d429d4f0e1472f450f8a1e2bd2752c6530b393a8e1b584809d430e2c6364e9f80c601741e288ca9d3b143c3604e9b8a1625ca74cc45f098d3a5e74982ac9d2b022c5ae8a05940a090a749c147037a06a2748c873160a371a747c73d1c393a3642f87a309893a2e3c8886a9d13034c06780909d0f11cc347ca5f0d1d2d461488b508c7318dc31c4e85802e004c24b4e838a8a1f4a740c02d0fa137e610e82d91bf139fe1c98e7d8b161a242494e7b85be1ab273cc80119ba36745be40b9960a330c6e380b9174d39de61986a89ceb04fc1ac4e7389b239c671c84869cdf384c62b4e6d8962395a735c13f012139a618689e69ccf117c2374e65827a14d2731c3891cbd398603e84869cbf12ac2404e5d80da02b24fcc15713f1317662e827a9cb72a043c04ae595ca315a72cc86b0df2388a370c64907221b8457a4e578712121272aca8114ed394e62b8c330a6538be1488e2e9ca3117424949c7895e271a727c7a30ff938f671e84d69c9b186c2bb4e4b811a2e9a724c5b30a9618b42bc4e47933a15044c74e4590f21be4721c3111c830b4469c4e3f819e131a596c16f165938f609384dc9c7706042d14b1d92ee2c744ba4e3981f2025a71bc0f9090d38d63c4879a953b087412182af055a021408c8a9c9c67188c35d4e31843a0b645c74e2f843a377a716c735100138ae16e86ab03820ab2714c325064626fa6c5c2231b15389e1888e229c4b0ab4158822b01ad388e16b8bd89c43230402c4e1f9502315a44dc3e50f8a00b444d80069c3b045403a80d69c372dd462b4e19823e13fc4df4a6994d2090a70bc06f012129ae53588829c2b1a6c45a4e1390d2384637d85349c1f01b423284949c1b18fc4cb4e0b889a14e2704c4ad11f90f0600580090782030a703c48312d538161c484809c07119403a84949c031d0c06b4dff822214d26fec73d16f937ee2f281a89bf302341234df788c202142384a9b8a262a6a6fac43109252c1e2898b0715e9373e2828dce9be708ac36f4df18e2626fc6f18b5308de0dcc5be8def81061b926f6c5bb15a137ae6f18c869bd3150c3724de78a02371a6f2cb631bc711843724de18a9a15e253bc78110e2099c362809b14ed377e1688abe9bbb11744be4ddb861624e26ecc0d7055d375e06484d89bab11bc3448a209ba71c4c5be837308ed374663a86e708c202145a94d6984ce34846b480ac9b9f1ed42994dcd81ae1d940d44dcb8a8225da6e4c16f17892afe0458d39157e090a6e3c45d092937161688dc3826e0d526e0c45d0e9d36fe10e82d91b7b02341214dbb8bd210042f64db98a9616cc2bc4db781da2a760f88a9c96a72d4c34d4db58c8e1b0a6d9c79110f136c6201853a88db0914344846d0acd36be21083e49b5b118436f4dab89ea36a604d8a1c9b4f119c3734da58c2e00b44194da391be22c44f34da1876614ca6cfcc9b0d31367622785329b37055c2bf4415882a05026ccc46701a227026b9c45d10e621dc6618b051ae61d3a58ccb191099365e37d85329b2b28cc3604d9395a634e46c8c6f910f1363e22689e69b1b1c8c3a04d8b8642099a6c4c5450c7e1f4c43886c09b0f152c2da859a9b0b152c2bb4d83864a0c8c4f34d818d2209ea6bfc0911afb1bac3924d7b81a627826bcc7230e1535de031805f0a7135d64b984f712fd236646c80589ae71bec24987ad0a6535c61bb80070f551eb6211847108de02141d984030f5935be10e87d28f7b1e8c41187bd0bd135b637387409ad7043c03a80eb01a910a629f854308511eb61bb87a50f5a1b7c2a383989ad31cb463a4d67909635963e988709ac7150c29f801708de2e9c1b880851ac510a600b84291ac70e6400387b29ac30dcc2374d5f922e13dc48a4d5d92c613dc4b04d5b88c612526accd5909f614044b84d5992fa13dc4c44d57844609926aac1ad0bfd354e2428d5186ba129a6a7c5230a4a01626a6ca83176d352e05284989a93) (ReplayFast.packedGroup 6 0x17d44788b5b027e2b325d6c5970a7a23945d78b6b1755165e2d2806b00ca0d842cb88e10b52408c46645978b4a155c667806900ca15442cb806b00d200c40198baca0470d941ea501f8d42333a80dc50118753d6e1b08486999f200c66788d106c21202770cf7106a9333e29e806b00ca153c46e83610db61b6477088ed11e2233464e8ccf11c216a45b58ea38c0e15544724d0b961604fc5f74ccf91da23740358069006200cc2a885b911ca18ec5d786870d5218f46234c9d89ea140446a836509452e360c1819096d70dc466746f188c635947c3451380fa2d4a1ebc3d711c216f4289422d8dd608b2289c3d711c2154c1eb88e116d6144c34d884d149a2c045c686f10a02327446886c10c7a166c1ae8480993b1174249838f117a02944d988c4993726fc173870897f7342c2494b8d971a23b41eb88e10a261a6c4268a4d109e2a0403580690d5218142808bfb0d81319e1b58576971b18b41eb88e10a261a6c4278a57009e0134028857706d63b447108b8d17a70e0c4684b6d811622f2598c36b16621aa25b5cbd307ae23842808c67092a12641c78b6d109a326c4ed85131eb605bc2478b6a96db0f5c5b688e098cf319c46683d711c22c143b8887310ae1a5c2d688dd0a961b0431e8ad7136223125e9c3d717a5319e1eb88e10b8601ac032901a96db1a6c289cb6d11790f5e035806518ce1404751884d1602144c80f88cd193a234422e8493071e171c1eb501f80d601a41c98e7d0c7a18fc472861b1bff1724343451391ba144c1e98dff11d932762e38c9c9d471a5c633c06b00ca16942d5901b1199144e2808513117926a608d8c748a2723745e4884d1602213c52b86bd09120134028852f18ce120c7518bc910ae1bec4268a4d109e2adc55585a70a7e227402d804f009a21f402885630ace18140e5901f11b226a44768bcb19ba18442898ad30c9600b438487d1137e046c7bb8cdf2043114429c49a9806200cc35d84d913520bd471c501f979221345808a4d109e169c29f889d00b621f42318f871f2233e43e9849303ee028c04f81491dbd319e468845d0926319c80ec36b08dd37fe280889d00b621f45e4884f109a215c5558a81149a1bec66e86a91796144c56986130c22192c6ff89e6a0370f5c1ae83d8a0330b5c492501785ea08c4162448f8d1a123a80ac1050131404e71a82aca017095c1298103201540461188253201f0bc4179803aa01b095c12985790af6040c20c900b83be00ea1ccc5010d82124c2188398a013170452a4e7d94462c0473e50079d3240163b98876a00712b424050018836041c01d4fff8f8e131474c86c5085a045c03780ed03ee1c3463a89bf0e861b9c6f480d504521f4a7fec4fb0d2e213c426885719f2321c3e38a4d0df60dcc1b88e990d8a373c299811703ee33ea7fdc5bd1ff305f42ce4bc18c222f02079cd9d0a6614d422680f313cd3fde6528a391feb04ac0594ff38a82182c0cf85eb05621e444154ff18d862a847bb81eb137d3fbe4a58bf3126d3fb62a882311a860d8c2de859a9fd73db47f4c2250dcd3f9e01688330c293f9604a80e49dd73bac26c4aff811a399457f8ba68f870f943e187429fc722f402c4fe184363f7e14282649fbb04a405a4fdb8206025a7ecc6050d0d3f5e10d874c9bcb022c09f8fb7018e379437f801c9fab18f42f34fd385ca0a146304fd1820e03f41644fcf8a161b027e6cf250d2d3f2e4278b3e9f9308340c84f03852e3c0a698cd310f393f1e07d80e29f8b21cc1468d309f8707440d94cd98512086c66c86989d6310947584fc18aa219942d14fbf853e09527dec45d18f53eee280853293bf0dcc4ef4fb9892e10bc24a4fb782b6087c1224fb5814a0302591cb2308e53ece058827a95cb2b945124fb18aa2199c7874faf824602d27d6c86513913eae32985511f5316f456b4fa785c205741244fa587263e8e23184f709253e864268a4d14f13e7e0458f5c9f3b0c447cc4f9b81620a02176c2ed010e0922289c51315e93e462318f909f3318fc3614f97889208343434f95841a0d4a58dc09b16353e4e0b781929f23142c24a4f8f950231527c6cf410d1a2d8a7c5c09b061209ea7c4c31b13cd3e1e28586c49f0b0b3c7c1c67b0d753e0623184f709293dfe2d28b3a9efb117424b4f7b89ae11142fd4f798cd2147c3694f778222044c3624f758cea1b4a7b9cb7513913dc6540879a9edf07cc7b7414d829a05141204f6f83ce0d4a7b6c22708c21f4a7b5c7091ed31dac1074f67828a09927b2c53b084a11427b1c0a51b8d3d8618483549ebf0bd412c4f5d88be11c27adc63d0b413d664398b0e9eaf29345874b9f85c22e7c1204f5582fa168270cce19137e11342994f538b7a16727a8c1b105993d3e217858a9e9b08241a14f4b85ca0d4a7a4c21b050a0c5405482669b7b0b8c6de4f478d362a9e553835497130a141858b8895072a0c4d84f4594c62c2a7a1c4f717fd3d06172808b1e793cfe27f8e0a9e7b090c3bc8f3b90ca2c3279ccde3137d0ca63228712823b0ca4133811d0d893cde34d8c019802125a79ac60517c93cce27d86c5098e0c24798c0c9058d1e4e37687929e5f18443544f2d8512386a795cc55058d3ae622f8eb89bff140c6ff4f298152125275cc08b1d713c9e34c8f258e9a2132791c2cf18c1371627a86d29a3b0c3c6e24325864a)))) (q (q (ReplayFast.packedGroup 6 0x3d4e01988f10b5a1b644744beb82de044c5f58f52a087150c0a2856499a317042ce4beb8066196c47846e38dc605da5b4c07d059e0952588c64b13f31b0c0f99038935314045808a4d113a016c43e868d0442087c56986c11536125437381f7135126d660e8cd090db3124361403380d601a4019886d0c7a27e458888d5136a116c470853f0db623b42e9868716d218140ab8bea9623410c46689f910da18f4019806b00d2019422d829d11c214fc2d483930ba62da4343819502ae18140b78b110ac9410e45e813f0a0221b44fc863d00d601a42eb86db11da1a1c3028e779cee14d2648c50108ba32426d8c71306362b4a613c373190d27e647489f911c2169c34b88570df6213c55b853f117a04fc82185631b6223a44fc88e10b4e1a5c42c86f9117a0a5c09f884f156e410c50f871510da192c324889d00b6309c28386bf00960d643b7820e984f23a44fc88e10b4e1a5c42c86f9117a0a5c09f884f156e410c50f8715109a2934436864b0c92227402d887d2092309c5be504993f2238447485a70d2e215c823c6fb1cc941164268a4d2079410e47489f911c2169c34b88570df622f409f829710b21be44268a4d10da192c324863f0d7a227402d8b350dba1a9c6068617105a309e81e8712981b071c0e6835a966b101429d49f990da18f435e89f90c8e23942de8c2693f323a4606803310da18f44fc869710b21be44268a4d113a016c59a86c51542141c025876f117a410609f903f86b20d540e2820e9c171414705503d8a0e40ee18d86c493f3044c2d28ad690db00cc4fc89b511aa140443649b58b4a155c018903b136a23a40b68b68936b169408985a70b5a23844da88cca07716940348065207623a42d388e105322d2281dc5a505361a9425788cd0b52116c47050398a7e16324fcc9f9166b0c4459a88c8a06f0a447c64fad89f61b0259ad037006527e659a88e913f2238429f8033117a1b0c4398879183a1be42c6816f1f5a40de0898cb49f5b1af4027804d11920d0472188c116ef08bc75e49f98066116c59a88e88c77181c2a08bb70aca157e167815704a500ce4628557022601ac0348065009e00c4019855f0c7a2ddc47485d30d0e1b6c302863b11da27e4460829f032a060c7f6869297bf2c546d449f9862e27e47d64b77918a157c31e828d0d36213452689db109e2adc34a86bd113a016c43e8bdf11c214fc2d386490c9618fc4728c270baa233481b88ed1782347c3898b7705ce0ba45be5037809a013c02888c51b522364089861d0f6136a627d8b0a984f01ac03486870c3a1b725efc1130b7a16740b78bdf1e15157e4628c2711d20a34531855e984f231418b86c3118a21cc43b86fb1b52309a4fcc7830ef2200c0348065050a086c7f09037207205bc46888d5032227e452d4da98f06174c18b804f009a014427a850109f6235446c903b1c420a1410d903704ce36a4468503b900627b281cc285043627d445e50378f061de40348065050a086c7f0816f0322055c61188bc9eb32c147ac503585ca086c121503388c6142c5aa503182261a4a817c6c5205b046c24a502b88ba321a814c2e90d59409e146826aa04b0f6c30285faa047026c5474df5886637d254dcb01149a2a6a65bc319193b192c3614c0b90e621c46618a81166211ba601c08b17032c345718f5c967300b43fd49ed822613643498231196d26ce11882588e0b0c5c4fa46b187ee135a2b7c5b71365157e59088c482271ac4468854f11ba2e0446683710e0a15bc47483610abe300c08988e10aa2239459c88ed0a7a227402d887d13da1a7c427884d10ae2adc52686fb1766158c30586d711e2399436286c116fa0c6418d832893db15bc60688e88e0b1c142afc11311c21ac41b0856f096e27b425d41138ade23a40898c0a826b04d429a411389ea408c089836509461ac42b784ba8227044c2af870596723274476455f8a9e23742aa855e87a7175434341138a9e23742b788e90b4e1a5c42c86f910aa280429e8be10226409c2c641138a9e14f42b788e911ba169c5f086050d6223441d890250d2e216437c88571562215450090230912227402d887d204e162c21783970f6628c438288bd022631d40b88007003a020409f80be82272ce4476854f07a61aec167856f11d2047c089829706a9327664e8bc2a04f2ce4476854f07a6181435d82cf0ade23a445e86d711e21afc14b8bd8a04b13d4811809b06ca12a2811c54f11ba15bc47485a70d62234446a8697109e295c5c088cd06e22fe25c0c36506c201ac0328b80a03f071c1a946b186c21ac2751c281031609ea740c697140e159a358cb3911da153c1e9848711ba12042aa86b098d7138c6354ccf82660d52650c697175f213c5afca8115192ce62a78b3896b73d7452b8b5e967315bc4748b5b06c223746018b3910ca3a8c3544bad8c0e15925adc54f0aaa1a9c5ad88dd0ade23a429e88e50abe181c5f04b5b91ba15bc47485a50b4e23845ad86dc975312e42404b5b8aa2152c3ad4a479d0211422cbc7cb08a115be2cb88dd0a9615342e28a470ade333c03480651751291e0358069009e014434386d90ce1165e2cb8803199e155c7ad8555148d165e035806511a20d842cb88cd0ba2408a2cbd01f0b2d17d622e8ca08b2f165c29e806b00d222f45d685f50d0e181430e8b6b11d917d6401863d0caa) (q (ReplayFast.packedGroup 6 0xbc02c404f82fe265a026c02f158500c64b689a71bce25ea017c275119a00c446e85cf005e23b45ee806900ca0144027804d00d638840898b3f109e1ddc5c18cbe80d3044c01888dd02ae1bca032c06900ca234245ec36b17f101a6028804f009a01ac71088c5050a2324474869b109e1ddc10d802f11da09d4466803111ba044c1c48c6b0af6055c730824480cb01ac46482a1117a0144027804d1c42231414288e90d36213c3bb821b00d201946118157032d235639d87e291932eac017c02f0c0a23244688113006223742bc8157117a0144027804d00d6388417282910116092452c8f8c919309d4466803111ba044c57348178eee205a460c4ff092501ae035828304ea233401888dd00d201940b485cf032d200e533846e849b0c846ab406b8062237413a88cd0b9e093446a8275119a01ac03288c1073a0f52126c03111ba09d44668113100623b451b88c911a20e248188c6b0af6093424348c9900623b451b88e111d200c446e8275119a044c035806508ba1a6c4268b01118215dc1ea838f09261ad44f648c18062237413a837d1199200e47088e90062237413a88cd0d36213c52b85cf005e181413a88cd00622374089857710060e24468480380622374089802f0c0a319c5fc46f3900615e2259c2e507af0a145dc427584ea0f5c438427584ea23a440186d911e201a4035803111ba1714343863d022631fc37943d784ea23a41eb88ed15022c3447088c084eb0f5c34a827509661b7213ac8030062237403580691bfe23244d4811319161a5c4278693043209d401888dd009e01340288c4f06be1f4c36684d711b2117c5e949a987ae312a464c3d70d2a1b74259869710aa280401888dd00d2200c0358be91bfd12ce401806b00d216942d58b470d0d0f5e5e186db11d2200c64583b1009e0134028904b0d2e213452683d709661aec17a88c91a8213d427d88d90deb0d7c26b44b391d209d463584891fd90f5e01888dd009e01340288e210b9200c446e86db11d2412c34b884f0eee200c089857902ae2e0c464904d0db623a4149904b0d2e213442787771006322c1d8848907ae26a425984790dea0902826c11304ea32d435d88c5059e3362825c03111ba1b6c4748803022601ac034804f009a01442d285790d0e055c31e8ed11c420a4c34d884f109a1ddc5268b830de71b0c46483170de53fb625983d6974b04dc5d24fd39cf6360a7b9c6ad0a6a07347bb80f29e2b01fc1224dc58c1a279a645ca370062237408988030aed27b6027804d00a213d427b89ed11b13016119833104f12f5e2808b9189322db65198ad2946f00c42e488dc900700c446e86050c5a00bc47646f3996a2312017d031009e0134028802f11d21bcc7108803119208cc7e988c490070144027804d005e23a43798e211e2a0144027804d05263882379c03111ba01a403286a910ca2aac34d869705061694379424785b6207a017c051009e01344708e21006223742e68219005e234417289c910ca1de412382831e8222f2123c21900d201940cb815716da091a017c03111ba00bc4748803146e3b325bdcb6f0fcd28de01788e911c22f5a472c31714362c2a470c03111ba17340348065172108d62828af4805f00c446e8383022600bc2e7857b117a3dcc645402f805e238446685ab18e500be01888dd146e08d41c18c811b8a23a40178bd704e312e4242402f805e09c422dc097090d08d6027804d00a240c47f68e2111ca232411a8f6908b6219447488bd15562d72472c8f120620144027804d1fda388411988c511ca21946178aab180a2dec47448e580a2013c02688e4985f30bc42f4fed806223741c18c80972305a45c84f6985b61aaa7a9c2d718c1371601888dd10063714766c383090d371601888dd005e371423e8c81012d371601888dd0b6e00bc52a8096946f00c446e804f009a014451b838911d232047f688bc980b13d428088d5180a287268ac3171fc1123e2478bfe96d714fc5b5479385ea1aea177c79305dd325603e825a979b2a1434f48e593923882018c031117915ae52b8ab71929016e1858bcc80672adc3bb8ecc806315ac470853f006623c4089804f00623d4c476805b0db223a42d38be10c0a181c47286550bfa06cc01988f11ea615ac47086d911d2169c34b884f1502044c68a8c891181345658688ec90fb0e5476c405b806623c47a988ed1a2a04fc32a8113009e0134028805b0d2621f4710829105ca2724434886b0df61be41aa83091b8a14d243ec13f046208bc46488c505ae0a2c1858ee10d55016e01988f11a2a1954089804f006218142fe805b1182211411881b280b700cc4788f5311da1b64474855d0d2e216437c884f15020a5c3088613027e016c43e82e51a463da2824c35506b607a41074f6986aa0d6c38481e91ed13fb67108f73852a3dca68ac8e51ea623b4303856b11c200cc47886d91a2a23a27a9c033178534565b98bc8992b3454237475b97c61f9a2b5c03311e21d6c332856b119a170c0898c79873e166a3adc56b119a00cc47885570b861d6a5f5c21b04d122763e384c48ad73d4c5f5803311e2155c089806900ca013c32d86d911d21b5c47682970d3e213c4268ab71502276c2de875b15ae32544628c790ad6055c0cb82a11fda27ba2b5c89d00b621f42b585650d560dbc345854305d209a45be809d0dbd) (ReplayFast.packedGroup 6 0x266c69f89de900b20141c65141806e00e4182513f8d5644f61728918a277219c78b5139841208042fe5137825a049426d513580aa44ce02b8340a26303e40714bc792fa266c5e3895ea25f087437b4b2396461a5a896c5450b1944ae4a2891b1c82240a894c9690a8a259a893c93f08ba24f2892c8730d89448641a912122463a04706ce0d1339448e4c6863f13154486361887310162aac2b38697131d447e14f8252a23b269c280897aa23714044b951198a0225d241ac835131a15144c55117934e267c61d8998a22b14044bc511396761b12888c09904b1443e2a08e80a21b1e044278697126a241c4788978a2170be401d5109975e1a6a883cb95011d44164e182649ff7403c7fd431f8b4e40e45248698863b0c7418f89bea2070a542d5869ca203190c2c650ff86e22adc52b8bb313c728846fb89e308ed3d7e1188f5e891f1f9c3c0848ea1fb0d7c26e4a69890e01f453450fb97f211bc22f8970a1f308ac3a650f78cca1b4a87ac69104ad43ce2a585b70b3543c626287958f462132195c7950655412e2a5904a9af7033c6bd50bf874a42fa877c3ab0b3543b651b8ca483a7049c11982cd1a56074c0da50d7a1ae3e6e3668a3703023e6c34890d09f3706047cd50d7a1da1b4c86b8a86a1db0cdc19c86cf0756154c86c82770b4543ae16d8f691d173a2c15750e98e7a03527f6c4ab1fd9439e3b79048a1cb05ec14050e3866e438619c8050a1bf12144178096a1bb05ec13f49cd8b860e7c4e650db8b86421286cc051074e42ea842c66d2109435e05890bc9f373e6c85e90d58aa643427cdc3391f35434e17283548adf152c2b750d18756168a867c3db098943363aa870aa1970fdc82d50c9845e0a6467150c785ae388c862ca7f0f35430e331866100a143061178299177d42fe2e185a0a17b19b43378050a17728dc25450b986621b4a85bc659042a1a1a85acacb0a6d30062d382890d3906ce0d985fe8653191c19447db88ba300434b43458a0242d435683450d36213442b8a4d0df61f6c56943458a020d141a68bef15a542d6280886510be21a45558a4d0df61a6c56983490a6942ce341867b03c142c622f8b52a007296c8018103083200ea3abc4d909ae037c1f7803a82f30b947b78241173e05e43ab8160a15f1e0c63b50ad895a128a693c2f71a4d42ae2eb84b1186d402e14c822f201542a614b828d11e9429e14b8904a14b2dbc43842dd856a0ac4114822b05be0b744f04c3b8c7e30ec5e24ea19d42217a851cb3b14f1428642787771705427e165812501c9427635d909b85f2426617b803aa12f0f7c4f35095862e24aa849c3310da6210c1404a0f8a822edc3038a0e969b1b0c5508b4ca03f073480f500190e21e24670402f805e4002805c02f2015404601790109dbb00bc76e4639805e18e2312c02f0c49351e0178d469a8b00bc6a24cd7805e335a576c02f15d9336e0178cda9a5300bc6944707805e1c1a55ac02f156927a601789e8942f00bc50b401f805e007a506c02f141900ee017803a93a700bc4e9509188ba423e792869aa11b11844e1508b848209142b380f5080e1c2a844c5a702ba287c0e68240a10f16ec32e908587461682841c53f0b4e158a840c61d0bfd41fe01784e509c200ea065c70b019631d25d6c541175941f61488eaaa0f7077412c4059805e147c2908058a0f3181c4ef500d805e05a48065077862e099a807c02f201d41d60838304a0e7077c0ee825aa0e314cc7328a46a0df00bc4e985fca0db00bc01d89e907d6135a5a3c02f04fa167c5a3859ca0d7137c52284d720d303f4827506781661292832c333058a080c3694d2b825a34aa831c8e90e154186364905f983e40e282ec3170d91416e30085fb040606ca82bd0570bfd4166185828d18ed415e10081b2a0ab041412a4e05805e0e2470285770af620bc20d81dd0075414e1f981b4a0a319bc3694ffd8b4e117c7fe504f8246038a826c53f16c140c60969030a09716cc2ce5031824a13627fdc0df05953fb61d084a29fd718fc48e4f8d852e23ca7a0c91f051a24326becd7d011d1d5e3ab87509c430ce419b8e209dbf05cc0af4ecb841a0652764c501181e1174439887110ee330c5828a810df62fe45d384930d521ab47dd837301ea0e543098a46985f30bc3544eb980f60352759c1990bd13ac663f8b131e2d3a865268c7e9d2b06042ce4e618fa621c43654c47988e2e4a6ffcf171b472c4c6a04d63949a1e8c36286c1098a07dc2168b4c9a9f350448747dd872616a43ee4ccd921e088c4864bbb850a2eea65fc45d19173bb43544c6b89be135c07e80e298cf00d42794c4f827e0a2c0624c4b921a23cc4878c3385160c2c7114be9961a24625eec91b206e240a4f1c15b13c52f4e1af84df09ae03f420b84f2979f04fc6198b62978723545dc4bbf82f609e25dcc08b05222efa5d5c103060d2dae7178908968f04a45064ac3840e0142533c0b10949296646488fc946f00bc6a747ad8d121eb24f6c45d1ac5277e2d48b6a93530a5474a470585161c12437c5d910dd23c61438ccc8c4f182c31348ed805e03e401d48e98d163faa470c00d13bd237600b8ede91b3087475c48d184663b2a466c8911b451f8614b87e091930a447a048c58c5e3a82379c545179d09d632f8ffa8227018c758406b802e3aca034c2331d9101960ff81b280a3))) (q (ReplayFast.packedGroup 6 0x8442718a85070613d41b585bd0b4a459c34b884f1502462c3f08908950b0844271847906ba2a148be86dc950b0f3c10884d120fe3b5411984e307060dec8a6836b0b4a45b402c8663042606ac10582c902de0b3c2de92030d2e2a14886516da2da08428a6c3610422133c42351458a3214740284dc9846646c2108c5d3042134f62a0899e982328046e4421186be084426b4863853209521c6c99f120a24746088f691a7108461af8211071a137471e9144871b1b7428f835f1c7a014428d83611ef6084426e8d3d006a06dc01b8fc7234a0f3c2e485d50cc603241b585a5071a11ac2de8215106a082c0b78187031605ec12d84b910c5426659d82bba3ba1b02108c21106c20d7c26e82bb0d75203e35d837f213115d690889588adb24744b48bb9120908461af84dd01be0d847bd86dd0a3638f428f8051079e16f41084379814a2faa108c56d09ea0d841b585a5106a084440781570aea0de48a689a312f625b434b845d109a2c048cf514d9c0e45344ce899712b641e44b5514d8d2e45349094575807606ac10982bb03c10846331836106fe00ec10891fd05770aec349456d870200ec0d585750426078415d856ca42f2c2c497521582f6082a621d1231885484e4ac89d9242325a44ca8977241f11745aa51fd835647f40f0520d961624da905cb0b12653dee71e8f7b236e0142660c64313cd17e6660860089ab1a4426a85f8a41322c4149831b0e2623343b49207827a4122902c45d1b11480e4ce89a323ee263a900c317126547fe4df84650dc947f60c3820aa3f70c5c49851f9827e240a8fbc86f13762eda407ce07101e159a8fac317126947ce6f3897489b7136c05a452b80ae14aa8f8c1db04a947be1af91a48adb15b434951ed92b626944bc91d715a628cc5aa4da39b462a328f5c84f23d32a048f251e792923a867508a8ca3cb1ab416b8b0d121d478e16b82e5121d47664e591d90d814786188893aa3bf25dc5fc8968a3bb1b147b4863f231d476e03e82589bb7376c4a6514b92920c448a544db8256136a8ecc5011255475e88a89a489b7048c26d4ddd9bba25ba8b5cc7f22d53dee1fa8f7aa3ab0c448e9c501127d47461498922a39f08bc14c8252a39b0acc156811701ad472e00f82a1031947264ba8bff1205471e15982af03de06a28e2c92716aa24c28e1c96712c22d544a750cda19a057a8e0c30b125146fe1118934a37b088c3e94a05940a1a628ddc45d044631ea8dcc29921b946de2fd82030c0146d64bd896d12422a4448451b38cd606b42fe51b180a205ec05a8280a35f059412951ad862235046d982b0a3570c5c49251a99b660ab28d3c2db0565469626b919709b9468e25c8482a3432d544a2519f92f626645aa895ca33b0c2c49b4ccd82e61b7c73c4b17962e33328cdc9771ed22b4a8cccd9117b5465e0939130a32b0a348a4890ca3270c444a1518f86222512897c31112953da618889469c0f263c4b2902b12e5218e88688631c0e1e744328c4b22923da44a48943127624fc4a28393187944364c8895d1332268c4bd8393215230f2431c8631c0f2aac34b8e0690c71e2c3ce8c4b225e44344a18947156e218a7b4cf69061635228c5d16f0d5a2e4c6085181929624847208908879f174c1e746a1a30242b21e7c3cf14be462c2ba86a1231e27a417b919106c21b5c65a8342a32308040fe81e0a3171a848c584e3231f0f3c1af835d0dba1a048c2518d835e18028c5c6a12313105c8c3c5d507194616199833500a2147c3308446a30714044bb51818a32014252fc12d14bd372e6e58972a2ff3e6488c517d8a36128a8aec23122b945ee0948050a2d72f2c49f51699292315c48f5165950a1a5a899c3f722c90f3e1e785cd22d645a40969133079e45a409686a10aea1464028820103fa45ec4f486b903c145ee8b586dca2f325b422e897aa2eb25a48ba896ea2ef07f40c651759f32259a083c105020e09628b9c2991fd545c61178258a2df2a344a143cf8ba645ac35083cf22db138c36e516b8da245a6350835f22c9459e4c78949133a268c303913b13ee21ba8afc697109e2a043568f031211297e092835f09bd0f3e350841706be0d741b0838d079e457c52f84dea26744cc2974a5f8da204b41a0812d00ae14bc19e869304e6129a407c80f13ee297c42a869712d62fe44bc5165a2be137a8b1c223212145864b6897b2056268a8afc0fd024a038a8aed00f04b1453e1468698a26f24bc1478900a0af08246aa90568d431a8489b856d229e43f28adcc1f1f31454675a84a8a26f44dc1af91510d763f1c26e51599292247c10e82aea2a31a842e29150a2af2dac4905151a2a21b728aac22f182d452e4d2899d12b625e44cb8f990726307c379487f878221fa89bc35f226d305610e8c14947728ec44246a1a29640c435086bb1f8e43f27f5c22f04ad20167f5891a8d432014818915106821a8402b852f0dba296c89890fc8d430d7c26d880500a644c424191510d41454e4cf863f13311a8635086dca2a31b4437a514f857e1a4a8a6ca0710dd2016402914b86be137415f9146a2930a4c1428934a28f0d84349480586be44dc402834106be44dc4e78050a28b3f1c35d480580a60d7c26e914509ae1b4440283cf00ae0d7429784a7209e03ec35d514586be137426b8053100a174436886dca287264c4b7895f134e) (q (ReplayFast.packedGroup 6 0x321c1b692c90d8638a46f78d82a593187431e87b0a57f13d493089430c3a135c1f792751232464c95f52c1a5821a5a963d1930d854b1627186b0891716942ea861d0422122a961c93f043a24526f5c50112a102f639087d50179122e27a861d0916138c26c84d7090e0fbc93a8e388917122c4ab896706e237ac3448c869bd7141c282837109ea49844a288911162237c34b884d149a213c3c48b3d25861b0c90f8e291236056c6f552c39162237c27a85d90d7e2d340f88c870d1a3ce615a80c914d9122e27a853f0d2e21545009263109e2adc520884d149a1ee424592c31e7213d426b83ef0c3a49d434b848b0a7e498442a8a0124c6213c55b87b90f12176435386bf0866192c28392c506e22cf45b08e9f03961c3437789bf0e4a20cc05e52c589b2032449e8c1512254b0e34b853f2583215450084e9152d3ce6361858b2072047c0f9842f24e20dc459e8e9f190e051479c4df180c6017c29d40bd8a7e1a5c42a8a0124c6213c55b8a4110ae1bec3dc8a5706e22cf45b08c8708ee185c2308de30052113c59a815b078a02f4047448b89ea14fc93088551402498c4278789109a18742ec88cb129e24ec28285071be2135c1f79275122208743a692bf0d7e0c8c2c586ef0f66122a95fc4d9257b032460a4df19276213452684e713d237c48f086c29be306e42838505119614fc42a8a0124c6213c55b8a41109a1a9c32586ef137e1ecc4198df1122208743a6848b1bc62b6c0a290430ace101c30b4df18c961afc0dc88cb046e3b740b291cf124e0a346f84b439686188469483f720fe3b6a95dc30904fd4a961f792a4878739e418d871280bb018c02e88d307260f0a95cc3931a954ade1498910a56b35044a452b382f60142958c23d08e54abe34b884d149a463c36252ad9676250a955cd4112792cee59d8d4093f3189c4dd8ec085bb0dc429f89bd13be184c4fc8fd310ca217c4058cc3183a1e1c16e49f986e214fc43988711016330c60e878905bb28842378f01028a051c81c86bf08660b7408c8e0093c70dc429f85050a0e26f44ef89f90c2621944058cc313c527e629f8ec11a462df4389864b2552204c43889f8a5530dc455b8a5713c52ed623b846f011a2ed294ac21b14ed489631092949fa714142838e7b1fa62df491286c2837b213c42a884d156e20945008a4d178a1bcc7cc81f3085e01ac08f8c750ec21efc51f8ba1029605dc19081ed0c1606f42b252a785e205941188252a54b1a0420e52a3806a08c4178911182ca4442700c68d08c23c040a2814720721afc32582b5055a1c340778e00992b055c64a50cb8aaa432a54bc55507ee0da454b8d44a543006c1e2529f8aaa0fdc3f6529d951a251294dca8d127541364c8899912ba41344b652998aaa0fdc9138f0f23f94a5e06f84de9ff708c47fd803aa52b0bc410b81af02ca0782949ce65252314cc3848423250f1f2c943528f984a241a946c0e11daa48e292dc31924b54a2e2288532a5130cbc1968050a50f26fc2289285826e14da4dec611137a4962941d07f0ead4976118900f24b94a060dc803aa4ff017c0308358a4fb426c93dc61d0d7549e62118532a4ef116420e510ba4ba349c88552759dba1aea939c7c908a1497616382c501be49a2790c309231e49748fd4df18a0e14144df872110b21be44268a4d109e295c7908df100520014937808f1ba53c86361864b137e1c4c3848769041e3c82938c30906220c5c49e892924bb08cc693925ca4df215c37d884f156e04fc59a853b0806420a936c4510a751fc62aa87f0a4d7141428389bf20521c22934c1af0075499e4278a81205149965408f2ea4c7005c00a858ea4c3187492e925f835e279292ec9e90ead30d62d2836b186a08426e1c70905de370c4df525ba0523e2292cc3730c22158a6f8c5071be1487e18491fb231e08bc17a9017152a037c55a879313d2138c0e8921ea4af10ac1f1463b956e2a0431d448b885e122c1cb525585c60d52929c1ed0bd949465408b92973b246c5ce898aa49f1ab45c9913ca49b19ec108514181360312805d00b2282473a925c9450c7e251a924c4bb094538ce924816b13d238ca924c1db0c46153476e83ef20b5491e63f893ca48b31fc4875243844630545dd811500ea270a8becc7f22f9490641488748e97001c3a5523fa47241fc7385231812a48c291ec2db043a0ab22b9c573042148ee83f8eeaa3eb47d44d25239a0fe136291bc929121a40dc47a49cf87e2273a8c1c95d072625ea54cca4d153244647cc9182a46b2aac6295233962a1b0a918d07f090d48be26c84d701be0fac01d522d88ba1ab46888b5498e311746384f0f8cb23c3a915cd37059148a61b184a8a44f0fd432b85fa85d70bac3564f738d8a1b040fb8d771166224c4cf89591ee61aa2912c64b0e25488e76a907ea4430fc40284c678072319a90fc1072221487654f82cb040206d290dcf3b133d48660d583a723f9293e5278f98a4232c344915203932e1bcc4ce51fd80a2038426f5189a2da267a1e7d11b242d08461e785c9231208428eec2e5123d46c62808960a33b03f426f51878622376a8bec947129a25145cd8924a2db2c3448e43cf8ba60f3a8b3c53f15b145368ce894a950b19544dc43cf879e45b45428f74a21b15142c74a858ba62a12504c2f714112a161088417150a17248c34a85a29a) (ReplayFast.packedGroup 6 0x146428e8a0900a115ae88a8c0f12f1134e1b888351f32448443988711016330c60e8bb308de2f1495481451e0106f6273909b13d20c248fa82331daa0b1425d84d32432128a05ec5c909161b742d280bd09ea310c2d281bd09ea42620dec4f5106a17542d281bd09c619ec10887930d76121c167909b00fa0fec34b884f109a215c42c8ab7149a1bec37c8d770ad6265448d86270d8a1b0418c8645241115ae34b88570df635dc4268a4d10aa28044278777156e33f45209263123a0a4c5348fb704421b1457a831b063227020dec835037a1a5c27a884f109a2adc526856b0dea237c4588891132a38044b346f589ea2134526856b10ae1bec42a8a01109e2adc67e8a4124c6238c4b48a97167915ae4ab8cfd12b106f625e84e713d206e46c140bd89161b742ea85c90b4a02f40de91230ad6250c7bf8c7e8ad716941518697131a448c4c588db106a12f44278855109a20945008a4d178a1bcc67e8f9903e610bc03587610f7e135c5d083db03da07042f341bd8b4a17242ea86dd091602f46ec81bd0ad6136437a84d7090e314c1b180f9109a413c52682bb095244622b5c945132a255c44888b111be20d44b38697109e213455b8789149a2ecc5b0860b2552246c6eb8605243e1aec36182cf158d06f62458dd90b4a17242ea86dd017a20d425e8a4f0ad618fc38b84d90dea121c629867b01f244c442a884d10b21aec82790311402293437c82cf24c62f1467e917d02de06f413f805f00c20a0c1ad4717897a1a5c31f8855109a1ee45008a4d24c61c5c67e456b949e122c6ec85a50b92175436e80bd0ad6136437a84d7090e314c1b180f9226221348278a4d14ea466a2b5c83512d22cf434b884f109a2adc5268b6103960aec25e856a949f175424589591bb247845278c529c032ecc5b086c50c16487c954891a9bb31b742d285c90baa122c05e867b0d760bdc9174a9796c218140e58793123a36749544717837a233c1b88e9e817b20d425e84e713d2138c0dc8697109a29346c180bd22464b1a05ec8570df621344ed8a4d10aa280442786a7097a1c5c931856b1aee33f43628af512b225a44a380bd1c511c5e52b8ab711be22c44488957132a259c5d98371167a4aa423b8c8702ae246c780807d0d1a3b7412d9173028a0a0c78589308ad7213452688551402498c2b58dd910aa280493187b9109e0dc459e8e9f190e2a5c3469263156e29043c489470e2e141428382371c01360e34b884d149a2154500884f104a20d41518d8311b6262c891898d0d8644b42c58cfd0a0a07cc03587610f7e3c860f68ba09b07215c37d884d149a2154500884f14ae2adc7c48a4124c6360c6bb8cfd12b225a46ce8371167a4aa423b81571e4224727c4ca57156e237c458889112ae26544b38bb306e22cf4954847702ae246c790c07d22b9360e42a8a01109a2934931856b1b0637664b488cf152d360e42a8a0124c6213c55b8a410f72295c1b88b3d1d3e11dc643815700fa1a347af8717152f18fc0de471794ae0dc423b891d2552022c6f786ff889e1bfc950456b919625647cc86f3178a140428285070e2d122e36e85d50b9216942458a97131e256c6ec8d83129215ac79088790df23e2448f8e43120d3e2630e8211254a49d2790cd83256915ae271856b12d537662ea8a9712b617244c7848b0dba18742d292c512d649844a4856b256a21c43c484d909ae03241f79275123e0c4460a456b86e2239c44a85d90d4e27a40dc8d4110e621c443b8cc30ad61bec23b8d9d0a6a03c46d24a9789161b742e485a51e422a5c9568d838c3a08446c192a524f9360e4f484cf09a23ce254bc5d50b4a376454b92af0b4a3e2254bc5a50baa376430e82110a7e360c35d848702061a5c42a8a01152d360e2ea90b30b4a1a5c4268a4d1b064aaa859c5a51bb23e2634b884d149a187410886c10d8a18f41848f89254a442a7c4c6910bfa0ae435d4dd98c3a27a426784d10d2e213c42a884d10ae2adc5008a4d0df63ce436086c50c7a1fb48c7853d1482498c6ec4f3985ee06bc8c6869105953c8624586dd0b9216947908697109a29349308d4112853c862d28f390d2e21345268f209e7316942ea92c50d2e213452686c524c249c46c1c697109a293436286c10c962bd442b86fb0a7e21545009263109e2adc5208d4112762d8459e81cb1b053c8679086c49bb327a40dc86c10d8a2bd432591e11b0735dc6ce8e651f11122e2e4848b131e265c36e84f50d6217544ad84f5258a25ac1b888e7116a22542d284bd13d206e4282850724c225246c183110a7e1b0c43988711016330c60e87890ace11dc237903900e61a3470081450dd608fc04687431bb1360e27a89e9258a25ac2ea895b0a0e14140dc84e70a7e0dc447388b5112a176435385a50d7e192c38686ef009626fc3a1872510661d9c3b7820f1b061e2c3c7880b19861bec2b3856308ee11bc30b80731bc600a459a815b1e3304fc0474d83a4c225240dc85d512b64b144b58371116a22542ec85a5097a360c48f821d05a237bc156879b035200141688c1506ae04f406b4def956e1f4c78c85669b0749844a48edd02ca473c85989350332088c79c448b8b921b7427a92c50c3a08442ea85a5091625944aa8697109a2934427878914ae262c45788db111e13d493089430a0a4afc4f492c1037214f4344854708e2))))) (q (q (q (ReplayFast.packedGroup 6 0x24dc1859114a13325ec4a5899111d622dc44b8777156e1694490821d1706189c3e9815b08ca39942ea86e72132182438550f98f62462a0afc5d51751011e3d880bd0dae16940238c53109e2a048c5815f1e7217544b6845d13222574859c371190d057e3d880bd0dae43e4023c04702be02f433d82111efe136485980e2a24324144999111827e3ed2023c7b1017a1b5c2d2804718a6213c540918b132225b4890916106e24442890c7b1017a1b5c02390f998a6213c540918b133e2adc42a8a0114ae057c41a85d512da26444cc88b7112e08dc2d28e01209a0dc4510860b08de3c040a2858f071e4922023c7b1017a1b5c0af8c53109e2a048c5899f129626444cc88eb116e225c42689db10aa280483f81b9106a1af42d284bd1eea0c24023897b0baa380488a8ad90672190487c511592f6252c4cc88eb116e225c54085a51c020e4c56c858f0c8205bc18090f9926e0a341118c76860302d4530404791d6225c42c86f910ae1bec2448909181204fc937829706aa0d6429d82d5084a1bb438487f70ed6145c023820e82bf02f436b867b04221a0c3d888350b4a314c4278ab715020c0487c918b112e22dc47589911242267c4b68bb302be44462ea895ca217252c4908a6985a20a4c10e8a68a1f313642439131216704947ba43018f121ddc5408ab7060216948c58897116e23ac4c8894b1242267c1688b83043a189c0ab85d51c0243fc4b6907f03c2066415683091ee9426634b884f109a215c55b877716021bec6bb906d112e22dc4cc899112962574490919f12f614fc5f0908305260874844846502b60dbc4f0506d909e2a0478b884f150227244874aa981ae2aa41075031a262121a7bdc55507ee3dea7ced1330d613e265128c4a9f0b0ccc71444d589aa3dd27bfc03524611ec633d87b09e7325ec546893e8f6302f42aa86550f613a7e6bb90709c530cd40284e01a53625726f9c08511c12f465e88f989bdf1a346de4dd98a7e287c47085629baf120c2408e3921f9360e0ff818298e714fc5f04b2198fe2c8449249d393a61aea563c293123529060b2803a9413270c13447ed8fda4a0a37fc8f70deb2a34484415f956e28840ae92a8817b02f436e89a502be138c7c182cf0cf6084437f892323a229a410e86f512991bfe36e815f09c619ec1088487148249d41f591a482bf02f42ea895f0dfe13d42e48993133614fc4d288b9113223bc2d2896f06e22cf434b884f10ae2adc37d8b611cca36740e58b7d02be248c0ad8dad1646021436f415f8b9202f44c9899b0a7e17544af89a512de169437f86dd0d2e213c55b8b6109ea215c37d8d9d167a072c44c88ef1cca1c2c3aa8b7d0e7a1e2425e82371482057c4a68ac71f0a2822563c6dd0b9202f44c9899b0a7e360c6394a418dba1bfc17a8ac713d2133c2688a410c6a3ce26aac461011d310e3208a02986b2df44d9cdad21f21b7a37fc0bd0b92264c4cd853f1366310c6aa8d83129a0b3c4d285a51bae248c8e8821d0d322814427807d156e1ddc61a9089090e1bfa6ebc9b318860bec17e906c9b07269427184e713d23b740dc86fe9aab26cc62182f905ee41b2621c9b318863e0c639c0bd0b92264c4cd853f134a138c4f481b918e61bfa5dacb7d0e121c4c3e5813724d91bfe2d2896f0d2e21543dc884f0eee295c4a688b9113223bc49191d105a208746fb8b831b7e17544d488e102b6257c6f786ff176931ce2d289a512de1a5c42689db037225344c9899b0a7e22e444c82370baa257c0b28371167a473c64389391bb63c0414681451aad310e4d9926114823e0a563c67b0f25290605e89a10b92264c4cd853f134a22e444c88ef0b4a138c4f484e912de06e434b884f158e248c87f8a40958f08c48884a418baa257a4d9c0bd1482219452789b2952f05bc18f4a4f98aa269a504c0050452051c8e649b38b9202f44c9899b0a7e290443289b30d62172405e8a089367269c4c989a50b4a282454689b31299290605e9235134928264d389a50b4a34fc63949b3934e4a643028d29020a1a5c4278b6f17c2248c0ab89b28e2f080416344d3843a1d32245c1ab058911b622e892884bf34a432c8d54837b2adc3bb846d0fa502f62e485a50baa1b742458835017a265c4ad899d0c7e06f427184d309ea33f461d887310ee21e439a8c1d0df61be49018ad912f21bd44a4924d02de13d42408487093e01f4483813f1c8614e448f83b914c2031c05f825f12691bd6271867b04221aec3c984870ad70be404b44d38dba06f4271848b017a17542d284d909ae0d7c1b1867b090e03e4269914b209e12a2269c4e309b2121c3c98e38837b122c05e899d132e17544ad85c9131e239c45a8895106a1b742d2896b06e206f426984f519fa30ec43988711016330c5d98a2110a60514302860b0ad61c5c4a4456b91ce22d444a856a89a716942e485d5091602f44ad898f12d60dc44ce899711ce22d444a883509a6252437a887310e2202c60e8bb31442214c5e281450c161c5e954815f1e021d446f987d28deb3e744a444d38b4a17242ea86dd091602f40de895b131e25ac1b8899d132e239c45a8895106a134c67e8c3b10e6202c6618bb31442214c0a286050c1615ae3c98bb5123d134e0de91d709ae0d8c92441bd92d626744ad898f132e239c45a889513d206e426983090ad60c444a481bd09a2) (q (ReplayFast.packedGroup 6 0x246429f891a9ecf27a435c8e7f82ca473a666c22320b133064a5896d12f624dc22e82230e9931de4b6897b16ca248261ac63115da037c91c47b18a9a489a371c16b20fe2ea226ac0fb0609011e2e4804686db136424381252261057e81884d8808f02f436b8047017a057c1b6805909aa078c28d84f5132e263c3718ccd12f225ac60787b08dc7268c4c7899d0c0e265c48f89c910ca202c5828c1d0dc5135633d81b10cc60ccc78784d50bfd2d0e02c866316850db605e836d1ee927461fa88df233a27423f6c3f50fd90db6023815f1346265c4c7867b06da25ac94c899d0c0e277c3d8436d8cf602f4340804702be0ccc19a80510cc20c241b689a3131e265c94c899d186a25e463b82190d260d9c1b2918498ef0ccc19a80510cf64a644ce841f06120db42d289cf126a239c45a889509c22e4c432886b10161de43c186f918ee33045d6828302ae404261ac41f126a265c05e85a5186a13845c9886510d6202c3bc87830df22eb40ab9067123e086c660c93511ce225448f91dd22922d5c7f08355048601b408789c2986b330426b415f817a1b5c0af4be988ca140c4e148df9a52489a0afc047132e263c05e815f0b4a268c4b5853f12920b5c35688651016496443486fb183a2c14661885f116a225433a88df19de25e45fc845d174e0dc43a68a3500e208a437287cb08a23dd427a853291bf16944d1896b12920b5c47388b5112a0c2418087b18baa256a180c53f0d5a2194405925910be1e1c66183711442277c23784770c261a3415782ad01da051c61a415f82be011c4d1898f12920b5c5db8865101630745828607132e02f433a830119de3dd427a805903c61b8e4bc88e7116a22542d285d512b60e4c5fb8b5515b61264320846520861a0e50186e28603057c2d280471346263c4a482d7176e21944058bad02ae21ac37c885f0f0e30743c18a8123ee265c05e868312f216944d18bad06d6181c2ea895b07262fdc1b78adb0c8619048218ba9061225244d182d711ce22d444a907f03720c0449a822324860abc76f875501950c060b783091292239c45a889504ba0ce40bb8301147e032c8ac4683817a1b4418489a31292426446f891f120e388c141828b126a0cdc7f591312442137a0afc0bd008e267432a8997131e1ec44098be90a361b4402c89790d0616942ea895b07262b6c0b7820b035a41fc0af4be9817a011c4ce8c69008e267435891331339237e3cd8e41120d1ec64a48b5f1345057e33d821102bd017646f805d11950db61988f74808f011c3d880bd0dae0db427a851b17d233342ea85a50d2e2134580884f1502484c8268e07a2fa2552666c231017a1b4428d867b0422057c629c4d124452fa605e836d0da2146c290851f09ea1b5c02387b118a6175442b86fb10aa28044278a81106a16946bb8dc917d233345ce8e07111e25544b9892f15b20e4c66f86411406163a703c5a5240533364268b0113b62154500889713322574490897b126e467c73f83931e9211943208c719386163a5f4c8570df635dc4268b0110aa28044278a81155620d44c68995133e2474459889312b224cc4bb83931d822d542c7846519990db62ea80bd008e19d485c86d70cf608443d888350b4a0db45f48e0718a64a8c4278855109a295c5408a011ece41948268b01131625544b28973125e0e4c22e8c7104c7163c131874c9ecf27ec67784d909ae0ccc160805107d23fea703c0bd175242e44fd84d7016648a25f4c0bd008e19d41b687b109b2135c0708cc10b4a2fa434b4cc1a45242e4059436d817a1b5c33a80470f6220d42d291ff18a6319c4278855109a295c5408a01160243fc11b90651ece413444788db115e262c4aa899112ca381c4b9917d0d5a40a41b68ad90a0613fc35481cd198141365c9896d12ba0dc48b04f6793b62a0455b8cef21720c247b3888f11b622bc4c5899112ca24bc3569029051a3db435481cd0c1a2df4826868d1b5a05cc132504d8e9a089436f4f679726225c45b896d12ba413449b8a2106e2182c1468c870d1a3d9c7805065846226344cf896912b20dc435691df059e27ec85c9065243a3ad486c50ff906a487c87f899f24632dbc48e521f93222dbc48c50ff95022adc5c98897116e23ac4b6895d209a248430590fea3ff19d405e86d7008e1ec483f84e123fe314c427885715022ac45f48165201e4a9c8ae91cf050601f48909209172648664b9892f22222402904c93712f644444845121a24225da5f4c84d13b6213c5408be8a40721344ed88551402213c5408b93112e23ac4cc895d126e24844bd91670726086c7a486410b1e46263e9846513852fa633a86d721723dd48ca830906660cd48c4920317d22642901cb93112e22dc475899900a224dc490897b083e086c63b51ff89c241fc05e89fb19de42e4184833323fe0594833d15d08f6419a8ffc051083e06e42d291950d32213c4268859156e2a044ed86f923fe493c05e89371242086c133809b21b147fe41a898d132a267c48e88e31166224c4ac893321a62f047f08175174945f64c58965241e25ca8a5c945127e24ec8938b54a22b198c02850f98eee087414982d11a3a1f4c0a691fea133146c09481252452137a023c0bd008e1b4428d85210a3e13d43d886d7106a314c4278855109a215c5408a0113b61bec87c899f00a242642ea894b2182) (ReplayFast.packedGroup 6 0xb9c8385203a536480c960c29b17b9278e4f184d8a407487c0e586d92536480c95ac54d255f186c7685203951a217c9018a4d044645ac49c52ad92de258449e831115a621dc37d85012553309447d529b8db24a6c952c93d127e253448785011dee23da94dc6d90396487c52c520390ca217c526916b1bba26842a2874e94b336449018a590a9a186c344857706d60482901d1e514b2217c2a28a4d233626828abc8fd2542242a6c8c96112de244c47d83111c8636445694cc58a9a32b2090ccc523c9019e084812100cd43ae18588f4a0ab2ab45dec22305162ef27c9cc1d1d522b6c0ab8f929cb321ac37c8c3297bb08bc5ee84d513c7137c633840d20ea41542794765a3824a94494471da1d625120e5c6d903951bde10e8cbe8397278c3b289e30396252c4b689a7225e0a7c8ab41cb9cb2278c0e592030dee47944328cc30e3a248c93ed03712151c768f2886b0df20a0c38e84a501364ab44878e2711e51bde37b896ea4070a6c9304e5993c639649094ee98e9e3cea72cc29d1dd1278e72c89e3128a2664875c967123608744648902a09b4ad449149e39cb2493472c89e3129a4b244b74fd3843a4ad24f1d04d1cb2072c90f86f70d4a1c768f28865198612bc38e927113c6228445f890f12220c4418046f7927a222446788a912ca244c10e831109b2032437b90eb0f121e44308861310e221ac7e98d40a09b41349094d6f88ba35046b78870a09b396495192710a7e296494d890e9cb3072c72c89991336463c94e885f149a2b4c82689749cb3072c72c904d97ba498272cc1cb1dd22f7611784d909ab1a4c16e90f504aa059426a42dd81f202620e5c1cb243e266494e88651986259c5ee82dd0d4a1d961418e5885bb319c83a86a31cb2240c960828b1261072e901921f03961294352809b05ba0a7c956890e85bb480c90f81cb0d4a0a0c252809b097a0b7495792ad053a248c7ba876485bb487c52a81cba406319c25781cb127a252c4a1893b20f2277c4a386052195072e90184af097a072c93889e324fa244449189211102228445f85a905ba368a0e5d203095e1a8c6339075258a4b040e589a7113222e447789931bb6257c180c2d70601072e63390750d464b0418881cb132245bc4978901255221aa0e5cc6720ea480c35184af25824b1411b853f259a225c45b88eb12ba242449b83710b52088c145868f259e202c3c1856314423c2c0e5904ca59f04fc188879d100221cc5ed83591b9e14ec1928c7f05a60b540f5844f13cd4b36633907524061a8c2578311258a0b5c5468ea110ca217c31f8cc30f0e1c7496582af019229b48ce88b311c60c062d48300a597086434689ff04a94b1690184af12da233c454896512de23ec4a782d7151a368c1888ea1027e16a4432886b0866141c325880b0df21c4c1ab8769041e071c0e18a1ea5374a8c44288c7127e25344a591271286140476491e50d822b4c432864b0636330c5828ec51bee23742495203a406487c61b8ee9a5464a6c77492a2a4074a8c3519203110a231c49f894d1296250c47b85011d923bdc42d92c51a9d480e9519203258a49c429f8a5994b2269c964c90b124608744644a59a58e087452c8f88a58f24549508920a58b319c83a92c1845e405412a52b59192242a956c4bd255e4ad495652bfa06e23da95ad2af05060a74938853f0eca269c49c8ddb16ad4abe93e893ca5474a8c49e49e393c624f4956c94b11ee4aae8f28ae3206d278e93e89e316d7269c8978b6a93c708748f2886519861c74464889f11f222ec2d4890b13c6368a7c4c97b223a3bdc4844a59a3ca21943a7845d14b139664a289991336463c4818e5925391d96188915706222c5c8f282d710ca217c43587790e9e29343c386f908c23e6419286c3055a0abc6258f890c963a4c6df8764a4fb25b44b788fb122647947b88e42a4074a8c9098ee99dd2269c4c989391bba49f2774cee9126e25ec88e91bba3762422774d20306223ba46d18a8d0a0221ac47e92a98df24a961458e229dd3220c461892b1d923ba2951c96d12de2584950c5011b454a6e44288c7253624fa909c9451332484c4cd529b929a252c4a189251d922c3a93eca8d0a7e088c7765271928624644c9896512020c4471749eb93d632aa347c68f08dd49b6439880b143d408e18490228e97056c3a5526382b63732930c4d909ae0d8c8a8524d929625b44d3924992122484921d12f1c5d31de63b8908a46b1734023507382d643d4839857ca44f0dc44af4c9f951e026c64f522382ae01f47f5521f8ba6011a909d1191b4532561b88a5d04321d3440387d9144232542394a5d86e20954129807d02ae2972901d11b1b4541a683484a4a2d7466c31f916aa037406c56c4ebd845e49444098871178a3e640b783091d79327e64f849702de1f9c13c82190fa541a6251836320d147fe4be863f12ed477e4028922a33b256431f895ea30b448c4c9517d92d218fc4b7506989ae41a426f5161861638ba6f9c08d1be544ce49a8e8b84460b5c78b830b1d1537066e08978a2231d8c74950ff927a243c5dc88f6a1b304fc482509982d245ca833c2fb1cfd277618589dca0cb0a344995059924a24fc88888f6a09b05cc7805031866e1b4a071c05507e2038c26f4dfd9bfa38726e6c35306aa07940868dcc8ecb1d9406b4ffb925224345b188f49eeb))) (q (ReplayFast.packedGroup 6 0x36462a68e4c93c708649659073060a03ec4f14c4d951a21a437d88651986217c6b0837113661c7c3e484510a7604fc09e808e8eb31d646c84b5188463a7a3acc7590a7a0484626890f195a2d42626c759024231326b6c5470a7e1a2416b86ad10ca21a46618b050df62fe45498ba7241e3a146e3853300da3c7c6b84c4d839613d436c8c4d0db635b2729c29b201935b629f8d6d0b8a151429e8ed10c0a186c4cf8dff134135b64c88da31325313636d8d6c8eb3072c27a81210eb2259c4ba894512361174729852b133631346a0887310e22c146f3809b151e46f44984e5392ce25140e584f512ea327c96d4d918db641c23acc1cb02421d644878b51053624fc49e91270db6252c36c852b129a3134547809b1b22379a5a8c925127e24f489386db12961b644a6831716123eea3acc1210eb22d42609cbff18262ef26c8c7e71adf295c54087d318aa4b2a64fc45d151a21944348cc3160a1d3c37d8a93174e3a1411582291cca14d436f813f0e3e023a5b6cc3311f91d660e586d90db614ac62684f51ada1d64547809b0256014421c8445193e25ec4d3912f16da00c264fca8f01362ddc117829b25be11746b784950fce2a047008393193e16949664d6f88ba026c2e88495182e1f9c5408f17030a3f623acc4f50eb225ec8b589a68eb3455c96f845d0eb2368c49c4d6da58e248a5a8c6d90db64a8a57fc169182d1eee14f8afc82a70cdc860412182a6265c57f8545133a14fc4c7853d129225ac4bc87bb09ea08dc25e92c500b2048431191b3219504864a4812113452bfe0a9896b12f211744a492d5097a08dc9628a598dae268a4f6cb511215054e3dd84f5097a35bc3458a591162259c4488975128a27b416886d51336463c6a08aff10e621c458287891bce0abc1568e031c3a054c6b649ed94b225d44b384f5133225144488689161a2194729812119862c14249842313d9296636c8237254a1b6429f86db046e1eb42e98a5896d7315c4cf4a59846e49c452c8b6a8f5b364449e41218d1208dc8f281211ca621940078cc3160a1eb424952db8daa2662949c29111e935fe14283d70486056c6bf4d6f8f764a4c6b786db129535be3dd92db252613d436c86db12f635bc4d352dba5261b6c4b65293846e4a4c36c92a4a52713d436c92db25264b7e6d1897ca5b713d46d1896ea527117496a47bb8396265c9498545133a14fc4a4921f046e12f496292db0d7a1a9c3dd52dd811a11c2949c1cb12f225ac22e894925aa072c11b929313454b6e4d191c9131d4a4e25e81cb12921b5c9624fff802e3ffa7f8c45f1fe13a7e0058e9e83a704b40e951678b52459a93fc45f0995400e0179002a20b099c05480a7220943e600a90f89bcb0a446f24dc3a4fe370a7ffcd7725253fc60058ffe953b10cc54e40f39aee03ca030c0611fe12afe1488abe8f5b005c3d64b07872a2c1a780c00d1e014876118921c83a7014c0e952d98b4e2c42769c2311da5274628f89d0a3df11fc8f7506b8a3641aa123c21d048d2eee10d8bba84bf00d412f51a7843a469a801c1df2005461e1519186a4af0ffc92b505380ae414a96bc3ff07c5405623f9014918b152c462402f83be00ba96ac21d1dda315a7a3c30f026e3d1a969c05f00c20d6a6f0c6231bc14b4628192cf826e14d2964c3190c961b22962c895116a265c4b58979123e26948eb845d043a0b441888d4110e621c443b8b050e9e1e2437d8de70a8e45647328e1d1c0635b28cac64302ea44b2710c50119f9386e10783568f77072c3dd92c48f63186c3d847bb8f76246c48f8921124619548f2886515562f2434d8919232a186c3d88e210da51eee2ec921f043a0b4496482930d36386c4278999112e22dc475897b156e295c3bb845d1706090c6de8157010a4b3c3dd8990a59f169c6b090891b4a3762964c21d243e265c4bc89a308ba315c090886506d6370429e853f1c9a263a962c96b12da2de448952bf9dda4792924c21d11920b444d489a2a48b15343118e330af147262a68623258936ce1888c7f1b66305235bc6b71a5e3b7282dd1c91261072e36d81ca955b390455688f09bbf24a44868ddf11e93f4e39e80d69a1334244b04e27951a3dc471341cb8396416c35190688e3b2f7438e838d127a23ec4b482d706222fd609f8bd097bb3f4c4b741cba43e072c82d8bf5248a2f7400f9202a48b072c90f92cf0db24b247e9838d2492252a1c6c71d1fa64794432885f10d6330c52686f9071a18fc9228ea1257d3f4e49189a71fa62532967c1cb243e25b449e8967122623ec16b813f05221b644b792c906222f444b452c182d2473a94dc4650dbd484e20b8576a40705a414f91bb832e064c10a8182a2970a1414588f2a0b7416c4a5896d12f61b644d3911d229645ae8dd8936a2974b048a54c7b98f624228a5d05b12da25ec45b88971296072c2ab8921043a1b644d3911d1ae6350282dd05b20e31b64909505ba5361b6483881cb243e416c901893f129a14048b58a3322954b3625a86a4a0b7153430d85770af20d7c0b5905aa593153430d92c58aee15e41af816720b54036117900ca55b05a466188bd0af53f0e8db8fc30c0142be142821d23ca394c43284ff215d41c61d886d925364ab4901894d25823eee49f8501224e231c442885b10e621c443b8cc3160a2a0437d8bf909261ab47dd8403072a) (q (ReplayFast.packedGroup 6 0x1c243b786f9027a0ba470d473b932624bc88d8c7b120108b639d86db1e3e1b64116896712ca25bc8be896912da1404623422d845a1cec36d8f1f0e8e262c4cd89951262266488c8607185d1d1e1e086db1e3e08b414f873b0d2a02f411882a3097a117441a905d0e8e27c465f8d6f0d521f9c3ff887110ca219c742880b198620a45498d6117f22e9c03e807104ae055c2b28c0f11de268449c92d1044a1b9c3e08a2f142619043218c74945f0f8c92b8a2e93e3117444b89a7223a22dc4cf8937161e454c5838d8910e621c466188251ac2179c1f188e90f811d1e82e845d106a1d1c7ff8d3f0c0e14044f8920a9fff117444b89a7223a23ac45b899f161e3624305860910e221dc37d8e6520c508b622e83c1053e1b6c39d8f1f106a1b64116899b133235bc3f388711bce408c569422d897a1a5405e82a307821cec78f86db053e097436c874720ba117441a8237045a32fc6b786a90ffe21c4432880b19864b2c5d3807d1fd6055c2b28c0f121632d409f853506ce13d426f82b71f5e2a3a607cc910b0a2f2a116c45d112e269c88e88b7133e454c6c48e2110e621c458288251bce17a403b815104591d1e82e845d106a08dc3a38d3f0c0e184430985011126238c6b78c0f1d921f9c3ff92c91ffe124a3a3c45d112e269c88e88eb133e454c58386c11b12182c304887310e221dc58288250df6379c73280770e162df43a3830302a22e8282ec45d106a264c4c8918513e22f2a7b0cf610da53c7e1e08695017a359e1188844960711745814ce7827e242a589c62f19cd1cee34a80bd07821cec2e2854f162531ee22e8c5a962731dc5898be698ef00d40b58a1697cf403c01d80df24392c4e317882094b305a42bf49f19ade21c2410c3810aed0e1e2e28695017a0a6c35284b502d24044317838716b11cee1e0854d0b8a4aba108c57d042215e21e0c3c112c2245436d8f1f12f51c0e0d38dba8783432c1e0891b0db211744cd87030db62664586885f149a2a6c56981f70e751c0e4cd86db162626621e0c6d9219629641e086db0e0620844918d670a8d208631e86490c961cec402861b137245aa39dc50108ba2c3477b886510be21a46618b05149a1bec6fb8e851bce2c2c9688d7710c11c0e34a80bd14b20f0436d90cb08ba24844d3911d22a6153465a8937043631ea2faced50369151e58689a687831b641e08be710e62f2c49143c197ce219440090cb0782151c36c86db08ba41745aa89f117f20eec29945478db20f045f388732196296434a80bd18ee04fc148808b0aae1a545b287e30e76031c00e8703104216c21e0d0cb17ce21cc43283c10db22f2c2fa89390db62c342a351278db6269a2fac695017a32d429e85f50db64176586911c87831a5405e8a5921962f9c43983c08efb08cc13c4547934e447482e43c188ba1b6463b808b052204fc89387d90fc6288c580873b0efa3a141e08bb9018e027c00e86fd0dbe151c10f858d028a308a893cb6518ef242c2808e210d92241418b854d196a23d25f3d0cb08ba29645f385a50db231dc49186db12422f2c2a78c0a98ef1b6486591270db6330c63b51279986449a8b5c5c51b212f9e36c8be7124614045e5887722af1bec88bcc2511e52f9e86586d914b21a5405e86db1986449c2e68b05198600c488e8909236a026c052836b126e36445f3816f222d449e81b8b131215432e52c8695017a259c48986db12da3cec36c86db12da0b942e28779219645f42a6861b0af2055c1eb8cb51251432e36d896d0db22c4c4b750738a9a32d209dc13b0a692f9e1198be6a0e3330c39a87791bc92c4e5868b1317953ef602985211f770fdc8fe4f898cd606c47b3c555189b0fdc3014a598db61b6434a80bd14b222fc440891b122a244c48c892112463b245878bcb121a39344024a598db229647c4896c94b3313452c8f1f961a2194661903711f938ce10d8317050a3c7c68f82670d862a8403c8d6894b3313436c8e3308ba296488d8bcf1201296622e8b0d10ca217c6618ec5149a2a6c5fc8df715a60dc418c8a589e3f086c7744c4d8db238cc34a80bd12c2259c4b28c4d0d6e393611988449be737cc1204e3392de2c346b3c865198649f2626d17d12d20b945e58b13176d237e1fa929711bd2cc66ee89a7127234fc10d8c8a94b3140422e8b0d10ca21a46618b050df635845498e851aee1b94943475980a6038426c84df1a6e319c16583f703691ade4b0896d125225bc8528b0e8c47173452a42b19dda1aaa0cdc2231acd048652b8a8116622fe205ec7590242247c4a4899712f225ac31180bd23ae066c29f85451ada263c4ce92451345066e48f8979134a02f48eb899712d6117418891ed1a8221c44398b05092629646f388770df6399443c86f9198612f464f89a3033618b47b381690d6e1aea0cdc78912d6117445a88e7112a263c6b087d3045608a436f86e716fa1d041698e1d056206ec0cd8357026e237252cc96b126a088c7de890693c705a48dd46238eb2048448f899712f2278c29e853f0a8a263c4ce8a590c4638cc92285730af929664cb853f131e14f44a4896b13462a34432921f2559278e3ac89e314b12ec609f828b177a2ec47da49e382421d644b5894912f2117448f88b5112a1a9c64f8a8d09ea13fc4328cc31b822fe45d3822b0452088c1b5807d126a31344c7829913c5) (ReplayFast.packedGroup 6 0x22bc46d89e686fb0a1c6114301842a05ec0ca422da53a2662100cc250dfd072e38b82010db608dc116837d0396147428c84f50ba6295414f84af003e278c180885b0e6e21cc438883510163074540918b1c0225b44cc894b116e454c49b89910efa1c740cd85a905a634047804301929a376c4cd896f113222e4477895f134e0c044c9473790b621e437c873711f625b43b2893c8e6f007c4f1885b10e22a047008873101646ec0ab871d0e8e216a38ec999132214fc4f54717840208b41be81cb0a3a14642e98a55093e2982100c37d039613d410086db17ba49341c6c85b23d221c2100c37d04021b6c1c64201845a0df40e5851d0a32174c14e82010d4915b63488280871b49341c6871d11f60a4448944558e2e0b2a1bec22d08aa0df44b785d3095e295461c86db0ada269a1bece3306fa08b42e98455095e295461c86db1d2213d4754873712ce24a4830831723791cde39b8bf5137630bc75ec60712393aa64cc8f7320c138ce1168455095e393467bce910a3a305e0598cf697eb243465c88f4957f13d4612445586fa1b6c22a91431ace1b6c22a89a712de0df48a18e4d0adb17e449c44558db608b422a856d04620a7c3498d67182e05945f3803706ce0d9404c8255059e1df455f84f50d5a217c5e1ca4d246d2afe8a884de8efb26644848937133e04fc145877c8e8f21c443b8a810df61d1a4f5c5a914411d1e35485330a6a1814224813f216e3f8a2b6c45506fa1b6c2b687469377086c1728317050a221e53f8a768e8f3c3c3a3896911f624a44b6891321960b945fa477d862e2f423a3c22d09121df43a388710f432a04608477d921224844c8893712ba454c045831713d61b0a2b6c6db1e1e1b6c2b68889119e22a44b288fb1252253c4b68913219614fc18b85a9237a3cec55086c31d52202c325815d17821e822b6c22d0db612242b684f50efa3dcc3a3477d926e3dcc585456d8bb208b4244856d0e8e21c454086a90c0a4a623a3c7370a7e1df444385a913be26f43098cb9117e2284440874712191df647988bb113e23d45868e5b1c651cde4978901243a24622b6c897121224844c8893712ba23ac045821b0a7e0dc409f83170b5232ac5608abf0fbe113c17082e313ee36942b1445586fa1b6c116801f053a2efc11985d3196a393429e8365209a12a40588051083e15b460b815702ca2f9c01b83fb07d2115404c844704aa18f433c82cf032a05bc39b89671316255c4cc899506e2181c5c989bb0ad11cde5e187370d5a2a04438877c978725944b4894f12da16a475e477d8d82141c36187370efa1ab44328869183a1bec2c68593002e0c6409f853b00c60edc67d4af98fa2114239bc99112ba267c2d48a2115f22f122b6c22d196a0d9482684a901361b6c2b689671206246c4cc8bc3206d15b61168cb51c9a0df41b2904d0952026c36d873710e621c439a8a810ada480c4b2925112d9480e608890917722482826c29d177e451239bc22d196a0a74726837d06ca1b6c254809b0e6e25944b488fb129e25b448985a90c0e494409f829105ca1acc39980c5077a47da39bc7370efa221c608886519861cd481b856d20f22462608c6a9161a45b43038918910f229c443891112aa41c479d477d91f2241483c89008e6f454c4848921132225744cf86c3177216a4184873718221df21bec5d3045a1b6c88f837d12de269c49c85f914aa480c257801e8bf34134491437d845a1b6c88f85f9095e2a941be8e9109ea3dcc91bd061245347ec36251ed8116031a7b9c8770df63dcc43851bd91f625b4489914185ca286a1bec37d22d517e62e986db223e007c90185f91e1f259c4988903123648744cc45f9845a174c36d911f003e480c8a085f910e221dc37d8f0f09ea3dce54092289e1f1a8c74845f9845a3dcc2a6916b0c360d7c78785f9228a137a8a0c6db045a447c8a085d3003e480c7b9887110ee21e454086fb0df246f493084f5245146f68f6863f237947b669b801f236a47b48a5831706b208340ca816f1a6a060c10c81ff040a0b12914c53523db04fc4798b0d12113dce36d8f73198647b418b91750d863e648ef9153120a487610d88c8a3db48dc49b506199fa482a7b9c6db1ee613d436d822d24c2319c69b854f20c212a491484df06ba037c5768576a37b45b48a951b5926e46ce586890c9ee721944008cfd1ee545062e9801f0a9a45ac30d835f1e1e17ec0c186790329447e2a78cb4a19723ec1458928a0c717349014a8f8dd2244a530ca61009a2a3a100c49f256609f413f8691068208041048c4ca0c33ad405980530252340a826c21b209941768a084a8977f08cc1968bbe8dd30a14374502382ce15fa7ffc539159233f2562cac517712fd618b8bf49fd324345dc88f49e3f13a44f4863902ce15e2748c4a3094a0d8c75a84de860f077c1834a5d8a7e16a452e4e1b861241821e0ce9119f908b636c822c870f3ef4028422d845a25d434a80bd078208c44be8f1f12ee47fc2a286db12f60e1c4b98b930c0e219c42f8829149a17a4361819906120c5c166892b01c202d45474387845a1b6c4bd897d1e3e25dc4ba8695017a0f04118838712560c5c7cc887115021ab41678c0f82d2447a3d0c3171a3e2c2c4df926b0e1221ac09e82e90f4128be3a789f1844e3fa23a3c3170d862a8468f8b0b0c9649ac4df804b10d6)))) (q (q (ReplayFast.packedGroup 6 0x25dc4ac91671319273e4cc897b12ba267c4da8bf682bf1abc26b84d906c6057c59884a90246273c0284d8fa55e2482598c6af09ae0d7c94349b58b4e16ac4aa415f8d5e135c1af805302be1f7633183330da51abe28f87dd09c2050483f84e50dae1b64026851b0a42011c6c7805112b625e44ce89a3132e198c1098b3107261514343894905ae1b443028aed03aa1abc4c7820b10ca16a44da4d8f809a1b64023851f0fba13840a0907f0372139436b851b09ea01640f1866304262cc434386d115da07541058d8f02f61682598c51f0cc60ccc59847dd8fba1b6428d9115975247bc8d150f99792281c8414dc99356310e8f5869a9407190487c47dd8dae148428f851b09ea013436c8c4300a2078c19987dd0db2146c1c18ba88fbb268c4ce897912b6263c952868312b6265c2d4897907261514473889504622ea4928836b0fce204c3ee84990b1e190404d816f14060a0449a4683932e263c2d492a5072626742a289a311ce22d444a891f1392219442f880b160a307473e8bad16aa12642c78641028a11943414c43a51a43f41c18c430462451a621c0df0a36148428f8c4306623722621c36b009a1b6402386d70a36148428f84f513561a6c427885510ae2adc5408a010df644546bb8c4306fe050401d805904261a1c3028b9d210644fa5cecb9d13294ab606f810308aa0162621c8351332225c4bd895d133e264449b83930b56337c56c8c4315b54a3628d92878db22ea20eec217032e0774343466d8b7a1a1a138c94b1c822482026c2710a36196c02685bd25250136138866d0cb60134868c51b00ae4a1a026c55319de0134868466d84e2196c28d866d13f632c22d0d0a90d3509c62de92ad0cb64b142de9293251a09c436992db066e05fc028843b0b4109c696286d3251a1b6426f8125226209c296dc17d06754b3632d86d2a58f25ec5de893686db0db436952c58a42147c2de817d00a1363e427885715021bec700918b1aee225c45b897b0a6a14cc968813d089e363a0bec66f02fa4ace2a9859ca55f30544a5528d8b7a4a324e2c553138a0142946d28d255b0d7432d8840a51b4ab4688865b0da60cd41d4c0510aa60ea2336cd1121720cc4119866d251a0142956c6d90a3e148432d80510da22cc45d452a5933a263c30389a2966341fc27084d10356084c0a08b3105914a8e0be904aa1d743ac47b529d827e39ba94cc13d06a94a5e09f8900a5271b4c09284df06c62102209c33501c2104a943d22118d549f61aa813f11ed1f9614e87e483b348fc0b3819703b215fa13fc51f0a421b44028817b108609fa895c2e513d53b660528ed913862faa3f6c51f0cd215543f650af82b64a6a77dc63b1025388e16b8f1710d63bec37c800b25a6388c1aa8c4b225623d447e889f0a6242ba247c86515022c142478d4a9cb7396c5de5261803e418a92bc4b11549415682a8c329e973d2c6254aad929624dc4848921155a25ea77dcb1710ca21ac3bc86f91df6312a922c35f06c2180a920c29f254d48ae480892f12862ec44b9521d9fb60b227fccc4d087e137a333c6671ff146ee0bf829d168e338a719c6670c05340e26f84d701fa038a1e7c0e1066a148402985f5046213641e78c671a0534de36c8c489a230ccc82843a98cda0ea2624c1cb0aa607ea598c02f0d0d28363c186e891e3312436041fb839607ec2dc8c4d0db613d46448a0d0ca633242ce838f02de23c428e83f71c7a17ec69b86051a5608cc598897d1bba248c4d384931a222722608c317126d2cc6598887310e21e0c5828a8115861aa469e4b3196622a0458591b496631f9c5858ac3925611b424948f191e20142506c1cb19121b6c0fd8a0d00a62b0c1b18e3d18ce34dc0da8f049587072c0fd8a0d01c204b428e81d30db616e46448c4d09ea166c2cf8ac30c7a05bc26e835f243a2cc4360887310e21e0c54091b5182234f668a8920941b16e45068c4d888211142cd4a0d8a5e0eac8ce45f58bea0b32478c6670362313246fc97d124624e4478890a8eb30c5c18d88a300951ade0d786210bf907ee0e5855303f50f3e69b84d883f7072c2dc91bb0db607ec0e585b9141a04a419780e111be0c24644875914be137c10c83db06c6166c53a863d0d6e48741e78b31924626844c9854116610f3e3618e33079e21cc438845d0e9e3c1c69e521d8b7219cc2bb48df839616e446f81cb13762832901c17f0b411d666448758941b46740268a0d0b3947f62f392410d8507ee0e585b90aa607ec8ddc65d07530ea42cd4413816e050c09741fb8db6072c2dc91bb24062b0c1b191fd09be197c06f859d09e607ec20d84130d0d480e26b84d901c20d8c8ce51bba37634a406f8a6c95871b6c63381cb0b72167c2cd865f158606d40708c89245527161d489c4879f25944b9911b111e22bc48c8d73079d1cee39d8964a37b246410d892ea37726ec7d880508d6f1adc489519d8b3e2b0c2cd443f887e10ec2cd517da2964a4a8a8c4df057e450e2a78692a09b2efc0284fe3a33a255a5dfc29d177d0c1e18382c49ee715142f44f0f87d610726b2c21b1ac9341e68386c49d530c5c6a44e3392ee24544b98a1112f5103e5308577081e00ea236c46d125529862bd81dd0aed27ae10d82851e7926ee02980551f751d960b5825883971b640e54747a2fa259a39bc8931166238c4f34717911e) (q (ReplayFast.packedGroup 6 0x27ac3fa8ba893d7256c2d4898f042a153430d84150d0d1fd61b58949132e3dec302861b2276263c4fb853f0ac51d2e026815f0db2146c36b851f0caa011c3a4874b06d627ac59c83af07ee3dec3fa84dd0c0a0324422822f1c3226d434b884f156e420c4c889431d1624ba70cc999128a3a2c4984b398e960dac0af851f0caa013436c80470e921b5c28d83af13d63dec3fa8605167226d434b884f20da2adc84189909673246c4cc906d167d27ae7c480588e97057c28f8655009a1b6402387490a362ea23a4c4e520fe13842678d29028217fc0e786868dc7246c53489448d5f05940c841d9862a270a0afc1d90db2057c36b89a312b61abc02686e320d2487c4a482d7003e241c3a4907f08f211ec0dc874b13d62ce40b586310afd2ce64ce89a3132e263c35685a910ca202c5d6815722e527ae49a822306160a2c619879d0f0609940b78165042e06423a5c13f12920b5c47388b5112a247c8b4821d052221a44358f3d0df61be4043853b1c823474226844f1cd11d2636c890709ae13641b180c909523ad4091913121863f1c677830904de09cc12a891f22b238d469c46e383b2122436c815f0dae268c0268997133a256c357846b097a011c371907f09c2422c8d1898f254a16a43a48b9310ca202c5d681571d2211ec8ae4749926a268c4cb8545116a225448f91dd161a21948a48779043627ac1208c8b00e61d2a371c4d709b20d8c07084a91d6a430c85c41d9809a1b640af86d7008e25e44d186af03b225243a48b3909ca41fc0dc86e315da05ac2bf91ef1c321e74761917312693b0e61989069c3325243c19173126a2ef448346e3846e268c4a482d712b6265c4bc8393133a151447388b5131e4a948c585a90dc644ec435893514021be41179167120e3b0c31e813f05063d8259cc6d922291d2636c815f03b2252402686d7008e25e44ce89a3132e15144ad88e7116a2254357891f043a2ce4272907f22d24afc3a4886510d21194064880b183a1bec26f92d11c32263c576816706be15fa70cc5a9175a459c0ad86430c82270259cc6d902be076436b89a3009a25e44ce89970a8a256c35784d901921d22598c2170d0d1d264a4891f043a0b5c47388b5112a45a495f885f10d211943c386fb234e456496881a3034a1b9470c41d982be1b6402686d7008e25e44d18997133a256c47388b50d5e2cc4272907f0372422c49a81d9046e1b8c8a3898e8dc70e4c2d48b9310ca21a44058c1d0df62eb48b38adb25a2190c3208edf0ea626fa0ecc99d134615144738895123e4774586821b13d621943a780730ef21e0c60e83d71e92055c0ec898f0a9e285a0ecc3930b52459c56d86411385057e371804d0d5e1d24834815f08f6487c0ec907f0372138c59c915f10ca2aac34d85a1050608bc8f88fea9673266444b88eb12ba267c4a589090a8a16ac14b869f027e215442b885914022ac437d86f90a76113c3d0858b0c7a190c677830906aa0d6416a8f6a8f430e3c1dc905c8e931b8c0ec815f09c241fc357908b1d2211ec81141d982be138c371848920fe06e4357804d0d7a12f43a49069243e11e400f87a123ca219455586970d360a0c56381d913691e864cc889711d62574490894b121216ac168821d0526440c09f8c09140a215c42c80870df61be429d8d1d084a113c59c85168e931b640af907f0d5e0134023908b0e921e848d1c54f17ef0e0c53047498d5e057c83f804d09c61b8c845899912ba267c49085ab05261a7442a884d1402276c5fb874902ce2642845c33123451d26490829312ba01344cc85ab0d3a21344ed88551402213c3bb8ab70a8a23ac44b8489037211ac25e893704362fdc0ab824517c2422c3e980730e912fde49b804d133225742d589210db2472c1848fe1042e2fda8e5c04d13321b64677863d0cf244b45fbc16f23952e363398cee8dc72e3402686e3243e057c83f8bf722be2194555869b05064a3600f9287842e05940cb51eb936224c28afd07f2316451e2a78c7697ef01340af907f09c61b8c35781b9133225744cf85450b5625ec4a588b711d6225c34b884f10aa215c5408a010df62b64968863d0c86190438986d30dfe0c2409f915f0a760b542278b7c971b057c27186e3009a280e50191e510ca2aac34b869b158e16ac95b4a039332225c475897b12ba267c490894b0a8a16ac59f8393109e215442c8a010df22fdc2c7864314051b8e0af84e120fe1b8c23f8b8d204705948ae4b8d82be1b8c271907f009a408c1988b8ca047013435791a3171b0e0c5ce46e38db2057c27184e120fe1abc0268047171a0ccc19a83312046451c61a86e30afd451e2d081b9109e215442b8a8114021bec8f5924f136a4a1c4bb8959131a41941c99146a50f1ab45c986a905d225cc4aa80510c1a4b445fb841f0c861c5a927c9951726262a8f5c99912f6257449b899107260a348a3cc3d02de085c0b2801f0321408e02686d9008e1abc5ce8c3520452e764d58b9d0d352e3602686d9008e1abc8d191470462403c16281ab03a2073c00f8b8ca34708cc85c8ed50cc619848c4c0e100a1451e4d591470d352e765ce91890f4326ac34d87a1109d462641a884d13b6213c4d58999112e23ac4bd895d133e24dc49089910c823d241c9821b231230f28a3c6d30c7a2e7489fc54f14c12e7642a8a01109e2a044e78b9d249e) (ReplayFast.packedGroup 6 0x146c27a845d0242467a207c6d70a3605f40f184f5081e25e4341895a881f1b5c0be851b0cc62e741e4c23302f6424a105c96b1112233c4b089692252259c4a789130b56337c1c98b3f013621544268a0113b62c0473e858f16aa19040b7824704150db6427884d15022c047288f3885431a6c146893682fb16f40be425f88ba1e0c582874f04ca394429e8b2c848f1194346828d03b244120acc15917c1082e663892883ab170c7aa40e386121232026c0e30caa01340c7d29f20fd013602686b101c50136026837b0a42147c071818f20fe133c12f8050831f038c0c7848707ee46920c7cb4301c701341bd820b20fe13940ea86d9009a210c0718aed0dc5038e123804d03aa082c83f818f0db2210c1508cad01c619dc1b283d108f605948b940e3a0621b4c19c805109ca038a150c6d90dae091c0c78add15aa2172123c04d03aa082c270907f031e1b6442186d70462403c8458ed51f6a2b7415080510cc2091a150cc350dc5091e118900f1f6a014422b824722ba41ec0eb8686848f01f48d7821705061a1c30282a10b42091a150c84f10ae2a0455886a92411082e0c784d706be0754026818f09b2135c36c88430dae3dfc2438e5f00fa082c331866123120a841e4420b831e0db40ea804d1efe063c26b86d91086082c150c54f081d082e0c790b903aa08c4243807d009a397c7bf84d70db21b5c15083e90076403c8d78283048e082c34d42a189b20384369833300a10756026837b0db2013442189eb20fe44fc4f5907f03720a84556818f0dae01341d886d903aa2b1c369865b0cc2014420984ab14cd104e2098895116a267448f8949131e268c4bc91dd120e45a49288291027e217c3cd8ae5209238643b444138fea213c42b841315021ddc37d86ff2316225c47588b71322252c4bd89211332302414a830d24de13fc7188bb48feb1fd434d4ac78542075455686d90dae0134421830906720144209848d0d360de43facac7079b0f345e48918891b247c4a489a3120e45a47b88e408827213c42c8a810df21bfc8c5827086f305fc84241d58dae1b640c784bd162e2b740ea83790fea2b5403780ed0232035c45a88e7133a247c4a4898f134625e449a873f0a8213fc18e92bf091a2d5a1e6cbc916ba2402150caad031e27ac272907f21162b74150866108260142150c6d9009a063c4f5907f21162ab457382a120fe210c02890df08ae07741e69221088d2e660da806895cf0cd436941d595aa075256ec04d09563a42556caad13d61394029818f0db201344218c6b06ce103c36c804d1086198c029818f155a31ac1b1884120621b5c0598a4515aa1fd448f894913464a9449a91490616388a56ac5a1109e213454089db0dfe462c8574aad831e1f724f5c18f1ce5210e2dd8046831f01341bd818f00b11b8e0b5857e842b2f24928884e831f063c7bf804d042a153c5768c82842b063c28d88430db213d436b82150dc61fd411790688feb1fd442ec949134625e449a89071cb6462a3fac5a1109e2a0460486fe8dc70ccc7a44215831e121c03e851b10861b6436b8215234a0f261bc836719590de69158bb10b4242a4427885715022ac4890920910ba416210ac07d066608c410a827b0502093c0ff82c4842b0854123c99d131e268c4bc8935120e3dac9288732842b1684854820b909e215c558921922424944904418f809a0dec0c741d59292268c9529132831f063c02c41b796ba365c42b418f809a063c2e3854f15ce29843028aed20fe121c7ed907f090e01f436c86d70a3607540db8215162e4174105910a842b198c861420b93561684630885705ae2ac482c41d5842a38e403e86d90dae146c026833315aa4ab416482a1043207fc3fa905c831f013412384cf15ba1b64023851b20fe1b5c27a8379031e247c4a489a3253a241a0c7c2130cc6063c19b817b14d2210c5cc81d520d20644343869107960da20c7c2a10b42082c427816f1502063c8c5830915590de6123907f0426133c2688663009a1b6419981ab18a60b243488add06d200bc02386870792437a105c5a1109e21344ed8a8123160de20c7c18f1732082a123c6630a361b5c36c845b090e00d403e8fdb01f213741b3836302da3b7c0db89eb0dc6247c4a489a3254a241c14882468dc7198c37190c3866e29a610a92148dc71b8c53485a724553b7e02686630db20ccc76f8ad503f207fc5bf82a1008e063a857d2c7129541ee017907aa0db2644570899886f325ec4848921126e0a541bc4f41a2923d02834c33721c929a65348bb1929224d44bc8bb1120d29a634b8857156226ac82c8a6911e624347b58914a0bb247c4d191dd2292207a7dac33309153b5619a80e11da93dae09f828b1f693d862a586928feb168442b8ab1109e1ddc4d585cf031e06540ab80190fea091448a88f3014a030a763c8251ee528667638a1925ad3d261188c529dbf121c734ce39243938d6604890895bb154c56e4e198a8242bc2694d03a4ea3b7483d4b39880614ca598c94b09a62482577c99f0a82264256ec39f06d127ae71d8c988feb2bbc47a47ed92ba25ec56e89908e930fd4681415f9f3a33ba026c04d02be19543a48f9d0da5013602686d9008e057c3a4865525061fb401c862102822cc23a5c68d055d1d2636c815f0a3e195402680470e9601645a186d713461d2428d8047132e))) (q (q (ReplayFast.packedGroup 6 0xea2c1c5031e51147e029805920a23444337820503f1146e427884d1502462c5778cc08793140c29f8491014e31c21b6c28d0d3e21344ed8ccc85570b4c1a981bb05550ace38687250d36213c3bb8b531382023c0a28b82848f0b4c38441f98aa6168c054c36318d501660548058836f089459c8d7082fb11741468c0916f226c45a9884f109a215c5558a5715022c0437d8cdd17f21ab47078533011e100c1738d7882b3004c43040a98152056402681cb0aa217043334159809a146c0ac86d709ea02a47c480bd097a133c19b817d12f62de41e4417d809a146c0ac86d709ea02a47c480bd008e06dc25e84cf066e09740f1851f02fa07e434d829317aa24246b682b283f3013427a851b03c602a47c48159017a1b5c02384bd099e09740db83370a3e05f4427884d10ae21641b68a8116021bec37c8017071e0e546e381f90b4e2a344c88909198a492449041f99aee0cdc0fc8a8d2182026c12e81e31242091c9248d1d10c105f60be8bc9167e250c95a890e82fb302446388a5109e213442b836d14ae2c0437d8395174e371c968817c8a3f26645bc90c1123506de25e804d09ea146c0548f89017a133c19b89670a3e169c4b2861b218242dc47d8913089206da28fc04d01523e2449e8ca112d9133e2ec851f099e148679c8a831255133e0f185210d061b8c00b8395099e1a5c34d858305260aca267c84f109a215c52b8a8113b61bec5498d77099d1b8e1b68e5117aa1f9c54086f48d0708b42baca831261148645288c7128a24944d8884f10ae0db452b86fb072a0e4c5fc92d10a661bbc59c8af88a3f25844b6893d12520b5c8e0828d1362088c933884f109a2164540878913b62c0437c8e2b055a0abc6ab814b1c063732267cccd151a24da1e4d0c11229091e14190dc83f3117434b884d1602383c591836b0fe105f6707886082b302a42a8827481531b6428d84f5009a05f405480bd02b2302447e415982fa146c02680a9017a13d425e86d702b208dc0fc824704fe2f5415989090a8a35b44a342b397aa242464f88f684ff2f544814247846e213c426885706da2a0458086fb045a371c6bb8247128e267c6b68c9e848f0e5452b8a93002e2a0422e81e30a8a1f4c1238bf90d5a2ce473292d11935091e03b81e3129608a446e80a3121107e644488cf115225a4894893d12da07e4105c69b052e23ea0fcc2d7109e2aac540878919ba3c5c307860d16fa07e43e9822b04521b7a0fcc73d0d1a119494d81a52399056602686d702fa146c05480bd09ea07e422e827f01e7213c4268a81045a03cc4a38b6b123903ce2a291e5166102a607983b10a3605f4023804d03c613d436b80a9116a239c4ce8979132e25ac4d1854508ba056448f82b3131e2e4c432886919862c1437d8d611ca214cc968839519f505664cb897911ce2254586886510d22c146e086fb04163942054c6d701e605f4023851b015225d44bb897b16f22454159821512e502a602686d701e60ec428d817d008e198c27a8247056602a41e485a0815308c4207845d106a078c427884d10ae2adc52b8a8116021bec5498e511b8e3a146bb80a9249e0e540ac898d1cca169c92c8ee7252105665408a5724a240a45fc86ad25a22ce417387168153026c41a81e3133e26644c88e650b4e2ecc0549069126d02a62d38395014e02a44df88dd0e12182c0ac440f92d2259c4b6821512c90ace2a78b1318ee2f9a123c51b048e09fe34d828304fe26aa123c04d09ea05f436b81f908ba03cc1d881e3109e213442b8a5716021bec7288dc71d0a35dc5fc85330a6a2ce42118451021e2752105c221043e4b4446e41f99112233c45489692252244c4b682e505262cfc630884f109a2164555860f0c1a1ddc37c8cdd0dda1c3c5be87250ede07e43a68221043e1b7a0fcc68d08ca090c048813f209103ce0be804d0a361b5c07980bd03f225d44a88f390b5631ba0fcc4bd009a13d428d817d04161b5c07980bd03f208dc22e82470d361a5c15985ab12b224ec4ae8545193d0ace11b8999128a327c146853d195a24c2123c84f109a2a045808e0116aa08b20fcc889119e25844b48967127a253c4b682d70b56337c1c98697109e21345558a810f122c0473e8cdd0d56470c2ef860f0d1a0acc7478e7881e71b5c0be851b03c613d412381f9112a22d44bc899712b6268c90787e7160a2a0440086ad25a20b9c07941f98dae05f428d81e309ea07e44ba888b115625444bd85ab0d2e213c42b8a810df61ab429a82e7026e03ca0fcc247041608c4199804d0dae146c0be80470a3e13d422e840f099e1a6c14181f9058a0b342a7900f09a2105431783811e1d07e60ff81f914a5133e22e884f109a215c52b8a8116021bec2ba8e51233e2fe43548533174e2ce46d0860f16a1103e2078697091b26d44ab84138b5a262a207c84f109a2a045808575233e2e4c7034247809a1b5c28d817d09ea25ac44488cf12c225a48948967129e25b42d583930d2e213c42a884d24a228044ed8b011cfa25942c791c30c82091c88f89288417146c0be804d041602f436b8a02841705f428d84f5009a0ccc10586d7081e25e44cb895b13464774916440f8dae146c2078915091a3f2a207c51b0cc6103c34d83c91355103e207854f009a1b5c27a851b02fa0ccc1058047109e21345808412891b24545b7897a8827) (ReplayFast.packedGroup 6 0x4dc5cb8f970a7504860708335058d020e19d86d7008e103c04181b7126e153c090884f0b4106de36b833b008e103c041845d097a0a3434d884f109a295c5808a09036e2fe45a9836b00fa05f45b7891d02d215fc317915c82fb0a3434d88570df637c422e8b53109a2c042c1884f14ae2fe454988590df22a04356902916f21aa4173860d02fa1c2c016870909fe1c8c3e289bf25ae0c4c2ed8ac70a7a04820dbc28d0d3621345808a090aae0164475899f13321f6c28d85ab10c20c242a2828d0d36213c52b8a9310ae1bec42689db10aa280422e8b5317f208540ba86430b2609ac1328491014e06da10ac28d0d36213c52b88590df23c744268b0108ba160c1ca89bf0e42085228dc28d0d36213458088eb1412213c52b805910c20c245d3828d0d36213c52b88590df23c744268b01072a11742c18855140246544df87210a8a085634d884f14ae2a4c4268b0108ba42447b682250436237488340838aea020c49b8933042a24ba041c575106a0a3434d884f109a295c54089db16022a4c50487f50106169c4c688db0d5a1fc481486a905ce146a041c28d0d36213c52b8a9310b21be442b86fb109a2c044ed885514022a0422e8a350b062fe45a9885d11c626345b78d611dce0dc474f80831e3a210a041c28d0d36213c52b8a811dce11746b088e316a62134580858313b6215450083130e6e020c63a485d95023a0c8ca8b931eda089446d89c08feb0a3434d884d160228244278a571526216437c885514022adc2ba883508ba0a8c02c88eb133e26441ca85830b4e2ecc8ca89bf0e2621743fa87db0cc21b4c1848f1d06a6370c0e1860b17c1103e023804d12da24a44d8884f1502103c0268b790d52244c302854f1da1218633086d28fb702a402683cf879e01423bfc6ad0d524b441738dc4881f0134207451b8c1a1c2c0ba831310c10cee02686d70152016425e877f0a42196c3698309067608143ed88e9109e146c2d9854b024123a634b85a525251f6e4a58937051a088c34d884d0a36276c594904a8eff1b5c3bf897b125625dc4d8884f16f22a0448a8b9315aa25ca3bfc77f0152196c02c86d3066a16941d4477f8dae2ab402c865b0da60c2434b87db109e213442c8a5713b61be4549877f11c6267c4999065174e2dbc78e891d10862b544c648439502295c22e8d611dce1bb4385872511d2099c4fa80a7011d1dfe34b884f155a016432d86d30612210c2d9854b02421dfa56ac54b19111dfe3bf893690871a5c4278a571526216437c88570df621344ed8a8100b2196c3698309097a210c5fc902917261ab45d392d10d522de44978f8511b60b9c306828d083e00b4376870b0e2e1f1439292d70bb62b1c34585491dca3aba563c8590df2213c4128f6d0bda023c0f28e748bb70a342ed81eb044e3c641ac484388ba264464389370612196c1b8895d10861dfe3bf8908955b016432d86d30612013449489b1109e213454089db155a196c026854b209605bc7f08c8912252ab6026896912da2e4c4b24a8383a206d2533c54504460a34848486191d209921cac39510c1176e2ed909094a705fc8254a09802e004c7be88aa92af05fc86d49518e261b7c0538fb890c313fc72847db802e004c3ed88aa8fbb0dc42d68b3d1646055c37ac07d1ebd198e1b88b228667086c84842b392b60dc44c740a98db2016437a833701521b5c4d180590dea0ccc0fcc949151a21ac37c815f9d8624d2054c05910c21b5c054866b20620acc290866b02bd02a602c866320621684430805903f2487c331804d05661b5c3ee8cef03fa12f48188309040a078c3418951109e2a0442689db151a014c49b8223051a099c04d80a91489254642b86fb109a276c42788251502221445288c71296251c49290290d5215141468f6d0c0a183430786870dda1c3c5be84490e5e1d9c29d8533026e04fc38980ad0c8210ac929826a840b2224467896d127a25a449482d71362088c146884f109a499c630878913b6183430782af1bfa099a0fcc0590566218436b87dd0cc633bc102805303f1230625283a509751f7633190310a411b8e0b282588a3f083c73a43c9873a32ba159c059009a122428f82b30fba02f21b6c9a3133a151422e88e7116a22544c792a5172632fc4328227044a2c14517858318ea237446042b38a3e013436b805910c2487c1b689510cc640c434182b30792133e5d785a08793198c818868303c6221445288c7124a26c44278a5717f20dac1e48d91128d0f262a287f08567117424481e311d6225c45b894b126e088c146830b0d36213c426885914ae276c58086f9177a2fcc13385831e3a05cc05388dd0dc613fc159436d8a3e01644308489009a1b5c0f184bd12ae198c81889eb099e1a0c1b683c90b4e280e4a18811125d0f2634b884f150245bc34b884f14ae2fe41b98371174e11744268b011d0a140c27f8a9310ae1bec4ed885514022a045468ee7118e24945da8c75051a020e04188e9079228221b6c8eb112e22dc4a58991126e13fc2d3836c93d7146c2ba89d5979226ae89b869a92af0164430804d0dae25464b6893d0cc640c4494881185ae2042430c0590fb91fc6146817d212213fc2818227044a27022bac5750fe121765d986271c961c223fac697109e295c5498f1b16fa07340e48be08fe3493c4cc46f58cc61b4a333ca1702ce)) (q (ReplayFast.packedGroup 6 0xfc64b7922713250ace159896a879f0a347a243c98cd640c20bcd0f7066e05e21d4c22313b90e1e2db8ed086db059c50b42898c1a183c38541f98ec61f0479041218fa62c7c13240dd8b1629248a740a988ba0a24600884f109a2adc52b8777160242247258d61072a160c4f3404d8db2013202cc5532375013602c804d02421d2402680a900b20144248836d0dae268c09081f881073634047404d8242020c02680dd07e241aa06ec083074e01361b6899d010602a402c8051075233bc31e8387126a02c452283cf132e487c5c6804d096e263a026c04d0dae0db44b589a30242252454688690df6219c41482d70216239c45a805920f2283c50981a307b6135c26f890718ce037409f803b0a760fec2108cfa870f0db436b89a30242252448382c19cb22a32090c059058242e4330805901520b0436b81210fb50b0605482c107921ec41c343c985821b5c04185210fb50b0604180a907920b041c343c986da263c026896b0dae268c0418059254a1f6c02a8575132e277c1e4895a8aeb0164054804d0dae1f6c02a8bd31389146e318868686db146c041836d00aa434228dc36d00b2146c33090b88a4314843308cee8a4301641f8915085832a2c7bc80df058234a44f2451b8106146c522836d00aa02ca28dc36d074e020a267c23104a912ee547892889230ce4634436d80b202a4028836d18d23ef47ce43d582de3f241ac436d81060164054805106da02c452284a5009a1ce21b6c08300b202a402883a919de0f3c33b836d243e1b5c026849120d629d4251835f013612ec85485a107aa213c42b801915022ac45c286fe8923016404180a900a20ea436b8cef079e0db4339921f0c7a0e3c24884b786ca0d742bb44918d0620d420785a714062642207ca4b0d2d0f3e04180590152014496683a98252049465e8a4486db02a402686d7079d03ce52b87771be611ba041c059010603cc7ce8c688667244c72088fa84bf428434d4179a1c243da090c3311ef23eea079c08301e62744348884481e703cc0548e2881e701646348082817b0a2419940a78e162df43738951014e3aba041c6d700b201340418121017a03cc49a90b90cc21f6a079c04d0242020c4b586d712f203cc3f38997072a26742a280bd10261ffc4d188e7116a225425e8179123e097c2ab836d10ca330c5fc836b008e153c63b85770c5e2f9a1b6c5450d5a1aa4814877f05ce18348ca81750c861c242c9881d072616c212fc99d0a8a268c22e88b5112a263c1b68b930c8621944338cc3145e20a45fc87c125ae284a0bccb0d04363704432412180b202a402686d7010625e40798781134626744b592cd0612048411b817912920b5c546886510be330c3c38ba717f2097c19c80511966255c159425f92f222d444a8935177a088c15782ad01da01bc0d28d7c82f3048402c86d7259a0c24026808312f225ac05480f30ffe4b443cd84bd06620cd449a8051083e2b540bc82058516241a0bcc9a3133a117447388b5112a263c9528b930a8221944338a2f198620a43e08c7517f23c746b092d70e1606742f5412180b21b5c96683090b020134041897912d6268c05480f30ffe4b443cd8781133a117447388b5112a247c586886510be330c3bc87871bee04844a48179067248f402881a3034a107c4e04179843a24d48a484d317e60c2c2a0854902f10486026808312d61b5c4d1891f161a21946618df712f21de48ee805901e61ffc968879b0f02239c45a88950cb642e4369893522920c2410d8fe104be05347b784ff138103ce4d1804d12d6295c5408bf9161a1aa4546836b123e1814952894904623d842a780470aed020e36b812101063ce44328aab17aa23f2041c20501060134079869b0506085419d822f15fd0cee34d8bd5052623ca10ac27f179206de5ea890081e706dc22e82150242081436b8083109e03cc540918b14ae2e9c135c07d2131085636b826b010612f436b81b7040a25ec090894b042a107c4cf89990a8a1174427885701e6295c41287d30df608ac11488b7112e23ac5d38bf925a201f419d909913210cee00386e50f8a26fc96b81a30c86282a10ac6d7042a09ae5ea8908842b016405486d7009a020c0db820512f6048402883390da619dc339863d08ba487c427885501e6295c50084b7117a29644cf89990a8a26444e785a7145a0f42102c12101061b5c0548059040a25ec10a865b04d508160908083040a0854054865b00b209ae3698339075108562d28697109e2a042d9918a840b06dc36b8121010602a402c865b0b7a1b4c184833900a2085434d884f0f1208142a58cb31ff203246c742058152016432d86d30672014410a82051321085614b8908840b1a6c4278a5715022fe41b889571c0106de36b8121009a25b449e8a8d10ca05f6555820a8243020c02686d70152016485c8661079d020e02686d7097a0cec02380830a421a0c090817d126620444a3417d8a4206dc4f58683024205f4267892482fb26c40be884f16be22920dbc93d23820812090c96d1296267c533893681070cec02686d7008e02a435e84bd0106222c46988ab12c225ec495897712ea26c41468545109e213442b885916f22a047b689db0df61be448a86ad20521aa411882cf05ce1814306870b005a2df439687fb0242014420f8661036e1c4c28b831302ea3024056826a836f) (ReplayFast.packedGroup 6 0xd5c224820d169224bc493819706e2055c2378c7f0d1218f47ec856895cf25bc4b6893d15f223ec546831105ae04fc43586f906ae2b760bf8eca8e0b1b6426782010e0a46c44b747058db61b64100911d0ab22b74280894d151a2a04432878119861c1256ec6db0db2080488e85b90ab225f449f88fd1c4e0a2c5ce892a8e0b1b6436d84cf0402156427a8501174e242c4a6807d177a24e41178feb09aa09540ed907509b1156610084cf0db61b6464b8a49046234dc6ac8489095e2cc42ac86c70d5221944058cc30e0a13ec5a283f11ccd1c164b1895312fe260c65583710a8201f42b4815704ad1b1e4d384fb130d156654584fb14e9080652486db099e08044b688fb027e14d43ff8a81151a2b9c598893c8403292464b86d90db6133c2ac8add040225f4257890b07e204fc29a88010ffe330c540846f151a117c4a68d37131108065248c970db21b6c267855915ba1c1452b8cc30ffe219429a85330d5210141008a49192e1b6436d84cf0ab22b7466188650d5a073452b87ff1aee1f643d18a4d1a6e2cc453a90d908be13141f08b930bba22bc447925b0d8d2cc62a88c888e0b292464b86d90db6133c2ac8add0e0a2cc41188d370efe01f412a82cf187e28b2598cda3127d1c162dc8a49192e1b6436d84cf0ab22b742578b3108ee1c1403e887115021ab4167825504622d448c54b31966208c469b8b8506e2240459b897e970b23e44a98b37827e3d7429a807d0ffe3e3c12a4b3196620dc447c8ef51c012cc64808ef522dd1c16237845f0d8a0c24598870510b52cc618482311a6e338c5254add934e25ec257890914ce04fc29a88010ffa330c526846f1a82117c4a58d37130d1c161178ce28ab3292436c86db099e1564244870508da2b7447a470594921b6436d8c97099e15643828489096a2cc429a813f1216368c47b90c902fe2efc197908700a12cc61178a490b721b643ff8a811662264c5c989a10aa246ea598c7fd149a08bc569873b8612338a382c489121224dc09f853510022c14018809b159d1566244825d0e76156459b89088ab315644858c7b12dd156612e8b850e0a30bc5878cc311f621c45fc845d0ab235ba267cbaf0ff2007c2dc9287192e12b436d86d9099e13d46ac911d20fe2cc44be892b1c120a2c713922f127d2cc6280893912161a0c59844cf975e325c25686db0db22ec45b58bb51272242c09f853510021ffc39a878315023dac5de86ad00fa253416784ce96d72dac4844bb58db2325c2568baf176229245da853517a621c45408a8d027e23dc48082311726211486c4bd38d06216a5daca490ffe1ff45408a4d10b6485c5698231172621149004bb192fa24ac6188a2c975f16e45cec22f00b12e3609f8e768d9b262423186cc95932b246d44b85900221cc29a8b0f027e23d25b5cb37126d2d5e59584d909ba127c21e87da96a30eac6644b4390e621e43c186f91fde33cc1ac4b3d8aa61a4a59bc9a7223a1c12598d05512992cb628087058e0a2c3a594ca4d1b511c164398783160a34343824b2392de21944348cc30df611bc29d83f1089230b258fc909126e269c4c3813f162713ec57fcbef1b512be647d896f2196389c49e4ae792ca2e4c4b44add827e14d43fe8a4d15ba25f4572cb0b12552b7609f85350ffa29343ff8a811002330c39d8c5b1146220c4618929127224dc54d8d611dce496c5694ad59bba01343a44ac7a03224da522c92912c225bc68489631f2228cc3614749948a1d244b04aad9bb6461c8d54a8f9a9224da545cd3f134d29d64bf89870c0e260a533c95d06e22642525c31712592926524835d190129262a585b9166d29163a48ce8945b309447e4a0da30e355a46ac8d5018d28265858317141a21ca474c38d09ea287404d88e923c9280e27d892c91d32194474886a93bb269c48489371242252c4e78e4292a312b44ee848506ba25446a949dd895a277427a90ad13d70d7486f49dd895a1a9414186db13d628243ba8a4d1406269c4848937124204fc18b89dd06a9280e504877910ca1dec37d8a03142f30944854a03961a280a504c6db095a1a94141807d13d62744501801f091228241728909126e04fc10d8317048a0d640ab820d032205bc785878310e62772504d2d30486092410d91bd04420574451892711ea04fc69c904906360c643b487290e2602bc7058e2d0181280e4798d0b121927ae03e879d0f321de452689d113d62c2c48649eb8f362a044f5821b236927ae03e879d0ef227443cc8a4d04862776172920c93a3248c49c9035134d273e3cc8a4d0f3a1e0c42d8dab20ed255e25389519fea128a430c861016523a63c186f9162e41dc46dc90d11ea390c49248c9a35e00ea45ec4ad1aa12186095835d215921764c98cc312de242c0458caa908718b4641481d88d63b5c5a2439187222702408cebf043e18543fdc5490fa51fd61728f3c8fe3488c23947db825614a23d8c69106d114be4bd8b2f130d14a6294804d0a5d1dfe238874988be11744b84295852a088478a473988be262237fc6ff192e072a37fc29f053a24e4491821b121625bc46491268b071a341138225092e160c46e46cd8912356462d46838aa63222318c6730d75176e49188df12161e0c3ce8d388b6301344a045758e0a1e0c79d452188c63d0a25bc6cd0d9e04ba088c111021e099a248c85119f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fc2a9859f07560e7c4af859d0cbe0d7413a8fab1326248c51285bd02fe154c2ce859f073e0a7433c801f169128964d285ad12fa26842a0829315821a744d3884f109a1ddc512894d043a134c1688ad508c6090c4c4807d1e1928961198cdb0502048c2fa42498ba60a4423588ef1172226436d90ab053a269c4af801f0d4a2d14172813f0492264c512899b072630fc3ce880110ca34e41ad8f3f25a23b9c0f487130ed2412261fc5a91f2528967d58b49134208345db8f7106b5092636d85d3053a1a9425690ab003e0a4412481970cfe0e0c5ac4249827e269c17281670d5a219443487790df614d46ac907f02ae2894124894d00fa32d432cc571090d189611b89930a9a11ac14e890b12720e0c61f8577168a189436684e507ee3b6a049c0c5018e01b404946578cae19640284cf784620b2a679cd65161533be1968f50989b0eb462690ac96d320043ff8cc315023d745b486ac99d330ac00f4cdf85960b140928342999b4b4429980d50f8710843e14cc788be2f3a662c4e503950df610d837c8647192c19186c299833a343544cbf873e32ce1bd83d0995f268c8f389a49943129c25084a28bdf15441b185ee993f13ec4af48c1918212a22f7c5ef0b35326e2de86530aa21b7430e85fb06c6166a32fc65f0cba01421d1c3a316fd31ee2a88ea498ef15446a245258a4614941d281d500a131c6531884a98df196c6f64c6b8c5a2b7a1bccf8714663e4219cc299254e335c3c94337866e0ce41bc805098cf1e8c42f4c538b5a1a5a2f0c5e1098930fe1c190de986b004c00a8beb114530c636081f70d8930b614e8932980310642404bf3853609525e9c903133625d44b3875f126123b62408483083223b25dec23105ea427c80b4bb5949a1e8c7994bb1967211ba4eec5b713b92e76231850b07ca13125c2c5451e4927762a5859e8efb3e442858d948ebf02947ac8de68aeb086c2ba470389ee316a1eec45f183636a2142c5b9199102ce0598b1f03963124804924c81671eec1428b57121204fc49b828b134e0c5c47588971242277410d82a30b8a1a945c2899901661e0c69e86e902e605d404d8a1d09ea0f744cf91530efa41842a28a7705c20b8c43c88250df20d6410787690ed61d7c381870887bb22f48b540b3933224dc18b88731b523e644c380b3133d0a161428999170a325a142c9910a7e24dc490828512122d5c4ee82a3176205cc0ba83dd21be0d745ce43dd84360a144d3831711d622dc44b89870d8e36a453b87d31412286c3e380791b4e028417082e30e8231d438580d507ba1322059c0b30a3a26ea059d0df016622f25d8c93716ae269c69e878310e636a44c385d319ee25425cec4a3094e14740594a5b890a105c52d4b8596d616e414f86d9095a3fdc86f838312a1277649b8921043627725b5c6d916af2dac4bd4b519fde252c111893696872b8c58644a1894204ac8ce4b37811211c2591cff10d812be614f8c2a95cf0eac2b74add882e0964083847f09dd2b0634c82e51a9920461f086410bcd1eae1c18487005e15f23c7c8d7009a23ba30aca8114ae117c35686a908de073407a840716fa1bb401687250f5620cc30a88110f1e023a408c0711e0e0dda30aca5708be11bc20387c706e218543c7808f00e201bc3e985e124fd1e3e52b846f080e37dc40886de885701bc93f8e9908560f9239dc50109ee24e4026892c8e0b365c43b45599516013453a44d5a1b214d2267c5211201091e14f81c2840313ec6d141c3949216e464b86d90db6133c10085590386356436384af003e2b9c12384fb11fe2be44a042479312242c4a6845f027e2c8c54641c38b72292464b86d90db6133c2ac8705095e007c5738b5103862a2c4d08993134e242c4af83f1129a3c5c2a0886510d6202c66186f90ad232ac619815700fa3fac49c41c38e0a2d442dc86d90db6133c5248559192e0804257801f15ce13d428385050e762644484895d14ce2bbc4cf912f129604fc0e18ac1048e13544a5912f116e23ac655846f18fe1e3c3468871137e1e24411c1a3055913563ec87e3149a1be44e5835715ba24da123c4d51296257445b88eb059e091c4df81a304aa01f423b87d91046282c1ed84de958316e436d8559027e252c8978219045e24dc4e5828b1685091e4a582d305aa242409f889711d61c24227878f1581070e484813f129644bc4ae88b7112e23ac28285070c8e0ca44df87690f1e2b0423b844f0fbe1f8c4fb86f903860d5c0e3c2d5048d070e10781c7038615a23c7c73f121204fc4a5912f116e225c47584bd00fa020404480d70f1e1a3c10c822309aa095412b893703b641d45ab478f8f7e1a346f181a5056a1e3c37d853b089e1c241f182d31fe51cee52486db099e16e42ac870516a2462c42f8a4d10ca330c36c8c97040212bc00f8ae7166e23dc49d8943027e32ac03e8b850e752d462dc8b508e772c84361822f0e752e1631e86bf170a0b3c12a869121dd2e16356886b0df20d5c1aa820d05162d244924b378db615642dc8a49192e1b6426782010a0a141c38284af003e2b9c25e8a8d06220b5c432885f10d2330c52687870df637c457c889f120223e41b8846f08ee31fc3468461055e36dc1564af994921b6c26785b9151a21ac37c88690df6217c52688651986202c16b83110db2156464b84af003e2b9c09f8c330a76) (q (ReplayFast.packedGroup 6 0x314c50388529933499496c89e6826b141c09a4c7781ea11da30aca570c2a3d7262fc04d0db931361108085048906f6344868d0379208e2558e04863b088c37386e518ea0c7441148d591aa11c239dc00b0e752a766df8a9c939f09744e74809846e20225c8c48917211b3659686cc941b097450648118a8a204237fc04d0dfd311e3298c76985b08cc6774c198cca3062608c54f19590f2602b80530a520f225f3c98709ee25ea381c4630e052f1e60889a69783271c4864bbd827e24225c8d05b238a12545aa80a511f12c66285909495b3117458c869a8ecb11fc3b2907e93eb117440141d1820a335c27181d1177927863b690488e77131c07689e08c770b9410d8ae883f707ec62683ab1941160e77d916689b701344af89a1133615140e5846b0db6269c00f9063132616a43dd8b4509b62b64928881289b7007c831804d03b2266a1dbc4b118bd07662c0804d230a20d40e586db076e12b425891ff1fc616a408d89a1134e242c26d829f03b224e4117863b10262f045e341d9809a268436d89a7097a1e3c2c09185106a07645c944db8b02072c02686db076e12c425691ff230a3f8c2d4811b1216269c44c84bd0f1e0e4c8ef8c4704920a44172886512721cec3bc8783160a0c547558ed8876f1b6c0268581230a12f457e8283053e0a7405991df076e1e3c4d088b91516311c48589390c861904435813f04360b9437c88091a720d6c0ae83c3862a339410743b78b02477c141863f21b2480486992310f35076614580a513421904321889910ca1e0c58285830e9e27d4134846503b10ed602686a3230a1b6c8a986070c7e174c37b83b512ea12b43d686a5100a0a0c14e89c9126247ec5409294876b1a8c36d9153009a461432386450c7e1bdc64c8fe3185a1a8c28086071bfe251424488350dee240c596813f12620a7411983b50786246c953907f17ce0fec1f584db04f60c246838b9105ce0ba405188cc876b181c1db83b50a7220043ff880b150215a45db89c902ae0b3c129891a993342ac4988b2d120530b6351863f009a1b6c2809153230a181c6ff89450c8e19146168c99100a27e417289c91a0e47dc434831b06de0ecc37d88cd027a14e264cc501053e08c4481863b18bb04fc3ff8534985b14043038dff128a0f0c48d829f0462240c31d8b2d0fce21c449884991f162b4a1e1cdff128a0b944e48d0710ca0c248fd8b05053a08cc62e411b809a1a8c7f186db230a454c41a863f0c92192c08d88050786241208dc04d0d463f8c1c9864b0c9218fc36d918522a620d44828c2d165a3b9c499811b0b1e2f060b78d10823714045008c1d10ea337408d43c3872614046168d231d82046c439880b160a2f0424c80a30e6d046e44988e31166140456983c310162c145e0849902361cda616c50110ca217c5828c1d149a12646a5858f15a6026c4998c2d02de4aea40ec99512b2406c4bb47ad895a1eea351c2470dee123c258801f103a1a8c2e087ac9893170414e8d96903b123c37b816f02fe12b436d804d14ee207446d8922903b013436d84ad16ae35c453b84ad0db6013440e87810f062a0443982e5188e1aac585921b0c0e446a40ec21b17d63c2c40e4a77926e2a3c47a890d0cee04fc70989c88f5b06543d68192938f0c5c49148db91e62cb448a473b9246269c17285da8cef1cec495448f8aa6271c31e86f70b82325c14e828320121b6c02680b30cbe19dc53b848f13d6167a247c04d02de236c27a848f15a1311e4918a8b1391123e42f8a4d0d82242c4be848f12712b4635486ad22da2a2c623913c91b7236c26f835f21bd236e07088da8cef170437b89c70cee32fa53bcc97053a40242e0804d12a1271e37b85c12012154c4f5859a91b7154c64c4445888a2b4237bc1cb0dee236c53b89c7217e147432f4a77809a31240e58d950dee368455686db003e29dc1068dab050649348c5886b0df23d2a53bc01f11b636540e586f71b4217040ca8283009a31245568b170db62f74926918b1a922a043518a7691b7013462481cb1b2a1bdc6d08aad162e1b6c46d4dab809a31240e58d950dee36845568b170b821b6c6d5819311b705bc5ee924d2316219443587830df2236c7ef8c4a9b57085c6ca816c9b43170414e8c2b003e365e7568b490f5b075c0b646f78db636546cb804d189249c4926918b10ca217c526919b0a82181c37b87ad1b4232e448a4da1949a330c81b85011a9d1bde47d88f711e61bdc47e4d97809a31245ee480993920b948be88089b2b091c0e54d8f853a325a628c3ab10810bfe08181db04a20bfa5ffc53918a22ffa6c6c2cb08aa06d26bec90b0a8e2b8c5b14d79997223fa6b8d14b22fa2432335c909126e24844b69161129519a6334866b00a1305e61584af073a0a7425184a70256305a6b6c5cd1ca6418a674d063053e33a26b2c3e1212d357e39a80c49aaf13ec4b14d539256118c4964d51862225026a6cf871229352658b8ddf124934fe4a6821d12451ce639c896e9a7b3a6c4bf4445895e16fc1d289c7088a3282688cb771fba289a686c50b1a81342e2a785788e0b1c146a04d09922a357c280804d124533ee80284c698db152c6364add95ba1aea00cc019018d336e2228528982713ec7ff4ac18a02026c5c84a2589ee304a2cec441025601421cfc17f0b7a154c1cf8299045e2d1c864439f8b7a) (ReplayFast.packedGroup 6 0x20d44e68297027e328c3f0844d09ea13f43d08db703eb163c0fa858a82371a9c08d8db10ab229d43038a8f1a960a2c46c8d9705ca086c4a8845f1b5612b444349518d4e2a3c6cb821b025220d477448d98d4e181c547855914ea046c6d88129106a1eec2568dab08be0a7c36c8d6f151621c46d448879b861a9c5478ea9110d207677086ac8c0f352c40e87bb1b2e1a9c2ac8a75027e2c3443486fb0c0d2076353855914ea046c6d884ad1b56352c09f8c031b2e08bc14d8b690c0f14d427d8dc28ab3156408d8db10252341c0e545598252072c026811b1b620ec4152c5d30f5a254208dc6a702362a3c1528a75009a2a2c5968d4a854b1a9c08d8a8f170e0e4c1528fa3160a21cc5858dc282372e1c353811b14ea316409f8d4a82371a9c152811b1b2e0a6c1178b87072604a441a804d15162c6c4c685a903b2406a152c50109ee156208dcb87023616a44c6829d0726122435388d90db236fc2158a8b04662c6a08dcb87072612241d88129106a1a9c15286070db22a2c40e85010236075453a42a5970e04a441a86a70db22a2c8c2901a821f13dc427884d10ae2a0458086fb0d5a07343e38463092a323c29a8df10fa6131c087807716fa0a948744b87825230da0f1c4631e4d04a635381e3254a04a45478b871516341453a8da910e22a0458682471b2d341635381e30d464a92594cb2910bd2e1e35381e315a31b64952466d841e0d620f1c6a702522a3c4e689b1109a29344ed8ad10cda2a2c7548b0f1a3e2c2c93386c3154236c427a8db703c607d40289027075a2e1a336c6a702522a3c4d88ad10cbe216437c88570df60a343028d0509ea1b4c1848d4b027e0d6429d820d089219b2682cc091a952b466a586a702522a3c6828db1021626c442c86f910ae1bec4268a4d051a2734619813f15a2348c5458ea9157a499c1ac86c303d636da691c65b13f534164d8884d149a213c3e38a810d4e2c3c545804d14ea13dc2318b7923161ab42638d9704620cd41678f3096f7348c6cb4ad1928e181c4a149cd8c2218344c64129825226d62a98fa88b3309dc2b6c5530b45124e2de9202879706042b68e3a8253197c0948db101620f2c5678d9687971a9c1e58b7925490f2e32f81291b6202c45d78d4b1b2e23642158233065e0a042cc84a7197212b46d5412982522ebc353865b151618f42808bcb10e22a0456841298d4e196c54584890c7a04a495289b50b5a3412094c1291b4107562318b7b092504a6353860502520a74952829916f2365a094c17f210e27342dd8ce3165604a4028865f03fa0c040ea83cb0d0d26d64da8dc58d360a5c6a549b5909a293488d86c0882726d42094c379316181c4ca48d98d4e0a8c2e986d915164a846d888d914ea1bdc2568c3711d1236646c82911a9523662e986a70546352c46c8dab095a1b643528a8b053a23a26e1c6d9151536fe2808d75009a2a2a3fdc2250ff536de6db898d0c261cda6dbc60f0c0e1c5a28ac515205d36c64bb860712e536ae4b4860712c936864ac860712a9365e75e89189a97241430389009a933e8434d4ba58246039257ac5330a6a10145d2407380e639aa1e2caf50c923d3a00dc3710b5a1a247408b6102ba056c6d686fd16fa101423b83c50116006a688c5b7008d332e3248a428a23144481d4ba7974e11bc6fb8ef0997f0e3c7d147e582ae2ba22d8c4af186d10ae47b86db129616c449e842b048e4aac48745b18db610ac47b87e5121e252c8f1813f161a21a443586fb0df234e465f84ad0a6a24fc28084f70b6132fe6c78cbe8fcb0a7c0e1842a8cff141c94245bf8b7e1112135c26b08e110ae33f842a8dc31ffc43286c50a6a0d1c356467f8cfe1b8449f86db12961b64474894c8dc319fc47b8925165a25340268703128119fe37085cd128a1f9414e90ab095a24ec00f893f07261b644a685011a221a441c185770c36251c67e8873183a19fc6658aae9a2312b449f894d0a02251449d83930dc22c6c55d8946963733f44398b05183a126458d8aae99df153c80646e18db21b8262cc4f718b23e92370c6e119de2534492893f165a23da370ccef127e1b6c4a58945129a10ac4a1853f110a231c4528ce5096223dc49d801f0a0216a41c9901b0dc2192c6888b05183a126456d809b02de289c48785d3053a30fa688c8651dce14044398db11cf133be2158cef1a0f12b46724cef8db6252c4a6842b11d312b43dd8d7111d133962e98c36885724f40e5894108be1b644a688f709f604fc5e78535121e2004661842a997f1b6455641bd82b606f475f4ca18a0a13e42d8c5b112991e9e21981eb0e2510ae22f846f06d6091c4a2842b12760dc44a1916b128e23dc09f85350ffa293467e8ca08857117c36d894b076222144638247128a10ac3ec8a5719861e8c3ff886519ba131429986ad0d52100421081cd148d10ae36d845f08de17441d8842b197e217c43487a30df613142998b3908420dde1bb87a708a132fe4a1894b08be11bc3e7c36b0d5218142a7857688571b6c4a5845f1eba11ac1d88885118e35843e78b9320523b9c5be873d060610ac3e387ff10e23a7c36c850f129910ae22f84c7098a10ac06a804907c91f3e49e845f10ca217c4348cc30f461bec7ae846f06e20dcc65f84c7098a01bc07692cf0a66035421084510f9e1d0a65fc4fb19431b644a64a078b5a))) (q (ReplayFast.packedGroup 6 0x556017907f02aa1a8c329929e82ab13940aa84b1076e0a7c0c1c37b012e12120aac04d005e264c4cd895f0b5205520b1c5d3251905560268141005e0a944be907f0db6269c49c815505060a7c485892320aa25340b1862124bd058e4d38993113222e44d08a8b0b15055602682170db6269c2e9890b003e0a2c943863b032d0506026802f053a174c1cf81cb20fe42ac485801f04924a1c491402f828205540b1802f009a060c10381911245081e14e8cee8323242c11b824917b9060e026829d1a6e33bc4858249124500be0aa804d134a058c4d38141005e0644103907f06da059c2a5857f133611fc1c4917312be248c2d58bcd059e0b6c0c1894c840f01344d3869b109e2a0464b8b270d5a05a416791ce8307058c0c8907f009a05544d38141005e08cc3b28183124506460aa804d134a269c0178f3483072dc44d2415582aa058e2db9234828301342b892350282269c0aac9e909d2059c10841418ae2055466281cb15da41fc2708167042e2d641c4801f0322060c02b82070282146a0aac04d005e269434d884d10aa213c540804d0ae2266c31c854d13421a9c29e89390aae226445c84bd0f1e1aa4356860f0c1a13cc83f896f0c46325c4a6822305be0a245be8755136606940b9816302a913ce54086a7009a18e435682cf19aa1a4401c803509e648443b2c16b0eca15fa31cc04d0ae200bc57989a50c72248c34d884f1502335456f4af386da072a31cc04d046e1a9c2b8802f06da072c64789a48ae3013449c802f0a962bcc4d285b30ae218e4647c92318c6269a2b8c9e90ae22982579c04d0a96173478f89a714920db42fc896e86db41fc272836c8c7301344d2854b005e269c34d884f150233541c34623809a269c4d28f2d191e2532108c5710c7215fa017c04d005e070e4918291121500be14181c302d243d412d802f0421070e141804d15e62694311847b0386072a579c04d0ae70a5c4854571882e0dac02684e312de15cc348854b0ae2072c4d28af31966248a579cedd04a60964141807d15e532ce02684e30ae6152c0e589a512de0dac11b8cb308ee295c42791d10d3532ce02684e312de022c48545738ae63c7a64bcd3718bd323e02689a71a6e2de44d24c3f89fa4b3a61bc543180708a43a649fd8d2208644fe4bf38d5a269a593cb2712992c663608b190d852f0e69e8901125e3d8c4b948d182de234258ccb1914952e1e1af857696f7242c4be86cd12710a161c78393050a266a31dc92302ae18ea5b4c42b05b63cf2508c6db134e25bc52b8a81206e2a34491842b1a6e26243568a111eb9221e03e8886964f315c4914add9fae24e2568d28905892a3e237836b14390cde19b90c894ef14946524a759c8a20323f8cab714ae1fc42b34a4792a20c2453d86b0943b16d46c24a1180fa0b3c44349f98d2a169c64d899a939b144438983291d391eae12b87ab04b5254692e861f09c23dea443c22f17e51eae34887aa85f7335c17d84ed19ae18e40b5888704b21a4446cc3830af9221e66b816b09da18e423f88868cb308c432c8cd709c61ad40b58add110f153c2be465984621e4c31c8637012a457432c8692903713e42258532841308248bd475f91fe022c4b146a583320b2a247c5c115ad04a60948283091e23d44518883126624bc08d829f121a162e172813f13f22724432886b0ef23b3c37c907d02b6412436f87688253123c49789330a8223d445188831186046c2e9858b12621a9425684b11256249c00f8129072624344e48c3f10c9162e353858b192d04a64938931126604fc62c892d0252136a247c48f0b4a1d7c25886a48ebf123c2d2892f0d4e249c2d489310d4a162e0e184ad14ed123e47a811b05060a7c486848f124e04fc35486b310ca21a41df87350df6031429a809b09ea287433b448f8db212c449c811b053e24344e4886b0df2217c52683b105ca23d44998d39091e388467e892b09ea3a44501448f86320c6c45188c3126624bc34a89310b5e123c40d892d06521c4c1f08a10825318fc80d411b9a96046c6d086a70b164a943af8dab21561a9c2c592a5023636843af8dab0db22a2c09f8887025213ec53a84f509623a42094c11b1b421a9c2c592a509621b645458535170e046c6d086a70b164a942e88129139a1ffc3fe8a81149a30c491b903d046a36dc5788b7a910f1a9c2c592a50ebe36ac08d8da10db22a2c6d88b2d21562a3a3afc11b1b421a9c2c592a50ebe12bc4438a8b025211ac0e58a750ba2300c27d813f1b2e14d45788bc30ff91d7e35388871516162c952812908d6072c53a845f106a36c42858c03027e1d7c6cb8535151e1ffc14d8d6e910f1a9c2c58ad08a1b118c28680a30929162e6a586a70b162a2c0268a75181213f4353858b1516013453a888702362c9c4e68297027e302434d84f910ae21646db86fb0df200fc29d8c0d148d221e17486ad10ca2aac6e2458b970e37144268a4d196e213c54089cd046a40f42c5460785d22f322acc39d1965046e2ac86a715160ec4094811b254a104c34b884d149a40f45c386a702364a942ac8a8b109a293465b83b10252104c41a88551402332c4278a81139a162e8148db68ab31a9c0268a75076204a408d92a5082620d459389cd0d2e213c0878a811b621ab41748d4b0d4e046c95283b10252104c34b88570df62ac442a8a01170e) (q (ReplayFast.packedGroup 6 0x22d400188b90dae2de445b423f80023852001c001116a0a4c0018a711869000e35e8001002e005445a8293187a22bc36e862d0d36213c42a877714022abc459854d0b9215e40ab8cb517062292000c23f0db2000c45786db116e22e400a801700022b6c5b788128003000445580130b4a16a44538c29053a018a11fc6d91172000c45780011156005400b88a1047e18fc45983b715b616a457c88a6876f1b6c45b88131502359c54688a4847f1b6c45b853f0b02005400b85931026280443a8c7f0d861b04215830909f622b40e5925112a222ca031ccbb1145000e00088ab113e1b6c45b85810022004c09f800311422c341488d5f10c9000e674829f047d000600088b90db214dc03188ad116a16ac2d388a7115e000c45b84630026005c7d184f703aa1f9c79b88a115020a0c3568047859e112a001c0010dae22e2000c53700c622b42318047002a004c00b850b09361fac3b88a0110ae2abc4598001116a169c457854d0c360eda000c017002a018c45684630026142c24d87eb14022abc3f387c715020114001800110f61b6c45b84c5098e146c35486ad0c261844077889a8a37018c45684630026005c285849b0fd6280436d88b7002a2abc3f387c7150221ec28d453780c622b423180150026005c27b849b0fce1fac3e38a0115b6163c2c888af0a7a151431e88b30c360f0a28dc0210d521ab426284c7039a10040778fe68787433c2fd43b79da22cfc4504063809a22e42808063160a2004612889e80c7013445c85010026005c24c4047802a004c00b85a500c622bc56d88190ee2011c456804d1172140424c4047808e22d42e888a7002e00542d28063115e2b6c40c87711f49018e02385c51169011e2c08695008e22b423185a513b23a1202fc22f02fe432414c8553168d01763e38e98808306bc06d83ed007500fe029805515a2337a01ec6db130900963e283e4804719dc56140098042002400889e680430f0c473857b0a6e235c0e5878f11760edc469803d007e008c0208021004a233402f80630a3635dc7ff85471002238c3db8b2d0622230c46390ab0466232c02e8abb0b521c5a29bc8bb0ae223ac1db88d3007a00fc0118041004200942bd88cd0786239c02f8063097a118c28d8bff0a6e230c40087ff18b2330c54088cb2156233c3568f9f0efe0b3c44388be876f0f0c47383b70db623aa1dbc3c311ce160c14f88bf05060b9486283b68b070f0c47385830b17174c53e45838af60f0c47388cf0396235c6f888010ffe1b6c6618a8111d63d7454686ad161a01f446382cf117e08c47df457b8786239c2bd8247117d15ee2b888eb1be22dbc3ff457187861b6c473454780be018c28d8d3315a514ae17d8ecc8897173c0b482530d222d021e1c44b07861a6a28dc4f70a021e3a279cab90189136e14c85cf19dd112e14b88ba88132fb486443c390ae1bec6f843b785ca4b4a16dc37b09010a1e4d3915320d90a162a88f0884933d9429a41418d5a1aa417486110e1d00be01786db028225bc37f87391afa1eec4914141805e1eec0178923049205046eb42499216092449c821b0db6269c01782e5052204fc14289a1113222e44778989076e0b6c5f9881d15d2021c434886b06260c5437c835b0e2a12141078d6506d61da43b587130e12112c3068408850b1b6c4d385d3113222e4142898912160a1c16d813f124601fc148824905ca2c3440e893910be21ac55683130d9a086c37c897d15d20d6c53e8715041e18943b4876d02b63bf46d38adc876f01f416dc6db134e242c1438923049244ac49c42878ba600bc3d68af116f50a160a0802f090600bc0a087bb1c7207661fb84dc805f0a1c23584b1168a242c4af81d90b820b6c49186db0492269c49c802f0d9a050435186b118f60a1427a816f1a250b6e12381d8847f173467741d9850e242c0ec8923049208fa0ecc6db050e11ac5a284b112be242c09f899b134e31644c485d305b608bc1038845050e12c44af89930b520a7c2358b45134207642c142db8ba60a1c258801f053e4a1c2358b4512be242c09f899b18b226240a084ad1272136c82a894d0eae25442958aa2850f25bc14384af0db62b544858d7d1246091c0e58b7b1ab2309450887fe850f0a1c16d88650db6151a16dc95f10ba0edc893428792be0a1c491895f003e3654491829f12de262439c86db0ba6091c4cd89e3132627cc2d4853f198632544328a4e850f248c4b78baf045e266c0e589890e721b6c14382cf17e6219466189f313fe42644c9428792460a7c52e8c0f132508fe4cd890b12722264477846b095a12c45a2895f05b61ff43cc87750e6208fc2599126847f24e44858287046e22e4477813f1ed61c5479f823f0bb60d6c18983c285b70e4c052828713b62c045f58b95257221f45f4402f876e24e42358b45095a0b6c4af82370b9a0b942ed8315121624e4366802f050e086c3538237113223bc25a899b09e6274403e8ecc89e70e4c14387750ef6276c5808ab11db201fc7b544b58a960e0c50e857b0c0a055c40443b7876e24e44b782370bf10ede353896f05b612d457381cb0e7235f21b6c56f14a60b7e1b1867306ba165216dc6a7096212bc4b78ad51af9084645a8895138106461c98b1a82ab01344564141809a050449c81550396091c02689230db6269c69b8d3f12de242c045828716d1) (ReplayFast.packedGroup 6 0x96c089457593d215d448b801f048e153c6b645758aea258c36d8d79130d15d64f489530b9a1b6c4c386bd11fe15d414e88e314fa245c4b88d5905ca364c1848d5104662aec4c18d3b032226022bac9e9003e1b6c4c38575122e1eac831457591fe24b41458a4b043615d44b884ad1caa2c324f4c6db130e27a448b89f1125a44ac03e8e6d0ebd27c64f4891711fe1b6c4c390ab1972258a4f4c8ff0b9a1b6c4c386bd053e30a42258d59059e279e09f8c40917b015c029852885fb041417e82548cbb151c51f8176892f1a345118b01092d12866f68ca5147216ec32e84a0902b068c0cf881490c3218445e49e39462151a4ecc309161126ee4dd83e493a30c0c11f45238a463fb24e6c67316cd272e35d81e119ad270e62490ab003d133e4bf84cf125d122e8c8848a91b7236c48649c189d618cc1c29276937f13d427d8bf1130926ee3df8570917f0e2c45f49b38c7a294a4a8c54d0bf523be6d48c211e1519e636c80b2891f19e424747ab82d2402414f8c8108fa1eaa475c4bd12f62f9c8cf8fa30cb6239e1c790f291c70a64677457d85fe15f2470cb330cbe3a5402848dd9a9e248a46bcc251201231e09f8297154e1a7a001c1690532000c80848bf8c5e15fa357c899112218fc44946358b4a1aba0efc05301c2077c31a82310bea04b426f83670d2518d60ef80e1117e138c71e84d921fa0fac463909b0c6a1aea45fc1df117e0384029804d18be235c46e84f503a623844388a81119e2d5a470c04d005e482c1da86c091bb014c07081df18be235c026802f117e136426f8cbd09ca0d9c65a80b716ae046c467885f028604bc1849233153218f42dc884091af451465e90ac83bf26ec1fb85551c7a41fc0d7918d03be3c12469cb75119f046c35448cb934a264c18f899a917f22fc30d88c393ca3dec0d7907e917f0e0c2a788c3117e038402985f50462232c46392389197344453048c780a641fc0da8e3d090e3c141f5909b1755230e0708053118641fc91c8e3d0706121c1f583f7007606d40818f0491870e0c2e6913e917f04b4070923914be344489f48bb84fa09ec0b78e1a9173018c3a648b78c1e183411f48b592f2475c27b804d130922ce09e813711633f4c11f48af9dce40a411f449784c6125a456d16b133d00960168024915709441278196915316443a148a7826e02b2452c2e32531228e48a8463122d22866878966913f15e411f489b8a6e08fa443c915122e40cc488414192f644ac48a4001800227c2010c02102810846010821090fb00847f3401b8002008400d487b8002008457a4875800200844e6485d804200045d3431d8002008418e4815804200046b247a7804200043d348098042000464c473b8002008439d46158002008430a41c78042071a1c8c00100420e423f5c00100422c8a3dec00100423bba3dbc0212199029e0008021014d03ce010800101e502a6000802101510a2601082888eb300843ac4159804205623c7c0011afd1dfe0108da48ef700048384765800228ba3abc00113651d5601080011bb11ce60008de48e2f000478047138002008492d470f80420004935470d804200045a6470b800200846bd470980023bf2194c00100420ca2065c0210002032a37fc0211d911bbe010908c8ddb00040108d6285df008417746eb804200047fe46e7800200843de46e58002369a030c00100c11b7e000802111c1044e000811280d70084035463b8042237231cc0211d7518960008de28c4700046d645f9800237a22edc02100022a722e7c001004237422d1c0210002374a2cac001004227022c9c001004235a2003c001000d164600086ea8b0b00043724583800200846cc457b80021b9a2bcc0010dbd15c60008021137d151e000802118e914de01080010e2513ce00080210ddd129e00080210e19012e00080210095126601086ec87a30084387402d804200b21dbc0210e15096e0108708847f00845be41bf800235ca0c5c0211385061e60f916682ab16a4481411d80420004583850b1f9e1b1467e8c310a221bbc3e2811d1606394459187e6823b0084000853f0a1616144de83e519821314309877310d2496a061c987132225b422f8a671029018e8df8948808b168c628818b030e096a021c5d507a1005e4a4893f15b224f200acba5094d004e01080010f12088c4e5884b0642362c193811d086635a4025807900ea1d9c3e98ce1056a06fc6fd4011855a0ad40778e1c8003000445a889f052e0052000c0011602018c00988aa80031cc400088a30022227a009c013002e12647c0850102a900460088013189d000600088b10186010c454873100262ee444f4043808642ac453404380861b6445c40438042018c455800111621b6c45b80450086004c43d80170a0212643f38b05150220044398d9d179608fc457824719ba2284760870905ca20dc5db864c847f1b6c45b8001116229245b788a082ab055445c40c3848e2282031c6db00c612b444f88b711520004458824719722282031c8b7000222c400986d9048e22e44508d8f00c500560088013027e13ca001c62f1a5d000600088b50006228400a8013002e0edc61e88af047e21344ed80c31146016c452851b8a9e322224dc4ab1cad030e00088b5002e005461e88af047e215c558800311420044009909900fa030c44f43b7916a0a5c44f40038002)))) (q (q (ReplayFast.packedGroup 6 0x330c37d8a2b023b14d409f8614808f11ac0238d37007a047411c802e808f0474023802f08d610ac70f8871032608ec27d803d03961a8c2a885be8477216c0174193823a00bc62b8865198611ac70f8871046e0774425846d1ff50476023846b005e04740e586a30aa216fc12388da823b00f4017811d09f623cc4868ac918490476017803d008e175c1238a55053e12bc22f846b17a604746d4887310e22c146b7853f1785047622f8883125e24ac37f811c808f00bc235819304d600f427d823b11ea243409f829f008e3102135c4450396292446d423b89f636a4438887715021bec3568c25059e23cc14f844a832700bc2358193088a00f411cc237161a2ca45fa4193846e00bc5868cb917ea217c7ab88fc81871b6c05940b981fe050a059c9090db202cc05c8247124225b4247803d0d8e331a05cc0b312da030c4bd81cb0db21b1c01e845f04d626444d38193017200c4569809b178e0c2436c89a7053a09ec119912e818702cc0e586d90d8e25b401e845f01862f3c48440c3818612bc2e8892115e214ba05cc8770df621cc059896d0a6a02e448441938fce2c1452b88730fd611c20c6c8710f8e21cc661847101da131a0b6c511186215c2061c0b312da1b64335803d08be064c1358a6712ba26444d388971212007c0618921011611cc3ec87df0fc6288c4fb86f9189226640b6871d0a7e16a410c821f0442055c0ae823b047206340b78adb0b1a192c2c283910ed604cc18d820f06a1063614e8279031a0c247ca40c383262ebc0c9829b0166030c8aa4679977a14d2061c66b12ba02cc4cc826b132216a429f8157018519ae0c980b304d610d60e58fab0ded064e36c8b1f0166064c69b82470cd5064e49b86d90166072c01e826b12da299c1ee89a682db02cc4b6826b132226640e5853f007a117c74340b3832612b436c816d0165064e5b5816d82da341c4bd416d886a2664135899119ca12c44ae85a90db2269c28084892306007c484813f0ba605b40b787ed1c2220620b6c29d03ae064c0b68a2716ee0c2456045cb865208fa21ac26b048e270c21a45b18f6a167e29b9272886b1b6433c84ad16ad09ae135897b086a1b644d3911d16ae167c4cc91830b6208cc55d899f053a2c6a2d8c26b0db22d5c48485c5223a269c215912f1a8221e437c88e304e1167e5de86d904d62d5c88e89a70a9632d42158bef1a8112d62a591ba85bf152c56b82df0add123e36c89a7091e25b2135c5c50db2242425a852f053a29f44b681cb007a1b1c22f8c25179e20044908cc304d514be36c8679095a072c58f44b58db229245738679095a19ac69b8b1e888b172c0e5854b088910d621a85cb0b6210d42578678886b2dac14e86d9086a24244bd87f912da44745248ef71241123e69b9243085510d64cc897b0db2269c5de84350962072c4b6852f10021ff46618a4d17f238841b588ac886b30e45b543b58a9e2e1a180c62f2425081e07d8ba483bb02d436c8d5882c70214046889e816b013401780b50856077433b85d302c6091c6848b6f0f0221c468a91d902de18f463d904b076a26f20b1c1dd0cee02d421581631a122dbc3cd88d116d9058e0e581dd016a10ac27a829f24ae058c00f907f20c61ac4026802f137a046c1da8eb083bb013401780b508560c442e981dd03963eac0bf86a3040e334416f859e83bb0a7402685d3005e02d4215831105ae42ac00f830103ba1554215804d005e13d4349822f14da0fdc68480c91a8618f46d941dd8ba642ac00f804d005e26f4103843522323e644388a811c3e2edc0ee4435853a174c2478b48840f26f4026802f040e44642a586a2840f174c026802f1f3221c470f925103bb3424103911a816b01340178d3703be27c44de84b5046632d40ee865f016a0a7421a40b59a6e077c05a41dd9a6e12d44f88d37196a08cc4de81df009a00bc27a85d3053a42ac826801f03ba3ebc595843584f60c2454c854f10be2e4c88d41dd89be48e421a81dc896b01340178d3713e219dc4f491190b72091c684821b096a1a8a4f4c04d005e19dc18b8d3713e226f47cc887124a2446c28d89e893e3077c27a92830cae4a7a4f4c677062e2344684914111f926f64bb88d18a0213dc017804d007922be8ca863a8feb0e9c67547ef89da2ad23d5c3110de11d261e8876e8e271cb42a341d78326075c0ca46cd85ce3034630457581f630b201ec575122e00f44b186db0ba61b644c3802f05ca2c34434886b0df61be447f813f1a72292c14e8a7d1ab214d22bac03d12c61eb401e896324ae254c2ba897f12e21b6c36c8247130e00bc6ac898111fe04fc36685a90726368c29a892d0856200460e88d115b504d6174825a807b23fc09a803d130d04d636c87ab122e04d41238980826b1eac48b813512a62a942578d5908d61d2414f857512fe14fc6b78c5c826b1eac48b857512fe223436c8247005e260429f89df0b5226f4309813510021ffc3fe8c1d150229341e288af0e2640f4361864b0a6d04d64ef86130b5214fc4de813f06e204d46128e0b0fde11dc0408089047e15e429b83190c9605c482f86c28fdf1f646618a4d10ca1c3c3898c9c8f57022c2ba897f0d2a1eac4a98cab16861fba01ec69500791eae34a87ab0fdf00f44c347ab81162d0c5b2847112e21a3461582830fe9173614e87ee8aeb15d436c802e8227) (q (ReplayFast.packedGroup 6 0x237e8648916840f08cc56882070599234623287d2808306c40d7804120a60142456c03d130a21f614b88fe90db14fc1e2880890330c542b84805a0860894132444b840e0b12076c2d1043a0a8c01e8985052620144c48d51021a31fc6a08aa101da0d541a98f770f4e1c7c0f2884f0eee1e2412185db182a04f409f8e1683cb00f459f898481db0b4410e879d0f361de43c48243055a30540f8811900de03b4225410d85a20874149887310e221e43bc87890df2090c1568c1506aa2e7c1a980f103ca04340378aa8900b00f44c282930d36213c70f87f98dae261a3f6c769041d1ca60e98cda8ab700f434d898484d300f44c289b1109e2a04797803d130a26c442689db109e2a04174828d0392155c446823f0e52156c346845d08c2188c0a2826504d23c2c1848315131202b44678c0909ea31a22adc03d130a22340e482e9076e26c4426884f14ae0b9448b82d7128208c416781570ab611cc8ed89168ab7156c000874c8fd72dcc4d847cf874a12a23dac96d16f225aa3d6c86510be1e0c52686c511bd10fe21f83f88e3b13d491f8d588e2309dc5a3432b80960caa37bcc0911e9178642787c715021aa42f0810e885316f4664409f8dee24c404f89270aaa10a449785c907063642214c129126a16ac629884f150204a449a86d7126e45948d98c89158d027e37b8931095615542ea804d1aa624ac47a892d0e2221345808f81013e1b5c495884d16023e8c4278a810cee0ec449b84290d5224bc3028c828e2304a449a8b5d179224344d7892e8def19942a886f70b8631e237bc55111ea04a425c8129126a16f436b8b3304ea0a5c49b80510d36348c4278b5f12491b861c189fc8d8f14fc56d81f50cb910a642787c71502220c49b86a9098a1844214810e825323d436381290cee1b6c1238937121a0b944f3412982521b6449c41298d7a1b1c2e088f50db6091c49b890d008e0b9409f8929095a23a4094854b03f6280c62041298db624dc02389290d8e0a9414281288d8f1b1c36d89370dee23d409f86e10db624dc3638677125614d440087ff160a2a045c8925723651b8636d89370d8e1b840ee86f7895a1b6421a8afd053e2432370c6e10dee24aa37fc6d908691bde36388f5027e1b6c49b8c4105ca1eb448646e191ea04fc36d89370d8e24c42448d53188214d40268ac705ca1ff449c890d149a4184920907f148d1b1e49480470db624da358c2e30e2119ae11789ee8baf1cfc11d45d1874a28f22dfc283201a42a20bac175062609922ccc8590df221344ed831502220d52298c44f0a62071c1aa458d80961dba297c3df0989133e2d3901f174631ca25ac6c105ca12d431f89e7120512d617290d9188112be09e8c4088db08d43228994886b00bc1728237008e33941d6843509ea07744f584a2886b4294172802f1616279c47a43ad839623ec4948d5711c90d465858c2511e90a6e2bd87c0847300043e6406d80da099a0c9c72b09f213f42b880ad1d5d0476267897281df0eb42cc84a8808f1b64023802f047200f4077829b023a08dc27d81930d8a1b0461885110c7a0d443ff85351b9e0d1c2a386ad0e46045a1a8c4fb08be2a043e38d6f0d52233c262853d2049047614d845f0b8a04744388c0b0a7a35ba08ec23709f6368c2158c310a22047416786ad10d2045c37d871f1b9e14da08ec233181d045e22f886510be21a466187a30df611c42638c251cca01bc04740ef805e08e401e84fb1b46117c0238351022e03bc27d8da3085622041c6887110ee1bec08e438d84661b0455d8804822f0d440178239007a13ec08b88811232246c23690291e5e3b9c12d802f09f60e3421a848f8c9205b2236d15710d1045e0178239007a13ec6d1811686a300bc11c803d09f6368c21a8511022e0d442c0802f047200f427d845f123223cc61287ff0ffa2a045c986ec886b00bc27d887110ee2a0437d8b0d222d0e3601784fb0d8223c443b82e522ad0d462dc8047005e08e401e84fb1b4610ac11984b48473011c017846b039634dc2158ea1136610d208bc4fb08be03be58682e510be23c452687a31862144426284c7085a15c439f823b1701011e2358047007a34dc21581cb005e091c1c691e523c60c44432885f10d621b43bc87870df235c42ed8c4a808f03bc4398cc310e2117c023846f0b8a2a043e740ef805e13ec22f804701de045c237836b22d648da08bc04701de00bc27d845f0b6a1b0431e8d87071e045c3028a8e822f00bc27d8c310d821b1422f86a91982324442f842d0f46131c08b85710e7e08e44258471047701bc07680d4847318f4628892a81df00bc27d845f0fb2330c3d188650d521ab40e684c701de1814262840107b61b143608c31022e18f42ee842d12a21cda023c04708d60d4401e8d37047610ac43586f908da08e44978c33120111b669b842b124e30cc47c4239805e011c1a8803d047621a437d885f0f0e2194661846b1a6e2ab4215823906e2373c590832508de11dc346846105ae0abc15680ed03e2112e06b84458e7e15c21a8c239005e13ec90b826b13e6295c66186e084d736a4493423990e22a0411d8239007908ee23586ad039634dc12391e2847300bc4388a81119e176435686a9039a1f1c22f84fb098a131c20080ef0472223c43e4239805e13ec43b86fb10e6330c4f98c2511f1064e439887110ee) (ReplayFast.packedGroup 6 0x2f8c43887ff0d82461426a802f1726217c4348a4d0df633f46128902871b41cc02c85cd005e00f427d85c508d20164608829d14fa0e34586885f149a12d21c6c91b071a28cc443446988d22ebc4e180588de708cc4f7465d8db20b6a2cbd1f312cd016636d82330ba6016405980471a6e447c4b28889007a1b644b3802f1aae165c79786ad1dce0ba412d85b50b13162443b45b58a1e05b22cbc8690b131bec954448f827e23ea234c2330a9616d48dd434f8d260d8422d431d8856252216dc02f1349098e1ef889e83cb150442b86fb109e209441c83b7103618241ef86510bcd024634d88590df2215c37d884d149a213c3c4800d02ba056c04881e5155a29e44a68c9b12720b4460a89a11a3a034c18e881b0e1502464268a4d01221d3429f899b231e29e2048c8590df22134526884f0eee117c37284670eda16142c8872504c625341689049048604fc09e809084c713ec53c86c1091e463a0f2c84d149a155c0bf85bd073e13ec360863d2565078666b82da838b0a4c7884161842e0782091c2cf21360d6c1fd813d047d03b612d8596807b048c07686bd007a1b72091c0ed0246245c0f2884d13b6058468a892d069e250411988450de505de31d822111a1058637985d9007a26140e2898102c203b4091891703ca2134526903d196e08d442b86fb109e1ddc55b86a7111a05dc585865d0b4e14fc149821f02b6410c8448e651d02101c3bf4177807a26140e2898102c2169c0768123122e07944268a4d207a32dc11a8571109e0a4c2808177000a3afc0de846882ef03b4280803d130a07144c081610b4e14fc091891703ca2134526903d196e08d42a38a3f0ae214dc42c86f913b62154500884f0eee2adc149888d0ea21d7c45286c3047e16240bb926f04361ba413180790b251d7e091891703ca213452680ed038a260465b8235207a0c5c32e47518526422411085848de700f44c281c5130205842d380ed0246245c0f2884d149a40f465b82350ae21d8442a8a01109e209455b834f0d7a260c67e8627178a07b43794161807a26140768123122e07944268a4d207a07144c08cb7046a151c51f85710f7e14dc37e885715622154500884f104a0a4c1a7894112fe05843618a4b062e41cc4c1854511fe04fc3968bc50b56254c00e854f10861d7c063472d82ee052c5d0416181da25fc3fc8501007a2614091891703ca2134526903d038a260465b82350a8e1cb429b87690ea2216437c89db109e1ddc1a7894105261afc31f89830a9a32d4496821b1a2a1ba45cf8173041e05841ac8245027e39723fcc1c51302048c48b81e5109a29341a7894101da1b143608cfd0612292c31e8983046618742a685fd1df20104163909b0fd3172469641c581da0714525834f12821c3e2a98cb4838b00f44c280ed0246245c0f2884d149a40f442c86f910ae1bec5588293111a229456986c50d8625c427a88ff027e34e41ac82e10f4e08fc0e2803d12c61b365dc809b118107166528953089e14ea091c03d130a23fc14b8a6f11fe04fc01e8985052e03b44468a4d038a0c6409189870d36213c42b885915021bec37c86cd0e1e14d2091ca4d038a0c241a78941152a0bd40768a4b04620a6412a827b05ba048c7f241c581da40f447f86c5038a1b0a387c70f166a1aa20e2c13f007a261414b869b10b21be41ac835503d61e9c0e287ec80db01c403647a196a632a42308592869f00f44c2887d0f4101861888061069e1cfc12d81bb1c491e8601e898501da1a6c4268a4d1a8231fc42c86f9208a0c4447f813f17b60d6416987a080272a841118013000a164a3d0c1eb0e471e9c3f641799a6230ca076c0ed11e2261c456803d130a05e448b869b109e2a045468c89128103b6076854f12fd156e09f8c090a7613d43d0426984460c2c427884d10b21e244ed86f900b60ab4157835506a606ec03a88b281db23c40768963007a261447f8bd510b21be442b86fb109e2a0452b8ab7027e0a5c2ab8989111a261c81486cd151a1ab461286a9119e250427a855b0caa00b485c87d1125a092413483710b5a375228bc4250a2d156e30887f881db23c44c388ad08d600f44c28179111a03b44c085a70a7e156c427885510ae2a045008ab10df62e4c35486ad1dce184417483b7047e00b439187e90fa223fc09f87e1012614ec1248425077207d43278ae081db23c44c38179131203b449688ad122e00f44c2855711fe1a6c427885915021be461989411662233a4f3c5791dfd26f659c837491b3153c46c49af85360f8a493c6b5124d254635d892795f606bc66b417982f2261c478c6d713111fde110857a82f300f40bc40f181e2090a379c9830a8a262428289830c7e1b0c6dd85ed0de644b40f983e30f7e01aa28bc517094e1fda46fc60d188915b608f85368ab700f44c288ad0d310ea614680a107521a7a034c069217206c451b443b8a0e213452689db064e1c320bcc985115a318a076c1791f3622f421d817f01da250411982810256167485e856c81db10ec07688de88771b440bcc17f11e2250432d86d72096261c4bf88ad05ae156c4278a81176e3c5c4c1860502f23f0421d8c1891e3196c85c48e582660284060475386160b4410d884f109a1ddc3c489db1b7a2eec5fe8243029a0abc04281151152035a176c2e5004e04e41768d1b2092087c3b5875302c1))) (q (q (ReplayFast.packedGroup 6 0x2cc06d811d0db200bc0518129162e35c405c84ad139e10d462540b981b6005421581dd0172236a051c02f01b6005405991e30856339485584ad03ba04c4440891b11e6244448a88dd062204fc584839310e221dc62c868d08ca2f5c54087890df6028c73d8e2b055e36744584131802a02e4215411d8db602cc00a842b0d2a072c01e82010cb90426026803c81b70054215824701b6072c01e86db0166011c47d82d7027e1b6462084fb005d0406678839d1fea28a206dc6db053e162c00a842b01661b6401781dd01b62d7c43840db802a350421540c38bd220542f340b99a82387c438405982362f8a00ac6950cba030c0808871150200545868108802b036c92b8059023a005408d80b924c1036e023805902520c5c35e801501721d1c69b80db00b2291208ecb150201042602c80db11b5040605c805901b600540ee923681b7042405c80db0202005436d80b3023612b402c81290f761b648ef802f138e48ca084c1010db602cc25680b90dfd040669b803d01b6005402c81290db61b64059802f02362f7a07fc76703d9036e06d80b900b21a5436d8ce90166011c48982e5075a197206dc4ad07061214417854f1912025a05cc2470db6036c36c8c17017217042568059054a152c46281fb070620ea06dc0b9002a036c0ef86a30706152c13a89c481b703fc36d801500b204a4059811b0d5221a437d886503ba036c451891518b623ca06dc21b160a00f408e8a2d160a036a07fc03d0172016409485c1002a152c46286d9087e00bc07f816f1ae2236c10d88ee81ff273482540db88c614843a78541120902e605c8047018502e60618247122634dc01e805902521a54586885f149a36a432e40b58aa206c47d885ef1c65005636c86db0166011c00a8d3700b204a40178d570b122c2a00ac0ff016a21142aa82c301b618041af80151fa238da00ac0ff108a0b0c2aa80db0c020d7c1f683db118608c4064845b007a005405c863d09e21b540178d590992401436040db9a5202e407f80db0cad03fe05c8673016a211407f8109028212142438101026105061bf8155007504c625888c3016600540ee8059016e211405c863d016a11e427883ed0f62110c1d78665005e04c414e410981fe0502080c6b919ae06bc16440ff816a02e400a80590202041407f8f7b016e075a080c0b5017204041af85f71fa2121a080c0b90caa005402c80b5017215540c780b70c02064442282b9236e18f401785271ab20404084813182622b32080c47902021ec4097844300a1063e05a80b90aaa18040c88015090604040c781d783ae0a76293812f0cad075e25b8668831f005402c80b6802b016400a84ad0539005600a803b031e05064228231012d00560a084ad002a120442281558d220d7c8c64015816a12b40a0801505ee06bc01c89e509e100560d782c505921a448c689e506c600520a0c4ad017202d42f89003059234a401a8fd111d902e602c8155035e211434880b9095a05040eb803b053b218441741d7883630020a0c5fb13720fb4417803a8173055442282c30d2202d40c881b1035e016405c85fb13720fb41f9803b00a202dc36c8527025e040407f84868173211414e835d02aa06c40a08051058602d40c88059056e121c05b80b903ad0ade42281550362050402882c3016a06440d7805908360adc01d429d82aa06c40a080510be6181442282c3057202d40c881af00b21ec41bf803b0db602cc14e82b7820202dc0ebc1d7025d0a7605b829d09061b6407f8527025d0a7623e81dd021204c473b4141828218140aa81af016a0164094829d06ba110424386d319ae00bc05981dd185d0a760aa85f303220ada0a0c6db02aa17cc4228231016a064402c80b300fa181401e8129056e0a740a042b78db219f42938446853b0e3c22086d3005e1d6c68c41d9890220ec20d840d0bf5075e36c8526832306c40d781df20fe014477582c3108905567b3884502aa02d41188e6882ab05540c8841b081a17fa0c8c0b502aa3f4401d86b7016a00ec3488d2709e205569228486816b02d415f8844816b02d402c88450aaa0af40c8833f02aa180c1b183f3215a3e1429641918db606420cbc3db08d213120c8c845057a155405a80590166064430186010c7a05543028335005e2c5458c4191908a0af42aa8d67016a00f418483f31f0a016401780b3054607746b886c50f5a21dc35486fb0c0a17f446d863d145a0bac26a418f895a296a0aac6691e9902d60ef804d00b23d340c781d880b308cc422838d0db602cc026802f00b2077c11990ab053a41342e283090ba629f400f80b503ae2cac54c885f0ffa055483f8a2d2482085c8b681971726059c0c8895482ab1714184805921560a741c685d314fa0134017823303be413400f81d716562a643fe88070d261b6c05980b5083e14f425e846b1dd6037c15b854f069e046c8e781570b9a05540c8897282ab159435081548323262c0c8898c8d4315942b483bb171517367f1895512b247f450c856883af09dc7d781d7247517165df829d071a08cc02c869303be09ec2fa83650d423eba1c6c233071a0cc414e8bbf04f639342fa8ba5006a03ec5cc44d589f6118c7e788770ee6131426386fb10e61cd43be887f0a6a14cc0758d6b07fa12d639e823e88d3118c516438d81860e340178469007a393427d802f0236) (ReplayFast.packedGroup 6 0x24c58b8f411b92225c4a58991133224dc8a6892105a2169c29f869919b2213c426815b0f121f4c4ed86e5055a05d488840938126075c36b814901c6057c026803d016a0a744278ab7150208b42d38aeb0a7e216437c884d13b619544a58937229a088c14682650fa605d40b986e50eda03a45de901f0cd9024e0eb86d70292038c0af804d007a02d414e884f156e2a0411685a715d6215c37d86a90d5a184c3088a8d05d2096c3e58093127a117c0fd861503eb04fc124409383ae1b5c0a480e302be013401e80b5053a213c55b8a81045a169c57586a90c221ab4174861309321c9412d87cb158e0a34546853f10ae1bec5588855140208dc23588f70fc204fc0498ca109fa092429d83b903ea15c214ecbc923d502d64c88943016a2a320afc5d904c2057a100c2971205057e026803d02be225c4a589911332248410e82d10b4e14fc1498a050d32213c42c8ab70eee1e243e986f921122e0c22f846702b61b942bc87630eda1c7c8e39049027e3a220afd1e9109e2f545bc88f281c700540a486d703ae013401e89a3131e057c8ee8a7f0f3608040a080e31291080600a91dd0d5a21943bc891f132e14fc44a89351e82086c1eb874f02b6057410086e5027a27820a0c6552172050451b415f802a1b5c4d18d6712922a3443586f902be09861178844839712d406a414980ca30641b1842880d300544d18949036a319c54640658c4201a40a4867b0bde31ec0328a14815702ac2c8872e829300542aa80690c0a1b5c0eb865501d2072c13089a3129624245ea8cad0291098600a81d70dae1814034865501d215543548865155608544a48cad01c5091e60488f68397005432a83090da613d436b86050396195436984f503ae2f8c3ff884f03fe302446b8bc9120507fe00a928e81d30054026803d01d20c2436984f521d645345f18c090f362524619893481d3077c07485a1109e213442b88591502276c55886f90d5221fc4a58991133224dc5de8b51099e169c29f817304462e241238c728293213c42c8a810df23c5c8c040e9802a268c4a490c7120d02d64328aab04e901a6694860503ae19540ff814913f601a433d80e9053a154405a40e9829219ec32a8d2900d227ec0ff80e90c0a1b5c0eb8991126e155413080b51331098644b84890546013401e820719122482123c7d308ce279a103c28d0b4e1a644278ab7210614fc2b288590df221344ed87c70436056c0ae87d302ea119c37285850e821db41db820f24de0ffc5cb819301aa13220a4c55503fe34a407486050dae075c026803d040e091c14e8897132225ec5f38937133243e4231828d0a7e169c5e48c731f9a213442b88590292089c58086fb0df215e47c08b3904c2133c11f429d96e609d64d8892f179224c2123c1ff0c0a1b5c0eb8655009a00f42ec823321720cc41e484f50cf6091c14086a910ca2c14555869b050609ec04d8d5b04e90a0636b813084eb25cc5e48b1c848f0cc4119859d088209ec02882831a563c8c098420783fe181436b8655009a00f433d859b071e081c7c286d309ea3eac1238d1712f61fac49542478fce1dc454088570d520a82103c655009a19ec2cd838f03fe181436b81d7007a11041d190b9040a25ec4ae8fa30ee2215c6298990840b1aa44328203955616820ffc015054634a407486050dae075c32a804d007a17644d1898f0d52219442f886910d61de458287a30df61be410181ff0a7a14fc4cb820512f222d40da84c7040e16ec4ad8e031b3a3332103c0150caa22d45fd8978840b00540eb898f0caa1b5c69489a30c0a1aa4432877910d61be410181ff0a7e265c29e89fb0cf602d605a8b3300a1080e00a80e9009a00f4231897900d2359c100c015126a119c22f868d112a477448f8f4109661e3c0ad815d027e1b944f04069a17201a42ba8a3683ff005436b89a30c0a322c10c884483f716b485941ef8c22043a053c543014d077e00a90a9040a24d20ebc1d703bb17246c841d78caa186c2a689b683a72a3447b41b5802a013401e897908c622d426240e3802a247c36b86551346241c071813f09ea39ba071c0150da642e4071418986f60da202bc331046601340c4805300ae0a040ff82c5059a03ec07240578312015c88f8331009a081c0ff8203180a42e414184f5036a234c71a41b5802a447c0c4804d00ae0cc41038203217213d44d192a5171a241a0c4c233009a0cc40c485f5036a112a0c4c2330662447c13d82990502077c0c48ea303ba074c51b872903ae14a20efcee31a4a0c1a0eec01504660cc413d8299050205fc141911f0546097485c863d0cc20144085819102361aa44328aab0d3647740ee4191932206444cc41dd802a013401e86bd134626744c792a5132e241c3558a0f027e219c40e882903de204419541d788721a1a0dac5f5036a00d45d241cb9c6a268a0c8c0150c7a268c13d828105062a5a020c5fd008217ea0c7c64f02ab13cc41f414183620cb45344131802a268c484804d17ce3022094c46f08e202243de411d802a22544a4899d01a6033c13140db85263e3205cc015120e247c4d18291218d02ce34d82da81470bd432c40478622364a017c70b0991005636c802f0db602cc02380150856036c05189131c3e0c443cd83328147028c2dc80db01720b7c4e140b9805e005436d80b311d202e2051c0150db6)) (q (ReplayFast.packedGroup 6 0x131426485ed08c603240cc811707fe426c1fc82cb0d220e740c444dd84ea1372270c13d026e226a26ec4d505b613ec0da860b03ae2b2c43d4275836a135416d8647066a1914017831d0c1609d4261c70f054909d616d84fb03ae1b1443b86fb10f5047607189b504e900be26a82db09ba135416d8311054613ec0da860b0c1215040eb87890f8e138401785e309860472017c4d505b613ec0eb81b50c12182c27088250f8e150401744e18f8e13ec270411d898e047473044c38d1a130c15a402f8bda069401744e18c8a191c2ee84c901a2033c44d44df8f8e1e2471f80cf0e951376438880c89ab155c36b82b8823b0c74114811c87431f1c3e98e9904521c2a040c081001d0bf614c822f0d76473c12a82fd02ca335c04c41918d724b2a0a9c0ef00ca08bc01086d70236015c15c8991133e225c4a589990b4e182c3048153146e064433089090da60a5c1848bbd0d3e231c42a8859038e280437c876b06b2083c32181e72071054e0a98064832328dc87180510da602c40c84131874212a2077c6d7004213543678fa90d9e1b44871854b01de046c09844d5a1920192144c11b1e2d0196032865b0212008448e80e301b61b5c490869b09aa213c54088cf0b663142032c02101c6246c03289190b4e0a2436b892109b3046c62242899f1a038a032c0650511135e2a28f6f22010d1e2a2864114850a2636b80e301b6310c49040659236008448e80e31102042415186d712423e3488f84d7121a183430789b1109e213442b8a8113b61bec35682e9116e0a2412d873d00ca1a34372817502e6099418a83470ae213e429a40658f8e1fec741822704c6019226bc0e312423e345f244d5910224546848463109e17843068be289a328dc05884a3074e0142265c45f1dda1ab225ec5bb00bd12e62d68662814f1a2405340a9843602a20eac4f703a912de0ef921880cb1a3403244978d16125a080c4ab020109ce01c8d0284df09bc13944b5897a13c2259c4bd09dd039e25e80e681cb12f407243f9897a0fe2258c4bd0a4d00f626e803c895f135c01e44ad89b200f2234c4e100791196272803c88b713a401e444b89a200f206fc0df00790386070803c888f138c01e43eb87d600f2221c4e70079110628e803c87eb0fd401e443f8a3200f21f4c3e900790fde1fb803c87df0fbc01e40a78d16029a022c691008903ce0798eb6831b117c0c644399356024a21ac5c90ccd0dde20183768857117c297427384e61c42145c28b11c9058e2d38c728017002c0b140038b8e000a007c00f0f79003600687b6885315543fa43378b860cda20dc23315a1104e2558558881b0c643ac44078cb6412a200ca6b03ad0ffe2758ea687930ec420943ad93f20b6a15ec02105790e1e2a58386874741940da438da14e06d21b1c79703ad0d3e26f803c869b04fc14b85391f2e0d6a048c2d12351005600a8090867f00543664335802a3832198c0150f690c1e00a88ca8607005445a42eb802a26fa173c0151171018e00a806285bf00544604211802a084200bc015002d0b0e00a8e46857f005465742bd802a326a159c01505650ae600a92a4856f00546e042a5802a47d2150c01523b90a7e00a8ba884eb00548a441ef802a4562027c015009d076600a8b4a83af005444a41b5802a26720c9c0151269057e00a86dc829300544d14141802a256a08cc0150971045e00a897881d300544b540e3802a247a06ac015120d027e00a8996812700544c74069851a31c2026c01500421b72012d03d186214da010c5d903ae1b5c0a480930042009435e8ad5009a00f404f80690261027e007888f1122222444585a7205501a603489671aba2584450814112c901a60348d7509ee13e40fd89750b4e2f248b28c87109e215c17482e706e6185437d80ed194501a65bc8c090c2a1ffc42785350a661a6c1a686ad10ca217c08b8cc30f461c7c87d84c506062ce46d74025802a1af456a804d007a22544d1898f132e25e445a80d501c607fc40087ff160a2a043e385091dce00940da4065898a132c08c8eb88043052404980650dae075c32a8555150a17ec1ed8069009a00f4010899112f62f9c4cc846321e22f22010c04d007a2de4074802112ea246c27b809e81d32de4026803d1aea25cc48c809f88c632b4262879504e90086026803d0d7a17642d3853f1792459442782e905ce2adc5408aeb0d52057c0108611195a20f41db81d9013e0a340744069802a15542fd83f307b6013401e89a3131e265c4bc81b500d214fc23187f30ee601047c2874f10d20864795415f909e2a0435486ad161a44f448a8f7503dd05065e480d5109e043c5f140e385d212ba06ac61117c633043ff83fd0a65024e0498d67002a024c0a082a301c612240a486d703ae013401e85d91e82035453280151e822a048d9815f161a246a0afca810d521ab4540804d007a1af42ec82e5227a0ba417388811eea184401083b7107a03a600085a70d3221344ed885514021f4c0ba86e502e6340461e84310c9d035600a8f41112e26444cc89371242169c29f821b0d32213c4268859156e1ddc3e387d313b61be4844846702ea02d417182070efe49bc20084070ace056c37285850e821db40c9820f09922e5c06a40b588ce117c10d8cd902b61b943b69049027a04fc3c74093802a038c0a486d703ae013401e85d902be) (ReplayFast.packedGroup 6 0xb4419861880131a3427d8cfb0d810016050868d000a00bc0da84d505b6155c15c860b0c12002404c822101b221cc66184710116035206cc23703ae3e64361903d15421b140f781a7013e191c27084fb047e1cfc08e808d05c6036407b879a813318142ab82b909aa00bc00280a108d6086418e80e30f26052c0b28f5f020e02620d3c6c30c8e014a0b2c31d01c60bd410c812b053203f406482db0326059401d844309f6401c6d441a1888600ea0a5c005063a155c15c82f5005e0284235821904a6095416e812b99ee11545414053a07a2a842b8403f80a62a0c01f400985b60a94184846b0d1a086418e80d5024a038c110831b06322f3c00484fb0a0a111406c400981160a4409f831b06322f3c5b188d50a0a1f8c00482e30e31049617a8a9505ba218a050c5570572001418e802f036a135416d860b0c12075c302812b013e052c230845d01420a9418b8319063603540d0813f08ea0a44045873310e2030411a8713015d02860508193036a135416d812b013e3e644398cc30ef200bc2ab82b9000a0c740da860b0c12075c30280d5024a068607182f505f90286017814b09aa0b6c0958335013e00140da860b0c12097405085050d9621cc4388783104a06840ef826483430b6c2828461066a027c0da81d702e6188c2bd823f0ec607b45058421027a42d2050c4610a82139430581d70342141c3658871104a02840b9857b03f1028628386cb10e61e0c13680a101a9068627281d70dde456c22e86090a822abc5e285a90aba0e5c3d787b30f7e189427983e30342282c3a2882a8297135416d812b013e001401781b50c1615043a788731f320b6c0da809f066a362428285070a0215043e988130e9e209c27283190ae2151c3b08a3109ce069c0a58aaf178a16a41cb44e78ae21efc2a08ba089cb13ec22f8d8889c716ec06a808b00be038a095c005063a135434184c3005e135416d81b50c161824071812b0f3a21cc08e447594ae1ddc092411d81c6075c3618aa103de18f432384e1047e047492a41efa07a0ca4361412b8c1618240eb8cc30ef20354092c08b052236f46118fb7047e15843118472819b11ac19f80d48197026c5dc4005805e06d426a82db0c1618242a081d70256001427a84fb0a0e141423a80e3062203343bc81ef019615c40d1874f0a821184271802d09321f143a18ba101ae049441544e388c2150416c8df9055a056c3c6800710521f145d040cb8ef2096c0658df902b618920f7c7790a82191c3a7846109c5033607181b503ae1e2c41380cd055a139416c85ca819b038c15181b503ae068c0d2857104b60b640f780cd0421139615a85ed01920f6c1a744e383ae15c4108825b02b637e223ac2db0a0a141c27d812b036a15040eb831107a6027c19a8f9910e621c43a78789104a118423a81a3034a084223ac2ad17420b544e843d385b60c4418184f502fe064c1d584a90136083431e86c310e6077c3c1805a841b0eac2de884082ff08bc59e4005836a182430584d5005e04ac1518541041a00141e980e308ea4324567817f226a082486a44dd888210fc028447585b6045c22e83110e9e4492065c08d19861de423a85611bf1001600282da8123064c19082a30122216a002c1930c1618242a080cb034a066c002832103ae117c425887110ee1e2437d82b5116614d2065c1930642137432286470bbe066c0eb84610c4615ec11f80cb05aa46b226ec1d71cc21b2c3118877208e08fa106c1b509aa083404f440b81c60f4e16d82eb8622093e71780d4841b0b6c0248cfc825704ac096c2db066a08a4115868d18fe21cc66180d5166e075c44f412b84322cf2092c791056900be2ab82b901d21354302802f088e1aec0a68047024a121c1af84af007a049c7e3412585b60c7418881b5013e3e6443c86f910e21e2419a82cf03960d7c2408125095a13d421e812b0956127c06a814117b6390c2d4828303be038c12588ba825713d416d8311036a027c7cc88790df2045c45e81870ce2050406a813f06ae3ffc106844907a50496081831d059e0324898904f19c20abc0f7812503260864127827a808f0b6c18e8311088e1aec07d810303960d7c240812b095a44c48278125150e011a095c31d059e0b6c27a843d0256197c294849d01aa124c42d81df233104ae16d831d06221104095812d008f045c56988790df20b3c06a804717b6038c14181df049609ea0e5c4af232e00f207dc2db088e1aec167848706be00f407d904f088e00f406482eb063a0c440e586c5032621c43c48acf03dd072e223803d05d6032480086c4829b111c35d82cf0f26426c0a680d4830f06d404f8335030e38820a6c2db03960c2418d8319054a06240a688728313111c0da870f013e062467e42758e1e027a0a6c23301c60a442238779183a41f40a681170e1e09d21c8c5f5117a12b213ac1b50a82027c19a8e2122ce21c40a0882513820e141ed84870bda38e4676414d83ae0ffc0a0870f013e0cd42d4903915c205341c841cb81c6111c16d8d390f322934362818989ea0bac256840b1ce100be26a82db09f609d401783190d92012643b86fb03fd00be13a8557057203a401784d505b606d430586090a8213740da84fb0d8221c43e383e100920c740eb84c509920624233813d039506260da83e1083e13ec36090b510e211343e388250282))))) (q (q (q (ReplayFast.packedGroup 6 0x76e32b908082f70dfc1b3841d0d021a1445540fb817600dc0ef8ab5067100fe14181df007e08bc05d84eb01f605ec13784db006e050c104830903b646e44e0803707d60f9c07384b1025e01420edc0370136413c0ed81cb07d21f6c256426f845e338c59585530b8609ba104c297121623f448089030a02169c88941db852e23dc47e890b06220de20bdc4eb02322a2207dc0fb01f3046424140bb83be08bc1418edd04aa094c04a8a40807f077c117828320ce00fc76e803b012a095201fc1df03b6077c8338cd7007e1aec01b8ab4807f077c8338cd70e0e00fc23e8a88807f077c06a906719ae0a0c17a8c11007e026c567809f017608bc07c8d8104fa05ec422836506ce06d40e5841d0892304c16d90e32176114c14f40f9995a077a01fc28303be00fc36b82db20ce335c11780fb012a00ec1ff811701f20fac4e040fb84aa121c1c28edc807f1b5c04980fb022e00fc223819505ea3b740d981fd87d6072a0cac1df045e0a0c12a80e58d76013e04a8ab4807f077c0a0822f0506076c04a801f20ce335c02782f50672094c4e98ed3007e0392027c2db03be076c04a822f050609cc12989d302ae06d400284fb05fe02c40278279226a0d0410481fd21aa065404f82bb0b4a49b2027c16f04ee013a17fc22f159e09f404f816f04ef16a461d427383be076c16d822f05063b7417f837f09f609cc567827d013e05bc2d48c3b108a06d2139c2db045e02c41398279218205bc02780510b5230ec21481b484e709dc8bb834083b708bc1418feb04aa076c76e8cd703670dfc24340fb85b6077c14180fb01f31224117877d06f20c24188831d05ea2a7c12a82531f5e03e40e88acf13a60cd207dc489050603ec2238119053e0d7c0e5803d254e23b43c940fb888e122416d81410126077c117828304aa09cc24382f51dba0d7c20c803d095e049c66d88bd036603ec0c3447586060a3433b4445823e40b221bc4fb1b3d105e43d841589fa15c2189c31310310f8e65290ed0cde14921e3c03b19ae120c08186ba839f0c4436581cf10e2067c76343a1a5860abc49f43978b9229621c1cb5b02910d5e29e81d90bf90c861fb85550bf50c0627a84ae85db14fc04f42e58b5a444a162c3ef095d0b0606f803c857f118c7e78c310a2a0e646fa89e284db24dc02b894a8427426c16341f988be12ba0e7c45f06221b2c43887c708560e820e6cc030ead06ae6188874830b154c1d5836882cf152c2d988e0820f073c1098cde817307e4049402d86d631b2002c02d05b6001407e86d7029206d4306860f020e181405c4165898a393c29a40b9812602e40c986d7029203540ef82c1063a146c46c80e305421f9205cc0930dae05240eb8057063a2a34432886910d61de437d86f91822038c06a80b9027e0a44176830d1cde044c29d40fd805a0b6c0b28005020e00b416d80fd02ce024c2e480e3036a00b416d810901fa041c002809301d2117c04f85450c0a05a42bf836b0d1d059e08480e9036a027c2a282e5099503f600280930a9600b416d86050b6636e4203865b0aee43cc0b3843701f9059e0c28686825718141c340fd878e1052050c23105ea1e4c095830101fa12ca016c605000a024c050802d0b6e152c074810702ce18f42bb81ab06ba15ba0d5c0930b6e152c302857706d60e1c35e8193054a35c43618d3510e605bc6618bf9022e0eac4ee41678b6e152c2bb835d21e500b605080e90d7a041c0028093036a181404f826d005a06240af81618b9204dc26e81c1039a116c22186b90076059c0d58160839b0ed401e41c188961aec2a78821213504de2e4813701be153c1da8577086a105c25741378b920ed41a7402d800a041c050826d066a027c07481b503820c740c985450d7a024c0eb8605057e31fc353887310e221e43a78789104a1be409b82cf05a2073416a86bb01c6116c22181690076058401681991b7504de190813683830c740028093020e028413681b5013e151419a86bd01d2075c63f831110e621c443c874f0f121be415f86a7026e0b3c16892c101c504de23082ad055e068c0e081a50c4615ec3b4882d0e82083c30c8357005204dc06b426d836a027c27280e88313045c18192048147153c1c140a181aa02840a480050126041c0da86050312038c05182fb063a09b404f88c524e909b604982c5062204fc5e88f9905aa21dc1cb86fb1669062609f80a1029206d435e8107000a024c0eb8605046e0a441f1831d088a30341368d3906120a940c4823301ee21cc438809f066a1de4412854501b22e3c01640d987f603646dd426d814205240028093027e075c302826d0572101466b844709f642d419a854b0b662fda222c3e3063a06d400280930142052411b813f03ae18143ce87990f3e1de452686fb0312111459a826c83131af40da82a501ee027c67f844703124272222c291027e2f4404f86e11ec10f8e0da800501260a4409f860506220b445e8809f0a9616cc1c1c3830aed0e5e0eb8397039a00b21cbc3110126075c162802d17b6070480940a18d7a0282162cc1103bd0ae616782e50d760522136c2e105c600b20fcc5c91a1507b62a78ade813302640b2c6d70291052e0b4829922a9041e10c80052286024a07bc54b196903660cc909b05890286353815e81331a9c346868b25aa086c18e8057032500be36b82da805b) (q (ReplayFast.packedGroup 6 0xec4275827307f60bd4167802f007e1a6c427884d10ae216407d87c7149a2c0437d86f9016e039c2ec8061129a25f41868f4708c60ce409f8cd30b3e14e2073ca4d07fe039c4c9894d12fa26842a0846313820ce43a683db05521332073cfad01ce18f435f85bb0c660d320d9c0391dba011c1c284eb05ea07f424341978622474c15d4101a2fe0aea023c047003e04020bdc44d09f214e2080c0391dba13ac319822f02f61a4a030cfad062201842188d19127d03ee4268859149a1be45ec80b791fa23dc686890a80c30c6c18c83110ae224fc3df8b9c808f1b5c01c8edd05ea00bc01f804700c20ffc4e0819707dd0186023803905ea2ab476e84eb04e60b3c0178061016e264c48583ad118d02de5568fa10b41018602380391dba18a417a8aad09d60b3c017803f07de072c257803d090e120c27a81270192104408c81db09ba066485b85a50d36216437c80b7235a49f2023c03905ea2ab476e82cf005e00fc02383ff0d36213442c8a4d0df20184781890a80c32b4c5ec88fc808f00e417a8aad1dba13ac13982cf005e00fc03080fb055e011a07dc8c701f5018601f802f00720bd476e84eb04e60fec16780610366092c59e4061891a1a6c42b8ab110fe216437c884d149a213c3c48aad00c202de463890a80c348dc361850724960d4c1aa813d00c1011e4af85ad1325011602384828073074466b8e7f0072074402281010dae02da137c8f70a4224fa0e8d27b00731b5c01c40e58612405c5564039808a00e407284ab035b0dec24240e581ca335c01c8e7f088e00bc01f835d032f1a6c556884d10ae293437d8a79025e242c381893881cb011401c837b090d010e1af803c8073011404a804307fe00ec73f80450072010c0728447035a20d4017803f032e2ab40e88899121624e44a6899b01663024111884f109a13f427c87d313b6119c0c5826483a306b4104887315561a6421c85a704fd06b62a984a0832f1fbc04a83ff007612ac11881d1091617541ce841308ae014469584a28087010c13b80e4825f0ce451640e78576475453c4043805e16844268857149a1bec072844700862ab419c80e680870394223847b08fe0114118869306ca010c224812e82872ad435d412f90ae1bec02ac3390a65013e55a8792808f072c1af8480808b1b5c0278261008e013c02a812f09da0bec66b8447005e00fc1ae86e3155a08640c2810b008a1a6c426885710b229344ed8ab10df61be453c887f12be264c4858939133625342d687e1194605d427c85310ae1011632983ab008904be66b862b023212141b0835f016e46347e1917080ab013c2aa8cad008e013c02a847b00fa0bec223802f007e09bc1a08aad0d36213442b8a4d0df60274073ca79142d015666b84ed030a01542aa9015088e00bc01f8339016e08bc4f7869b075e213c42b83690f8e1bec0cb40b7888e12c466b84ed030a050c13780b7067a039c09741858aaa195c6a2906f07e606b4028404f8dae011c66b8e7f009d041e6ce84e10a69013e0238301009e11e417f404f8602011c17d84eb088e00bc01f810706ba013c0c283f900aa10f4658435d89d6408c66b4107807e00bc023844705f60c0423d8107009e0d061d58956820f01f4023803f005e111c17d87ef003e335c118810703a21a0c4e5869b1b06213431a8a4d013a48dc3f0890a813b1a6c42b8ab110fe1bec27d84fd09f2327c4c9890b1272266c09f8ca30182031c04e83b9031630f2180c04709da050c2758cd7088e00bc01f84b106820c0423f80b706ba408c556833d01ce04bc32f8339108216943f080fa860300fc0178047088e0bec1a08119090a01f4341830086831a6c426885716021bec19c8a2d08c62e4219cc4f709f625f2180caad24561a6c4268a4d160229e418085ad12bd0c065568a7901f624e4290897c808f49ec36b8046841313ec15d40478412011c35d8ab5012a03e217fc35d12ad07960f3884d13b6213c55b81e50dca20143048749041d0abe5568d48809f1a6c4278855109a215c5008a4d13b62ac443f804f1272264c485895f129a26844cd8bfd0b5a088c1d49195068e05cc74186e50a8d013e5568a78808f00bc01c803f0d7618140238ab50cf619cc1b5835f18a209f40278aad0d36213452682bb14f20c02027c04f058109f64c990f91335013e27d8a63246d011e0278486805f00bc130804684f32f6c06a42779cfe335a023c02f008e419c66b42739dba0bd431b838b0a9e15f42434047836a1b5c16d80d5027e00fc13982cf05ea3b7418e863306222f6c5e88799013e2934406804684e700bc104c22f0d762ad404a8862805f1b5c15282db005e18740c9803f01aa04fc1048b13088d09be9128cd68413064c3c992750d76018c18e82cf17b61e6c3cc8789149a0abc6d480c907de00f2017c02f032608242238da910ee1bec27d81fe8413064c1378273007200fc0c98317036a08246d48f99095a027c75a8a8684e7064c18b84f50d8a00e401f820904df045c128cb2d01a9082643c86f910e6202c00281b50126035409f8355059e1aec7c18631156a19f404a841318a2121c0a0809f06d616a442940398c5a0bec93a852b0a9e1aec01b803904a2351a01fc6d7007d065614b890081f7428c48540bb852e23e201fc0bb01f600fc1ff801f03be13ac11781950d2618cc0bdc17b0365) (ReplayFast.packedGroup 6 0xbdc84d83850e390116017809d008a248c16d81c31a7e25344c980b3109e215c3bb86fb1706005422380b7157e242a022c09d008a025c07c41b1852203520a6ca4d101903e6017831d01c629d406a4097805e027402280db012e24ec531880c812f00bc04e804501b613ec34d884d149a203446e894311ee1a6c4268a4d101a221442b86fb1b3a216437c884f0eee06c411080150529011604e802f088e02dc27a804501aa038c18e813f1c8638443cf4045805e025c04e8447016e03e402284410cae04be30e8320808b00bc06d84dd09ea111c022849f093a1a6c4268a4d05761b1436083090c7a0f2a07cc02f088e02dc27a809d155a03e4071831d03260b446a08a1b01a903e60178d71088e02dc27a809d01f224bc638894281f30274556802f088e02dc27a80f9122224ec0868d4081f300bc04e8447016e13d455682e4813b00bc07c812f1246070c485814d134239344d082db12be04fc5ae88570df605ec42689db109e1ddc4c988991272086c0e282bd133605d4937853509fa15c412d80870139053609782db121603e44af813f005e248c5ae88570df605ec4278ab7132616b40e18627029a302412e82db16ba216437c813f13260a8c27e870f133649bc0d9832b0c8607460f98306836722641ac88a5047e1e9c29b81e7060d053616d8b5d027e215c37d853505b6264c2a08b5d109a24e410d874d08ce213c55b895f0b5a189c09f88570df605ec44c84c11946113c0a6858103560c4c12d80870d6106ae2a0884d04361d344278ab70c4e216437c89db06b222940f28fe0829b257c16d8b5d10ae1bec651844f09fa24e410d884f156e264c2d68627027e05ec42689db10aa280444c899b013a05d40c580871fc218e4886412f81f204bc0a680d51c9a06aa0a6c02f01b604bc30e869b109a29340a686c50d820c2431e89510366426a0d8c13b0b5a04fc705802502da08fc2fc815d181a2f82097c0f9025e13ec06a813f03562fbc0da8cff04e906ae09f84fb15fe064a097c02f01f2053406d869b109a293436086c5061206ac65a8857156221fc61886fb0e1e11b47f18d9d025e3d6c66b853503721382097c2331c7204bc2fa41ab81b61a6c42b8ab110fe213452686c50df6213c55b920b1782485c13585ad1b3a189c58581ab11ea04ec11f414d89f603e2097c2331c7215ac22a40f9805e111c05b84f501f20b6c07dcc09121503e604b802f088e02dc22084dd01f613d407c8049020d04661df83bd10a5041e36086c509860cd207dc4470362076c30e83ef213903e622380f9090e0d7c1608ab5101d03e604b802f088e02dc27a80db0d36213452686c50612137471c80430902127c073823321c9039e01780db0d3621345268b0b0ded02de25684af1c720d7c2434097805e025c07c80b712460b6c0e18d3f129a264c59f82d1109e005440b40b781f2025c01780b70c3a039c071811701260c74181821d05a20c446a086f110e231f41ab40e7816e187407c8097005e036c07d869b109e213442b8777149a2c0437d8a3b1f5a29e48f0919303ee1afc6ce80e7002a090412282cf01ea1aec66b8dcf208a06e444d40e784321a34961821d13de468205bc0f9012e00bc07380db01f61a6c427884d10ae2adc3bb8789149a1bec51d80b71f5a29e48cd8c310c8a47848c985ad0c4e041a07cc447012e04640224097805e03e42238cd7012e04bc49182db12be25f459f884d16023e944cd86530aa21ada097ccd7035e1fbc223802f01d60504071811701260c0c1ab846319e6064c11989ef1a4e276404f40eb888e335c17b802f01b6298c7d68a790c7a0c24493409781f2335c0dc8447005e025c49182db1132070c4d0899312be25f459f8541067216b423181e3109e215c10f82210f8e1bec57b84c50a6a03ac131409781f213b4223802f025e038c08b82c30606118c6798193196a0d8404b8119090904be07c844719ae0bdc017814d01b6298c53c83091f5a1afc0fb869b10ae1bec4268b01109e1f1c1518119025e12142318df5088a0dac263857101921cfc163823b046607f20a6c0f9005e13b404b40f9805e053430e86bb05f2025c07c41b38aaa0fb42fd418787de00f4070c32101c2195a0a6c02f03a2050416d80e3022e024c1618303030e05342318cf30e1e064a0a6c1d1012606cc55a814c83a300bc06d869b109e213442b8ab716021bec0e88923113226844c9895f12fa15042d6862704960ce46ce8f8108c6078c03b8ebf0af639941db424b83a22684017892301b61a6c427899312be16b42a0897d109a2c0442a8a010eee06cc0a182cf049601f407c424b93263edc121868d043624e41cf899b16aa0e4c51a85030d8d074607c807d005e036c34d884d149a074453c8309023238e4240836b03fa08cc2b582c683fb036c34d8857156221fc4268a4d14f23eb435f81f70df6213c3bb8047096e482c7d3826b0c8a21ec50341d181f200bc08c8e39008612020d9c0df00860a7a07dc9191222245448785ad0a162cea073c2db01c6045c18e82c3043a1eaa05bc50b127e372c168831109a613041d040a7922a142c46e40618ad61aea023cbc11a9900fe71c80428073213c42688590f1229344ed8b010df229e41a98899132624e44a6897d075a088c2cc82ad08c60ce426f8fcd0376029a017c6d7036600e476e804707fe))) (q (ReplayFast.packedGroup 6 0x9ac10d859284ef082c42c82770df20ccc49e42778e1e21344ed8125097509d600a868302fe09d44a38933074609ce13989b084eb05fc0ef86470652150400a817f04ea18f434d884f10ae216455b8a570df61be413b82731106073a13bc69b10b21be442b86fb109e295c55b8541110a073e0e785a518a109d649e8929051a082c139c84d13b6362c092c09b05bd008e28385050a0225dc4b98dcb0046446431f85a71792329c207884f10aa21344128a01149a44b47cc8cb700bf01ac02587bf0eba1cb2011c501111600544b089730a0e141401180db1a121a6c427884d14ae1ddc4128a4d03fa017c63f86c323a60c2418c83170a8e14dc33b823301b208fc01fc03f0389017e06d869b10b21be442b86fb1562213c3bb8a57156e3424280888b0a0e141432386bf0652073c2d6873911f9008e28089730046474c02f8c7f10e62aac62989b11bd612f433b405f8a02017c14b88fc80bf141c19487690c8e0c44280869b10b21be481f813f11f9008e00a850112e608c402f869b0046213452686c306120c5c092867680bf05fc23a40238a0a141c32384f30f660ca43b4871f0d7e08dc2c08501111600544b0869b109e213442b8859156e295c4ed8b010df61be40e785a50b5a0e6c81f813d027e09ac02f802284d7295c7b6808f0f41073e3e48bb3049608fc0e784e108a20d54128c37118ed092e3058ba30ac9091e4288f98848b110c16241fd9bde4b720f9c53f081e1ddc52b8ab7037a1b0c65b806b0c4a1d4496e8d610c71079e32586490a0e07860de85ce83b73a642eb816c83a3100444041cf89c214ea0e1ca93111506ce15286c2835b06d42a2800503ae073a0c1cab714ae1f4c958856882ef111419581f703a105ae10e82d11d2e2e0a0aac96512ce244c3a385a70526323492341478c4e08fa0a1c93d12261d1c188810d248d041e8b1894c81f30bd496040f18bb631fa073c0150612028c15240a7802a0c2490080a38462049204ecab714ae1f4c9588a20812f117c6b0407382aa193202ac16b0de9011610e82d901e1005600a862d0b92028a01fc21f0fed00d6914899a802b1b5c00a402f827a01ca00ac045006a00fc4c9802f1a7e070c491894d05a202cc4278777048601f416d8b8300aa12ac2418015088d01560178d3f0386248c4a680b3109e1ddc16d81c510b21be442b86fb12fa3474168890b027e390429a9049061a13fc2c6403f806a00bc02a80e3063a0c4401f84fb0d8a21e437c8e4301a900fe022803f005e01540718035063a0b4418881171b26035202ac02f006a015427d809701b611ac04e887310e21de4555878914762f5447b821d06220b445c18c1504860ab40a380d31d1215e438f409d806a015427d8d41048d025e06d8a6311b90156022803f00a90186142891a80ab00bc06d8035008a0ec434d884f109a1ddc5268b0100aa029c53c8fad1476464c0fb86bf1a82144449f8fa308c63afc07c82be80ab00bc06d869b109e00d44268a4d0f12215c37d8447005e01546a08c2511ed015627a8d0923a612b418892bc806b0114017803509560154276818280ab00d4022837b1cbd00d601780350386264c05988570df62134580884f0f8e1ddc4918045076211ac4be806108c60ce404b89a100aa1bcc4cd85090a7e00bc0e180b310ae1bec427884d05b6226449183b11d7e1d34110858512161f2c09f926f2041015619c897d05b63e8c2318899076224e410d81c5165e015409e842301da0ff4262409785b6118c4c988990a823afc3e9821b044224e41cf899b0a1216142bc87cb0f4a14cc4de84510c1209f2030c097142d00d6022802f006a024c03083ff0956426c073809d09f60a1430e809f078e041c43988790f061be472681b90a7e13ec07181d71ae20a940c9821b1a2a33cc0ba81730dca1db428f80d4820f1b1436083090c7a2542073c04500c20ffc84d84ab006a00bc00281b5058600fc27d80e710e621c443c87790f06209437c8107046632d42a983350bd206641658e390359041e27d81b5000a038c0eb8d71054a064c452821b141234546798b9f0136119c51c809f066a05cc13191fc81cf2c2c67e8275032500fe255802f088e00fa030c035012600bc07181d7008a045c18180e7013a118c30e806110e621c443c8b051d8a1f1c37c8251032608cc379809f0a7e041c15c80d50a1a34e468c831902ed041e66b86b9098e06bc06482ca80c3187401786c50d820c2431e895121361ae403040e7806a039c43b86fb01d70c0c0ff40e78606041a023c38f092500d60228047095600bc0f080350305011e073802f01b601141d8869b109a293453c8fad008e050c075861d0d76426c030c38500c2121a0a1c69b109a2c04526884f028606cc8ff870f12e906ce0fb8b01149a118c68c84451536151c51883990b02161c89186af1d7e05da0a1c6bf122a247471082be808f00bc06d869b109a293453c8fad03ee1afc580884f008a0ec40238401242e2b942318d19088a3afc54d804b107a050c2ec80f90c99050e83082be81f314fc0bb40e7808a00bc22380e7095600fe72f803f0905039e022802f01b6025c34d884d149a039c1198bed013a111c01780f921360e142438e39072103e6223814301be0b1a05bc8570df621345268350813b111c30e86bb030e426a04bc447005e13d425680df0286) (q (ReplayFast.packedGroup 6 0xd9c17e86b503f1028e4a688590df22154500889912722ab48ca8269207e071c3b54089802a242c15182370912213c55b896f1326266c2d38bb309ea216437c88571562295c44c86a7027e02f405180a5065e0cb4044805108ee03041f8809b026102f64c9899b0b4e04fc02d884f156e2ecc42c86f910aa280442b88991272465405e80a680b7216437c884f156e016a05ec13f0df62ac4044853b0516145a053c2ef07a2439a023c84f156e25bc4d089931336169c5d984f510b21be452b854111321f4c023890b027e2cdc052894d053208a4115882514ae15040c887f1095e003c1ed860b033e17aa052c2370d4e0a8c0518309014d011e4c98541109e266c44c89391eda1fec48585a710b21be44278ab7027e011c02dc60b0e2a287a023ca57025100fe4278ab7002a25bc4c9899b0b4e295c2a0889915aa25f4281803f00b6011c06d8d09037a189c42e4047802a25bc4268b0113360e5435382370ae6011a02dc5410b4e00fc4268b01072a213c3e988551402209411582290d8e18ec2bd81a30c861f045d04047909e2adc4c9899b0b4e2ecc42c86f9109a2c0442a8a0114ae22640bb84cf1e3a0bbc11f84d70a6d00fe42787d310aa280442684971eda1fec457401d80460e7c27a8857156221543dc884f0eee295c55b8015004625bc4c989a10a82226449c828d003a00fc3e98047124607f400d895f074a12a4065890a808f24e414684f5109a276c00a8683129a049402d403f8436088c49186831299007600a802312de264c4d08541109e24e47b6828d15aa25f43fd80bd020e248c3ee897d10ae2ac444c890b027e0294062801d0af21bf2011c047007e008c00a81b712ca263434d869703b7117c0b6887310e221dc66187c70df611bc0e7c4c50a660f841dd8376836f011c01f8015041606dc375869b18a6265406d83a3097a25620dbc047002a008c01f820b17aa117c2a0869b18a60a4c0b6887310e221dc0c68cc30e9e1f1c37d8471012e13140c0c53300e205f61f08451011e1c9c3e8416d88be1b0436285111a8219141a4816d0a6a1cfc40087ff198602de3e3847104763a62023c03f0046213452686c1109e1f1c52b80150a2235040238965131a117c32281db08e1011e4268a4d007e14440118015008e25a422f86eb0dd9011e4268a4d18621b0442787c710ea19143e480470856215c37d884f14ae27cc9454047802a123c603403f807e085401f8023109a2934023898d19fa262a053c4cf05de0d52023c84d149a008c01f8015106a011c15d80b7132a4b242d3889310aa280442786c5207a0f1405380db03c224720aad03d0fa616c403b8539027e056205bc84d149a33f407f8902808f25a44b2849112cd00fe023803f036d011e01180b7007e2f54629869b01b612f447c403f804600fc05b884d10ae29345588d41008e008c00a86c10c7a05fc14a84dd03024352023c023109a2934360863d109a2c0402380ff11f9011e0238e50816f02dc2d040ff9de6215a01fc023002a0f3c494803f009705f4439403f802a3504387893c804713ec01188350a0e141400a81cf01b603fc34d884f10aa213442b88251402293455881e7007e26348c2898b123232dc02584f30a8e1d743e2870102aa0f2400e8901252e47b20aac25d0e5a44b201fc0150046073c06d85050a0e03fc0f3869b109a2934427883502aa00fc449891d03e6265201fc69b109a293412e884f104a1b0c18c804b09e61d743e2803f0e5a0c7a01fc3190a8e0c2434d884f104a1ddc52b8891231e246c11981fd01b200fc466415581b61a6c42785070d5e1afc8ef81550c7e191c194827283cf1a6c4268a4d03ce26344c58b9b125d079e0e8869b109a2934427883503ce09dc8fd8bc103e7169c0f941e783a21a6c42791df04d605564ca85a703cd03fe06d896912ca259c3a3815512260c7c2d382a30d32213c1238ab7104a0c64313804b01fe139a0e7c0230a0e141400a81cf04a209f413f81b7109a293463f86c312860c24051427f8a0a141c0118015039e094413e825d106a09fc18483110632028c02584f3128a251c47b875d0f8a2f2414b884f063e2094396427f848e26545288bc8848f1b0c1238873155609fa13ec27724020c6418b91fb01ca24bc5e48199109e2094273427784ee29cc497427794a20a7213ac04b09c21dbc81f42518a0e14148c286bf04ea2654325838d1792216437c84cf10ae1bec4278a5709e61f4448290d924de0d5412482510e6d09d631f864706520804139c7690d36216437c91f9207d09ae35f85070a0a140431f8647065224c438f8769051a26c4427884d10b2276c37c903f027a04fc13541cf92d225944b387470b4e329c494824706120c44051893c8047008c27a8015039e09cc06d89650d36215c558891909ea0cfc4804273802a1a0c0bf8943125e0a3413941cf804613d400a81cf04ea036c13b869b109a215c5268ab118fe0a5406d869b109a2934361831704f90a5638782df013643fa13ec0db0d36215c558827c828f2ecc0a3427d824a3fa213bc0150416213452686c3248e0c5c387892884eb1a0c0bf8b210407080c43941cf8046141c28284f5002a1afc13a80db04ee1a6c42b8ab1039e247419f8904839f1a6c42c86f910ae1bec558884f14ae2adc35f863d0a0e141432383290a8221fc0e7426b9eda) (ReplayFast.packedGroup 6 0x87c2c2407b8046000400e801700f603044398aab17aa1a6c066845d11f903361418cc30e9e06443169099072e032e1af81ca8183065c080407b81f2000200bc0151c92152c656815701b61a6c427884d0eee293407b807b0d82350400b863d11cd01ee6848b8323a5008e00e80010046226449c828d136201ec0608923019603343a9894c819b24e44d8884f0eee010e31681370b9213740e080430d76115422d84430d2210d2021c2cf0d720f5c0218d9a8197266c49c89b1109a0a34580862d12fa041c057920f12be171c8a1869119e902be27a80ae818f08c417a879308961152060c0010c5a07b205ec001015f18b409b407b927226c44278777000218b4724854b02ae0e1c49183d7059e01ec35d4023804602bc06d869b109a293491b85070a0a0744000801d009e122431680bd126218fc0b08b20817b1a6c42689db149a213c3bb83171eda2e6c361891b0c8e086c7f085930b2a05141be40af804616844268a4d246e168401185050002007402784890c5a155c353884f104a02bc498863f1f322c84184840d01ca08c43c980d91062066422d84430bd200ec0dc8618815f216437c884d13b6213c2838505062e0a345cd8f6d0d8607bc0d386470ed202bc34690410b2502be448884f1eda1fec2c2404f809e080c91b404f8cee44641468a631735008e00e80010c5a3924636815706d6008c06d869b109e213452689db1602013c1af808b0882137432f92a28117152c257807b88b6110c21a404f8eee295c06d903d009e2c2c3608c3115ca24343228de7152231340ac404fa07a1ddc28085050cee342418b8f6d04360df42c986c2804718b41c3401d803a00544b780010046304488f814280470054724854b02ae32b406d89130d36213c3bb8b83196a24f200ec01512de00044948317051a1a6c4268a4d22ea2c3c36185b312c218f4628400180020054074802305b606d404982c301fa007422f84fb036a075c04f833519fe36245a7800910e621c443b818d00f6330c41286fb1ac220447b98c3f0a6603b40a8819d0421007600a80e908be0b6c27d801d007f038c5e780d4803b0054074845f05b613ec0498237003a21cc4388877031a330c3a787c70df635844f98471098a30940c0402380020b6c0118335013e024c0da801501fa03a401f845d08c202f412e804f01c603540eb813f0522022c06080af19fa3ffc439880b19861cd43bc80c702321ce2057c5050a0e02ba060c291027e0c647cc8bd110e60b8c405877b0b521d52057c08b0522129c108872f1f6e02bc562404f80020b6c0da801501fa0b0c0118335013e03a401f804f10e220942f383db10ee1bec05e80d5184a13d40fc86b90d6a0bf205ec01501d20b6c15281b310e621e43c186f90093064c34681d701aa077c09f8d3502ea40fc0b986250ed500fe00082db00460cd404f8093058606d400a80fd01d200fc07180d503ae03040248cfd10e621c466187350ef202f40c140c181161f4c3a687330fb21dd423980bd86e21ce2024c5070a0a13d4148813f043e012418c8f9923fa2f4443983db05c6330c05e84ae8093087c1108210807f000406a800105b606d400a80fd0586008c19a80e90126027c01f804f10e220942f383db10e61d3c7b981510332330c6b08049166e02f4257843f01820c740cf812c81830bd420d40bd88b6110c2378471007606e4040404f85b631fc36180e70639012616d8015036621cc438874f104a08640318f7305ea066416580df05ba013c37181a0807f075c08b830303120f047108b0700ee21cc4388cc3104a35847b985e702a226ba011c001002a03a4011803f0092102c065404981c60b6c15280bd00921b1205ec193054a03a422e811709ea03a406682df0e62026c4ed86e8807f000400a8023058606d407e82db02fe00fc024801c807f0054074845d022e0b6c01f8871036618f4106403f904a13d400a80e908ba045c16f8eb5069e08341ed8fd48047008c0008093058606d400a80fd01d20b6c05e80e3007e03044388d4101971c3c18e40c1812603a452b87770fa63afc0c192dd04420acc00780d509c60a447d340bd80020b0c01182db003a1a0c439874f02fe018a011c00101260b0c0da801501d20b6c01180e3007e1c3c175831c807f038c16d82a5032635c410d87d30e9a1e6c43887d90eea2e7c6b0811c8047000434183d3063900765858409032500060118993000226c45e480bc80030054011896f132626842a08899109e215c42c8ab714ae1ddc3e386fb0df2007422f89f3012e1f4c238800101b6248c0fe803f0436169c05ec939073e266a000c071187e117c11b80011cca3094262817d0a6500064c984f90002266c2d385731132028c6738088800322641cf89391216000409f80a58f9a0922051c13d01ea09241ad83550f9207a429b40898a8214ec07680478c161c542b2403f956e051c3138a570a8206f4023401d803a008c07f890a803b008c4c9801d1336169c427877714ae2adc00a896f1342150444c803f01b6248c0de81fd0c4e051c023c6230fa608840078473047a443a01fc0230ae6008c4858015004626844c9801d1336169c09f805b007e011c044894d109e2adc4b78bb309ea216437c88570df621545008899014608bc34980a505aa14ec26b904906aa10942b68768814b0f443b79049059e)))) (q (q (ReplayFast.packedGroup 6 0x31fc550832500e607ac8fc83588117091493a407b80020074025801512ca24f47d589670b4e22245e4884d10b2444c52686f90a0a141c65b857111f60a5c5ed926f038d012e30e80e1009601a62218186809730b4119909b058e0b2c19781af00a200ec1fa845b0581012622d803a803b00042ec80150d4e007444c896f132624e41d6828d1362213c426885914ae276c37c80491336012c556894d099e28340b980790ea600360348d61001901e609e82d506a90036006877f02c501a629f86230e2e20b40b18e8106e6185a025c53f1362215c37d884f0eee295c55b828d075a22642ec86a70026248c10d81fd21123db40de8fcd00961d54312877f080a0c4c299842f08660372025c28d043626c442689db04ca05cc13381750152213c55b87772112295c0fe853f10ae1bec55888550f723db47e687550c4a006c3bf8b350e561ce44534049857a000200ec0010012005400e80db0d362134526884f03a240f4024804b23f60c6418b8bc1046a24bc2d381e08097187401fc03f0d85012634d884d149a40f442c86f913b607444b2892912ce228448985a7062e2c3c65b84cf046a086c37488a51f9a1b0c029807904b649bc2c940438a0a141c13a401d801200040098aad0bb200744ea884d149a00040098b210c3a00fe31e8320803b262c4988945053a0a34111843b18e1004e30e80e105ea1e4c67b845b088649a2004c0010c3a194c19040038df630fa000c003002a03a4009845f05b613ec00080fd0c5a007401f80e908be0b6c27d81b5045e010c04f83350a8a33fc0d68d89001221c418e80c9104a0bd435285e8808703a422f862d1c9216cc2a58c6d01420dac18e846f029a1f6200ec45f05b613ec0da81d7054a064c36283dd10e621c443b836b19861f1c41287fb0df631b42388e990856131461f809f066a01bc39d83e10a8a17a42c2819d0ae1004e00182db002a03a40008013003a0c74188807b005b093c071401d803a004e00180010c5a155c00988730ef200b418e80630086038c6b882d10482055c05c404380060b6c00a80e9002621cc0168063000221e437c878310e20a94316838715be027c19a853d00921f4a016c0010006004c43b86fb01aa02bc61240138006064c16d800103662c2c19a84f50115000e0218013000218b400a8003005a25bc4d0804b17aa242a025c45f109e295c238846f00fa0dac636899b1d06426469f402d8006004c000862d002a012c01686970d36155c1c684fb03b500b622f884f109a295c526846f005a0822025c93d00962032001c0430002000c34d80f901b5000e0018013002a25bc0218001109e295c07c805d92463e7c48540038546004c000862d0aae000c22f806900ba2654058887319862aac237869b06d60e5c06d40b189f629e42da85110e7e01dc3ff884f0a6a0d2434d407788be295c05b405d89f6117c02e887310e221dc6618aab0f8e1bec23781cf0d2d017627d86c118621914288816d0ae21a6c858873f109e08ec02e40038026010c000801509f601a43a3896719f21b042d58873129e2aac001833a80d3004c27d8043000218b400a8e490b66152c05080db0d36213452689b30d81015622f8c1b14f1013e494893d09f601a2021c0130b4221345268043134236a44994043800216844278a57002618b400a804f12de24e422f8043133611bc741836b04360e5c491404f802616844268a4d109e295c00a8017008613ec91b404388be015400040179b5224a2009c001002e268400980431ed202c44a3810d00f62472021c013003b447c0004013802e26849008933074626c4427884d10b229344ed86f915a600744a38b21154240f41118d21002614dc09f80238ed240fa00ec0171342480449989b1109a29345698977109e1ddc000801d002e26849008933136221345268ad312ee000431680bd018e137200ec0431239005e00080170a7a1514011804f003a01dc656899b128a246c8c7810d016329ec058401d809e008c00b85450a7a007400080cb133644644a2918f0182444c439810d0b4a2aac48d85bf0d35032e344853d0c5a31b4656836b01b6200a027c023002e14f465a4023802e151434586890002013c0118aad019624e44cd828d136216cc045884f109a11044ed865f0241032e01180170a8a000406580db0d36213c4268789149a2c8442d85e509ea022c48d884905a22512045c62d18da0d7c04540cb8a7a31aa011c0170a8a1a2400e80010c5a008c06d869b109e295c06680cb13350336000862d003a005c344802301b61a6c42689db149a213c52b81d10a92151434580cb246e24c448d903d0a0a0c9c2e7404f802e151400e80010c5a013c49c899b12fa0a34636836b13e9013e00b801d000218b40278c6d06d616843448c8481971a2402ac62d203a31b2011c23105ea1e4c4d6845b088601545a94017803a00040118017223e253406589231a7e0b444d4890a81970004011911f00f718b49609099072e1ae4065405580aa00ea00bc0230002005c03b807b01b61a6c4268a4d223e0aec27a80b1800218b42e480b10d2215dc1c083b5086a116c25740b1a286000203dcc11000101de0b3844101622a1a00bc023003a000400a801700f6036c34d884d149a030434d884f14ae070c4268b01149a02bc6188cfd0d8240f44ba85971236191484880770ae2) (q (ReplayFast.packedGroup 6 0x411452b87c7149a1bb437d8bb1098a30c428789ba801b003c00380010bb20054006845f09f60044188880d0e0a444c02a887108060eec3e384c508420f944eb8450802313ec22f801110e621c443b8cc30f8e1bec5d88471098a3a6461f85330f8608ea008c4fb08be144453c8c310d8202c41a48073085a0592007c0070002176400a869b109a2934288800f001b13ec60488fa8013001c00a80090aae00346b8801103ae0b6c074819301c613ec6d4845f04362f3c5048cf310e206fc477814f0f8e3a6403a81150b221cbc0564011801a35c40008009000e0054008896f08be1a6c4278a5708de0dac0ee4011801a000400385d9002a35c434d884d149a005c288800f88be13ec376880d016100360008ab30013001c000861d002a1a9c0088009001a0b6c0748093032613ec406845f0336004c438400da30e0a8c006896f132624e422f89b1075a0a3411181fb16a6213442c8c871f9a257c4ed8c370df20dcc29f806d00f2266c007828505a600e2006c00d0546013c22f828d125e1bac27d880d126221c432985510f8e0f0a008c01105b603a4049819301c636a427d845f10e233cc009c7c70a7a07641e140119ae21764008889912de264c49c89230166117c85883ad0436213c046808501e6321c36f82e106e61dfc11f870917c100466b8800d8bb213ec34d884d149a005c90b845f0dd641143764009800e005411b800905b603a41528193063a13ec22f8da905ea08c4439887110ee330c3e386fb098e30940648a9508aa0d0c0858471001a01f41418254801b21cc3c18cc310e2117c0c6847100ee01b40414009800e0024556894d124a3f1453c4009801203ec0ef80090002001c00a8b3114c6005c90b86eb0069002600080070bb200543538009113225bc4c9893908be13e427e83ad051a26c46438b5303f62cc442b885906e601f44cd86fb0df23d7c051815702c61dfc6738c0c801313ec003c001000e0024025854d0c3a0c841fb8fc30cea3782004c001000e00742e491c8800f000400a800d05b603a4004804b063a0c44016800d00020024025831d04ba024c16d861d002a08bc335809f0a7e00a41418013002200dc1fd844307de001c122803d0d26137482790571b01001e18886c510ee1bec439809f01d2075c08b82b708ba2c24583822b0452001c3e884510cfe14e409f803e80530034000800905b6012c18e83110c3a00a436288790df2004422186bb059e09e201fc6c510e62c1407481d7022e0adc22e8495045608a405540118002002430e801080531874009c01300233b7493a845b1cfe00ea004c00d0126005407482db000218742ec82a5032600440718d710436002400e831d05a21b14048887310e221e40cc87790f121be41ab83d71b7a2e7c6708f6d24c50076000861d00d2000430e80e10052007455185552271007684d82c9035e012435d4009801a064c00880e3043635c41528093002a03a416d81d7000213d428285070012027c29f8029063a0b4400e878b0f3a21cc156835318fe07c40dd87228053187407083f7069d00460ef8010802713d41224011801a0b6c0008013063a024c004809f0a7e018c0c982a5002a03a40eb85d900521b140cd887310e221dc43c84610f061e2437d86f9141a362c0ba8e6502e615ec3a087630022387415581a88053003416d800100260c740498009013e14fc031823703260a9400a80e903ae18742ec84f50a0a141c122927508b600ec0dc801d0f161e74400887300f20c8c29f85370ae21c7c39f8761047e0dcc34784610dde035c12682b50f023a4c55b8a570ad2168c78c8b34803b1e0c3a786ef14190036000801d0096005401f896f132625341d68697109e1ddc0068d3f12460b444f6400d807e00544b7800113260eb434b88570df62154500801d009625347d5899b046e022c006830f061a00a4732806b00f6014c299842715c101ae30e927501520fbc05b812e8053012c4a6830d061e08dc4c983ad0d2e215c37d88551402213c55b899b0a7e176435384f50152116c221803b03720284570842f00d614dc02987d50f9200a409e861716c20922050c433031d022e01f8572801b25bc4c983ad0d2e215c37d8a1713260eb434b88590df2266c267804b129a01e411b88551402213c52b88990bb21a9c27a808b060e2b8421780a908b6110c01d80a100a605c400640a182160612045c3ad0d2e216437c899b0bb2022c0f58ce706b1022e21986971132193c41b825b24de242a01fc001003a012c00a803f0622464c18c831b110a24f413080db121e3eac4a2853f0b4e1a6c4268a4d10aa280442783c503c101ee5e488570df6399493c805388b6110c94080ae807f000400e804b0bb201ec050803f01b60f34427884d10b21ddc3c48a4d0df2022c192832300f22a84029876102d6246426780ae81170f344268a4d109e250c48788850b4e06f4550903d196e173a01fc0a10002007401f82970116240205bc657024e00f2045c283045e000430e85a7222613d4045845b08861ae4464403f8c3a00fc34d40af8a6e1c7c34d884f14ae0d8c2d385a3047e309c9378d54807f2134526803e814301ec000801d0096028406d869b109e21343bb8789149a3eac48d894505a203c46a040a180020074025866b128a080405040a98c3a022a050c5d90d36213442c8a4d0df2) (ReplayFast.packedGroup 6 0x394490786c11762161c0aa400b8022012400d810901c6024c0eb800b08d6008400282c30132233c645886b08ce1be4150881f15d205740ad86e50af21db438f802f2091000600083828117000425a404d80020132042c0010459020e000914c80af000402b4081800219e203dc00111d501de000828680eb00045de407380022d5a038c001178d01be000917880db0004577406b800241b2034c00104e10186000900a80bb000488e40598002454a018c001006101560008b5080a7000444b404f8002267a025c001126d01260008148806f00044b6403580022662019c001134d00b6000895c805300044bd402780020c1200ec0011321005e000894a8023000400b80010022009c00e8029133100760008027004214fc2d380650212004434c884f10aa216455b877714021be45758059133e0094313868d005a0b8c09e84d704820d6c0ad801d041d00b600081090b4e1a6429f8021004a118c346884f156e267c31388590df2215450088250f8e1ddc426802d1296015c49b82070c120edc372815b02e634042ef871a805b169c1688b8309ae056c00386e5102218241db40278022009c48d8a6500022dbc4cc40278002004400585a70d32213c55b8a8115d6009c90889a6804f00042d38699109a293442a8a01109e2a0455b853f004e2484016903d0069009e01b80330b4e1a644268a4d10aa2804588853f078a40f429b876910b21be401382e3240d00ce2d38699109a293442a8a01162214fc1e2903d0ae21c8442c86f9109e1ddc55b846b00920b840ae90891f4e00cc1108e6b181901262d38699109a293442a8a01162214fc1e2903d0ae2096c937804580022422020c4690c3e061a01fc4dd07ea0d3a01ec00113320f142a38a3f09e61f144cf915319fe1cb45e240378b4e1a644268a4d10aa2804588884f24ca14fc55b8a81005a216437c80371eee0c6c93380398e9240fa01bc5a7006b181c436402d8c261aac0e48564805718f4509401d8dca1db2008c01b0042007400d806514ca2a0400840258002009200ec01d003600a65ba8021119d0076000801b00ca0424005865b00422bbc00e85ad12ba29dc4bd84630d360096427884d0fa6134c10d826c803b000400e8021133e196c44b81090d32213c4268859156e1ddc37c85630aca189c0ad80251296015c49b821b0fa6118c37280b512f60b8c53b83b706de2572012c0010cb6225c08484d308c61b944bd876d14ee25741b782d1076e0114824401d8002008432d810908d600742d6855d12ba097c4a58057126e086c53b897b08c63c9459f401d800200844cf860b0c12225c08486bd0b021a64427885710b22adc3bb86fb0df200744a58057126e086c3e980b505c612641db825b0e4a1ea4372815b1f6e159c0178375035605ec189401d80021a6442c86f9109e1ddc4268021133e182c44b810909a60b4423180b512f6435c49b401b8002057a005c0010016052407180e9161a2194661903701a9002e000800b0662244a005c0db0002002c00bc99116f22462005c017003a1a6c4278a81161a000434d88550f72213c3bb8a57156e225c4ae8a670b5a07f40de801b0972358404e868b038a002a00ec00100ca2484440892312221a6c5f285ad06e207ec4278855109a215c822811b0c2618445e6868d14ae280452689db0df611dc6e780f51012096c48d8571064e3eac486401781b6000400b896d18c6244a00bc001002e00745bc8990803b005c63180010d36215c558884f0eee295c00b83b1112e1ce448440178002019449088811232248c5f2869b208a046c309884f10aa213442b8a811402293437d86ad1b9e0ba41a2880900c2245200ac0df1a520382009c6970c2a213a008c0011322046c4e4400788ce16142c18263000e1322000c6d7000100362d5894e801313f40888534800f13e420a4003966e0202000c0150002001c0048011001a03a416d80030126005c27d880d00260c7200bc54d08be18744398cc308de0dac01440138a9a187436086c50c7a0c243f480128007117c16d80e303ae176400e8003063a203410e8fab10e20bb43e9400389f60a8c119802510e221dc0018016804b0a8c22f84fb0a2230c436280170f361ffc6e785350a6600941a585b10056025c3ec8bb50692048a00bca571bee005a00ec45f09f627cc3ec87df14ae29344fb87ff0a2230c46e785351b3a1bb4270853f0b520574510400d8022001c00a800d003900a62e48576803b036c34d884f14ae01744b7401788be3afc4548076802708cc02082128023000400b854d000e005400880e908be0b6c27d8013063a4724406884710e20f6c44e40178022024c0038015002203a422f82db09f608dc00085d900260c74406870510e621c443b818d19861f1c37d84711ac23a642628c2500de10841f2808f0e4e1f12009c007002a0044074845f05b613ec004822f05ea2ed43fe81fe802300342b98009045e000455d8007002a00344b7845f0d36213c52b846f10ae1bec3e3884d2162226411b80010bb2264c1f88d610022253461b8013098a3a64299842107ca01bc14d401388be1a6c4278a571ac207ec1d688570df630fc42c86f9109a42c444c833909f20a14051899b0a7e3f340e680710e3e1f240fa808e80230054006800712de42c403e8009045e0bd4431400f89f6117c427884d10ae))) (q (q (ReplayFast.packedGroup 6 0x2ecc03688590df20a5c03a8011008e005201ec3191b69005602282970066014c01d86c30d8a191c021401180820074007804f00da01145ea884f00662134526903d10aa2804412803516222e6c01e400f802617640208019006e01145ea88590df221345268297006601d4007903d002a004401a803f06120234048807907de311a01fc6c3164a1c32008c0410066006401b804517aa215c37d884d149a01d455e903d0bb2003c42c86f916022154500884f052e00740098b11002214dc3b4803f00e240fa01dc309012a01c200cc0510082004c01d805d00b2015c0258035009e011414b869910aa28048ca88590df2215c37d8ab1003a014c151828100ea49bc02d8019027613d427e84f90a6e1da43e4903f04920c242ad86d30c7a01aa02cc041008a0a5c0198059086d01760208035007601b4027801d008a04240198059052e329c34c8d9f063e213c42a884d104a28045268b1100ee0f147cc811f00bd00ee0208045052e1a6442b86fb004200ec01984fb0101010600d80130042046c02b804080a3004c2a980a6807f01fc018805d185a00fc028404183be311201dc01300fe02840208015012200ec163808b08ca019a053c07f0d25006600c80a6801707b400540af872e002a056cc65001502ae1c3800a8153426400540a3a50e002a050d225001502768e7800a813345740054095a192002a048d00f0015023654f800a811702540054087845e002a042c2590015020e12b800a80ff08c4005407b85e2002a03cc2f3001501860b4800a80630a6400540138016004c0ef803102d2018446c814b001500c60188013052e0112018c00b0036008408d8013032a0e342a081df045e0a0c03c80bb0b5a00c203cc00b0026006c010838d0a82077c1178283066e08042d3803080ab002c117852321c64304268827a8063002c789855f17c1005e025828f0089004e0188079005201fc00d810908c6004c00b840702de0db402a87850ee201ea03fc01b006201e4014801700261a6c4268b010a96042432d8cbf16fd01e6009801b004a005e01880170026006c03f804b04460074042802d0b5a1a64084802100da005c0258223109e1f4c42c86f9109a276c55b804f003a1af4029858100aa020c125807903ca01d41ac4085804201b4847865b0212117c231803714ee00a203fc019003a01fc01685ad0d322134084884f156e216437c90d70052118c61b8b01104a03bc35e80530b020084027806d10a6078c2b2836f045616142bd8837008a02145d183b705aa04e41aa4085854e17a40fb8df50ca101fe19b800a80d304ac00540658212006a01cc4bd001500c60058013003600845f28605070e046a009c00b002600d400d8075006205a42e48039005a007c2d5869f109a21644ed86f9011e020c1ea8054807317240228021009e005c08480850096088c01c80650052118c5124039806e2f5422f8b8480630064005801300ea011400d8021009e005c01a8109003a0a0434d85a7109e215442c926f00b62adc4128a010df200c411781530532287c408815704a60b3c03484d70b1a4122018c01700a6012c041919500f200e2009c01300fe4424018407f8036023404380130b4a022c03f40878036042434d884f109a2a045808a8d010d022e032869b109e295c54081d30d521814045408d8016004c2d288e300fd021626d800a8027006c01080130036042434c884f10ae2a04558808510fe324c34c884f1502251c49f86a911be1514087401380fe006c010869910ae2ac4009887f011a023e608800a811b006c0848699109e2a040428c930d32215c37d88551402213c5408925128e24ec354919511be183c3568347026a105a009c69910ae2ac44278a8114ae04242e380650d5221fc30280130117002c084814b072e0dac0458e6702f224a2045ce671279004e00988fa810f09bc492407f8036008408d84d900fe169c7a9894480ff3d4c4a14069861e333a032c54f1045006611b800b8036019400580db0361002e00d80650212002c00c808b0cb643cc1c78069022e075402440698016022c2a5801b0042006400281b500ca02640848c6f01aa050402482a103ae01a44e4881f027e1524435808700fe2ba435985790df2113c38a823e8117006402482a10036008400281b500ca0264084809f0a8a022c08b84630561022e00d8021003206d404f8545000a019404c8109001601a606a80490542075c35484cb103e04fc434886b01d201f40438ae9103a1bec37c849b06b61c540a081e9194614d422781128033006c03281090016006432d90f3071e01a434d884d16022de47d1802880d3002c00d8019004b16cc32d8c508033006c032802100321a6c5bc81090052013c01a84630a8a009200cc01b00ca0084084800b011a014c0278075006a01142a2869b004a215442b868d08be119c5008ab1006e01a40258019005a16ac1a385ab0d36215c37d8ab1109a276c42a8a010012156c0c5858e8033126c045807d003101a6084869b009e1514012845f006e216437c88551402213c3bb868d00ae005c03482d11a3a2e0c186824306b61c5403e849b005a16ac1a385370fd9022e2e384ab09360e24731810507b21164045408d80362de4032406f95da34bc01d405d865e3eca018c9450b5624ea017c8b70d51004611a8a57005201740378031161e) (ReplayFast.packedGroup 5 0x400286a910d21bec5c5844908250046001800101aa04fc08480070326027c35488671052204443486fb10ca307404985450e9e08941138011028216a429a919509fa0842008c0030002035403f819302121aa44338829076212ac2918f85002213d425286d31d6a18f475982cc8023000c00686a910d21bec6608b8b07be08e422840078002000c0068193013e1aa443388291022217c3d187870a8a0c7403182e705ae0c2c74582ad019e067c0d281a3000d003e001800d0002006c01080050212027c0da86a910ce20a4408885f0f46024c2a28057063a003c08b830308c62bdc3738c3701a2034c3218210801f0004001801b0042015c18e82d7010e001435488690df6219439a880b012606d404f803101aa04fc0078141003e16a46518c41175a046427a8157013a020c081807d004e02fc051809b1d4612a41d390e2801f00c42558054801b00040eb4003809200060018045001a004c03f8297002204240008015015600dc576800f2161000600180130022008402b804b001a196c0848045052e000400e869b0b5a213401689db1602148401485d10a4a1f3c0b786d301360c248134011801a005c0088012802f00340018001003a16b40168039007600cc022829700ea01cc142869b009e213442c8a4d0df207bc01e80228007000c00680ab0c0a0db4102400d8002004c00b800d006a16ac016800b003200da006c01b0212003422f80170026008402b81df00fe00fc5a9886500fa00ba00cc01b0212117c00b80130042015c0ef806100fe00642898084801b004c00d802100ae005c00580610002169403f800d125200644d88085109e0b74540808d1f0a198422b86a90c0a1a1c10b8d8c807f330c5558f5d0b4201f4054402f98aa02b2006c001001a259a00cc0010b4a004c03d807900dd005e0018001003a169c01a40038026006c010805702360812000c0130002000c008c07f1ec100060088019006e006c0848003002601fc00b8aed0002003e03c800e802f004400c80370026006c0108057002e1a744278a570212000c733836b015d0046009801b009a015c0ef80190212000c03f869d109e215442b885914ae2a045008ab10df221fc01f80ad00fa0b747ae808d12ce23ec49489691f0a46543038011083e14dc017403f859e459200cc0130016000a00ac00b00250046009807f02660c541458355059e003e03e80ac801701842e4800b117e2bb40458098800701040228019006e004c007802100ae005c34e88590df2042422f804b009e213c3fd8a57156e01b400e80750002011c0018e66801f010400c8037008a2f544268a4d001e013c00e884f156e)) (q (ReplayFast.packedGroup 4 0x13e43e680890fae16ba007c001000603a43548ae313e5002e0008007001e01a41b6819300160354008831c801f000c000800903be064c00d8021000a06d4003810901aa024c09f86a90e062194434811710161cd437d83e30282328c29a811909ea031404d8a8680130004001801b001e008402b831d051221a437d8008801f006c86b80068013000407540078002000c00d8109004206d40028013001e001c3548865198603a400480611cce3d741b5807d015e18bc04c40138002006c0048021000a035400781930022002c18e40118006396478b400f811e00260008003001a003c0c9801b0042001404f8093001203a44ef810908be1aa443486fb10ca330c0da854501aa04fc6b087650149003e000801b0042015c18e80010006003400d8021000a027c049800901d2277c084845f036a1aa44338829102221a437d88651986151406a813f166e358461f824901861f2432185368013000400d8109001e064c00481170e060352004c0010006003400d8109004206d4002800f0326027c35488671052204443486fb10ca30743c1880b012603540ef80110d1a119c00981410b52328c004886f03160ecc88640138002000c007801b021200840da8005000e1aa400880d510ce20a404985230baa3e1400984f5097e00ac36940138006) (ReplayFast.packedGroup 2 0x30002002400580e9000e013400286a910ca2c1400d865b21e60e3c006811706063942006c00700360094004c003001a0004032800b01d2013400286a910ca330c049809710d61be443486fb1016002400781b508be001c2c080d503be04fc59b8c250492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h58 h59 h61 h76 h84 h97 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u71 Z1150 71),(R u6 Z1915 6),(R Z2751 u125 125)⟩,⟨⟨Z425,Z3907,Z425,Z425⟩,(R Z1374 u123 123),(R (R Z2164 u105 105) u122 122),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u70 Z674 70),(R Z4025 u76 76),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1529 u96 96),(R u48 Z2388 48),Z3353⟩,⟨⟨Z942,Z4134,Z942,Z942⟩,(R u97 Z1725 97),Z2594,Z3574⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3799,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u57 Z1226 57),(R u7 Z1962 7),(R u120 Z2783 120)⟩,⟨⟨Z480,Z3947,Z480,Z480⟩,(R (R Z1424 u76 76) u96 96),Z2214,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z720 71),Z4061,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1547,Z2424,Z3413⟩,⟨⟨Z1017,Z4161,Z1017,Z1017⟩,Z1777,(R Z2645 u123 123),Z3619⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3830,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2818⟩,⟨⟨(R Z550 u44 44),Z3984,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1468,Z2289,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z4081,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R Z1584 u96 96),(R u57 Z2493 57),Z3445⟩,⟨(R u6 Z1067 6),(R Z1823 u44 44),(R u84 Z2682 84),Z3665⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3874,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1334,(R u57 Z2074 57),(R u120 Z2840 120)⟩,⟨⟨Z622,Z4004,Z622,Z622⟩,(R u32 Z1492 32),Z2360,Z3318⟩,⟨⟨(R Z868 u20 20),Z4113,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u97 (R u65 Z1676 65) 97),Z2560,Z3519⟩,⟨Z1105,Z1866,Z2706,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3776,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1156 71),(R Z1926 u46 46),Z2759⟩,⟨⟨Z434,Z3917,Z434,Z434⟩,Z1379,Z2170,(R u57 Z2926 57)⟩,⟨⟨Z682,(R Z4030 u76 76),Z682,Z682⟩,Z1534,Z2393,Z3373⟩,⟨⟨(R u84 Z982 84),Z4139,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1733,Z2613,Z3591⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3806,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1234 57),(R u7 Z1971 7),Z2787⟩,⟨⟨Z493,Z3957,Z493,Z493⟩,Z1440,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4066,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,(R Z2430 u112 112),Z3422⟩,⟨(R Z1027 u5 5),(R u97 Z1784 97),Z2650,Z3635⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3840,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1295 u58 58),Z2011,Z2823⟩,⟨⟨Z580,Z3988,Z580,Z580⟩,(R Z1478 u125 125),(R (R Z2300 u46 46) u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4087,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1593 32),(R u57 Z2506 57),Z3458⟩,⟨(R u6 Z1074 6),Z1830,(R u120 (R u84 Z2686 84) 120),Z3689⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3878,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1346 u59 59),(R Z2086 u33 33),Z2846⟩,⟨⟨Z633,Z4010,Z633,Z633⟩,(R u32 Z1497 32),Z2365,Z3322⟩,⟨⟨(R u84 Z886 84),Z4118,(R u84 Z886 84),(R u84 Z886 84)⟩,(R (R u97 Z1687 97) u105 105),(R Z2566 u58 58),Z3545⟩,⟨(R u7 Z1118 7),Z1880,(R Z2722 u61 61),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1190 84),(R u70 Z1944 70),Z2770⟩,⟨⟨Z443,Z3927,Z443,Z443⟩,(R u32 Z1387 32),Z2188,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z694 7),Z4051,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1538 32),Z2398,Z3380⟩,⟨⟨(R u84 Z1000 84),Z4151,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1752,(R Z2619 u59 59),Z3596⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3816,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1249 121),(R u7 Z1977 7),(R u120 Z2792 120)⟩,⟨⟨Z519,Z3967,Z519,Z519⟩,(R Z1452 u61 61),Z2263,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z739,Z4071,Z739,Z739⟩,Z1573,(R u48 Z2444 48),Z3432⟩,⟨Z1045,Z1799,(R (R Z2673 u20 20) u56 56),Z3645⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3860,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1312,(R Z2034 u56 56),(R Z2831 u56 56)⟩,⟨⟨Z596,Z3994,Z596,Z596⟩,(R u32 Z1482 32),Z2306,(R u128 Z3247 128)⟩,⟨⟨(R u1 Z809 1),Z4103,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1608 32),(R u121 Z2525 121),Z3488⟩,⟨(R u70 Z1089 70),Z1846,(R u120 Z2690 120),Z3696⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3882,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1359,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2858⟩,⟨⟨(R u6 Z644 6),Z4014,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1512,(R Z2379 u112 112),Z3331⟩,⟨⟨Z911,Z4123,Z911,Z911⟩,Z1707,Z2577,Z3557⟩,⟨(R u7 Z1126 7),(R u97 Z1889 97),Z2730,Z3735⟩⟩⟩,⟨⟨⟨⟨Z141,Z3791,Z141,Z141⟩,Z1216,(R u70 Z1950 70),(R Z2779 u56 56)⟩,⟨⟨(R (R (R Z469 u66 66) u73 73) u76 76),Z3937,(R (R (R Z469 u66 66) u73 73) u76 76),(R (R (R Z469 u66 66) u73 73) u76 76)⟩,(R u84 Z1403 84),(R (R Z2195 u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4056,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1543 32),Z2419,Z3386⟩,⟨⟨Z1004,Z4156,Z1004,Z1004⟩,(R Z1769 u33 33),Z2639,Z3614⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3821,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1271,(R u71 Z1993 71),Z2797⟩,⟨⟨Z528,Z3977,Z528,Z528⟩,Z1459,(R (R Z2274 u76 76) u112 112),(R u128 Z3200 128)⟩,⟨⟨(R u32 Z751 32),Z4076,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1579,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3437⟩,⟨Z1057,Z1806,(R u120 Z2678 120),Z3656⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3864,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R Z1320 u122 122),(R u120 Z2049 120),(R u120 Z2836 120)⟩,⟨⟨(R Z606 u5 5),Z3998,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1487,(R (R Z2325 u105 105) u125 125),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z852,Z4108,Z852,Z852⟩,(R (R u32 Z1612 32) u64 64),Z2547,Z3500⟩,⟨(R u70 Z1099 70),Z1851,Z2700,Z3707⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3886,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1370 u123 123),Z2154,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u70 Z664 70),(R Z4020 u76 76),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,(R u48 Z2384 48),Z3339⟩,⟨⟨(R Z921 u20 20),Z4129,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u97 Z1720 97),(R Z2589 u122 122),Z3566⟩,⟨(R u71 Z1139 71),(R Z1902 u69 69),Z2745,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1152 71),(R u6 Z1918 6),(R Z2752 u125 125)⟩,⟨⟨Z428,Z3909,Z428,Z428⟩,Z1375,(R (R Z2166 u105 105) u122 122),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u70 Z676 70),(R Z4026 u76 76),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1530 u96 96),(R u48 Z2389 48),Z3357⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4135,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,(R u97 Z1727 97),Z2597,Z3575⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3801,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1229 57),(R u7 Z1965 7),Z2784⟩,⟨⟨Z481,Z3949,Z481,Z481⟩,Z1428,(R (R Z2217 u105 105) u123 123),(R u128 Z3097 128)⟩,⟨⟨(R u71 Z723 71),Z4062,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1549,Z2425,Z3415⟩,⟨⟨Z1019,Z4165,Z1019,Z1019⟩,Z1778,(R Z2646 u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3833,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2819⟩,⟨⟨(R Z551 u44 44),Z3985,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1471,Z2294,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z4083,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,(R Z1585 u96 96),(R u57 Z2497 57),Z3446⟩,⟨(R u6 Z1069 6),(R Z1824 u44 44),(R u84 Z2683 84),Z3666⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1336,(R u57 Z2076 57),(R u120 Z2841 120)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4005,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u32 Z1493 32),Z2361,Z3319⟩,⟨⟨(R Z871 u20 20),Z4114,(R Z871 u20 20),(R Z871 u20 20)⟩,(R u97 (R u65 Z1679 65) 97),(R Z2562 u58 58),Z3521⟩,⟨Z1110,(R (R Z1874 u5 5) u33 33),Z2710,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3778,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1158,(R u70 Z1938 70),Z2760⟩,⟨⟨Z437,Z3919,Z437,Z437⟩,(R u32 Z1381 32),Z2181,(R u57 Z2927 57)⟩,⟨⟨Z686,(R Z4031 u76 76),Z686,Z686⟩,(R u32 Z1535 32),Z2394,Z3375⟩,⟨⟨(R u84 Z986 84),Z4147,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1736,(R Z2615 u59 59),Z3593⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3809,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1235 57),(R u7 Z1973 7),Z2788⟩,⟨⟨Z495,Z3959,Z495,Z495⟩,Z1449,Z2251,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4067,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1560,(R Z2431 u112 112),Z3424⟩,⟨Z1032,(R u97 Z1786 97),Z2655,Z3641⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3854,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1301,(R u48 Z2013 48),Z2824⟩,⟨⟨Z583,Z3991,Z583,Z583⟩,(R Z1479 u125 125),(R (R Z2301 u46 46) u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4088,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1595 32),(R u121 Z2516 121),Z3477⟩,⟨(R u6 Z1076 6),Z1832,Z2687,Z3690⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3879,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1347 u59 59),Z2117,Z2847⟩,⟨⟨(R u6 Z635 6),Z4011,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1499,Z2372,Z3323⟩,⟨⟨Z889,Z4120,Z889,Z889⟩,Z1693,(R Z2567 u58 58),Z3546⟩,⟨(R u7 Z1120 7),(R u97 Z1883 97),(R Z2725 u61 61),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u120 Z1193 120),(R u70 Z1946 70),Z2771⟩,⟨⟨Z446,Z3929,Z446,Z446⟩,(R u32 Z1388 32),(R (R Z2191 u44 44) u59 59),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4052,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1539 32),Z2399,Z3382⟩,⟨⟨(R u84 Z1001 84),Z4152,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1754,(R Z2620 u59 59),Z3602⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3817,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1255 121),(R u7 Z1978 7),(R u120 Z2793 120)⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u76 76),Z3969,(R (R (R Z521 u67 67) u73 73) u76 76),(R (R (R Z521 u67 67) u73 73) u76 76)⟩,(R Z1453 u61 61),(R Z2270 u112 112),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4072,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1575,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3433⟩,⟨(R (R Z1051 u69 69) u81 81),Z1800,(R u120 Z2674 120),Z3651⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1317 u122 122),Z2038,(R u120 Z2833 120)⟩,⟨⟨Z599,Z3995,Z599,Z599⟩,(R u32 Z1483 32),Z2311,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4104,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1609 32) u64 64),(R u121 (R u97 Z2528 97) 121),Z3489⟩,⟨(R u70 Z1091 70),Z1847,(R u120 (R u84 Z2691 84) 120),Z3699⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3883,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1360,(R (R Z2141 u44 44) u58 58),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u6 Z647 6),(R Z4016 u76 76),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1513,(R Z2381 u112 112),Z3333⟩,⟨⟨Z913,Z4125,Z913,Z913⟩,Z1710,Z2579,Z3559⟩,⟨(R u7 Z1127 7),(R u97 Z1890 97),Z2736,Z3737⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 Z1220 57),(R u70 Z1951 70),(R u120 Z2780 120)⟩,⟨⟨Z474,Z3939,Z474,Z474⟩,Z1405,(R Z2196 u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4057,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1544 32),Z2420,Z3388⟩,⟨⟨Z1006,Z4157,Z1006,Z1006⟩,Z1771,(R Z2641 u123 123),Z3615⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3823,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1274,(R u71 Z1997 71),Z2804⟩,⟨⟨Z533,(R Z3979 u76 76),Z533,Z533⟩,Z1460,(R (R Z2275 u76 76) u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4078,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1581 u96 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3439⟩,⟨(R u6 Z1060 6),Z1811,(R u120 Z2679 120),Z3658⟩⟩,⟨⟨⟨Z315,Z3866,Z315,Z315⟩,(R Z1321 u122 122),(R Z2059 u112 112),(R u120 Z2837 120)⟩,⟨⟨Z609,Z4001,Z609,Z609⟩,Z1488,(R Z2326 u125 125),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z854,Z4110,Z854,Z854⟩,(R (R u32 Z1613 32) u64 64),Z2551,Z3501⟩,⟨(R u70 Z1100 70),Z1852,Z2701,Z3708⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3895,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1371 u123 123),Z2156,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u70 Z667 70),(R Z4021 u76 76),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,(R u48 Z2385 48),Z3341⟩,⟨⟨(R u84 Z929 84),Z4130,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u97 Z1721 97),(R Z2591 u122 122),Z3569⟩,⟨(R u71 Z1142 71),Z1905,(R Z2747 u125 125),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1153 71),(R u6 Z1921 6),Z2753⟩,⟨⟨Z431,Z3911,Z431,Z431⟩,(R u32 Z1376 32),(R (R Z2167 u105 105) u122 122),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R u70 Z677 70),(R Z4027 u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1531 u96 96),(R u48 Z2390 48),Z3359⟩,⟨⟨(R u84 Z978 84),Z4137,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1730,Z2600,Z3578⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3803,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1231 57),(R u7 Z1967 7),Z2785⟩,⟨⟨Z484,Z3951,Z484,Z484⟩,Z1434,(R (R Z2219 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4063,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1550,Z2427,Z3417⟩,⟨⟨Z1022,Z4166,Z1022,Z1022⟩,Z1780,Z2647,Z3632⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3835,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2820⟩,⟨⟨(R Z552 u44 44),Z3986,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1476 u125 125),(R (R Z2297 u46 46) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4084,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1588 32),(R u57 Z2499 57),Z3452⟩,⟨(R u6 Z1071 6),(R Z1825 u44 44),(R u120 Z2684 120),Z3670⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3876,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1344 u59 59),(R u57 Z2080 57),Z2843⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4006,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u32 Z1494 32),Z2362,Z3320⟩,⟨⟨(R u84 Z882 84),Z4116,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u97 (R u65 Z1682 65) 97),(R Z2563 u58 58),Z3522⟩,⟨(R u7 Z1113 7),(R (R Z1875 u5 5) u33 33),Z2713,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3780,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1163,(R u70 Z1940 70),Z2761⟩,⟨⟨Z440,Z3921,Z440,Z440⟩,(R u32 Z1382 32),Z2183,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z688 7),Z4048,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1536 32),Z2395,Z3376⟩,⟨⟨(R u84 Z998 84),Z4148,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1745 u66 66),(R Z2616 u59 59),Z3594⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3810,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1237,(R u7 Z1974 7),(R u120 Z2790 120)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,(R Z1450 u61 61),Z2252,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4068,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,(R Z2432 u112 112),Z3425⟩,⟨Z1034,Z1789,Z2661,Z3642⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3858,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1303,(R u48 Z2016 48),(R Z2829 u56 56)⟩,⟨⟨Z586,Z3992,Z586,Z586⟩,(R Z1480 u125 125),(R Z2302 u61 61),(R u128 Z3245 128)⟩,⟨⟨(R u1 Z806 1),Z4089,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1599 32),(R u121 Z2519 121),Z3483⟩,⟨(R u6 Z1077 6),Z1834,(R u84 Z2688 84),Z3691⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3880,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1348 u59 59),Z2126,Z2849⟩,⟨⟨(R u6 Z638 6),Z4012,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1500,Z2374,Z3327⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4121,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1704,Z2570,Z3547⟩,⟨(R u7 Z1122 7),(R u97 Z1884 97),(R Z2726 u61 61),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u120 (R u84 Z1196 84) 120),(R u70 Z1947 70),(R Z2776 u56 56)⟩,⟨⟨Z466,Z3933,Z466,Z466⟩,Z1391,(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨(R u7 Z697 7),Z4053,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1540 32),Z2401,Z3384⟩,⟨⟨(R u84 Z1002 84),Z4153,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1763,Z2626,Z3611⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3818,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1263 u73 73) u81 81),(R u71 Z1988 71),(R u120 Z2794 120)⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u76 76),Z3973,(R (R (R Z522 u67 67) u73 73) u76 76),(R (R (R Z522 u67 67) u73 73) u76 76)⟩,(R Z1454 u61 61),(R (R Z2271 u76 76) u112 112),(R u128 Z3198 128)⟩,⟨⟨(R u48 Z746 48),Z4074,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1576,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3434⟩,⟨(R (R Z1053 u69 69) u81 81),Z1802,Z2675,Z3652⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1318 u122 122),(R u120 Z2040 120),(R u120 Z2834 120)⟩,⟨⟨(R Z601 u5 5),Z3996,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1484 32),Z2317,(R u128 Z3291 128)⟩,⟨⟨Z814,Z4106,Z814,Z814⟩,(R (R u32 Z1610 32) u64 64),(R u121 (R u97 Z2531 97) 121),Z3491⟩,⟨(R u70 Z1093 70),Z1848,(R u120 (R u84 Z2692 84) 120),Z3701⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3884,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1362,(R (R Z2142 u46 46) u58 58),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u6 Z650 6),(R Z4017 u76 76),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1514,Z2382,Z3335⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,(R Z1715 u33 33),Z2583,Z3563⟩,⟨(R u7 Z1129 7),Z1892,Z2738,Z3739⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1223 57),Z1952,(R u120 Z2781 120)⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,(R u84 Z1410 84),Z2201,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u7 Z704 7),Z4058,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1545,Z2421,Z3390⟩,⟨⟨Z1008,Z4159,Z1008,Z1008⟩,(R u97 Z1774 97),(R Z2642 u123 123),Z3616⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3824,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1277,(R u71 Z1999 71),Z2806⟩,⟨⟨Z538,(R Z3980 u76 76),Z538,Z538⟩,Z1465,Z2276,Z3211⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4079,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1582 u96 96),Z2488,Z3441⟩,⟨(R u6 Z1063 6),Z1812,(R u120 (R u84 Z2680 84) 120),Z3661⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3868,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1322,(R u57 Z2067 57),(R u120 Z2838 120)⟩,⟨⟨Z610,Z4002,Z610,Z610⟩,Z1490,(R (R Z2327 u105 105) u125 125),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z863,Z4111,Z863,Z863⟩,(R u97 (R u65 Z1670 65) 97),Z2554,Z3505⟩,⟨(R u70 Z1102 70),Z1854,Z2703,Z3710⟩⟩,⟨⟨⟨Z421,Z3900,Z421,Z421⟩,(R Z1372 u123 123),Z2158,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u70 Z668 70),(R Z4022 u76 76),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,(R u48 Z2386 48),Z3351⟩,⟨⟨(R u84 Z931 84),Z4131,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u97 Z1722 97),(R Z2592 u122 122),Z3570⟩,⟨(R u71 Z1144 71),(R u6 Z1909 6),(R Z2748 u125 125),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3775,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u71 Z1155 71),(R u6 Z1924 6),Z2758⟩,⟨⟨Z433,Z3915,Z433,Z433⟩,Z1378,(R (R Z2168 u105 105) u122 122),(R u120 Z2908 120)⟩,⟨⟨(R u70 Z679 70),(R Z4029 u76 76),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1533 u96 96),(R u48 Z2392 48),Z3372⟩,⟨⟨(R u84 Z981 84),Z4138,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1731,Z2606,Z3589⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3805,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1232 57),(R u7 Z1968 7),Z2786⟩,⟨⟨Z490,Z3955,Z490,Z490⟩,Z1439,(R (R Z2220 u105 105) u123 123),Z3158⟩,⟨⟨(R u71 Z727 71),Z4065,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1552,(R Z2429 u112 112),Z3420⟩,⟨⟨(R Z1025 u5 5),Z4167,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u97 Z1783 97),Z2649,Z3633⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3837,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1294 u58 58),Z2005,Z2821⟩,⟨⟨(R Z553 u44 44),Z3987,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1477 u125 125),(R (R Z2299 u46 46) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4085,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),(R u57 Z2503 57),Z3456⟩,⟨(R u6 Z1073 6),Z1826,(R u120 Z2685 120),Z3677⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3877,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1345 u59 59),(R u57 Z2083 57),Z2845⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4009,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u32 Z1496 32),Z2363,Z3321⟩,⟨⟨(R u84 Z884 84),Z4117,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u97 (R u65 Z1685 65) 97),(R Z2565 u58 58),Z3524⟩,⟨(R u7 Z1116 7),(R u97 Z1879 97),(R Z2721 u61 61),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3782,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1186 u20 20) u56 56),(R u70 Z1941 70),Z2762⟩,⟨⟨Z442,Z3925,Z442,Z442⟩,Z1385,Z2185,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z691 7),Z4049,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1537 32),Z2396,Z3378⟩,⟨⟨(R u84 Z999 84),Z4150,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1746,(R Z2618 u59 59),Z3595⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3811,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1246 121),(R u7 Z1976 7),(R u120 Z2791 120)⟩,⟨⟨Z500,Z3965,Z500,Z500⟩,(R Z1451 u61 61),Z2257,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z735,Z4070,Z735,Z735⟩,Z1572,(R Z2433 u112 112),Z3427⟩,⟨Z1039,(R Z1797 u67 67),(R (R Z2672 u20 20) u56 56),Z3644⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3859,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1307,(R u48 Z2022 48),(R Z2830 u56 56)⟩,⟨⟨Z590,Z3993,Z590,Z590⟩,Z1481,Z2304,(R u128 Z3246 128)⟩,⟨⟨(R u1 Z808 1),Z4102,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1601 32),(R u121 (R u97 Z2522 97) 121),Z3486⟩,⟨(R u70 Z1086 70),Z1839,(R u84 Z2689 84),Z3692⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3881,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1354,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2850⟩,⟨⟨(R u6 Z641 6),Z4013,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1506,(R Z2377 u112 112),Z3328⟩,⟨⟨Z898,Z4122,Z898,Z898⟩,Z1705,Z2574,Z3550⟩,⟨(R u7 Z1124 7),Z1886,Z2729,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u120 (R u84 Z1202 84) 120),(R u70 Z1949 70),(R Z2777 u56 56)⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u76 76),Z3935,(R (R (R Z468 u66 66) u73 73) u76 76),(R (R (R Z468 u66 66) u73 73) u76 76)⟩,(R u32 Z1394 32),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4054,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1541 32),Z2408,Z3385⟩,⟨⟨(R u84 Z1003 84),Z4155,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1768 u33 33),Z2633,Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3820,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,(R u71 Z1991 71),Z2796⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u76 76),Z3975,(R (R (R Z524 u67 67) u73 73) u76 76),(R (R (R Z524 u67 67) u73 73) u76 76)⟩,Z1457,(R (R Z2272 u76 76) u112 112),(R u128 Z3199 128)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4075,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1578,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3436⟩,⟨(R (R Z1055 u69 69) u81 81),Z1805,(R u84 Z2677 84),Z3654⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1319 u122 122),(R u120 Z2043 120),(R u120 Z2835 120)⟩,⟨⟨(R Z602 u5 5),Z3997,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1485 32),(R (R Z2323 u105 105) u125 125),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z845,Z4107,Z845,Z845⟩,(R (R u32 Z1611 32) u64 64),Z2541,Z3498⟩,⟨(R u70 Z1095 70),Z1850,(R u84 Z2693 84),Z3706⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3885,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1365,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z656 u46 46),(R Z4018 u76 76),(R Z656 u46 46),(R Z656 u46 46)⟩,Z1516,(R u48 Z2383 48),Z3337⟩,⟨⟨(R Z919 u20 20),Z4127,(R Z919 u20 20),(R Z919 u20 20)⟩,(R Z1716 u33 33),(R Z2588 u122 122),Z3564⟩,⟨(R u7 Z1130 7),(R u97 Z1895 97),Z2742,Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z3795,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,(R u57 Z1225 57),Z1958,(R u120 Z2782 120)⟩,⟨⟨Z478,(R Z3943 u76 76),Z478,Z478⟩,(R u84 Z1416 84),Z2203,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4060,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1546,Z2422,Z3412⟩,⟨⟨Z1013,Z4160,Z1013,Z1013⟩,(R u97 Z1775 97),(R Z2644 u123 123),Z3618⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3825,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1286,(R u71 Z2000 71),Z2817⟩,⟨⟨(R Z549 u44 44),Z3983,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1466,Z2287,Z3231⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4080,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1583 u96 96),(R u57 Z2490 57),Z3443⟩,⟨(R u6 Z1065 6),Z1818,Z2681,Z3663⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3873,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1330,(R u57 Z2070 57),(R u120 Z2839 120)⟩,⟨⟨Z616,Z4003,Z616,Z616⟩,Z1491,(R (R Z2328 u105 105) u125 125),Z3317⟩,⟨⟨(R Z866 u20 20),Z4112,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u97 (R u65 Z1673 65) 97),Z2557,Z3517⟩,⟨(R u70 Z1103 70),Z1860,Z2704,Z3712⟩⟩,⟨⟨⟨Z424,(R Z3903 u76 76),Z424,Z424⟩,(R Z1373 u123 123),Z2161,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u70 Z670 70),(R Z4023 u76 76),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1528 u96 96),(R u48 Z2387 48),Z3352⟩,⟨⟨(R u84 Z933 84),Z4133,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u97 Z1724 97),(R Z2593 u122 122),Z3572⟩,⟨(R u71 Z1148 71),(R u6 Z1912 6),(R Z2750 u125 125),Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
