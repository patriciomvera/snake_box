import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16980385985) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 12080021521) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401697964) (lf 139103053717661)) (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 123157785346106) (lf 58827831894059) (lf 58827831894059)) (lf 954875284410613892) (lf 59930430971941)) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (lf 12953460909) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 14832345243) (lf 10200743941) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 188022797254678) (lf 203416228479026))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 69825364451407)) (node (node (lf 1319057) (lf 3391803) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 14630469704) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57729259987013) (lf 1062977070778040484)) (node (node (lf 18143619751945) (lf 3391851) (lf 18143619751945) (lf 18143619751945)) (lf 12550824099) (lf 8781650092566125297862) (lf 15906726093)) (node (node (lf 4228112407) (lf 15033171973) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 12765570287955625000986) (lf 206716307046456))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 319523) (lf 125354526933016) (lf 319523) (lf 319523)) (lf 1597507) (lf 53332690051153)) (node (node (lf 10403111059) (lf 3408201) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 128657491050586) (lf 12685025453) (lf 12685025453)) (lf 129206509478091) (lf 8121032805)) (node (node (lf 7969822190145161560200) (lf 3473779) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 680003) (lf 8523735147)) (node (node (lf 53328528777241) (lf 10200743943) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 999920078253801626) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3277089) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 139649252048936) (lf 128105521160359) (lf 128105521160359)) (lf 46734143692867) (lf 876643)) (node (node (lf 83417800140907063963435012) (lf 3408215) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 7315529805) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3473789) (lf 981871590655615122) (lf 981871590655615122)) (lf 3422871575) (lf 1531270608053633044) (lf 1958125)) (node (node (lf 2885984291) (lf 15033171975) (lf 2885984291) (lf 2885984291)) (lf 11658900734477227884572) (lf 68725718556749) (lf 140204310257855)))) (node (node (node (node (lf 548883) (lf 1843393) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 1572881) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 9298167940976408625308)) (node (node (lf 1433735) (lf 3424565) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 138550948364346) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1026937276964839556) (lf 13134550210374361710628)) (node (node (lf 2080579607) (lf 3457381) (lf 2080579607) (lf 2080579607)) (lf 434227) (lf 7449731147) (lf 1941613)) (node (node (lf 12684861589) (lf 12080021509) (lf 12684861589) (lf 12684861589)) (lf 106115288703129) (lf 136904298930389) (lf 1859795))) (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299262110) (lf 123710025195727)) (node (node (lf 1543675923) (lf 3277117) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 16643981384) (lf 3020251173) (lf 3020251173)) (lf 12101424440460528091144) (lf 7047241799)) (node (node (lf 10330428900450345582600) (lf 3195245) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834789) (lf 12396576851988690042896) (lf 130307900350637)) (node (node (lf 10805829783) (lf 15704342533) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 122610379350227) (lf 136905775456473))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95668787273862) (lf 139648178307096) (lf 95668787273862) (lf 95668787273862)) (lf 5570617411) (lf 1585320401457250336)) (node (node (lf 14161240211) (lf 3162443) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 125359358771296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416439491) (lf 8121032745)) (node (node (lf 10404224882845128286226) (lf 3408249) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 14698586323) (lf 69826438324271)) (node (node (lf 106113677910173) (lf 12080021511) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 53332555817045) (lf 139104060407996))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 116560312827956) (lf 128104447385737) (lf 128104447385737)) (lf 55531042021443) (lf 7181459491)) (node (node (lf 99516071190675) (lf 3539287) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 14027432139) (lf 59930565173291)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (lf 1396146674166186006) (lf 119311307415701) (lf 1958097)) (node (node (lf 3422904355) (lf 15704342535) (lf 3422904355) (lf 3422904355)) (lf 139101174472891) (lf 123709890977997) (lf 2089213)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 14227767313) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 6510338127)) (node (node (lf 1695919) (lf 3359031) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 14631305306) (lf 129204227498147) (lf 129204227498147)) (lf 5302198343) (lf 128108474425509)) (node (node (lf 87421443301523) (lf 3408231) (lf 87421443301523) (lf 87421443301523)) (lf 483379) (lf 14027448523) (lf 68726792478797)) (node (node (lf 1302559) (lf 1572869) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 136354476007636) (lf 17114800375))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 92369177608216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3547567) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 123159530176596) (lf 4094009381) (lf 4094009381)) (lf 1663051) (lf 7449894951)) (node (node (lf 119307817394325) (lf 3162479) (lf 119307817394325) (lf 119307817394325)) (lf 33538930286613) (lf 15101206733) (lf 15906676941)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 105016045559987) (lf 121510733439131) (lf 16711884985))) (node (node (node (lf 237585) (lf 3490073) (lf 237585) (lf 237585)) (node (lf 22542605918217) (lf 11274879016) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 15101321377)) (node (node (lf 46730922074131) (lf 3211601) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 102814874558611) (lf 3506553) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 14698569875) (lf 17114718443)) (node (node (lf 123705863938201) (lf 1572871) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 51133398294557) (lf 210015244632126))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 128654940913716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 15772442819)) (node (node (lf 117110136283283) (lf 3490139) (lf 117110136283283) (lf 117110136283283)) (lf 1369121227842879504) (lf 14027432133) (lf 13355938164705535475754)) (node (node (lf 4093911069) (lf 3506559) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 990910679573217428) (lf 1941681)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 139103053766869) (lf 17114800321)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 15033171985) (lf 99517145063587) (lf 99517145063587)) (lf 11732696719070832476190) (lf 69825498701855)) (node (node (lf 270353) (lf 3506487) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 16644571256) (lf 129205167055019) (lf 129205167055019)) (lf 647239) (lf 130307766132901)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 16040714443) (lf 13429720636300764741676)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 136901614182553) (lf 1794139) (lf 206716307046456))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 10201137176) (lf 2751782947) (lf 2751782947)) (lf 12953559225) (lf 9371954918371161129118)) (node (node (lf 82814444134824463330082835) (lf 3195205) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 1612345847780524070)) (node (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363446580124630417428) (lf 6107603027) (lf 139104127590605)) (node (node (lf 14966841503) (lf 139271) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 122610245001371) (lf 68726792364093))) (node (node (node (lf 630813) (lf 3244315) (lf 630813) (lf 630813)) (node (lf 89464347826474012186542088) (lf 125355600674856) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161633475) (lf 827491)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 15638241449)) (node (node (lf 120407194820755) (lf 3375485) (lf 120407194820755) (lf 120407194820755)) (lf 4228325399) (lf 46734814781461) (lf 17114718383)) (node (node (lf 8265006124671624741008) (lf 14227767303) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860061) (lf 68725987057749) (lf 17114783935))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 12886425658) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747289283) (lf 57731139264549)) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (lf 11879702697) (lf 15906480325) (lf 131407411962027)) (node (node (lf 6241624093) (lf 139269) (lf 6241624093) (lf 6241624093)) (lf 8120639529) (lf 6376022087) (lf 1071986469257216176)) (node (node (lf 12013854883) (lf 10200743953) (lf 12013854883) (lf 12013854883)) (lf 139101174472885) (lf 123709890928845) (lf 2072825))))) (node (node (node (node (node (lf 155655) (lf 2040033) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 9298167940976811344076)) (node (node (lf 1433745) (lf 3211569) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 125356808634426) (lf 58827831861283) (lf 58827831861283)) (lf 1026932878448541828) (lf 59930162274341)) (node (node (lf 1677910035) (lf 3375461) (lf 1677910035) (lf 1677910035)) (lf 12953460905) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 10805813397) (lf 10201636888) (lf 10805813397) (lf 10805813397)) (lf 66524279021593) (lf 188021991850006) (lf 2023651))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 15704662122) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 69825364451359)) (node (node (lf 1450129) (lf 3440955) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 15033172040) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453641) (lf 1044961022799544484)) (node (node (lf 10330428900450345598996) (lf 3441003) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550824083) (lf 1712209) (lf 15906726061)) (node (node (lf 6375596055) (lf 15033475168) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 12765570287955624935450) (lf 16712130793))) (node (node (node (lf 1630343) (lf 3522835) (lf 1630343) (lf 1630343)) (node (lf 385063) (lf 128653061865496) (lf 385063) (lf 385063)) (lf 4765294659) (lf 1585320401457348688)) (node (node (lf 12013723795) (lf 3424585) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 136354072559706) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 7047258185)) (node (node (lf 1269787) (lf 3506547) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 679955) (lf 7449960527)) (node (node (lf 10625473221738958618640) (lf 10201653272) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 102816351084699) (lf 990912328639266970) (lf 16980484317))) (node (node (node (lf 1286277) (lf 3391779) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 102266661453876) (lf 128104447402121) (lf 128104447402121)) (lf 55530236715075) (lf 811075)) (node (node (lf 83418980732527781374738436) (lf 3424599) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 6241755205) (lf 61030211084363)) (node (node (lf 981886983818403986) (lf 3506557) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228177943) (lf 1531274456545656852) (lf 1958121)) (node (node (lf 3422855203) (lf 15033491552) (lf 3422855203) (lf 3422855203)) (lf 106115557187765) (lf 68725718556701) (lf 140203773386943)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144052860462039232) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 1573009) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 1826911)) (node (node (lf 1695879) (lf 3473717) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 139650460008506) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 204823) (lf 3506533) (lf 204823) (lf 204823)) (lf 3959857203) (lf 6375989319) (lf 68726792478821)) (node (node (lf 14832345237) (lf 12080685108) (lf 14832345237) (lf 14832345237)) (lf 136902151184565) (lf 123709622493337) (lf 1859763))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689390) (lf 140202833862875)) (node (node (lf 1812111379) (lf 3309885) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 16912449608) (lf 4094009387) (lf 4094009387)) (lf 12101532526851584983048) (lf 7449944135)) (node (node (lf 101715094462613) (lf 3244397) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834773) (lf 12396644407632502292496) (lf 139104127639757)) (node (node (lf 12819112095) (lf 15704563818) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 122610379350219) (lf 136905775456441))) (node (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668720124038) (lf 98967321215016) (lf 95668720124038) (lf 95668720124038)) (lf 6644359235) (lf 1585320401323032608)) (node (node (lf 7748434236364146507923) (lf 3195211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (lf 129206509461699) (lf 7047028777)) (node (node (lf 10404368998033204142098) (lf 3424633) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 14295916739) (lf 8523735119)) (node (node (lf 123705863954589) (lf 12080701492) (lf 123705863954589) (lf 123705863954589)) (lf 846779546229620890) (lf 53332555817037) (lf 2089087))) (node (node (node (lf 1679517) (lf 3195173) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 119858847760436) (lf 128105521225897) (lf 128105521225897)) (lf 46734412161093) (lf 15772459235)) (node (node (lf 117108257235091) (lf 3359067) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 13758980293) (lf 61030076801099)) (node (node (lf 4093878299) (lf 3408255) (lf 4093878299) (lf 4093878299)) (lf 1396149973103722518) (lf 121510330671253) (lf 1941737)) (node (node (lf 6644129827) (lf 15704580202) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 139103322218715) (lf 17114833089)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 14228267092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 8523620447)) (node (node (lf 927837191354318982) (lf 3408183) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 15033958496) (lf 129205167038635) (lf 129205167038635)) (lf 5302198343) (lf 130307497681093)) (node (node (lf 83573018345606) (lf 3424615) (lf 83573018345606) (lf 83573018345606)) (lf 417827) (lf 14027448519) (lf 68726792478765)) (node (node (lf 2214846491) (lf 1572997) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 123159866671256) (lf 17047683319))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 98966247473176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421881) (lf 1144037465621479630)) (node (node (lf 3422740499) (lf 3391811) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 58829979623499) (lf 7449665575)) (node (node (lf 119307280490633) (lf 3285391) (lf 119307280490633) (lf 119307280490633)) (lf 33538661720085) (lf 1008921229322190992) (lf 15906676909)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 121510733373595) (lf 136904835801273))) (node (node (node (lf 368657) (lf 3522841) (lf 368657) (lf 368657)) (node (lf 31338833174537) (lf 116559507521576) (lf 31338833174537) (lf 31338833174537)) (lf 13624713411) (lf 15101272225)) (node (node (lf 29139004465171) (lf 3342673) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 120407060603027) (lf 3539321) (lf 120407060603027) (lf 120407060603027)) (lf 4228325427) (lf 1744981) (lf 16040943823)) (node (node (lf 123708011454617) (lf 1572999) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504349) (lf 68725718605901) (lf 210015244501054))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 136351522422836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926090784102505085681668) (lf 15772442787)) (node (node (lf 99516339658901) (lf 3277149) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 14832771277) (lf 13355929156955920744490)) (node (node (lf 6241394717) (lf 1105925) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 972894631594852500) (lf 1908945)) (node (node (lf 12013838499) (lf 16912539772) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 121510733455517) (lf 2089185)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 15033573472) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 6376087631)) (node (node (lf 401425) (lf 3522871) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 16913006716) (lf 129205167022243) (lf 129205167022243)) (lf 13356253318) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3211625) (lf 18143619768341) (lf 18143619768341)) (lf 12550840499) (lf 14966972615) (lf 13429788191944845393964)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 864792845361676440) (lf 52233044189211) (lf 25233924152))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 116558433779736) (lf 3154452519) (lf 3154452519)) (lf 106115557105825) (lf 1144037465621381278)) (node (node (lf 10134659219) (lf 3227973) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 1612349146718060582)) (node (node (lf 7969822190145161576596) (lf 3359091) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464594523139899412) (lf 5704933443) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 120410684874907) (lf 208915598770268))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 128654135607336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235375299) (lf 7181475939)) (node (node (lf 46731190542357) (lf 3473749) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 7315497035) (lf 136904835899561)) (node (node (lf 120409073901723) (lf 3391869) (lf 120409073901723) (lf 120409073901723)) (lf 3825524759) (lf 51132995510293) (lf 140203773485263)) (node (node (lf 8265006124671490523280) (lf 14228185172) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570810925) (lf 53332555767837) (lf 17114718431))) (node (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 12482838586) (lf 1400875) (lf 1400875)) (lf 125907840311491) (lf 59930162520133)) (node (node (lf 6641530511650192507012) (lf 3408225) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460911) (lf 15906611405) (lf 131407411765419)) (node (node (lf 10805813403) (lf 1187845) (lf 10805813403) (lf 10805813403)) (lf 8120639513) (lf 6376022039) (lf 811091)) (node (node (lf 15235080355) (lf 10201735192) (lf 15235080355) (lf 15235080355)) (lf 139100905971885) (lf 139103322218709) (lf 16980582593))))) (node (node (node (node (node (lf 286727) (lf 2040001) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 9298167940976811344028)) (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026937276495052932) (lf 13134568226422340206660)) (node (node (lf 1677910035) (lf 3391845) (lf 1677910035) (lf 1677910035)) (lf 7084346957107568115856) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 12684894365) (lf 11274616837) (lf 12684894365) (lf 12684894365)) (lf 11511308765289616048152) (lf 188022797156374) (lf 2023635))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 16643981329) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 8523604047)) (node (node (lf 1712273) (lf 3522875) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 15301640264) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 57729796874309) (lf 1062975421309026468)) (node (node (lf 10330428896601853558792) (lf 3457387) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 837768498751226002) (lf 53331750412361) (lf 139104127639781)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 12765561280206010400794) (lf 16712130777))) (node (node (node (lf 1122313) (lf 3178773) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 136349643374616) (lf 96218610196643) (lf 96218610196643)) (lf 5033730115) (lf 1585320401457348640)) (node (node (lf 14161207443) (lf 3457353) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 138553095848026) (lf 15906218149) (lf 15906218149)) (lf 129206375243971) (lf 7047258153)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 6107586627) (lf 7449960495)) (node (node (lf 10625756950164884652048) (lf 11274616839) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 855787295844221098) (lf 999919527894007962) (lf 16980484285))) (node (node (node (lf 1417349) (lf 3424547) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 12886376500) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 811043)) (node (node (lf 83418980840616371454885892) (lf 3473751) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 7315497029) (lf 61030211084331)) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (lf 1396149973103820838) (lf 121510330785941) (lf 16040927441)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 106115557187757) (lf 105180088500219139439820828) (lf 1148553160883421374)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 589841) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 6510338139)) (node (node (lf 1433759) (lf 3506485) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 1572936) (lf 129204361732267) (lf 129204361732267)) (lf 4899528771) (lf 13134568226422339960868)) (node (node (lf 188435) (lf 3539301) (lf 188435) (lf 188435)) (lf 3557187619) (lf 7449731143) (lf 59930565189709)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 136903762026649) (lf 1728691))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 17046683665) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287689374) (lf 123710025195679)) (node (node (lf 3422724115) (lf 3162431) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 17046683720) (lf 7315234859) (lf 7315234859)) (lf 12101532530700077023240) (lf 7449944103)) (node (node (lf 119309428007063) (lf 3309933) (lf 119309428007063) (lf 119309428007063)) (lf 29140480991253) (lf 14027448525) (lf 139104127639725)) (node (node (lf 14966595743) (lf 16643981317) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 122610379350171) (lf 16712016089))) (node (node (node (lf 684626317392527492) (lf 3375385) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 6644392003) (lf 15101321437)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 136354475212896) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 14295916691) (lf 8523735087)) (node (node (lf 106113677910169) (lf 12482723847) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 68725987057755) (lf 69826438225983))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 128105521160329) (lf 123157382692916) (lf 128105521160329) (lf 128105521160329)) (lf 55530505183301) (lf 15369789635)) (node (node (lf 99516339626131) (lf 3391835) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 14832738507) (lf 61030076801067)) (node (node (lf 6241361947) (lf 3441023) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 990910679573217476) (lf 15906709681)) (node (node (lf 87650737709102135901454371) (lf 16643981319) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 123709890977949) (lf 2089209)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 14630469649) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341871) (lf 6510338079)) (node (node (lf 1187857) (lf 3424567) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 15302393956) (lf 102816082649251) (lf 102816082649251)) (lf 598087) (lf 125909316706469)) (node (node (lf 86871620378758) (lf 3457383) (lf 86871620378758) (lf 86871620378758)) (lf 417811) (lf 14966989007) (lf 68726792429645)) (node (node (lf 2214846487) (lf 589829) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 136354006204568) (lf 2039929))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 12953575613) (lf 1008928926708908190)) (node (node (lf 5570224147) (lf 3490115) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 128657088397396) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 1612349146718289990)) (node (node (lf 119309428007061) (lf 3309935) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782372) (lf 1728595) (lf 16980484301)) (node (node (lf 12819095703) (lf 17046683653) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 122610245066955) (lf 1121531562716496056))) (node (node (node (lf 630801) (lf 3162395) (lf 630801) (lf 630801)) (node (lf 31338833158153) (lf 119858042454056) (lf 31338833158153) (lf 31338833158153)) (lf 14161584323) (lf 8302034753247350751392)) (node (node (lf 46731190509587) (lf 3375445) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 13282196222757233557544)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (lf 3825623063) (lf 51132995625029) (lf 16040943791)) (node (node (lf 8264866511433774596240) (lf 589831) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860085) (lf 68725718605853) (lf 1720444884026638398))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 138550545711156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926681079912863791333380) (lf 1053967672365564066)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 15906513101) (lf 13355938164155175485482)) (node (node (lf 4093878293) (lf 1089543) (lf 4093878293) (lf 4093878293)) (lf 8120639541) (lf 990909030104334484) (lf 1908913)) (node (node (lf 15235063971) (lf 17046683655) (lf 15235063971) (lf 15235063971)) (lf 106115557138605) (lf 139103053766861) (lf 2089153)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 15301640209) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 8523604059)) (node (node (lf 663569) (lf 3309881) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 17047224446) (lf 837765199746654370) (lf 837765199746654370)) (lf 13826056326) (lf 130307497435301)) (node (node (lf 13745439023113) (lf 3228009) (lf 13745439023113) (lf 13745439023113)) (lf 12148170915) (lf 16040714439) (lf 15906726117)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764072) (lf 51133398278171) (lf 206716307046456))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 335911) (lf 119856968712216) (lf 335911) (lf 335911)) (lf 12953559201) (lf 1144036915530023070)) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 123159932829786) (lf 15906218155) (lf 15906218155)) (lf 12175328519692063703115) (lf 1612349146315407398)) (node (node (lf 7969822186296669536392) (lf 3391859) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608667668) (lf 5704933395) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 999920078253867210) (lf 208915598770236))) (node (node (node (lf 1286289) (lf 3178785) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 136350717116456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8338874188302428700867) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 16712016041)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 4228276263) (lf 1531274456545771588) (lf 140203773485231)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 68725987057741) (lf 17114587327))) (node (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (lf 125908377182403) (lf 59930162520101)) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751766697) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 10537361557) (lf 1089553) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 5570617367) (lf 811059)) (node (node (lf 12013887651) (lf 11274616849) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 123709890928797) (lf 2072801))))) (node (node (node (node (node (lf 286739) (lf 16711950529) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 9298167940976811278492)) (node (node (lf 1302663) (lf 3391797) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 136351925076026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172895966150788) (lf 13134568226422340206628)) (node (node (lf 2080579607) (lf 3424613) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 14832378013) (lf 11275378728) (lf 14832378013) (lf 14832378013)) (lf 106115288703145) (lf 1540282755110715414) (lf 2023603))) (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 16644186232) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 8523603999)) (node (node (lf 1204243) (lf 3178813) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 15704342600) (lf 1417261) (lf 1417261)) (lf 12101532530700077023300) (lf 1062977070777794724)) (node (node (lf 10330428900450345598984) (lf 3178861) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1482805) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 94902964506261946789871642) (lf 12765570287405265141786) (lf 16712130745))) (node (node (node (lf 40134926082057) (lf 3195157) (lf 40134926082057) (lf 40134926082057)) (node (lf 92370185240710) (lf 138548666662936) (lf 92370185240710) (lf 92370185240710)) (lf 5570601027) (lf 12986944728738600452128)) (node (node (lf 12013756563) (lf 3490121) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 139652607492186) (lf 15906349229) (lf 15906349229)) (lf 129207314784459) (lf 8121032777)) (node (node (lf 50031738707987) (lf 3375481) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 6107586579) (lf 69826438324303)) (node (node (lf 88521357631641) (lf 11275395112) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844221082) (lf 1810525) (lf 16980353213))) (node (node (node (lf 1679493) (lf 3522851) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 12080185396) (lf 128105521160357) (lf 128105521160357)) (lf 55530505150531) (lf 7181459523)) (node (node (lf 86321931657363) (lf 3490135) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 7315628109) (lf 59930565173323)) (node (node (lf 2214830107) (lf 3359103) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820822) (lf 121510599237829) (lf 16040927409)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 123709890978005) (lf 17114833145)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 1187912) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 69825498701915)) (node (node (lf 1695903) (lf 3522869) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 14228652116) (lf 102815948431523) (lf 102815948431523)) (lf 4899528771) (lf 128108474425541)) (node (node (lf 253975) (lf 3359079) (lf 253975) (lf 253975)) (lf 3557187603) (lf 7449862223) (lf 59930565189677)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280873) (lf 136904298930329) (lf 135255098540210))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 17046839422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019871287591070) (lf 140202699612367)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 119860995244116) (lf 4094042157) (lf 4094042157)) (lf 12101532530700077006856) (lf 7449894983)) (node (node (lf 88520954912905) (lf 3342701) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286629) (lf 15101206735) (lf 16980484325)) (node (node (lf 10671579287) (lf 16644087928) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 121510733439179) (lf 16712016057))) (node (node (node (lf 756683911430455428) (lf 3424537) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31338833174565) (lf 12886278184) (lf 31338833174565) (lf 31338833174565)) (lf 97322144410151951708749891) (lf 15101321433)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 138553498501216) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 120407194837147) (lf 3473785) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 14698569923) (lf 13503584176538449985582)) (node (node (lf 106113677893785) (lf 12483354682) (lf 106113677893785) (lf 106113677893785)) (lf 1548349) (lf 68725718605909) (lf 210015244632158))) (node (node (node (lf 918828892453732484) (lf 3309861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042054213) (lf 15369789603)) (node (node (lf 117108525670547) (lf 3440987) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 15906480331) (lf 13355938164705535475786)) (node (node (lf 2214830101) (lf 3473791) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 8117540287063797563540) (lf 1941713)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 121510733455565) (lf 17114800353)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 14630920282) (lf 95119098552483) (lf 95119098552483)) (lf 8523341855) (lf 69825498701903)) (node (node (lf 139273) (lf 3473719) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 15705047146) (lf 129204361715875) (lf 129204361715875)) (lf 581699) (lf 130307766132933)) (node (node (lf 86871553228934) (lf 3506535) (lf 86871553228934) (lf 86871553228934)) (lf 3959840803) (lf 14966972619) (lf 68726792429613)) (node (node (lf 4228128799) (lf 1089608) (lf 4228128799) (lf 4228128799)) (lf 136902151184537) (lf 136354476007576) (lf 25233924200))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 12886147096) (lf 2751782947) (lf 2751782947)) (lf 12953575609) (lf 1144037465621479582)) (node (node (lf 5570256915) (lf 3178821) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 58829979607107) (lf 1612349146718289958)) (node (node (lf 6789122479188201341064) (lf 3342703) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608782356) (lf 696403) (lf 16980484269)) (node (node (lf 14966579351) (lf 17046741118) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 122610245066907) (lf 2072701))) (node (node (node (lf 368669) (lf 3195163) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 123156577386536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235326147) (lf 1859683)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468971) (lf 138553766936676) (lf 7449468971) (lf 7449468971)) (lf 5436448843) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 4228325415) (lf 51132995624981) (lf 17114718415)) (node (node (lf 8265006124671624773776) (lf 1105992) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 53332555767885) (lf 17114783967))) (node (node (node (lf 253959) (lf 3162411) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 139650057355316) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681115943859833552900) (lf 1876069)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 11879702701) (lf 14832738501) (lf 130307900137643)) (node (node (lf 6241361941) (lf 1106053) (lf 6241361941) (lf 6241361941)) (lf 3825541145) (lf 990910679573102740) (lf 15638077617)) (node (node (lf 11476983971) (lf 17046757502) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 139103053766813) (lf 17114603713)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 15302008932) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 6376087583)) (node (node (lf 1187977) (lf 3359035) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 14227767368) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 1062977070778040516)) (node (node (lf 18143619768329) (lf 3359083) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 16040845519) (lf 16980484331)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 1116998273120665752) (lf 12765570287955625001034) (lf 206716307046456))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 123155503644696) (lf 3154436131) (lf 3154436131)) (lf 7121298999747529801888) (lf 1843297)) (node (node (lf 14161191059) (lf 3375433) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 125358956118106) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 1908841)) (node (node (lf 7969822190145161576584) (lf 3424627) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973740181) (lf 745555) (lf 1957999)) (node (node (lf 53328528793625) (lf 1187975) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276699) (lf 999920078253867162) (lf 208915598639164))) (node (node (node (lf 1417361) (lf 3211553) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 138549740404776) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 139653681234026) (lf 11879702699) (lf 11879702699)) (lf 6241787981) (lf 136355080077480)) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276247) (lf 1531274456545771540) (lf 1144045712696787118)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 11658617006051033448476) (lf 68725987057693) (lf 140204310388927))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 119859250413626) (lf 58827026554915) (lf 58827026554915)) (lf 125908377247941) (lf 55531981545509)) (node (node (lf 7822230220957683957892) (lf 3490145) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686313) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 12684861595) (lf 1187973) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 188022797254726) (lf 679987)) (node (node (lf 15235113123) (lf 11275477032) (lf 15235113123) (lf 15235113123)) (lf 7084401006900703232156) (lf 139103053717709) (lf 2072769))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25406880db1625325e34187b113fe083c5018207041a256c49e820308de11b42318a13192e0e2c5054c978b12286c64c8a230cb6325a64ec3ef192a281a64cc9bb12f602542a1800b101a203c415805b1932326e3fc8a2a9933177c3dd4c9799260d241e787f90f7a28aa64ac3110f01324e1838780991b0d945bd889498ff0dbc1b4830918fd20464ab8810963b2c7403f4c7d8216160a072c84501c9204e08583688f63080c511865b190632343d88a270f2e251c412890f12ce31f450182090422323c5178741127a24844dd897b012a1adc35a8a0f091e124c3e787d105b2069403f88391026204443c88cb00160c3c2078781050a151c648c6f50de2136c25c4c8f8fea282a63eca2318fa323632d80a3013e09bc13c82350f5a289c5078797128e20944878c8099170fe45054c898f3a321e4a38825121e308a642c0d9066d320e3618a0e978703745e14c81892a1ae263fca0318fb0e1c5054c7b878a281a63cc82b00b531de1c0879a95f32be44a54c7581ba157a639c6cd08de1a12638c46f18a21a12637c80914152426484868498db1b1c5074b19901e2c62635c4950afd31a64a88b9f0abd319e4af881d903a252c3cd4c6588de1a1446d855c896f09f414185a10b3e05140a384b709662c4a464c9551191100e22984eb090d100620180690801318e2a485be98c313d4278869e98bf13dc2404c5d89ee121a62dc6cb132d3166023812898af1b0c3628a5098ab183c5614b238bee2c8a629cb75133131465a48796989f25243cb4c4d92da312e5ed8796903f265440f8bb0989324e4462481f987e1b1c462881f129e1e5a623c7090d3d31164cc88dd178d310e2078bf8988326a438589a4987f00a401186c716ed30f65ce894891bb237461dc7991042254261cc82512ce1f5261bc7bb186b2e4c4ac4bb1976226b2619c82512ce2fe2618c61317f230be5be857e985b25344714c2b92d2237a614cb671205309e5c389a4984b089c36c86a09847125435a4c218cd61e3a5d2c027004a0c245d24c1f844e1b6460ec66b0e3a1a825f6c50317d92eee01480251775306e18d83e3069121061c38303087d206603f8819108130661ea83aa982f14fc30685a0982b1e2c3804c1382ba1712608c74b0f9d303e1848338981b0fbc3e44c0b82ba0f3243ac73100dd208e411887498132e4c4814c07980a1efa5f1c90916c92e1e0148027170d1cd639a8be2980b2bdc4444c0395ee2362600c6590d692ffe24a8bfd8cb21ae25fdcbc713312fe630987d297ef0ba40494bf5903a23f25f9c8dd0f7e20844b14b27964e259a5f8c5cd0c892fbe30b864917db14143e748a7914e0f825f5c95d110d2fa6363879c97cf23045f2c95d12092f8e39b806e97c325445efc90110a12dee5bd87d097bb1d0435e4bdb903a252a42ac95510a92f660dc842e97af1f4c28787d097ab0c6c1e34bd380fe052c41c885792ae215a5e8cb950fa52f3e2bf850d0f9d2f3641289670fa52f2e1f783c697930d1c3524bc7805200945e14bc588fe01ba5e1c5370ac1222e445825910e7207c4394bc1899a17125dfc4790ad92ef639d806e977717642b14bb98f7e2ede4a48bb592ba256a5d9c81b12b61efa5bac029004a2dd25d8c80513212ebe20f8b02975b183c3e94bab96e209625d4c5490bce16fa447c823111d2e9e1818276974b0ce45d1c88710362e864a4879a973f208446e49098ac2236e484893911b5223646e890111192e764ae88d697372ccc4454b99844e09c25cbc7d1172b251c5c9c96912cd2e3632c8b8c97231ad45c7cb67128d2e3601480270d122d243ce4b8b8b9a1efa5c4c4930d692e1e32c8688970b259c41289470f352e0e1d4889f904a227a5c0c027004a0ce25b8cb7110e5231e41088c696ff12642bf850f0d692df64718b7b929a25b25bcc6610f012dde24a84aa8c3714fc30d84990afd2dd629c856096e723145b8c81f129e1e725b7c825128e1e725b6c79d168f2d1c443487d926621f25b5c30b07aa0cd25b4c30906e208f419c86b9110a2d9e4b4890e96cb11bc3444b638cb21a1a5b0c18d0c0e13b427d870496bf11fc2b4834f07ee2d761fa806e96b723244aa88b696b31a8c35084f90e6601ba5abc6a30d4213e42404b5585361c1a5a9c8d7120a158434480cd04060d3a5a8c65b0e161bba48fc969123d2d3e14a83cc969b16040858a3e96971e341dc85be969324145a3c95d12912d16087810d16812d0e44b8915927224525a0c24104862bf657e800a967f03342af4b3d84061a9259dc0c30f1d2ce60c683c6966f0f1c0dc85be966b05742df4b33903e2422598c10b06cd2cbe237855c965b08f41b24b2b964e237a594c4fb0dfd2c9e41288d4964b1a9434f86db04552c46005821116212c8e2fa806e96430fcc5834b1f8e021c1c16384ef00dd2c7641c8b1b80b6204c4164b19901a002a58bc671099e1c1258ac0df1627002c588c05b101a25544154b0f86ca2c364a38b0b92d22242584c83712aa233a583c72d0e5601ba582c4cd0c5e16f2581c31b07c60f1a580c40f0fa12bfe2378aa295fb01fc408895710712bee41c807e95f31eec57bc81d12bd2bd649d8969128d2bce22b84530dfd2bc610c834c95df03dc2b94aed844e1a8a575cae915d60de41138a4e95d70dbc1a48ae986ea2992573c02d017a05f40af808100dd) (q (ReplayFast.packedGroup 6 0x5fc58f4cdd87c610fa43ac73310e903260648cdc9b270c4420783aa885b1834535442b885a02342154d918d8e12546c88796905720c449988611056255441b896d0fa61f3c16e88fd082e01fc5f7850d03860dec085879b1b2333442c24d6592be23f42ef8d650f7d2dee20b86270fa5244e5bd89129b1f18042ff806e9b1b01ac03683fe9b171b043cc8b8f0d7136261a68349031203f25abcb571b0f00c43514c658cb231926c2c93d0f01360e24f86429b0311bc5504d7f84361a825f3cbe709552fde0208bf6965f14e45974d7d8dae1a9a6bdc2c107fd2e6e1078b9b19e1336e4f7809288b316fc2e0845909a5325664a8cdb197535e64aa883697372e6c19a4d7788a6134a614c6b518521a126bac78119b615fa6b9c02d006215d2498c955126135c665a8a27143e33ec65a8a271a7a17c450985370b8e34e4676c46f141d237e46f896919d935be185833496872d0c1b24c37986e2bda6b6c70b0f7535ae2d7878e993f25fc4df8c9e9807300c2ae48d9929a2362483c94d120d35a6473890112e21f3a427c94d109d35866b0896e9acf1bf42e248c3929a230a68bc4091a2d35960b886449ac719843a0881a913722c444d4d61922a1ad26afc6fd07993576113826e9ab7031c0af4d598e7e1c026abc4951aab15fc35a8b6f922a2392487cb6f121d354e5ca87ce92cf259c3e94d51864a1e3a6a7cc4d0f9d35363a08a229a97338c3e74d498f76257c4a688e30afd351e5db87989a8b0f3c5dc4d43929e011c49c88c50955350639f87d09a7f0c6c6104d3d80ba01846578c6f0c0d34ee29f8c6a9a731e5c69bcc3d0ab934d618f878e9a671f3c4b6894d129634c663687969a5f196c3434d2d86c61aea41dc83b00fd2be657c87969a5712542c14b91892a2e443cb4d29976e1e5a693c94d11c632ea692ccc70afd1e7e29f860d0d8e1e7c4a38d2392d2237c635496796de259a690c94712d2237c68fc53f0c1a32ea68ec6d913fd346e03f883d126621840e148ff920223fa68cc01b02ba32b268bc10106cd345629f8cba9a1334243224d138e121a82688c3d50f7d18f6647863c9a1f1bfc3c583c69a1b1b1c3cb4d0b98ce1eea684cc2b11f13366085823d06d118f666c8085010218ec2f3863c9a0f338c35d4d058cb2328a681c0f70281340661a87be99ff1eec67ecc350f9d33ee3668a0e99f3198435a4cc189163302679c0cd19e533de078834e99eb0e7407b839e99e7117c2b94cdd99ba1e3a678c20f16c533be37c83cc99db251c3cb4ceb8e121a12674c0dd0671339e32c881a99cb25b444ac94d1129338e4b68ce1929a244a66fc0dd18d21e7244cc8e71202226249dc309104b209449d878099bb006400d867499b723844ae893c965714dc24a846f0afe2cac2ae4cd9810a0204030805d0c9a18ec30487eb1415335e3cd8c3d19512fd65fa894a99ab0f3c3df4cbd8a6e037465e4cd38706333a668cc2b128d333e369879c997b32f46544ccd8a6e32ea665c309066d30ee61d88e6997b32f446a4cc9904a237c2c04cc7892a283a662c73f0ef1330e29b855c99831cfc35a4cbf8e7e1f3a65ec82511be32ee085858099731b346288b64996f32bc5154cb5900a282a659cc510d0d32c65a4868695eb1e0457a879c995f1ffc5054cad89a61712654c5370abd326e5d1833c992f028c04f86bf0d9e09e44ff4c938cea1e3a5a9c7410d692bde30987ce81cb039450548d7904a24ec64a48518612204a072c0e5100a289a410c31106cd206e11e86b684a32bdc48340e581ca206c4a48250901f1b043cb480d8d7e1e5a3d8c7410d6d094610180a3013e09444ff87970d7e09e41b7879a84a31b3c1bc879c81cb288c32d8905127a256c3d889ff041e280c64b8a270d9e235c5a980e5079e0d1450583f907c628ac503870b192a1a143e08535195103963d889ff16a6083c50180e513f60e2450540e5992e289c3d889ff0d9e2d4c1b7879d12a220844288947104a224446b8553041e280c103893d0406288c32d89bb12f632b41a78307192615042a1810b06d2002c64d8251101a049c407816f01c932b664b8a270f6227fc3678b5306de1e744a8882110a203340858c9a994f11b43424c9d8a822c6264dc36f024a011c5074b5391ae325c51387b113fe1b3c1078a030406326c4fd83830f3a251c4a88825104222444288b5306920d4418380cd02160da412881249917042c0924b53879e1ec44ff820f1406256c6458b529937028404f8081137e03dc1a68137063e045a5a9cca71445235e64b8a270f6227fc1078a03127a24141018a230cb6284c29b8c9311ae32bc1a448d79446235c49e87b113fe0834103820f1406325c4828a270d9e284c386865b0a6e324c10189bb12f60254042806100ba25fc6568a2b193a27ec64d85c719620d3c5a980fd08d2006c05380bf017a002c269880d101e20ac02d85d10b86285a64dc70d1936157c2348c989963288c48287b113fe083c5018c97144e32be6568c8b145532b6509865b0e1631cc5074c9d826a32741a74cab8bb21eea654c5c708be15d2653ca2b194b1c2c3de4ca3847a1ae2650c53b0a7a2c4a64fc31d063e007a386c65b0e1a11c43424c9b8cb61a142b1855d0e1a327a64bc7b113fe241464b8c9a993f14ec64c4c9b941e1b44511865b0d0a1c2c64d4c97992e283a64cc9bb12f6) (ReplayFast.packedGroup 6 0x25a60178db4809f00ac027404d80560132025c0970095012604b8048809700d40254049806a0122049c9770125005e00b8092802b005404940138026024a00fc9db003d25764e9801e92af27cc00f495593c6007a4a6c9ef003d25164fb801e928727ac00f494193ae007a49fc9cb003d24ce4e1801e9253279c00f491d938e007a480c9cf003d23de4ef801e91e326fc00f48ed937a007a044c089003d021e043801e8083010400f403d807a007a019c033003d22be4b9801e8117022c00f403f807e007a02dc8af00b501fe47b807e906324cc41848179266205a005c933001520564a2881491d7251448e486d928a21b2424c9451091239e4ab89289197255c465487992ae21e2423c957108d22b64aa88ac90ef255443b4863929a218a41ec94d107922d64ae8d84889f257422741ed92ba07b2459c95d11d922864ae88a0916325a44754835916220d205cc8b10171229645888a490a722c4429483f920220fa433c90111e1219648088e68f03250c3c04863927e1e02421c9410f01113e459844e907f22d422741ed90c607b241ec86503d920d643381ec8173210c05c407f907e01fa418c83d00fd016e41a805a905f20bc02d48179062016a005c8170015205640a800a96ab19cc5aa4b5f80622d7a614c659185131963618c64968b00dc5a24b4180722d026f5c79b1599032606380c899bf0e0466f4d198aa234626c5c6591b1535e63358d7897bb19845ee4bcb86362f2a678c6c519e12e961ba8ba485e3026c17841c38132070a0e2c0990389038e01280e28427009c1094215804e085223ac02908e911ce01484728097008c025404980460122295c09d0a5514a604e852881c300940704db5857236d26d0c38b1835317e1c38da098bb00c462f449b80623172021c04309351276021849c890b00c4242404f807a013a299c0a50a6503ee01680fa81fb00b407e40ff805a03fa182c0a30609076605081d883b702840ed404d807a01320eac0a103a9045601f8114822700fc08942498082092208bc03f022d12060188480846700bc11941d78142075a123c041048d092e020824a890f00c424344838062120a244c031091108c60178230845b00bc116422f805e08ba115c02f0455367e0508d9e9b6f00b46db4d7789d635da201c031080537a60c686091bcf01b42034de5899a16f25bcc4cd0e0924f64ae893d16f1378e26686fe9b5f10245fc411d823a378c559411d823a107c55d88091562201455b84091b5e37826f1c11d083e2aec4048ab1100a2adc2048bf9153e25b43668c4a9bc32e145fc4ddf8f2e252e4a5894d12da2fe249cc3731661047654f811d0d8e201455b4925927224926ecccf90f35371620a87d092b7256c3cd4daf86de0dd46e24889929a2222490c53f185d20e64ae8920905b37743a3807f1072255c4168dd90e261c4402d4d9985160bba6bcc7270dfe13ac34f4cf99b5e25225f7c1b3078d256e4a5894d12da2bda482c7210e4601ba462c293078922e60bb87be912335e403f4887857a0a7a435c4951b3120de27b86a49057125467c411d900a2adc54f8a111332276418187f50ffe202455d8ab915621e5c4a4894b12ba25344ad88b906de0e4c1c38a3b14d2377408e8dd90c2620aa08ec797129225744ad8ddd0612252c4a6896d1baa251c4b4889111fa253c49c88c5110e0934508899913b204743e887cf082a185c03f883912ae20b44358ddf106e1efc1ed805b09c2139432584af023e04841b4833903be085208ec3090f2e252c4a6896d1baa251c4b4889111fa253c49c88c512922574443895b023a241430b85050a1a190c25687b902420cda482c3091bae1cfc3848ddd142226644ec807f1072255c4168ddf106e2acc3df86d907b61de402d852309ca190c25387cd0d660d9245cc805156e1ffc55c8a9f10122ac43cb894b129a25b44a4895d110e256c3fa8abb060628444cc89d915ee184c6b2882b117229a41848375023a37640de883719aa10fa45cc7f515761ffc55c8805156e2a7c4048ab10f2e252c4a68a1113b2184c6b2882b11fa25244ae895b120a26641f188411b4206f455986491bbe149c3de805b05622d8a41bc5dd0f72016c23bc2b3066904763cb894912ba256c6ee894712d2224418483751bae1cfc4a5894d12da375447e894f12722314443824d142226644ec8bef00fe20e441b895712aa20b445c88271bb21c246ef8ab30db21de429186490c961f342ee87b908ee0d9c19b811d009111de25684af088611da6efc7150e2e016a6eec5df1bb70f743df4dd98f7a1eec1ee83db0bba016a6ebc2dd05b60d926eac4171ba718643e94dd181b20f7419b4dcf82ee0cda6e6c77f06d120ce02d88f71065372e30e853f0afd37263bd86849b8f17345574dc59b4229a26e1c30902160dcc1b488990b0937065da88e09b7f196455948119022002a60acc15078922ee4a288ba9b7b0b3c16683649b77033419b4db992ae22e2471c94d11c616026dbc0bd02fa03fa6dac1f1046107e60fc81f7078936ce3c5866b0cde0a7c1e24db18b9a1eea6d7c95d12b61ef26d6c2b9078936ae12086650d6d36a63a087ce96132c2403f4da78c1e353a6d2c29b0789368e18d83c49b43089c60d4d9f834e05ec0ea4d9d837a19226cccd990d69366e29f8aae9b331dec2c14d9792da1f3a6cac3cd078a))) (q (ReplayFast.packedGroup 6 0x3c0c3e8896d12d622244508ee907553c0e18583d50e920b5c1d48719114622244e54b8386162e0a780ce5301c53bfe50889990b322adc1bf879b1dfb0c2c1ea8949128e2ed45f588a1172634446ee83ab0fa6177430c8ee89cf7177473d4efb8152150c2c04ef596363bd457d4ef990be2bec0e18ef78a4a192277ac6171d7a2fb42ee88610c913bce3748286991700940118c8a9de30c2c1ea8a251422152404b809d0f3625244a78beb18920cdc066857508be283436984ae9ddf25b44518d110bba3774208841306160f546b783d11dd2081458d8833075a2bec43f8617050e20b43e74eed9ade0f441028b129dd711f42b64ee986160f4419b881701563b9e42d814a9dcb065c32240578616257c4ac888910c6227c1d583a903d61bb414380570416052c06b833a97070f441568b8311093b8e52b830b07aa2b341bf8ea1159237ac4a48947176a22845c987bd07521f4438486e504f61cfc768870115953b866888c3398662562716c0df0675119630b86190bb234444af8bdb08ca38b452e44658b321764688895f1112236418583d5177611941bf89ed144a2bec42b8edf0296037c19d855f040a3b3276fc53d01ae157a232c5d91a22257c46c8bbb12c623fc4ac8b9317b6222418583d50f3635bc75483d1066e27b4512820501ae119276ec91510852f3e3128bce9db714342bf4c2f8c4a30bc6084ed98e2e1c545894ed786fe0c2c1ea8949128e2ed45f588a11a221ef474b8d6f1d520cdc273820501ae155c63c882f102a209442a88770cce052c14383ac88cb119475ec6171d791196448846515f503564488afb1d323b34634855d08e211a463c80d5102103464488afb1d3203447668c6881a3036c068846598f211944084ed58cbe19744084ed38c263aba768c66b1d9f1d045654ecd8a7614f44084ecb8cd61a82764cb9318853b1e3ff8a9c9d8b1ffc54c4ec385a20b6c12b4ec185ae2c7275fc53d01ae31a2232c53b08ca157275ecbed0c853aee237868c9d731b5c54a4eb788de158a75ace5110c21912759c53b0cce218a758c67305221c02757c5370b013ab60858a309d5714dc4314ea986160f4c06f83369d4f005c00980409d4b0cdc0b483aa9d4719ac39486a49d43083c3678b6d1add3a7e107868c97a70b5c5e94e69815639a274ec5171aed31a6634879a9d37117c2b04e998bb6175c58d4e9786fe0f4618583d09d2b0ce42acc77b0ab21a22749c20504163282748c53b0a7a2c62747c5d71cf53a362a388149d171c6c02d892e99e7083c5f28beb0d1233cc19c4e898e822c02743c6671d0b151445a4e838386192a740c23b1cff08e457e4e7d8e82354e6a987988b97172c73dc5270c8539e6351869f058a08aa630cc610a650f461e8820b0669391672287969cef12ec73ac8c918f1392e29b896d12e223646168e4b10c539ce5258a731be625b45ed83790f3539c62078e269cdf14dc7324e6d81ba17242af4e6b8dae1a82734c14b01c6212442c4e67881e0d9a732c6610e8222d44b587ce9cc7152c23e845c9cc31abc2bf4e5f8f36391672289469cbb19845694e5b8826104458e4e5986fe1e6a72bc96d0622218a72ac1471625394e424882e9ca3027404c86489c9f0c2445a4e4d9592183455f4a17942e005c009801511ed392e47f857f0c86391e225855f0aba035c24f84dd1c8d392618888b49c8f11d445b8665163139165c98df29c8737cc720c8b512d521860e1881710c138fe4b58df29c7b175c71dc4710ab938e6367879b129e24546734e359c6a252271bcab10c1a2aba71ac659116938ce42e81c29c6314fc2c04e2f949e0dfc5324e2d8f3638ae1bc8375149538a671486130c3a2af2714cad10c1a2b1a713c31106c9389614687029c472b342e68ac29c430a6c6ca4e1f81f20fdc1a54e1d8216161270dc37b06f228c270cc383008e097270bcad10b9a2b1a31cc085010218e270acad90d9e2982709c87500de384623f86a49c1f0b9c17582009c1b0a6c48287009c17241437f4e098122145c703c70713560a72702c1b702291ec633087b09c072b2c2e68ac09c0337cc53c4dfb9bf637fe56f870b15b137f60d9815e9bf72b7c6fa8ad89bf30214040863a9bef196438586849beb196c3424d87805e361a6f9c40f0fa5341656c8d0514c137c6046863a9bdf00bc016834c8c6f19cc18e878e8c6718dc04786329bdb022c043863a9b6b1d8c3b586fe9b0b152c338878e973706dc08b4b8d863a1e3c0fa8348809f027c02749eb821628f24bfc97f13d61eea4fbc9f30c0e15b24f9c573031615b24f7c31f0a9a1e3a4e3c63d0bde271a4f5c7bd07aa29b42e68a6a93cf23dc2e689549387006418f89c293c701ac0af49df805e00b41a849db8cb208f44ebc8b50d72274e2be8368939f1a944cfc1f1133d272e1078b6a938f16ac2f989ab00dd270e07889bf869a0d2c161822c937b0654448497f92fe1eea4d9c4cf08b926ae37f82bd0e0d267e15c822a92ff2a042e68a7e841b08345b149778d8a2e6a4b9c6c11719007e4cd801e92bb264c4ae49579366255a4aac9a312a925364d7894c928b26dc4a249439356250a4a0c997128124fe4c5893e9267260c4994929934e24a248ec987123924064c7890091ef267c47b409392fe024a478c97f11e123b64be88ec807b00ac01e403392ea00ca457c021115d) (q (ReplayFast.packedGroup 6 0x80c6894f67914625b41d486e50fa125964ac88b10b3d229645289649ecb15847b1cb9f0f013d8629b8a529ebf11442414f5b9eb62bea7aec5490bce15c27adced510493d666708c2d1ea13d5e44685609eab125454f4f539666210a5dec73917790b3623584a684bb00ec01b85828097209c025425984ba096416682f09ce7016c4694193832639cc4028a649ea312547a7c6b50ef615fa7a6c5df1e970f643df4f4991fa359473d8c789ce7064c53b8a6d0c2639ca168c2d105b6096a79ec2b30f793cae1eb87bc9e4f1c4c3de4f07847a389a77fc66504721ada774c4531d4b13ac2414e17879e364a224cf3b0ae9064e02b8ea514c22a740c9880515c5064e1bf8ee915a20dfc77e8abb1c2e17342a4844903253bce24a84a6906f19ac41b866b0d4a1a843b18af309013bbe29c855c9dc7050c1d64ed78cce2052752c0571c5b3b1c5724deb891a3b8a232c2cf04b50b5e2a485f10ae1015e232805703d72014549407b83d63bca02bc46500ae201452740579bd60f54232830b00f6103c78a8805151e1764688895f12b2225444f8b9307561f4c5eb87d1033e3cac504830b12b2227c1d482d70756257c4448ed700fe20c457d887f10b6015c29e8ecd029608147164e6989021a92602cc051a212716602833680f737ac1ea830b0aa62714777860f0c32103c77f83711d4a01ec4af89591112227c19b8e6907553bfe307855306fa3bfc03d4f058a9238a277fc30b06fa3c1c30783d512be222476b8a0913a23c12777c553081e3c543e9896b176a0dc403d4d618e96124c6b08c109dc715042bf4ed7804a009c19d4ec18a7e22d26f5c46518ab1fe4619c80515352e8e29b857e938b2014232497f916223e21e8c37d190a0f4458d48f59e7a16f2232cf2711ea29741b8846489af1c7434f4465959a0f5418584d7081e2adc62a85d91a22256444f8b9307560ea43e884650fa5135e51289ed135a2b3452e83d5061630cc5618e230c1e3c5468884130822257c4ac8963111222c45c988ff16d60cdc1e8820509ae38ca47acf27138a27844d08a1914ae0dfc4bf859911ea2ac46f58ee30826104476b497f92fe3bba47ac55306fe166447a446585ae11924e2ce2b170a3c9c5d189c5130a27f420787d317ae18643cd8ea507aa25245da8d110f7a17747604ba39e4e3bf45d1840f1e2a3bfc5574efd8bb23ba25d1cf271be6183c6198ba30f36267450a8efc9867103c7528553081e30ca7a3c99f0e093cce56d865b15a93c9e799896d17b63c9c52f8e5915c13c9e7998ec51e4e25b45ed8e589e8b19cc3c74f439166169a7a0c04709553cfe0d980ca9e7b06cc2e14f3b82fa02f407d4f3982fa15d279bc7ff15193cd63648b0d847a1e645868e269b9f0c2c6e74f3398863cc67978ace97a70c2c19b83ab0752035c0cf8bd29e5f1ffc5494f2d8e4a1f226e7c3d31b9d3cae01b803906d93ca639286a4990b0c2c1e98c849e4f1ffc5274f258ffe2a3a791c3d70f7a0ab41d44f218826104457d4f1f8a4a12442564f1d8e2e0832733c3111ccd3c6e3e9841108261efc3dd86431d7a0f5c2708b1c961f1b2411e8b0f0f313c6627485329e2f280c0098017002a24fa741cebd11223bd442e84e11d05371e2ec8dc69e17103c78a4eef957a2b347778959172638a43e94eef87aa0c2c688879b0b3725244a388a117260eac2cd87d292ff2b344bf888f12a63bba4bfcacd12fe257c5ed8eef8f321b4c551497f87aa35bc102820306160cdc1e88acd1d422b2455e8411082628644d089e1074225fc688870909ce175458d883315f621fc49686211e163bbc7768e870e313c2e4a4896b0f321f3c35f8ed10d413bbe4508f0a9c67394475e8645112205bc71944d79e0e033c3078ebd0c862bec58d881109ae15142cf4ba39586319c50a89dd133a2e8c40e8eee9e2b17343078d11186a1f4a62ac5d91a22257c4ac8bdb17261e6c62a87d28163066c058814a83272e8c0c98ee998ce34420c9c3d506160cdc1e88ea5145a26d42ee881d105e228c42483ab0f362ab477480ab12a2066c0c980e317be011c0934f13892a12b2788c4951e1f08f435d44a98a4a12442544f0d834a184457d444b8cb21b14344444998ce0f546888ddd0f7a171c2ee8ba307aa2aec185881d114628b44fa89b51ade0f4419b8205105e20cc066884910fe15d422f879b155a25244a786d318923c2c0718eed008e12ac225844911693c2e05580af075a22d416a8ef29e13179440b88f291eb319c1ea8a1913420c2c68887bd11ea05dc781cba3066d23d627385e511ea016c1e8888f12a61b243cc4ef1802a2472760c30b1292251c5f588a1172635bc1d487d105663b025c1c015129901ee752830b07aa34443de85dd1706184c3e9896d12d625c44278889114223fc5c08337075602ac7288b1b00f620ba752c30b07aa3a92619cc330b320c2c1ea8d110f7a171c2ee8b831de23c0c784407b9dd22344424807a9e073c0c5d289ac9e131f4c4b6896b12e2213c44488a111fe2e0419b83ab1636205c0558ee911a2212c03dc07b0336064c0718649024e011c2944f039dfa3c0c3cd89ec9d4b37744af89591112227c7524f079bba30146e84f058c2e186418583d51e06257c4ac8889113e2e4c19b83ab07521f440678bd29e07185c30c830b07aa34443de85dd17062c6c4198afb125a) (ReplayFast.packedGroup 6 0x266c2e788f70b2a0b4c4ef8065006200b4015800f001a00bc1c981d3026e045c5cd81b50a6e02340ad88b5079a170432b829f0dee1a926e8c3750f36251c5858b93129e31244a48beb176a2e745f28997049a0c244be8975005a00ac01086cd1f2237444cd85e10bc611bc7f08b1b201a20a44c1804903a612bc09b8bed02022dec7c38afa9ba3265c36683750f36251c585894f122a0c24008800f001a162c499810b06ce196424a8d910f9a1ad25e9c9970b8e0dd41848011001e003478a89330f3625245f28b9d176a2fac6e883031f02269c3668f9117a640364be89750042178406e8f5708de31e41048e910ac13e061ba879b128e2c2c18489df00ca00ac007802f0db23e0438e82730e1208d46ec8365079e10241e282e3053d3fde20b810706cd3c561c98f149feb33442c14fef9bc21fd44db8fef1012268a7f7c375061225f44ba80210f3625244a38951176a2e4c58588ff0f7e1eec6ee8dd51d7a0f6c3848f81134e1c547fa4f81806200bc36c86a69bc30044007800d131f1ffc4ab48a98a9215d2400c60f0fa616842048143078d0f861f0881711510b4e3fa898f05a63e044db8011001e00344a689571fee24fc1ba8de11002268a6f0c40f1bc13e06006800f00220b4c7b3c7fb12ad3b8632c8d749bdf2c2c598459b872e3c52169c98f0fea0b4c2cd898b1bde3fbc4d74def8fea166c4c589b71bde103c188897d12ea1e6c4a4894717b62ed44508b9316161f446f98bd706ce0d946eb81a300fe21fc188840f1e46277c0168011001e0034017834d069e0e1c1e7891d0f7a0ea411b8f67050d166e31f89b70022003c0068ee1100e166c4a64bd39ef6007a2cdc3d5081e0c444be8975004237643cd8949128e2ed45f588a11726344479187d11be62f5c2cd8dcf09ce2f4c7844f15805a00ac7c04ee1805a00ac1b7837306ea260c4d7858f1f010b4e3fa89b7131e103c008800f001a268c169893f1e2a23dc7708fe98022003c00685d91fd2152400f42d38fea26dc4c7840f0622277c4be8975005a00440078021001a00bc7f7834d069e25341b783cf0f3625244a38bb511422e4c58587bf1e9a3c8c1d48dd517ae0d942ee8c7905a62242219c34d08660d3a805c66110c540261ba8efca00f142425cc4450971401644d8368a00731ac4a04ee58c2a3b92800c10f0b013ffe40b88a907bd3ff631885bc9ff71ad435d866316893fbe4ef802d005e3fba7fcc825128d3fde4ef802d005e0fe41a74def93be0dbc1ba8def13153fbe1c5834c9fd70f8c1e24dd38826374a26fc4dd09be330a7f3c17902ea32a27edc2091d993f661db829c9f77105c57d4d8787aa37624efc011001e00344ef89570ffe264a4efc9df134620244c949df8f6e3f9c008800f001a3eec4a6863f1016277c7ec879706de361a4efcfeb1fce26dc183897d12ea00844a4894712a22f6c5da8b93161623fc3df87bb1fb60f3c15a89a70e2a3af47f786191fee263c1ea8f4d13162c6c72d8afb13be1f441b78dd69fef3f9c4db8feb17b6251c5c9895111fe25245da87bb0f7e0ad47ed89a70e2a3fbc30c8ebd16160044007800d1f762534183897d12ea008418d893f06ea37747facb1b1fe72bec7f8c4151bae1f427f7cebd0f9e1f4c7eac97d12ea00843e682dd1aca3f543224fed85321c027f5c78d1fd30044007800d0b8e17646b9801e9fcf1fd44c94fe58c163802673c73f19cd3f8e5da867b0f753f861b7897d12ea00440078021001a0e1c1c9893f12663e4406e8c790672082474888250cfe1582783c40f1e0d3f7e74f820f0ab60ce2658c6cf196119ee5ce88b50cf615727eec53710493f6e3c580310022003c006802f0d4a1c2439787bb12ad3f66008800f001a3eec3cd894c9faf14fc4124fd5832e2c727e9c53f0b3d3f4630e88f696db2db419a4cb186fe083c32d8cb09f93164409e4fc7805600bc7e34d878022003c0068fbb129a1e2c015802f0d7e361c4d386cf1f913f3e367820f196332c43cc4fcd837206cc1e44fcb827a06a408b4fc9930e3f1e18182789f8b3a4443482129f87197432f8b189eaf11bc5b283390ef63d5a7e0c141027a06a40eb4fbf812210a27dec6b902123a027ddc80513253ee62388fb788d22c4a7dac82512b13ece28b85c29a5f06b40eb4729842234ba393c7290e4e01ba7d8c23d0cc60da408688149f5f0e447d6c0f706953eae2c18fa996de1ae27d3c49709322bf27d2c3fb07fa01ba7d1c5831f4322d44704e6d8a7239b27cfc1550b853e764af87bc8c23184470e4f9b878e0aec1e64f9985a6079c142488797aa0f2c17288869f2f089c3504f95920e22243438f938efa0cd27a9c4d908e539de7a986848c43286c00a801312a9113645988b50b42169422686e70c42136c73b4b1184122c427c8c3db0e2e1ef27c7c65f061a22d27c6c03b16363e22446c337111a157a7c5c38918353e2628581a515f53e1e1b382d906d112362a0848d0b053e16067830f066d2f162b88573031a2f125aece1f16b91a6634c869b09f9381e3c58e069f07005400b803e9f03074c0a04f7f8c4230427bec6e907593a861bf8ea09ef700b401885769ef3117c2b64f77813a025c2578a0c9eeb14e42d04f73817603ea7b8c2f104ad31de06e8c77168f2d1c19b4f6f83c20aa41434f6d83ca08527b5c5370b023da6668879a9a27)))) (q (q (ReplayFast.packedGroup 6 0x23c450b8109020a07744be8da705ba3e9a808c613137602544bd880f1292251c4a88bdb176a2e4c47f8d650f762bdc4d18bf90e2e1c543a68ee51639403e501900d81ee15c266ec0a3014233726d1c3ef1b45274e3bf89d29d4b2bcc7524fef9516358c5424fe98316317400d80fc9fc30a6c3824fd5869a0d240c48fd49fbf0c6c1a48fdd87d60fb40374fd9863a19bc1a683490d421a8c0c484f91fab0b1c0374fd18b9a183c2d14fc7884a0a643ae8fbd8fca1e0c3804fb385320f1417687009f4b1e1c1e383cd031a0aec0374f8396ce30ac7a7857f0b0a1d2c3bd85410a863ef27a7cb6718563d3a7c0c2b3065a016c63c88b5125e19f40f287190cce2c627bdc86712e13d9e33786a49d1b13ec0c6806e8a8b15147464f5786363eb2653c715194d3ca673d86430c8a14940b88b1c9e2b00a4013868c9dc3016c49787189db315247d98c629d4f27ec00a8017002624ca74fc3091dc13a0e2ed86449cff0d3405f8d8896bb020c04080850a6a15242bf860d142d00360068b5c9ca700347d24e33801a3e0a5dec00d17791c9e0068726978b00345e24e21801a3a9a709c00d1c2538360068e0c9c3300347104089801a02226f6c00d1bd9382e0068e0a938f00344e34087801a021a01fc00d007d022e006808a808300340204d8f801a363a43ac00d10e936560068d94920b00344824d89801a362239ac00d0e692c8e0068b2296b300345ac4b25801a2c92037c00d00dd2c7e0068b1e960f00345834b21801a2c826f0c18d03020f226e8c4f9090536f630e87ce9ae713ac2684d5d85763f62691c17f02bd316e15c829c987b0dd41848b6c980b0e1c6ae4bed86960d3c1c7822c9627184c3214b1188e211a4588483f96fe125c25e883e841b2d8c1068b1297a708ec76186b69627081c5894b9f84120c3419c49e7987a15824efcc0516d526de24a853f0c1a15fa4d7c1090c3e3aba4d3c6230fa5268e3128c1093371dd421f498b8a7e262a4cbc7410fa1264e231865d0d11262e30e8580930f2fb42954983904e01224bec61d0fa525d629f860d0b01242e2de851f0dfd22ee3ad862f0fc906660cb81990fa5213e3b187e48da319ac794467b862a14f445a459b8a0214aa1cac64b0a0614a2169c7091bb1019e1f7834e80cb173c3df40639ca60382018c5390b9e157a006c00d132500be2ec8d10805b142c35a402b85da10ba010c299084a0f32008c625092215fa007c46910290036008800f001a00ac4d78f67001e003400882d3005626bc3fa89b713be1edc032801f100e268c016858d1266042c30980211ae614d42a4858111ee279c4708c2d176a22cc4b687bf079e2002010c00f001a00440178da1127e1edc403802d0b1a24cc1b989a30c26265c18485c7072a247462d802111fa257c4b68e7b1d7a1efc5fc8af707b63f52010c0470c26042c4be89750042213c44a88c3185a04947fb83691f0e3c7c2c0848d015e39fa016c063006200b403385731ef615243034065805626bc03288071345163e24a8dc280cb003c0068011005e0b4c01589af1b4224fc03289330fea26dc2ec861319790196032800f001a004401782d3005626bc6d0893f0fea26dc1848975004204642c789a30bb2265c29b86131c9637545fc84151a46235447c8e330abd0196007800d002200bc169802b135e368449f830900ca242c4868b9f111e0e5448e8371041e0ce406e8983132e11bc2c789a3017317646614065801e0034008802f05a600ac4d78da1127e01944c18397132e19ec05c89868b1f163c2cd467b88de0c244be897500420dc410786d116ca19ec74f865f0cba037c06b8ed880cb003c0068011005e0b4c01589af1b42019449f467b841e1b447ab4447938a1ef2032c065130e0e561ca80b98dba3f1a032c65901ba0dcc184820f06723f74442402b85a6277c016802f0056262c1f1834e80570b4c3fa89b70022003c0068065123a00ac05c89a682071d1c44840b986ea1b243cc894f122a00c4008800f001a00bc11e87b1128619ac38e86a48057378410786cf06ea0c241d0897d00421e644a4894f128e254c5f28bb517d621cc5c98b0b1f220ce419a83dd02062c6c63c882f1106215445d844d00560374067814901721dec344844708e638646de82f0889b105c1b381a30fa5040e38a8e9f0127138c3dd402b86ea083c18486cf0f3225245f5833507ba0ce41d088550056024c055814881270dd43cc8949176a3e44010830917d60cd41ee897d0f761c544178849128e2e4c19c895111fe2c2c4ba80931346040c07180a91f0e3a0a081cbe50205024e5f280930207156433d4093930625f4018802d0022003c010800d003e038c2c580af089a23dc2f385490add00ae4c18375041e0c24367879912922fac19a83dd079e0ce45da8f9112a223fc4a38b0b17262f944ef897d12ea00b40158011001e008400687b91f9e3f7c74f865b0cbe197400f84e312862c6458d80a906ce3e1c2048ef515f60f141e389a309fe0a640e9858b012606bc09c40658022003c0068de11fde01944d18fe913cd02e61848975004222d47c7865d1632040c06780b880cb3fbc2e387f5136e37841ba82d30022003c0068bd30f36251c61580650b1624cc6b985350a923f4465d40658fea26dc6f08fef05a62f4c6e889a706ea1e6c4a485c706121e54008800f001a) (q (ReplayFast.packedGroup 6 0x28405280630caa286c65a8a270f161e2432b85711426176441a89fb08860dbc1c08383140627fc1a5834d079e080c1138a1f19f61efc21c895f1446241c573c70b0d0d110e41a89fb0c72028405280630caa286c3c485711426176465a8a270106020404280610a6e1e6c4a48b9d0aba2c44573866b0886134c80b4ae795ce284a588c66d15cf33b450f48358142018c3c485711426027c0a0836f0c72028405280630caa286c65a8a271ed23baa031c639196a289c3c480830102021403088350cd619b433784d311e216f450b8ae713f6018c50980eb0aea2c444a98b8f0f35018e29f866d0cde23c4053866b144632d4513809512f6173c588879b18d225245ce8bb5127a330c03287bb09ca3f9c195871300c52c46051809f0106092c1bc837513fe282c6028a0295cf20d4336866f11e232d4513878b02322b9c1b783810706280c4ff8227069a03c42ca4ae78102020c04287890c72018441a866b0cda134c2de8a170a7e32d4513866f11e2288c3cd84431292253c509893d122a254c2ba80f106123c5a4a9ccb5144e195c50786c7092a1ad439f9034888714e42e78cb5144e1e2c32b80a501461e6c6348949129e033406e8b9d176a2454501855d00ca1eec27283cf056a1c241a78691044e1de44ff873f0d923bfc35a8443193120d665a8a27010602040428a1f15ce320c339867111e2203c0538949176a20d41b789531e2e35345098b110bc2328e38a87ba962332d4513880f12922e745f58bb51f223edc06f8537137602544bd8f811622328a7c0c0df17ca195c4dd809512f61a147c086889f6f14dc4dd809512f62e7c65485610bc617847db4d4d810a020c04089531e2e320c3398d4d196a289c50f880f129219c447886390f1215d405e8c63142e195c29f8e4e9a9b018480c4953943e32d45138c83101e25245ce86710ce623c4573878900c2254c81484398ce219cc4788a1f196a289c4078949173a254c41a8bb50c721edc3c580830102017c02e808514264094116834f079e019450b8d4d08721012812ccb5144e203c4a48b9d12a62ed431c87b70f16020c040805f00ba02141c38ca304060d3c1e784051a9a019450b4d4d8f122cd2651ccb5144e203c4a48be50cae328a41aca1f196a289c4078949173a2f94338867311e21e2c3c48657106a254c1a682030d12117c2ba8a1319472d9450749538c721e240418081010a033405e80f10b7e284c0188a16906b287c65a8a27101e253c48a887312922fac5f289530ce219cc47880a70dc2195c041808100be021478b82311a9a1c5438b902513fe0dfc4e5820f0d122f4c19e88350886328a41ac97b012a20bc4dd8835117308e440a433d97d62ed41ee88b9067920d64dd809512f620bc63c881510ee0c341448834a04b028c04f8083049609ba6a6ccb5144e203c4a7891512922ed45f286710ce623c405386390f12195c4dd80a3013e0254041808112f602143dd8cb30d0a33c4108820908be138c4ff826f046a1ae42218b1918f2178c2ea8a13142e34ce2ba80bd0b7d320e5738a1f196a289c32b8a2301ca1c2c6594ae79906287a31cccb5144e323c5178ae71a66287c305878b0f12203c4a38b930f9e1f4c3a08409144619cc33888f10c9e18e46f99025140d34ce65a8a27145e182c699866b1a9940d605280a300c2406434786930ef12b9e6478a2f196a2b9c5135033929e251c48a8c2b1ea140c607585969a8f351c3dd4e739ce614a2468c8d10a5140be2e787baa05b24544b78af6a05714dc6ab5029a03215d2813c457090d40960ae8d5f0b8530de2ec8c36a04705742e15021849609ca80fc495185140762ec846f0d0a2ccc4b087baa033115c241501597ca2382809c4571ba1403e1888edc967714fc720897c818b031459d4eeb9dd60dbc050809f0106020404285370bb231a406681390202045c2c08975018a030430585bf142d3bae050809f010204fa6b8c54b1dd534967f38b1a9a3b117c34f4c4788be311c3dd4b5d88121f4a09fc13f028202ec08b4ae798da2d74698894f128e24545738a0f198f30ac5c989bb014a028c04a897b092a31ac2c28f4f0ef6150c2a0873f0e821d2c3e986b91446068438e8e811a3a1de2573ca1f15ce31bc2e38d71143640445154b5d98da1e5c4a38b671726184c50d80810106021430e8a170142182c05286550bce284c29b85eb1456171c3128627137602544bd87971a7225245ce8bb5198e157c3dd87bf02ea139415a8b1b15f61d3435d82d90fa12b9e6378a1b0c26287c6378a1b101e251c615894f122a25245f286c115ce27ec692900f198e2d72807c6591ef21a248078a1b0cb208246638c2b172626ec04a897b0afe161435c8f4f0a86150416d874b17f220540d0883a95cf287c407894718561f2c0408085143618ec6929013202a3de408c880f12a223fc4a38b9312922f945ed86c10cb226ec04a8083010225ec04286850d121c241599019142e2b9c5158af71aca1c544d18bf90e9a016c58d88d315f606840cc8d91203714a43244ae780be01843e48c6315ce0fbc79d5019901e251c6158b9312921b0432c89bb012a25ec29f897d1316369c45a857f05ba042408281e31f4d349650985371a49405e2de8a16a02b287c2b89013901e251c6158b930d8226ec04a8083010225ec04285350a9a15242a58b5d0b02) (ReplayFast.packedGroup 6 0x11147a9407b855a01ea67dc66d1cc533e6349901299d307f46ae4c5b83e2316a673c05d002a004c00b895c99bb03ac0654bf780ba2fda663c0151c4132d62ec8caf97721e8264fcab91da62b92507c22b0d49017602e8a0e99330c441b44c97862224f2517c0cd0ac5282e4738afa80bb01745054a2786421e3a02ec8050fea017250fc74115ed01765178a2700ba287c3638c99128e253c48a8d4d198d31fe30785cd0c8531ee5ce8cc298df35dc2de4a2b8b0a2df45fc488b808e222c6744a238bb2342a223c3d5088d286e23e85749427185c6084a07894e19046354a0381ee27fe1c6834c93f703dc2cb49bb87aa1ef24bdc3870691184615882af04ad10e68028918846f196480e40e583e208b2051c46f0406158c04fc0cd06a1025614d8700810b03dc1a7408399f21e5a030cb9d17ca0182040c4990c21017602e843880c337242ae405f86120da202ec6770146027c041808100be021465a8a2700ba3c5c81f8949128e2fac58580950d7e1b3c03089ff13f60dec18480e5066a0f3c085836706d210242078235140e09cc118896906420f12072c09500c227ec65a8a270d9e27fc35f903f128e2c2c051809f0406325c1398235021631fa050c5970aed025605089fb18de286c81f894718562e4c04a86170f9e143470e4095996a289c04280830102017478b8c6f143602844fd903f12922ed46578a2b1f2237744a38b0b172602544bd82370e2a2c6c07248f18e9a1f4416c901081cb0e044dd809501c908de6378a1b1bba0e044dd809512f61eec2ee8b1b01cb0c247fb8ff281430284509903f128e30ac5c98c6f1436184c7578bf906be14dc71a903e81430214041808100ba3c5c65a8a2706ea039481f8947161625245f580850106020402e8f17196a289c50580a30142027c18482370406083c4ff826f046a0d941b48409020210fc09b83cf140508de18480a30142027c61e8339079e033421f8d17026d03966378a1b0c2632d4513903f128e30ac5078deb0aa604644a888ff161625245f580850106020402e8f17141626ec04a897b072627fc1078309187a0ce40ba8efb01c621144238b19046e0d9420a84171df1018602e8cb5144e282c33b805f0d7e1b3c4ff839311e2325a02eccb5144e01744a48d3080bb32d4513805d0d8232bc5158a230e16196c7e88a130102020c0428c6f143640f42e68a170a92171c5f28cb5144e32cc34280e51ef1017665a8a2719f6282c65a8a270f2e253c4a389151726017439f8ce70fa22c044ff8409140e0e1c66e405d98de286c65a8a2714163f445098797128e2e4c0408083010a32bc515903d0b9a285c2a485c711661f2c02e8df9176a31bc50d8cb5144e32bc51587090f7a0f3c3cb8947172602040418085207a173450b84cf0dee327c0308409081e31ea030cc6f17f2286a02ec0610dfe1c0402e90250fa637cc2048b03140d40f64598bb5141632d45138caf145631bc50d80610f761efc6b687090e2a1c5c1e78a23207e253c4a38951122a2e4c58588ff1d7a40f41b78437070e27fc3679041140e2c0c673831b078a017437f504198de286c6ea89bb012a25ec7a68b01062231e46eb8890a07b282c05180a1207a10fa81fccb5101e289a7e8ccb5144e3f4481dc96d17b6203a7e8ccb5144e31bc50d8caf1456176450580610146028481d83e3063640f421f884106de27fc3cd86cf1292253c5da88b3122a1eec6b6870914460f14581805d19ce1bfa02ec14318de286c0418081010a12c47e8805d142d40f66378daf143535166a28796a07731bc50d8c43140d40e61018cb2a06f2f943424939861224e281ac01b01f540a668087d09a93184c29b85d91a9140966378a1b01060204042860b0c1e285c02e85bea02f139c270864a9def185c77b48f191e208c202ec4cf00b9404632c86b69f6f1c2c32d8ca50d0e3e061e7820306913da64b68c2d1d5d3bae38f87c89db71ea42b64df99bf216f2478c0a3013e09e40f7827680bb020402e88f100320a6c0af48f18106017c478815d053935366378613143522663098b3111323872501c0cd066e03dc5014d3d8a7e18746354ced8032057a65bc7d30342160264cc0a3013e020c04080850f2e1e6c35f86cd0da60dbc50f89ff04f2089c1ba8f16991f14dc69c4c838bc61efa636c5e108d61572625c59f0f7612c438486fe980b3f8c23a48bf892a3e0c45f4bcf8a9e1e3a59ac50f1db52c466158b93179d254e2a88b34906b08841a7463d92da25ac46c8bb5188e157231cc0fd069d110e26785bc837f06fc322406180c232da031c79716921a22030c06300c201743db844318de1822221c0631a7a179c50d8cb5144e18f42e3878b0f1202140308443143e19ac336866f09a623c42e28d19017a281c50786c70f2e25244a78bb5122a1efc6888953079e280c505857306960e242cb4443996a289c03185c7202210e66478a2e814b05741e5406380c6029450987890ada32d45138c6d0f2e253c48a8952814b110c0668639196a289c3c480830102021403080a50cd619b426985bd142e31b441a8030814b18e405080a500c6195450d85d90886033465a8a27143e33ec21c855f106b2e746274439996a289c2218639014202940318655143617642a98a1f19f6312c4af87890106020404285390f76285c38585bf144610e46db44438c72))) (q (ReplayFast.packedGroup 6 0xe3407e50fd8cb6018a87dc5c1076a1f2287cc309161d43de00e848109d613c487ac0430a4143ce44989490f2e24e452250f18f7643be54790ed8bb22a4a875c5bd21d3152424250e787e601ba871c4f1090143860aa8189079533660c5818d0b8e004c00b878721c2438c480879b062225244a38bb5161634444ae893f06960e241c38ea719b22472870c0170026062c0c690e30f3606040358fa521c242e420f8ce6a1c301a43c3818d03020f2c14f806b1f4a10244a38b9312922ed42e38013002e1e0c3dd87d10fa61c2439f860b0dfe134487085ed12a94386034816500d6005c00988ed115e1e141d081550b7e2c8c2f98fa51d26007c204861321c143965a08364a1c71e1c1b78375069624fa870c7d312da25ac4b88bdb176a23fc2ec879b19561efc321837509c241f286fd0b900263a4c3108b83125222bc47680330d821e5c4a4894f128e2ed448a8b930f761efc5eb8dd511e2437638a82b51639436e03784c71c15436618d87010e422414825cfdd209506be0da81af079903060d780c1022d243e360890f2021110e2a78442a1af102c2068afaa1ab089c869c38706a12fa61c08be89ee308ec3a286b6847308e47b850b9802a42e2868c46f17ca2e743868b1596ca3b7c2b18b150ab9019e18d8066a19f152476c8d770b854336854834e9e0715d40668f02a1970f643e050c98db23f52863c319104943163c5834ca187086c5ab4e5584460d420a2c1451ca943061ea89bb114a0eaa85fc855029103ee2b989f301f542f626786fea17742dc0dc851f05da42e60098017128942de28f81b905da005285ac86d105d42ce26790608b3712ac2cd84aea1631d6c3f250af976a36c25f0c383008e1e845f0812497570e0c0238baaa15b162c2fc8570a15708841a64fc9809e3f22329c04f027a04dc3298590a0a318b482850a9863e0c744a244df8a6e35d2081c74902050b3626f82cc9c131d043308e089feb14dc7fa8796a14f0fbc606834b01e61cd22d2c5cf0b4942963ba876b0591428e1fb83f500dd427e84f85bea1431524631909f8b7a055484ec4c700dd426e1f888c4a1330dec51b50978e82352c3d8509584320d22708c2210d490a5e14b80148acb15941fd83fd1c2115963c6834f212215945de87c8a1270f2c0d88160a1231e3407c834ea11f0f9c1f2806ea11b0fcc845c3f100dd12ce2598b1c9c231e240378bbd1c2133d61a48cf5069d422624a8d74a10f0a3c1e2508587824162841c36f069a38aa840c7530eaa004a83fd07f0ce219cc48e507f8dfe1c141738753111d3a3636086c914b1017602e8e8c9f4b01747d24fdf80ba3f7a7ecc05d1fb1394e02e8e52977b01745de472780ba1c9a5e2c05d1789384e02e8e129c1b01747064e1980ba3862705c05d1c15005602e801480270174009401780ba005a6c7c05d1b1d21d602e88749b2b01746ca490580ba241239ac05d0e692c8e02e8b2296bf01745af4b5980ba2d62026c05d009901be02e806e963f017458f4b0780ba2c1a590c05d164141f615a8ffea0f714dc7fc879aa0f314ec29e8b40a0ef1b041088b63056a0cd283ac6590d821a12839c71f0e0541c602e85f30bde01ba837c0f7030a061c7d6878d0ae1003607b800c95cf196c573506d8cda19bc4a6506b858a0d3a5c1c05d002e2e0a66dc05d0c5e18c466d50698f1213e427d85749fab01741138f970d4613e47ea506796ce2c2c82a877d06d13f7602e8fdc801b01747d6834d001a0b0c778c18d0809337e16382c506a12fbe3cb895111fe251c5c98949176a184c29b85d915ee37743228cdf1d7a1f4c0cc82dd1a352f4e2ec8d6c921b01745838700914f130c2de488f80ba005c778482383722fba157c371047a1b1432c820f0d12240c4868b671616208c44790110d720d941b48bd304ae0cd419c850d03420abc0ba8891114d17f624185748bf301742fc85fd00dd41966719010a0c717bc2e150618e0a1bfc173829ca0bf017400a8013002e240282dc6ff20b61c0a82ec7830fbe1bfa82dc67320b30b9414e505783160d2a82ac23d0d961ae25b7cb6f0b093cfe3c58789036e3cfa829c01d09960a7a828c05d098e01bc2f6814f0b7d413e1918321127d3be60d78ef8a09b1964639504b82aa0f2a824c74114e1411e11e82410425411611a9010a087196c57a50418846108478b503f8a6e0c447fc4e73836a032a589c5d90c262cac29b896d12d625c446c8c2d176a23fc6618ca90afe1eec3df8b1308e205d424c87171ce53c662888f18a07b25ac5805025881e0c441b6501d8222021a809c8b512d61f5267eccfd1ad907a60f48286850b31e443b82849fe7189c3e981a10b0d3f8624a874118513f4624a870b18513f3e1888a629f4f13b42694f898a6e3de67da87ba9ea72a0c1078a4c9e3b06d42144efb80d2182277cc0c102bd38ce02e80131c65371e6e38ab10b9e2af258ac53b04122c52769c189080d3a4e02e8015002e004c4ab4e8185d6331e02e8cc693b71b144ed4e478ef6391a11bc6c3046d31de1c08c7680af0c9c02b47298e1e1ca2302c05d02fa01ba301c60300d61812731c03b1f4d38d60138e92906f1c7441b40578f96015a710c0391d0138263638d569bf30dfc7e74d1b8132346a6e4c3a11c01357628f8e0896a719845a94d4d8d8a3c72698c03b1f11345e3398fe09a17) (q (ReplayFast.packedGroup 6 0x1b5c22f86bf1706451c315910d0c41451e8a385c0a34f465422f8c390f1e18bc3158307002e004c74986211286007c2ec85370cc246967b18cc29927324c21551a3859201ba8d0c60b233e1e644a7894718922e4c3e98aad14c229247a0c4951e81467e5718adb1552265c24a919d99c62d4a645cc8b1301324e3ee8c92a337453465d8a34a33314d42a78551232f255c00f8955221a25328cac08f1aee45628c9c94717263efa8c6cab7150e2b6c539830b0a6e39063308e41132d462e330907aa2b7064c5454fbf932e2a5a649cb8d1926153c2a89121010e10a2649c5bf0b7a06c47df8d7698731e3c2df85bd018e4622328cb8d0812117c35f86510a9245c48ad90cf02ba0ed41df87c9231216f43058c930836107c8a1914b0c5242e400b8e93128624a46fb89030e8230e28a5cded08ae1e8a8a1c60b2315324e328854922b62e34867815d231216f430583b50f920efc0aa83c122e2102422f8c93085e0b84044847900de0b248a582030d7e1b748a1822ea297080c30586bf229644c2649c5490b7a10948bf87e1002e324a8c5c45f227146266bb845301153d4e7a98a62a2b719448b8915b086246248c5918ca3232b5456d8ae115523f863858fe0a31f0dd453b501f95b22b945568dff203d46368ad865122e210c4048863b2311462e32790cf22da3d728c4c65118df15240488c6ea30f253c8c2c7971531460e3a08adca2b71f748ad517b871a0d2a8adc651228b1524894cee90b7919468a2840322b643ec3ee865122b244a28adcb8d228a19448ad8403090a153c22b85c3077e1e8a8add15b08064564204845f0d7e460c8bd8bcca307100c2de854f090946065a48df6a2b7100c8ac917f179b005c2424651a28a100c5c684090836109489085c30b7a05741da83bf01121f24328490995d22a62328c45708be182c35f87a31016193c32880c1226a0dbc72e9131179a04ec0668a8f0c16441c56c8ae51bfe14dc4845135a2b62fdc3e9896d17b61e6489a47a38f461e3a8a2c40322b22e348a28431080645648bf89e30fba17028bfc62f0b7a45f62a785510115278e00b801313c6121a8bdc60b0c5244bc3e9896d12d62f6c5da8797156e2b5456d8ae117a62b328bbcd230f9145162018b8d224245142de516f840609ba8b6c0bd22a54516046809122ed44862a78551011143de56c8abb155a2b946ff823715a12fde6fd8ae497a301ac0368404971b43dc5fb9171002a44845e8916f17192f46337869b22d92e3689090f717ee45c400a8425219e0ed43e485491aee16f430583a10836102422f8bd1171a1afc36e82af228a2a7288dc21d05912e363d787a317192f468908bf7219e0ed43e4854921ee35dc2de9171002a109420d84090d7e2a6c22f860b22362a725e6cbcd17a22b925e6d09922ce456c4a38bcd1bf545e64b68bdb226d2f465e89166a24343dc5fb9171002a0b941768549224219bc3808d770b7a45de3ee842b22eb202431d5173a2ba1f4c5ca9160a2e306e40d88c62a297397488e87d3229625b2890d12122df19cc8af5121811a2fdc00e8019219e057c035848297ef43dc00e8bf7224219bc34d916d002a056c0dc85c11aee131c240516d86420ba48b5c295040145a621284270029459e84c8798a2cb29645699163932e338c6b14bf7a1ee2fda8b0c193226e2a1a8afc2ed05ca1c028aeca6115c629dc1bf8a61161e2b8a898d13115c5456e4818b331726253c3e9879915c52fde00e8485090219bc34d806b09d62fdc8acc1b9036217025fbc019002a2fdc0af82e50b861e34100515382fa057a87bc08f21ee02448a98430a2af064c5444c8199022ab28aacae5212e2b728a9d0f70122023c8a94c19861630628a9c7f50851279e4f38796a2a3198435b514f847a295a8a6c53714f9451e0af806b090144068808ab2a22710d43e450f781220c8487b8ed90782444c337869b0db24442889c01d2226120c27590eb228d450e7d79149228639748a5c90719c21a2489e5149955a298456f8ae515b2292424a8df7047a042c1bb90671205451e4029140a28b44fc8a1c96d0fa544fe4838ce1227e44f28a0c091011e10ba89fce5d224944f65698aa5227712545a951258d1237dc538820f14b540565568ae5092a37ec80a8584a22743dc76c83b50f92102422f86bf224a444c30585171a2e44e68979107226144de7158798a26b2b6c56a8df715c144ce1c48faca22743dc2a4801d222616f2898cadb15aa2b844cb8c091bed44be5718ae50f2e2d246fd512d8e822b6a895c74115a5449600e90eb222712fc24150f7803a43dc36b8484a1ef0244047801d08be1afc890866f090213ac68b90f72226182c314912522531ffc21751279c5e1e82892c32108121e4c3c78535224644945708aab1c122b72892c7d312da23645ed8797156e2b342ec855ca2472b8c5728abb221a2b42889d121003a120427586d90d3619bc19080912226170287bc62f0eae43da890c01d0909447e0489110a1d718bc875511d80c62b6288dc7d312da241c5ed879715b637dc56a5119847a425a88bc38f06910abe56b89f11452297c53a8309055d44565728613159d444e1e091118492080272ec6591cb9443e56880b9157544362ec8d38a2170c8488151098c262b32883cc4d0fa544163098ac8a2071e4c3c751018bb22b2287fc349069e) (ReplayFast.packedGroup 6 0x4ee24386510d1e10843f186d702751f8e2d587e30dfd2de62f38c5c84db2a1c6888a72827710842438bcd0ca21a3c8af85c70d7e474c2a485f30ad6159c2f890712386477409d842316f209b43c7905d099a410482f80131d260f544a68bc197721e5a136c3251ab62f04009413b88121afc2148f1d21e606ac09c826d0275477624386510d1e457c21085c708121afc02787f521e60e7478e813ca38710842438bcd23a641c42b585490ca21a3c243915f0d361d4438082bb069e0d443c3843722ea10a25e6c54f1799237646e801ea3670de458751758f1e18dc18f8086979b006c26791b2890f470c24381b908562f348ba51db8bda01ba8e1c7dd090d31be0448c6e890f1084243801b0a9e470a8eccab5132e2aea8eacab9191e2b827b1cab7150e2b6c5398537198619841858f62a2e3323c55c4ccf831606341a74bcd811e2f32243d1d50842474c2b586510bce152434d84f708121b6436b8ccf0856350c2198487063a45c2667c193150a2a1c5268a8b14c629ec3a0837f0fa22e5466751d7821628d28eac4210ca21a3c8e9869b20e217c42f987f50a9245cc214809105ca0b846bb82c90b8a1f6420089ef02bd474e62e8420a38b29f48a68d3891bb23746615171a3121712328c42122e247140dc85ab0ca2470457991d18a3e005a5bcc291002a19cc5bc50f3953629e48e787bf237a2ed48798a72a39f0f5453251cd8196021a8e5ce2f153137be6f78946a2e310843f085e7239647340dc9170a39b1f848e58549239a45cc21851cd88421f842a480911aee470400d91b2a3971f748e24cdb9d26336c8e4c017002a004c4a18929238f1c2c6288df4a38b1f842a484212382006c8e1c4532365470621091bf89ee120a8c3d1bd16672b5456d8ae1230e2ccc6fb51bd8f2e25248ddcbb523731efc54d51b3890e17128b9c08f036235dc2e251718c762f360488430971b024431d49e399862ada3f0c42109ee1222243c1810362057a210c4090d7e2e342108487179a1a3c34d915f13c611f48b887e12366444c0459172a36742846318293076a1c048d8c76705911f862a491b10fc61f8438083bd0f1d46c62a490a118c60a4c1df87010fbe30828d3cf2d07e20fcc1d9806f09d61c124f1c9e30372121c2108bcd0d1e457c8d38b8d08121afc8d591950a3e005c8b9c6d722e5278e21084872356278a8d3cbcd0d1e121c21091a70fc61f848ca87010b6a0ef461051af92a6257285dcfdd069d2f368d88bcd090e46bc8d98421171a1afc8b891130c1615242048ee9232a170c39f851f21760f0400b87051282195c3eac7d5236f25b48dacce1184546c624391af08421f8c8d851b3890e108417691b19dd246528d7d1451799469e5c68421090e254c221841f12b93a963a88700979b121c2108b8d0806456481189e31d4a465428f8bcca32b1bfc38187890782170a752c2ed15e602224f1c5bd0b821e241e08704890f121c4f1917108421a3c8af8ea5086145ce00991a09d4b278c8b88421090e1a3c5c687dd22be318c6f2815f00d2416438087510861278e21084870d1e457c5c68ea50372357400b89e298df004c5c18017003e18ac63786209d4b1084243868f171a110c4f14de58aa237940094c398362021c2a885be93c746ac61c8480890f45cc5c68421090e45c42188b8d0842121c8b891730a922c1400b91450fc63a944f18482a2e710841768ea50ca143ee1bd8a40a04f2b54539868917ca43ca243c40322b21944243917d0b7a357428f902713c701b482d44878806278c00b85c3090e1e2461cc06d20c119461768e2520b510865c686510d364654210917318721f241f883f307d201bc27590fb0fba10ba61ccb8d0ca2108434784090d7e30e423e8549219e46340ae83bf0f1e1f8436b91a1928a182c883894c9873194436b8c38a2f3338c4cb4c39971a194434d842122e6465420486bf187245e48d0860b222646248d1854f08f6170c1e083b502aa01bc18082c8a34725348838944a343254c8c6854f129a25144a18797128e2e4c4cb518d92a646242de51798d7e30e48ca842e9873107c61c517381220b9417091211aee408c2e18089076a055423d91a2a227004c28b90238aa2408a649c945003e250c8d689409873465422f8425187218bc3158cdb002e004c7498621003e31be29b910c987310948ca8953231245fc67344219926444c32886d70ca230e423f847d0842324c8ca869b171a102435f86d908620224637860b1a8620248b94d43a14633de18f8cf698df4654637843097d32b8c5568a6114ee292424a8d4317d13d065538a5b1e82290a61cc6510dae30e28a3cadd1ac6297a860c30b218130e62109195086202446bb8b8d2242324c328869b081230e43c385bd0b8645b42199146987310843288b8d081230e48d091478c161afc36c9147231a45e43e95173a2e6064c1848a62a3432e343288421187210848ca8431012235dc5c691211926194434d840908be1afc36c8435234e0dbc1c491a0a35b14dc70451a786a245b42e14c39a32a10c4890868f18713fbe7f78a4ca28f2a2c188915c8843324c3288b8d0842152423f90cf0fb246548b68c930ca21a6c3478b8d0f1e031c19290a3086e0d42210c421232a1a3c8a391a70fc216f48d5c4eb08a612028d4d0a3069d451e29a854f0aa245f48c48957003e))))) (q (q (q (ReplayFast.packedGroup 6 0x22841888a971efa22d25a6c13b169a18ac9259242969b0b5c09d845f0d7e490c29a87850aa22d3445d910d0eba0a5c890510d970600543108e93221a007a5a6c5510a6a492c22f86bf0db21204035804f0b22182c3fa81d7022e2a6c5a68a8715b62aa424a8661062235d25a6c797128e30ac92689e71a7203342ec8139169949366358a9ea4971e144275249a44e47aa923c06902a6022414e52459ca22862637c62f18de255a150cd77012201a40a982a104024622921c2d70d1e46ac24085bd0b8601ac6ad87d70f1d490629b8a8ea47f42d4109523d93ce05dc69c523b9ff21e5a91cc10d1cc52d1e5a38798a46f2aec6668a48817702ec01f5235873e26fa919c3870699485617384c7052e1c04146921485cf1bfc1738704a4632c045414f1d811a01bc14e80ef1e3a1c02917c75d1c4948b6537922b86ea0cda914c2170401489e3ae828d0e0148963f28b8d0b7945161118348a2530d2c133834ea1d3451486791310ae12e3628c8d7692970aec1a742d7a252252c8f687e921d21b7c8b9806b00da13ac24291f30b86484c47a8dfd171a0b5a874c7890a92100c6da494ba1d246fc4a55223a1460a3415c80132172417c8d48351129a2474183836f243d252e4a58ee911e9252e4a591290dbe45cc035806d09d612148f985c3242637f42b88b8d803242043278703171a0a72910c3d50759487e2078b0e852f19cc14b8700a43b19cc1488704a423053c0ac921100dd486e7178d52a4332a7457b8a92a42f2d24225521580de0a740778088a42716f489885c2929746fc4a552119d62021a907c0f112b948368b6834e929744a43a8845f0d7e3ba4241848523e61b7c37f87030b863ff4035860b0c561e2c13d81431bfa45b405385710fea165c5e8917b15321e5c4a4894f128e2f6c5f28beb114231246158f771295482e6358aaa92973f3c83b8ae9129541de1d691cf1535252e7e7898d139a2a0c53d8a891502298c4a590771bd647061208b191e913f3e1848fcea25343a48945131836645b2894d13123da44a48e08ee90906170c0358dfd0f260322904cb931b511f5655591f70fa930265438ad515b62b843858df3181237d289ad1350f3247dc4a48be51f9544c68f991c10c16117c35f9131225d481e54c92058f2e251c901cb9324031f3c8ffc741152d44c689887971292251c5f28b9323f63f2c3e951fda32239743cb8949129e251c5ed8be518922e4c7bb87d30f9e44ac0318685004e0acc8c18df713d22a1456589a31aca396a8fbc40f15113f2e20791f6938705044e18fca97ef2b6456f8ae517ee09446b651fb95123a2456e51f7a3ee2a0a8fcc311081e364c5808e67089a3c8c5eb83d91bae00dc58e51f79bee2a128faca83150a3d4c32d8688a3e73ba424184f70b7947c65fc8997159544c6543840f2261470687491c0a3df083c53a51ed8be2126a66dc62f0c62336a8f5c01302bd47a62f3849aa3cf19d40ff801503f61d643ba82eea3a32b545599101191d47067748483090a01ac27b90631ffa16f40af87d70191252e5438a8314f612546c547e195ae2aac57084952132362a210c20f21f90ec654a8d6d152d04ee4a586d70276252c8e0854f08ae10843f090710ad6473485d801d0dba1fb48f3842f07ca0ec4820822f22970e2c1a543b188421f84838813b129647042a78457239a42ec22987ed0bce479c2178301003a006c1d8914b23a1479e36e82e10f4641041d851e58c5214828e0c94b084213dc813504186364102813c6d70905252e4a5813b0a9e473485d90270d3610848e08b2307e2478c3ff87e9085d478e17282e105914706813869b0276252c229842109ee47042f6806f0c9a47462a785c507820ed485251c1a04e108427b813b1296114c228854f239a42ec23e91c10db21a6c20486bf0c1205540c585c50fc6182c87987d312da2f6c89b919ea383153c21291c1002e145429785c5030218228e6c45708a6153c382915f15e60f042e281b923a1409e4a5845708a604ec21087e120e247744a587e1084241c42f885670ad617cc2f3845708a2114c2a7813b0812117c35f90bb204e450c8e651e186ea29ba813c54f0036102435f8425083e470400b81d7022e1ddc28a85c50dbe39741e083b50592080c13482230272409c8efc063152947761498704a39b47342e251d38a42005a8e6c3bf220547062128427002e18bc3ab85209297108427b894b22e71b642415163885e42ee0dc9172929710848e9894b20e215ac09d84f708121afc8e0869b0fc642ec1f2830105920a4c87991cd15b6458c52e51cd9c5644dc4a38b9323871f44824899722bb43e452d50f394ee0c248ae50bb8842474c2f885e71296202a82ec92900c62532820c321045d3c763c586732399252e8e991c10a92252a734ca751272291a4a5c13b0d1e107c2198323064225723f1c31b217519461e085c4890f1e4c61043b1877a0ec416444338fb21e3a09dc42109ee1944347869b090e457c09d8f1d12961f8c36d8e69009e15242f3856b085610c40da81ab086604e40c9858f950229345458a6314f628d411e86130b1d3c7600e8bcd1aba06e400b47e388421f8c2a48c5c8fc710848e985e70fc5252e2b38c5c8fc704ec24386510d1e457c34d842108121afc62e856b085610c421986d903264584540894b151510ce8ba87870865) (q (ReplayFast.packedGroup 6 0x1a6c063813b0192408c606831b08be1afc240806b0c722d3c20185b7224649cc8ba879712922e7492b45b7a046345c4ae4403818e0c6c09d80c9181a408c34d848100d62d3c36c868f08be36d4201860b0c5218b46498015052a0f342db91029927324c4a64403a04618e435f85bd0b8214d47fe80cd080649ec54c879713ce253c529910d922a358a7fec31b069e0eec93d8d5b95322a5c6ad8235040225726adc797129e24543d84b4f8fe62d3a31cc31b07c63e2c31c4b4f9ffa1a3c06390230276117c5a7878f0fae16f25a7c6bf0a6a1e148cc884f0c5e16dc5a7910c9a871d4486d440395b6279c55a40c9863613ac2018fdd0d360f145ea87e302ba1814149828f2311031e8f480c71a8615242c78d5b204e3ba4035806d09ee490c3d485bd0b8623d46fe863b00320324048875324fd37c60488df0a46344ac91851fba3f64a068ff9218a4ff0a7438152438a92484c2b851fba3f625b44838ce11fde2a5c6fb9164a3d3031c6a185891eba163c8f485491dd2484a8b2c40f22c9488e2a49213219e35dc8d4c08f22d9356e3f680c69a8712142c7c6d7018d102e1a78349072203f216bc78d0b8623d46ad40c7818e0b5c2f88c5c85af163c06384f705ae1a6c22f86bf0db231742b585e70816350c54350cd8f622b6a6a1c1931532350c8d4831d1299102e2e390710bce102a744c949176a45c2205c2a70f2e25244a7894712a22ed46248b9311fe3ddc20583011d12064c8ad898d139a29ec5448a810f7e2bdc5fc86130e9a3b967728f289d13350c85191a9219a0b2418e80870116488c74451c5991e2a3a644caa31596295c6448a6c8b1f163c503c7f51531163e06382d70b1e281c2b585c70d361afc36c87f508172a6c3cb8949176a3354205917196f21efa205c34f06a20c7c2054b79a39e29e2503c4f70b8e1a6c22f86bf0c12281c5708ab7198623644af826d199e0c7418f894c940f06340c585c7238a1e5c8b88949173a2ed46889243199e0d4418e831f06de23722c7cb79018f163c76280c724fe0b5c2c787c90d7e4a04503847f1ca61b649354a0788be1afc3ff8a07152e49045498e099c122a32503caad15a22aec3cb89471856253c6248f1d191e125450352818ffa163a93fc2d7018e163c36c87c90d361a3c22f86bf0ffe1d8c3fe8db50e0213ac26691ab0576394c2a48e1302fe16fc54c9127129e251c624891518563ddc0c98a7b149a2a2c4c6860b0c7606446358f511bd612543bd85430e96487e71086b88b1f031c16b86bf0b1e1b6490f51fba28e338c8fd526b832649ac89b521fa4f645868b08e898f2e253c48a8fef1d12487a93ec10b1ccd3a263cb894717263a2293dcae315be29845568f7d8cc20de424a8f7ca4f3358c6718b009a9f1d046a7521f950a487c52d4f7d9efa1e72934ca8b15be298478e8311047a198493488429c13184c7044c898cc20dfc6444c878e82321a93bc58b201949ce939879715b62aa455b92758e82198481552739292251c5ce8b930f9e1d04938cadd159602e455a526f960229e2936d0a312f549ae5c78feea4d3245464052618f0a23d290aca891502176453e51239e3a448a8bad10915c54586543840f233d3c7629b8aba8b1f031c16b869b0d1e1b6493085491216163c78e91610e020a5c9358c6310121524485863aa2c31d54840801520be42e4447921f12993c762c782d70d1e4984063869b242a202a2c7c2d70d1e49842a4847f018e1b6409d86bf011a064493292690ec61c049088c630c1606b40db87930f1e45d41838ce903fa45840c9899b010e3c744a4894712a226344e68a05150e29ec5268a891502298c545858f06de0a9c5da8b9311fe046458784151bba39ec77a5269a4ca202a90ac549121649a4380829724d6318c3278571242a339a935d2471c260a348f552698eaa339a933caf7150149963168c6324c71d8c908526185ae1a3c8d58db4a4bf03d4856490b899a242a92ec73f1aa50bd617a82c8a43f0c441bc921ea4b7184c5405259899a18a42de5257951e2a6c05c8a92818f1fa406352558b7e170c3178d76a4a706740a5525198462a8a1d3c311074d493e5588a6d178628fa063cffd018d492e1d683ab05aa0a1a924c14f00dd490e53480b914d93ff6318808f0276213c3c28ffd0b7e13ac6bb87512421031e3f980c6969b004c0a9922700dd0a865c08988818f2d342a480c7160a0b5c34d868f0542490c3eb8c62a4871d443808297248e492470942a1818e0b5c3478751169a152458282970db21a6c09d845f0d7e1e3c427860b0fea2574053831f0026489c54d8e1302ca2a6489b8949129e251c5da8beb189230ac7bb8a791c5e473c6ec87bf09ce26444e88a65149e2a346f58eec818f0b5c5a68549219e45b42b8868f02760a842cb87d7018d3df64a7891520a919061ce8136818f1b64027916d0f1e356c063817b018204dc3fa840b873a0c744ae42a18db2013c2a490cf22da15c40a1869b0d1e117c35f85bd244a35dc3c3809109fe1fd406082490b2e0a84709815f03ae00640538137054a0dbc85283cf15322a6c3cb8dd91292253c4a38bb51142312448a8c2b0f7e3ddc320877b0efe150454b840b14f62934779c49520a9102e1d583ad08161034141899113a22bf2320cef3248619047be8c6b14f5490e7be8a809de73df47798a7a9efb) (ReplayFast.packedGroup 6 0x481c54e4dad848a0bba62ecdeb168922e601f80c720ba3a7447a860b1c12317419081dd117204ec22f86bf1b5a0f1414a80150c5244bc89c924322161e5c77290eaa2172b6c5548fe115a93b9672e87971292253c4a3895117ca312448a8b9311fe3ddc89e87cf0d0a018c6fb82dd0e2e1ee401389e9154e3b945654dad9b5a45cc03688b91c120324063803f20ba3a742e181550c1631740ee845f0d7e0f3c2038d5721fb438c40492430f2e43ae4a4894f128e2f6c5da8c49122a30ac3de8f77227a1c2c38b89e913522a9c5658d911bd631ac7a480b51631438e56c8adf23322b927fdca951ff62b6c8cc8ae0a0bb22e401f91f29ff7449c4a48be51cba2a5489285030d11382662e88b9007e031c09d925502b636b477490eb002a1d6414a824505f20bba6d6c8b90dbd355e56d8ae123322b5262ec03f018e032435f918d0c163a74811894d127e250c1ba8c5d018e00fc45c918d1d3a408c044845f0d7e1fa466d48b98d1e1a6c45c86d91aae031c01f910a9b3f182c3148d5ba4e6448a6abc0c7007e0c843c787d7064216f46648d77051e447a664c5bd0b7e13ac637c15500dd22e634d868f007e031c064845f0d7e46343058e9d2046170c47a894d127e250c0aa83750db224744a08c5d129a198447688af0066182c3f4862b0612255c4aa879b092a31bc4a7895117b635d4709891511fe35942a18541054e1ae473d88b9105d2f0e1bf8d52937b43f46fa870b0a05100e56d8ad314e2100c52d47b3851e080201fc549090a1b5c2a4803f090910864a6893f1252247421089428b6f097c1774503a3de297a201c20f187900fe2a491ab0aa214d43c480c908be1afc01f894d127e250445788ed06ea12543ce8949129e251c1848c49122a30ac49e84a718d634ac4a185030dfe1cfc7fd403f818e032434d803f0a92438c8d585910ffa010c240806d00d604ec68b86d910121afc2a4859123d216dc3c685350f12101c0fc840323ca1cfc93d8a990f2e25244a78947122a2e4c3e88a9722a20d7449e40ff90562a3201fc69b0aa21524064845f0d7e120403580ff0f6626f4664894d007a007c49f803f06ea1e744a48b9d178624cc09c81d312b93326063854923561204278806d00d6010c064813b199220242034cc98b6e1e343c481f908061d8c8f24c8990721bc24dec7b30aa2152429a845f0d7e465c2a480c90f6646ac063845f0d7e345c36c89bd224649cc8ba87971292251c5ce8b9324e22fa63a08b4f95ee32224dec7b30a9246ac3c68b4e8f671ff406387c907d215240648551090201ac07f853508be1afc3d9894d007a007c49f803f010e279c06e81d7027224ca3d9c549018e1f241f480c90aa2120403580ff23561a6c29a845f0d7e345c3f486d9009e26f43058d2f0f6604e40808be9128e449c5548ae315b619843a08d5697d3182c66447b397d22a643d99126937b013c2a4855101fe17040ad83bb03ae045c09c85510f1a1e246ad8be88f6725244a78b9d1892493c7048f408f570a6c1e640c9818e04ec18d80c90f5613dc2b590711fba36b43f147ab81921524063831b137a1eac6cf85690f661ea4241834d0f1e01b40fa86dd0459367e06485490ae203c46cf80c7137a1eac09d8ee923e641746f689bd08be031c0648c0d0a921eac806813b23e6182c774905d1a2e1b7418d86bf2292479c0ff81f5078a36841e78a95117e466488c8a5e917f28844f48aa71352290c52d88bf1e81479e18d87a2a0bb182c2a488f50ae203c4806831b0f2218bc3c7865720ba25044998675092a3874472891520aa1b7483f505d9a2e479a6cfc80313791eae18d868f0d3611fc3c787ab1fbd26f606380c908be26f42b48d9f1dd2408c941905ca5130c6c1f19132a0bb0c6c35f86df25163974944820304324172944d2890dbd4a2e18d8d17129a24a432c806304064a264ff8596a50f354c4a252859e3e2a52941c13b0192152406389bd0ad2367c18d92771dd2408c8f986290c1623d4606845f0d7e1b7c8f487930f1e49fc10c8d17002a07ec0ff834d246644bc17c836f15324974177527f8c164a1a6cfc69b17c311fc3f149bda4fe03242a4857101e203e4066900d018e303409d845f0d7e26f45f084eb0b7a182c6cf9286a38f4a144a04d9f818e03242a486bf08be04ec606900d0ae203e4078927f019a26f45f084eb0b7a182c8318d9f009a1b7c47a92831a2e43ac89791c71082202a8e3c6bf24860f3c1f18a992132354c6ec912b1e3f1c2c54b4be186363f7403783c5051e0a4c4a6892912ae471c4a149bd8a920c6c35f868f0d3611fc36c8e131fbe3f74153836f078a0a3c149894d128200cc45788ed12ae25548c68933123a250c30587a10cc2011c5f0894f12a22f6c624891517be3d2478f8f71137a04a293fc0c9018e04ec2a4857124fe03c48068ee90dbe01348f988f50c1618a49419287929a2504499928582163642941c31b0432005414a824505f20f141a2826ea4ff03c407c854906361afc34d847f1fbe3f74037836f078a0a4c147894d12864634305862b18bb39f44a240c998ba0322643c94d1282250c6438944a4872b845728add1556321e3cb8661190d47a6315884f0f0a16f2064c0c9090947462ec8ab4a33337dc1288ca4a2d7474456b4ffd91e22c722dbc15b0c5a1702064c6d70191100e8b580148193))) (q (ReplayFast.packedGroup 6 0x2b2a17ac90719c21a1489e42d7a11e0bd403742a385461fe401f845308ae07e46cf8d2305461b7436b860b0a9e007400d845f0d7e20143d6848900d601b45e882d71bfa08b492a90f7081648040c9896d120e47d23d6c2a30f5a4052845d1fb15394056151803f0a9e114c22b81f91b3e1b5c8744d9f85461fe401f84530a9e115c15187ed03f2117c4028a9d07421b7436b860b0d7e479c604cc09055d348e40182a2981344fc4b69200854700fc229854f054616f25d5cd2324192cce5538a5b1756290a179c7730ca90a8e01f84530a9e006c17982a30b8623d48bb481388be44bc3059143232247f492187971dca25245da87bf09ce1ef21f4c3e9128e46121f4cb93185648045568f1d18d50bee4098a3a85470bec317803f0a9e114c47a8017003a115c0fc82f30036170c6fe8069054604ec3fa83e908be1afc599845f0d7e1e5c4a48be51536266e54a8f1f1bea2a5a1f4c759003a1b643ba90fc85f7117c09d803f05e6153c22988f508ae07e42e1801b1a4637f40bd82fb07d2182c35f90ea87d3182c4cd86bf06de44bc89a8c0885f711f400e801b08a6153c2e18dfd00d20a8c47a845f0d7e1b646cf801705f6182c903926885f71b6417d876321f90bce17987e907d126f6534820f14a521463e4847921150fa601f845305e6303422b81f90d7e21441f48a990c16405454e491fa3d22a9a428c7c905e700fc2a784530b86055422b81f9123e18ac47a862f002e04ec17943b98f2e25244a38be5161626f4520885114dd0bce871860b08be1afc17983b915c22ae43cb8537128e30ac90543b9a2d60ee456d8aa9156e46c456643b98f2e460446f42f3a1c61d6422b84790dbe01bc17991970fae0ee43c750e388f601bc145869b05ee0b243eb83b90f51407e7ee83c485eb0a2c17a491f807e114c22b81f90a9e23d42e187750ec60554305813b08be1afc48f83cf077644e46ab90e3203e3f7423c8d9f002e237c17791ad046a46648aa501f8d7e117c1e790e3203e423c23c91fea03f182c80f51398eea1d8c00e845f0d7e11f436c8d9f223f005c87ec24705dd247e09d845f0d7e447c87e912f06360f1413d911f1cba117c35f913915c22b6c56a8df70e161d04481891f0de144e618d83c5223e182c35f913908f247ba8d6caa5235a2aca89cc31b00de0a2c15c80170c52202c93686dea1fb447c3ba87630276117c35f913921fa005c8cb806f08f244bc8ffc60b232247be6a788df954e237c8f4cab5236b14dc63551b18e1608da8cbc28b0b6e0b2287ece5d0c16117c35f8629225e46448a1880b0f2e490c4a4894f128e3b945f28915172643f489e87cf0d12082482451398dbe447e22f86bf0d3611f423d8d9f00de005c14590a4a10f0de4527501fa1c6355c80acae91fa347fc6a94ce98f261ea25b4d21b0f9e2b6c554848592da19848da41f98a9e23d448582e7002d00fe0fc803f19d207e43fc84849173206c52c47a98d1e1e3a242c8b9018e032401f81f9090a3a742e18155204e01b44028406890b22e40fc803f018e032409d87c9090a46346648321210d12163f68e9d11ea182c1d0845f0d7e1b5c36e9027090a135488f8321078a0a540ff80150f1e13fc31482af0f5215c40668b6914de29dc5338a7120923f425b4d139202a44fc5b4896d1b52296a80aca2d136a27d456f8bf721c6405480f85df07b6043c3a28b1c96d3397489f896d0f9e44ac3a0820f154e12545b4513995962b448a79096a23f1b7481186bf1286251488c891c917307e401f88b919d316f42759026917304ec063907f03f21b5c0638ee92046022c044803f11ea1ece4028ce683f304ec06388b90f6641fc305803f01921afc0fc8ce922e613ac81185c3129a24fc1dd83750e061cfc3a89286a0ff345c2dc87aa9abf1e2c2dc8d5e83f307e43d9860b1172031c064813b08be1afc6d28ce922e6135427590230f92253449f88af11da25044ab892906ea19643cc8949129e251c5f28bb5189224545c98b0b18561a1438b907f128a18ac4aa84951b2237ac6c584a70a4a2d1283fc3090cb223b445780331ac223c4226889112ba31e46ee880912a932fe6a190db197e42e26d2c3211b4933a636f81f98db21a6c34787b3117200fc06380c902761afc674907f06420a6c0fc8200a0ff242c88f860b20fe13ac2dc91ab078e0f24191829300de37b492f927ea0ff408c47a86ff20fe253449f89450e7e2f0a88fc60b0ea218c47078297129a24744a084950f2e253c4a38915185641543bd8c6a99d31a3c3d988b9007e031c064813b0d7e33a488584eb0b7246ac3d5910b0b72182c89183cd223e0a4c0db808700de44960c480caa2470c8c1db894d128a38ac92e8700a23f442c2dc83cd05260a640379113031237b43278570a217170c82ec3bb0e0933a601f868f1216031c3a886311c1e1c0414b808919d21f5c61047ab86421eaa707c6310646057401091128f6700fc2de84eb22e61ecc06488b9018e00fc84f82930b7e056c2de84cd0276117c35f8e0f078a305482091b09c1f254c5a583e505863ef43398e191c1e00527dec94d127e24a448e9127041e485a704c7511f791ece06388b9007e427c149868f0e021a6c8d888b9018e00fc2de84cd0b7e056c84f82930d1e1c04740869b12a62d2c1f287b312b922e670486bf20ba182c45c87ff21d7) (q (ReplayFast.packedGroup 6 0x1efc8ea422f8276163c229854f0546006c01f80c7003a1a6c34786bf106e17140c0815f011a13dc03785c708be0a9411783010592428c409422fa38a2a6209dc0c7054600fc27b813b0dae1b6411791ab0902213c00e84511f4a115c123818102b6005c037875905ee3662117c69b018e0a8c01f84f7235612042a784510b8a06040ad806f084208bc1f887730ec60b5c8524421863633a21dcc915129e449c54c4263847a294a117c0c70d1e46ac01f84f7054612042a785c5030201bc8ee86d90d36171c22f86bf23aa08bc131873f0772244448a8b9d129e449c4f143b9877220ac5548c8f153d0ee656d8c8f1569098e063803f09ee0a8c2a785c503021824037815b08a2171c09d86bf04c60ee400b828b05de0b2411a83cf0f7e257c6708bdb224e433457143b98a5e4792131c77705ee474a117c4f710121822063c2a30276031c1178791109d08be06382a3007e13dc36b86dd1dd2179c2f890710ad617cc2b385490b8e04ec22f86bf0b8a08bc326804f0742056c060880503ae04e4157826322910abe3f1831b0572407a131ca95055e44fc604895f0c2635b4565422f818e1b5c77485490546171401f84f72032409c2f3907102761afc5798b1705ce1cfc3a987670576005c0d383b9243225b46708a8d152a032632c8c22818f08bc01f80c70be241c42b585f30a920a8c2e3813b08be1afc42787870192006c00e84530b8a1b7c131815f011a100c1528421044648cc1a783cf230d108672e86df05fe117c35f87f50802336c164820323bd100e3a88af284c704ec151822f007e13dc0638f5f0192114c22b90710dbe0bfc2b3884f0a92171406087870f0617c42b585c708be1afc8ee815b0842005c3ac828b232e0bbc1e7823504c2098c6ab813d0805115e3ab87730a41032601f84f70906031e01f85f108fa03242f3813b045e159c063869b0d1e41c42b585f3054613dc2e3845f0d7e213c36c87871f4a013c060815d0b66056c8ee87f503ae04e48e58457051e08041e28235079e1ea489b8ae11552297452284950f7e042c83389588f5325244a78bb5189224547a087bf1556125424dc6610d71115e48e8941129a24fc499823d1cb212540859067128d108684783c50ee61d8c16bc28b23a508be01f85f10936179c838856b0b8e117c35f822f05ae1b7c2108bf7248646443cb8949176a0ec2210c45708a62bcc58b91dd0e7e0aec15c87a906a20dbc1c68f5922ea10848b347a991ba45d43cb8421928e2e4c90c42d7845e00fc2f8849b20e2152415184f70276117c35f80c7019245cc16b842102ba3ef4190828f078a0f3c7fd44218b8a37b47cd832323110b5e83882931efa1e2c3398f9b02ba3ef2117c03f0be2126c2f385c708be1afc117845308ae36d45fb924323221e5c4a4894f128e2ed448a8b930f7644f43858acb0c263b945fc422f893600fc2f890710be613dc09d845f0d7e031c0649173211e08bc16b83c7078a0574147842085af0e84820832106460b5c04582af010e47244a6422fa11e0a4c6d2822f1ec5126e01f85f120e2152427b85c702761afc347869b0db211f406380c90f523d8c7be924309361e1c1e283cf0f7e257c6708bdb224e2b8c554913b15b53df62f390710e0a16cc6f68f9b07920c8c89189550c2625127b1c301211e0b223d4c47d0db2179c838854909ee1afc147829309363e940ae894d128624fc4aa894506ea184c73e449b89360c8c3d44d5b8dae12226a8c2bb0e092dbe84783c887d320ac24a8b6e87731ebc21f42a385461fb401f82a30dae13dc24485e70be241c436e85ad0276117c35f83b907d21936402908a87d3182c2e383a11f360c6c5fb880518110ee601f82a30dae13dc80c90148547193415183b91efa0fa2326c7e905450fa630586bf0ffe0fa2151c03f09ee0ee43268609031a061c0c58f7d0546182c2e38d510fea122400d845f0d7e1a6c36c8591009e47546ad8f6306a22e6c875c139073d3d8e7b18d2922e1356e02785910c161f8c5cd839d027a47145398ab7197a29126a8c45f0d7e356a326c64d007d204e3c98d5087733df401f85f107720a8c23e85e70b8e1afc40987f5153243a63cb90e392922ed483fc3b11535336e5398ae1150e0f546ab481388fa1afc40943b9827600fc2d690711f360c6c2f882a308fa179c2b585f30ace3df400d85c708be1afc5cd907f19b61d643fa82f7051634bc17783c9046a0f3c1dc826104c6355c0a084038f2e2ee43f043b9809e100c09c91cb07722a6283fc2a3007e179c2f8847d1efa182c2e3845f0d7e450c772d12f248646447728bc0a02b16ac6da4f7d854600fc2d584571b693d6654e8e011aa625b47ac8aa891bb2a6c8b8895f12b22f6c5c987970f9e2b8a151c03f0b5a16a427b85c70276117c35f80c71f4a0a8c46e91ed164617c43d48ded0646007c647894c91bb13dc24084f70b5a3e942d490710bce37b47cd832322e6117c35f849b11b937b6190828f079923760448cdb1bd9126e35f87a90642250c4a6891d1efa2502151c03f0276031c06485ab0b8e117c35f907f05461e2c191904f0e0a25341ba829320e22372151c4f70b5a3e942d483cd0f520a4c838849a807f00fc2a78453054616f226fca8915562b3c55c84950c260c4426f4dfd8b1a40326cfc58905e50bd672e82f49a470c6c3c747ada3a2) (ReplayFast.packedGroup 6 0x10862a782a38b7e16f40aa84c300dd07462e384b10b7906be0ae89531f360f1c2e2907113f60634276860881ff00fc36c80ff035e19ac46e8a0b21720a8c33588dd141642e40ad81d10f5610820e8c40921e506be07f866b1416237436c803f035e0744243815b03721eac326831b17aa3e6c2d4464d8372108635282cd933e108411541d1835e03fc33586d9007e1afc0e8831b0d4a08a411082cd104616a61f68fdd21b6131c3b284fd0f2616a43c742cd8c1619ac50588dd002e004c8d084090f2e251c5c98cbf02aa0fb45ea41d18cd6282c46e89cf0c162c5c38087050e7e16e40e881b91f9a1eac89183cc83a3182c00a80131e2e2f0c48e41af81fe19ac50588dd0db200fc35f81d1090e06bc151c31b0d4a088416641af8cd6237450584870d4a056c3358203133e2c5c382864d098e08ac037898706421eac87090a1035e10740d582a31115261e4cf864d045601bc190818d07951936161821f07960c8c4a6448780262e0a0e8c0ff0cd61b6401f86bf0c9a1a94114822106360744166c4870a9e154404341d18cd6282c18d88dd1d26005c00988ed123a250401984950f2e25244a78947173a31245c98c2b1346336c29a854918d63fcc584801f0c261cfc3a682cd0c421bfc86d881913f616ec1f688d3130e12b40238ea703a203cc0c74cdb802e19ac610909f13f633643108613197d335e29b8d2a8c9b03fc3358a0b11ba1b6401f86bf0c99324e204873f172d193633587970c9a1a92584c94f122a3c3a326c94f122a267c58b87010e0a1cfc5cb8409161219340ad87a98f1a0f32326c4c7133e2c240ad87a90b7e19346f0860896130054009891d1e222502505c7551fd927ee2f491da91bb13343a986fe8f53056c210905081ff03fc36c87a881ff03fc30586d90d7e23745548adb0e82352c41548dd8d7e182c3cb894f128e24545c98c2b0f9e1f4c6088741144226a45538a5b1bd612546c888dd18d51bd61ed8f26890b41f43df445787b61efa07fc6d90d7e49ec22b80ff0a921b6401f86bf090a22044f1907104521a94336866f12861d0437a906c93c715b44fd85748deb17bc83882290d4a3f7c336866f06de25044aa87990c2640ca242c6bf0dea2aa456d8acd0e82121457b46f58d7e1e5c4a38c2b1726253c48a86f5144226a45538a5b15962fe43098495134636446358deb11bb06843bd8543243d220618d8549003205744a980f1166617bc11487e28d1f3e6c83842f191222204178464d98c60f2431cc2c320e1115e07f85490db200fc35f863f0bce2ea44a985bd0ada15d42c580cd1e7618e422b8a2d13ea2b7c5308aad1492198424a8383008e1e744a78951189224545ef84ad09561ad47b881250a0a13740848b090a5518e683686a50452088430284c31299115e18d86d90d7e1e4c70d878f0f4219b4337894f1286443448e40ff8db200fc35f80ff08ae19343c9927b06361a3c2a889e30f2e2e3c31c87890a9e1544352822111b9193693d8a0b0c992fa63a08d5494171e5c4a38c2b0dea2b2c309891e8deb1e5c4a38b9317d11a3e1f1831b064e0e842cc8639135a27b45128ab714ba2b8456d8acd0bb219843a0823d1ac6425c48889150c2e18645ce8bb5107225bc65587bf132e1c44204841520fa0f1457d817504f6232c2b184b90de918e63cb894f122a1a3c4a985bd0b7e055431c8229044201bc26188dd923a358c4a1468f8f2e253c48a88dd228e254447f894716162e4c4a48bb5173a19dc2e387bf0f763af415a868f08121f448ec87d3132e1d3430c8a2113d22a9c52d8afb06f208f41b288e70efe31b438c468f97ee251c5c9894f122a0f8c18d867716060f140ae81550b6618e434786090442135414f82cb011211742458b53144227a438c8dd51415321e264808a9813132400b4bf780da3bea46eca571ac62b2a347c66d0cde02246d944578db21afc93d80ff0d7e115c326cab715522b6c8ba927488af1afc36c80ff0c9a0c6c01f845712a61a3c46e4b698cda19bc6498b4f8c26255222bc6bf0db203fc3cb8949176a193418d9243007e171c3df83cf0f2623742e3831b003215440ae85c5126613b422b464d953a19345a78adb22ea1d045b44b4fa24e251c5c98b4f0f9a1d0446f4b338b8a13b47ee893397aa0f2c172829e81ff202407f488b956e29745548a73148a0dc4184823d11150ee652d823d166503fe1dc89530db200fc35f868f01fe0c6c49949e3a0da1e3c352854f04422532499c03f11bb20dc3c786a50a9e08844ae48378cda204e337895c81ff1ea407f8a988f531afc93d40ff8d7e449c4a38b931c5e3efc4a789151fa21f3407f8a968d1f254c3c187850f0e1a942de85bf02aa1a3c114822100de130c643468f933e19041e284090c9b467c7178799128e2e4c7df8a9c8c830b0c203458f82ba2c0a1dcc809077114be49f894d123a12261bc90f887731afc01f86d90bd217b403785c70772115e7ee831b04523f7c1a786a506de0334336866f08ae10248cf87991292251c5ce8b931952476222bcbd502ba2a6466b801e87732a5c93d83b90e8203fa210c2c3079108be5a98ada8277428c16440c78a9e005c0ad85c4807f00fc27b80c7091200fc27b80c71ab604ec3f4822e8603103c54e42a3809e190209dc13b0b1e114c151822f0a9e171401f8181018e13dc3f9860885af)))) (q (q (ReplayFast.packedGroup 6 0x2bec58d8f278bc63f9c3df4e7588e21c5434245078f9e25ac41c8bb512da241c67e8ae71bee32945a884e3056205e42838e7509713c4677d878d1b653c3e4a4894f128e2f945da891517262b9c6fb8d6d194a2d4c47889970562138c0bc8f8c9df72f945da8fb69d8f234c80d4db390722ed46b681d116a103fe3a08a84815302a43ff80fe9ab703c445440ff81fe2a726accd5904522c8c7964d5985861c9433582211ca6131c8304b43924a25ba07fc0a90d2e1cbc07f8b431ab619ac352822904422c8c8308f2d098e394a5a1c0a90ffa1cbc07f86d90d2e1afc5a1872f0cd62d743524b43a4d62d0a69ac0f306a134b633186b495df15245774b6d8302171259ecbeb176a26ec5b587091679228e4a48bb517b60f544dd870911452da624a8d2d10d52c361ba8a6696130dd453440a996d21a5c6d9866b0e3a02a458686a50452088483084cf21522c244a24b0d95ca2a2c36c871d0cd61a5c53b830b07aa1a945718a6114ee0dfc35f820316d902a66d9871d0cd62da434b80a90d4a08a41109061099e2c346ac894c961b1a5c0548db30e3a19ac352822916d2088436c9061099e3b1c3c98b0d123a154469a4b0d881e1afc1bc8b0c8c9b152407c864c9dcb054c2df4ec7920235662a8831f220502a65b48db30e3a19ac36c86bf015235645544ded9032234c6f64d59950e29cc1858ae107aa297411e840f06e2389c4498897114224541d4827b0e021cfc24a86ba9147228c4b683a90fa209ec6ac40a996d236cc38e86d90d2e1afc0544e7d87aa0c2c1d44e598cca3ec2232c23b08c902a689b8947172602a43358e59160102a67e78e2b226e25245f582a1128e2c2c4a789150cd627345028a4d14c608f45878369082a02a472cc73f139e1c02054cd530d6e3bfc35d8d310cc620440548b3d067137b625584ad09ba14aa6d9c6d90d7e356c93d4d998a92179c93b4d5b96d21b6435f91609aab0de452646978d2e00fa5a1cfcf15b629745398a8706e2358c11e840f1685321e1e586f72046170c3c6854f07960f1c14d840923452ece84f85c10f1a1bdc1e54b698ed603fa3bbd07118c51a663fa8783109e16c4337866d0f161e2432b86d90d7e18ac305869902ba3e6c1e383cf16d2278c3bb8ae114ba2aa45668ab7092a41542ec8bb312211dde3cb8777129e251c48a8c2b17062e3e2198aaa9707125463586b90a6e098a5b4c5c720e21ddc5708a5d15521efc24a895f19c241523bbc8df0f2e25245b48bb50f7e33a234cc6310c5e1a622d8c6570db21afc3bb8409083e16c2244c427084a004c24445b1953238bc3ce85b1129e292c48a8b83161d1dde3c1884f0c5e18c43fa877691172e3c41547778cda1e2c3bb815d1f360f1c203806b031a1f6e26990228eef19bc33686998112339a219ca9f0bb22a8a1dcc93f1286253400f839d86ea0c248c541ef886603fc01f86a503de08841ce8425083e109c1dc8653a226254a1dccb3319cd0e7601f86a503de0884114831b086603fc1ce8fdd0ee613f41dc83cd053e44843c787d70b7d0ee67ee84bf07c608840ae815b07761b641238ce70eb2022417784c30eee1a621cec31b12660f140ae8155053e2ccc03791210112130c66d41ef807e1a9410184330db203fc35f899f03de08ac00c83210fb61fd4320815521c20f343ec87dd084e1e3c631839d0a6a045c329888b07721e5c4a4894f122a198449e8b838612299c7798a4a8fb70c8401f83c507961dcc3ec81550f1e01bc2dd84fc83df1b644cf80ff057e0b0c10f80a5048e2ccc24482cd03de06cc3ed87f505de339a244c409084a109c2444b33990e45fa244cb83111e122478b45b1a1f2293a219c6d901fe00fc35f86a504061fd4219831b0452088483885b1079e0d1c1a18b331aaa1f643c7854f0aa225726aac31b0b8e0f34060865315321e5c4a48bb507721efc5b48ce9892a2aaa5b4c94f122a25245da87bf14be2aac330905496670c6c1dd829f22421e3c3eb8b328b630c6c499815d0b6216cc3c787d9078a0a7c0488cdb011110ce3fa87f30db2267c5b4822b20e20c846f483cb078a16c42194b698db2267c3f982c3043e2fdc5b480a50a9210243ec87dd084a109c297878f002e0efc26485c496d3267c16685ad03df0f143c3884e81ff00fc07f81ef0cd61a945e18b5d8cd61b643b1899f0e012c262a8910283df03fc3ff8a9d01fe1ffc54c81ef0d221e2c07f87fd0ffe1b6435f8b09181a0fbc033834906de1e844a38b9316d2182c2d68b5d17952da6337866d16d2022c074839e961307bc07f87fd0ffe1b6435f8b090c1638bc7e84b098cde19b43c58b09235e2da62fa85f11a322da2584c08f0122022c0ae8953164610bc7cd41ef83de3b1c07f41ef81fe1ffc54c86d9007e03fc3528bc3133e1ffc35f8b09043e07bc59187c90ee61d8c3ba83f300de13f425f8ce91aa9355e5c991f09aab0c841e682ef02b60052584c6d901fe00fc3528bc30ffe38bc4cf86bf04560b0c3e480a51612182c2d682cd081239f465f40a5864602925e1cc0d04522c8a584c03f01fe1a943ff86d90d7e1dcc3b1895d224e253c48a8b09178633a62049127128e2e4c71791c299b7127422e4cbfa2ba29c25e1c22b057e267c166815b223d2c26264852109162d4c54b49879fba0f1a3b2cbdb1019193683885748b530c6c0ae8b3312a5) (q (ReplayFast.packedGroup 6 0x278a2fec0a90c16035409d8261054e446c35f85c70bfa1e5c4a4894f128e2ed448a8b9305af1efc3dd8715127e185c30c82d71a220f64500898913923ff216bc98d05ad24fe5408d1114d90b5e53189cd140a0b5a2fec5c70d7e088c3cb8949176a335467b85c70a920bfc01f90df0ce2133c22e88dd093909862a4806d0bce2ea4221926522da17f209dc0d50c16098488a86bf22361e5c4a38b0b172625244508bb517ee110c034813b227224fc2a885bf028605648408de5051a1c0432b8fcf104a453429b8a1113322c2404991f8a2730bfc75890450e7e0f3c3df8b01242904ee5fb844322360bfc0368223227215442df81591bca0a3409d880aa273437c90a8b4f1d621cfc58050df844633548228d4181120102495ce91124d098649580d52236098417f80690c16437c2a885bf24b205648f59081051a202420082c904be350286fc60b08860bfc40490de927f24fc04389010616057c32c88250a6a16fa86fc40112ba411610b82910591098635f88090f2e253c48a860b08861afc130895d0ce60a4418e904484c3088c17f85510b7e496405e8159002642041468701218a09846a0c42b05dd24ae2e38d4080c326c44f88aab157229d432c846f19721e5c69c82091292253c29e853b102a3a445ce8061189224ac41385630e36037489c508b809212ba826c53714d1350635f8d291a8139ce33884cf1355350635f8d41191f2aac55c846f191d350615388090f2e2a3c546894f122a19647fd8947172623c44a48be5170e31245ce87bb0e2a11bc7bb8c939e5a3fcc5eb4bef863e422a020c087011600f4020826f12af0e1c67340d58c1602a435f80d50e121c8c48290a102aa1e5c4a48be5176a255c5d9c26515ad255e38487bb0f7a171c1e78bb284cb2aac8268ab881ab02a406a911b0c1600fc35f879704ca44122ddc4c71a2d09964a38b9312922ed456b826b202a09944fd806f12a6427c0aa8c931251099613582930b7609942e389530b7e4964494815b228509963df8a95079e3d8c05282171251035688d86bf01aa099430590a1226a0a4c03689570ce6085c1908eb124523d8c8a449578c16428489a8293054e09ac4ab80a507ca202a4abc955127e00cc45788ed12ae185c30c87971292253c4a38bb5012624545c982d79bba3ff2132c5490c1609ac2f38ba924b2254c0ad91431012257206ac6bf223602a430582d70f2e253c48a913f128e2e4c13586591ff6099406a909f0b760a6c5f74b4f803e17644aa45bb8f1a1e2438087050e7e16ec3e8876788120f3206ac797129e245432c8ffb12922f945c3894717262ed45ce860b04d61d9c14d829917de2d3c30484c70b8a057449f801f12aa2504476895706ea185c30c8cb911e23e4410480d497df154488a893f003e2fbc4aa4b4f831605542e284cd169e06be19181af1ce6004a3b3c797129e245432c8ffb0c1609ac3b38609098e345c38287890b8a05745a7c93f003e25545f789568ecf171c0b28155031a37841e580a508121e2c19088dd1416021c86f42658d7e446c30582d70f2e253c48a913f04d609944a9909f0f121d9c14d8b4e8ecf412c263870484d719c426788dd1416031a132c31b0d7e446c16b8797129e2454305913f1a821d9c132830304d6454c8aa806b098e436c3c48349077617128aac06f1fba062c1a84d418cb21afc88d860b05ae1e5c4a78915227e251c5c99155070e04741f18d410536457426391610aa2304a8b0c941007a01048b78cb8a2bb0f8c18d9057a0ae01ba6a0c31b20960f1426384091a821c0a8aac2d71015454e305904b098e345c38291530f1217128a9c15d12b9412e18d904b00dd44fe5fb82ff0886254c149806d0cb244fc4ae86730642411675892290e7e4112649c78905361eac6498700a2931cfc11a8ae9121d450e3398a0b002944fe8479137023916be3c485af23b944e602484e1095d44de16480a50406085c65c8940a02b14c480a513587d60bfc89a42d78c161afc3b1880905ae27ec2218953213e1e24380829b12b90b5e30582931d622c5c38087030f1646bc2e385b307960f3c3cb8949176a1efc16b8aab08de2ae289ac29304460b22643c31b1fba321a117cadb0e8228944d685070f9e338c11751278612218a85ece19129a19c485e4e198ce60c8470c46478332191a891c323035d447e38a8e7504a232aa88dc0a90dbd428683890a0a2270a4488d51039be62a0287ecddd163943e663184431ab622a49089152a1ef3f7418d84090d05223e3ff8a948a53004c44744718c8a190c0cc8891119e14a423884e10d09439e341909b21cd394e72987c8a1e7304472d87d2a19b3d3472d508b817a0d3a836ca8120a3396c7a5c5e31e953eee58d8fba9d873f7418d8683878e0f140aa901a859f3b0c3e882cf05b2095a103c2070d06158c69c8175194140ce390803f202926ce33889b2a04f08ec3a69010a03f139c342501b852601ba80ac721098e17a427e4093976a2f9438a809320e93fee01d80390d713fce32c894917ca39d44a38b93129e24544788b87176a2e743e690110d6a00e42858f2c9fdb1ff48824fd19646427a7dec74d1b893df626384fc9ebf13943dd4c8387ba320a651c5dd19453d6602d8b1b11a62bec29481990c9133ae35f845f19d600fa7a0c2b901c9121665585d91aca3c6c2424f2d8c4e) (ReplayFast.packedGroup 6 0x24c48a8b9311fe33ac7fd87d308123b0c242901515260f8c4bd49cd81aa1afc3cb8a9f141a275432c86bf1292253c4a3895117ca24545c988ff19d623c460887d308123b0c80a89c9971e11c4551488b8e5209447c840d581aa072c8ba476d88de2f945ce8b148e7b158c2ae80df19411656391913485530a4c05290451299072e4048a9881ab02a435f859901aa39740e58a1d22562a945698ad70f2e25244a78947107224545c987b116a6265c16c850b1a62123c43c88cb1922103c1ab8f990e260aac6ec41cb81aa02a472e86bf0b32072c5148add1556460c3cb81d19292253c4a38be5107224545c987b116a6265c16c850b1a62123c43c88cb1922103c7cc870f05521a1a0e5c1cb01aa02a488d81d110190e8e2a4856c85e70fac111831b069107462a48e5d0c161afc4a48bb503a21c243b687bb0b8e0bcc39e84ef0b790bce4a4870917ca1a1c10182f3139a2722179c06d129216547ef8387139a2a5a0e8c94917ca33ac35f81d118a20bcc445894917ca1c2c78a8bb5194a251c5c988390e823c3c4cb86f107462812445c949176a2a14453888a85e741c44a4864d00de27344a48bb5150a229c1798303152d229e38b8f2a85e7356c2a4860b0d7e0bcc10c88a71285314635f894917ca33ac0e88947172620e45da82a705fe1654445870b15ce329410183cf059209ec37887cd132d222e4a38b93129e24544a48bb50d7e222a2cac2a71292088c4e682f3928e2e4c4a7891512922ed451089e913522a1404988f10b2a0bcc30b86191e9a2c722cacaa7129e24546cc804d092a2ff411a8c5083a3251c5c9894f122a25245da85490c16273451089e91352024c47881d120e21ddc4a985bd054605540ad894300de12fc00a82f9048a323c5388f910b29323e10c88a901ee0134628c26f070e2a5a0e8c949139a0bfc0e889c8939b152430587411b65272615389471726253c48a8949176a222e51089e9135229c404988f10b2b165417986170c3243f22cac809152d09963e6893883a301b44a48839176a152430583eb04460c6c164926d04f62a5c3858d6d03a21bca0e5c0d501521afc0e58213a2562a94569888b0f2d077e6288264839703540548e5d0d7e20344a4894f128e077c5f28915172626c44f88a2915ba2aac55c82650f622d4c4cb8cb908de1c3438781ca83bf084c0ef42f39596268450c8f0e842725245f282130e163c546398a0d1e1d084e4a48be51cea251c5c9894f122a2ed45ce8a2113d226a455388f1197231cc1598c9283bf2ad450889991e1d072e16c81df1f1a34c4766923c81ab1dac06a413b9dd222a206ac0d50c1602a409d8ffd0426072c2a4907105e61dda0e5c0d50152084c5418ad70d7e2acc3cb8947039629bc1858537104a195c77241cb8426035409d8ffd0c16446c05481cb22090bce2de84c700de053c0a985fd1251072e01f901513f601bc0e585951251084e09d803f01aa1b84305911b049a1afc16b8213136227c45558ab91512196465c87971292251c5f2826505660bcc193830b041201844128e9109ce249c38d42f395722aac32c8cb90f2e25245f282650566253c48a88a1173a11bc5448a2913e226c4370859905e62b3c30b861912aa38f491e8e8a92ab1dfc29e8fc503be078480887cd0e9a0ebc1d4883102d63b9a179cab91556196465c82b3145226c43709015191e01bc27381651d150b5e2a490710eee16f426386051151084e35f879701aa04ec7fe860b2236093435f8949129e251c5da891517260bcc4aa82d70b8e485484e89471726253c48a8949176a2d3c33985fd0322084c30b8f4d0bb217744ec8a11133229a4478889111473e4463c421392922ed45588a1904260c2c7c88ff311450b5e3df87bb056a0b5a4aacffd007e182c80a89fb00de16540b289471726253c48a89490d7e25544e6867313920c2c772c40f114527265da8b9d17ca299c5348a011312272479649cd8d7e44fa4aac9471726253c48a8949176a29f4531898d139a28144808f91012623c42fe8c791fe606445eb889085e704ec06a860b22360bcc7728955213b15442df85bd02a642724aac6bf064e25247fe824d0c26084a2fec67311ba17f400a421397ca2a8c4d08ab1143227844aa8659012611bc0ee8c7316ca1c5c1098fc510de42ce91e88329dcb446c06a813b12922ed47fe860b0b8e3b943df831f079e42cc263806f04cf062c1338ccea1670c7c2a885c5017a44a2133c2670695027e101809e9ffb007433890b29dcb03544a48bb50b8e1efc35f911b064e04ec17987bb1dca0f6438a82b5079e452430b86191ffa086418e8ccf063a086487f4ffd928e2e4c4a78915006623b44578ffca2932a8c4d08ab1143227844aa846f18f207747488d389dcb1c544a48b9d14f629f44c68a0508de158c0ba907c85e700fc305901513f601bc17985958aa23b92179c60b13f6110c01f901500de1afc89f81cb8ec619cc46e831d04320a5c0e582f30b2a03cc4ff513f928e2e4c4a7891512922ed45ce8be5003e00cc4a088ed115e3cb62378659012623c4312806320ea0acc796513992ba339c2fec755052d04ee054813b220a09864048a948277035430580a9027609842fe9114998319c4267845d1982382a2fec60b01aa04ec01f85fd18c6437c05e88a8a1bf318c221806900da498c0af493f8a92))) (q (q (ReplayFast.packedGroup 6 0x16bc06a41df8f2e3cdc32c894f122a3fec4a48be5170e312437087b70a1e1d3479786191e4a11bc65c8c731eee0acc418881915f63a64425892f0241026604e80990c95048632c8797129e24547fd894917ca2e1c4a888ff18922e742378cb918e634e42b1871b0a7a3b3402c8527202e0824257812101c1035638f826b1fa20fc417f8293208a44dc052801e80c302a435f859901aa01840ef8ad5045e2b820efc5990d7e02a406a80612486077c8958d4b2279077e72e81cb1ac212546c887971292253c4a38be5189224546158b87097a31745fe41cb932a283455387410f9e141c8ce419b85621ef2030c0d501521afc030854903be26b44f68a2515aa2aa457086591ac2072c56682a9150e12542278df312da25ac4838c2d19c22ed445083a319d6329c7a88585114e3d344f1874d163629cc57d819b1831113e24a85c720e20a9c6f9896d12d625c46168ce1176a23fc7a885850f7e19143a681951e510e8e5f28bb5194e3282154c1df03962b3435f911b1552035457080a915aa19646b08a2513da26b40308549074625b44b58907185a33845da8ceb194e25ec15489e31ea231ac6f58a730e9a150c6ee8f91105e31e440a889103ba06444a686531be2254a154c5c720e21efc39182ff079e0aa21d1c1cb03be01842a480d501521f3c3e9873f08122fd40ae832322463e6c6f890710ca6113c0db8cdd0b2e0e8a5face190a9242f44a68723120a133c8388f9e8397072c0efc0a903be035435f8aa5143a269424a8d910f2e253c4a38915172630ac6088c6b1bd61dec58acb450d71077e35f8c4d01aa077c35f8797129e24543e986bf092a36441b18bfc8c9f179c2a4856d115203e4482864f21f125ee2a484cf198205542f985c2925706846c844bd813a025c7894485892a3872227c03f1dd23e7c48241df81aa2aac0ef8a7b141a27544ca876511fa257c4b688a718221f4c546880915463d3486685dd1e35077e88d8aab00c2035435f81df14ce2c5455187971292251c5da809317263e446ee8995141a2a8c4ea8c110f9e1d343cb8bf51eb1077e2a4859520e2077c3908531007e278a0efd0710d7e3b0c825806f07821934643803e80c31b8406a80a90d7e166403089ad13da289456a8aa915c22adc32c8d6103be29cc22788e1156e46d4554444f88de19645f28bb516ca39d47c88c83041231e441788c91d2212f445a830f102a123c22741df95c22adc0ef8a871c7e2adc32c8a870d7e2aa46b08be5176a39d44538485144a27b44d687d3219a2a642c7c8091599077e55481df11c246d20efc6bf155219642378be50d0a1c240ef848592da30b48da41df8f9e1f4c39f8409217a163c54c406181aa02a488d824d0d7e25ec24280611c8a2a0a030c6e10cb2324c4d889f115562ae40ef8a8914ea32e4159830b0f2e0824030894909ce22d4495871a992719643708e831ac2324c4ec8a11133229f4534879706160f544a48947176a2fac45080931726344445387d31e42396c43c817702da0cec772c2092495324e32c8d6108de32e43cb80271292253c4a38be5173a2ed40498c49122a2e4c6398f771ff61f4c38b8c9320a2298a741c99513aa283453d8a9f14ce1e5c4a48947176a024c5c988a7190643ca242c6bf090a27365528ab30f2e27264a38c2b23691216370824d0d7e196424289b113e228a45558ab903be29d42378cb90422082403084e70e36249c4968e912165121632c86bf139a1e5c4a4894f128e25445ed8be5122a2e4c47f8b8711e23fec6089245139231445c98093176a2e745f2865908de32e463982b31926121453649c993922a7a4e6c6590d7e1e5c4a4894f128e312448a8b9311e230443e989cd1ff631445f28b8701262ed45ce865908de32e46398f770566324c6ccc80914c9324e641820918f23a444128c8f865a15824e6ca9f14ce28344ea8995176a024c7c88c831f7525ee37080d501521afc4bd89cd13e228a456b8aab1572077c54486591ac232e43cb82b3128e25445c988ff0fa62a6c790880911ce2b3c747871a939b035405489cd064e1afc4d28a1d13ca2a9455987971292251c4a88bdb176a2e4c47f8a9510122b247478484939b25ec19380d50d7e19644e68d61191e1e5c4a4894f128e25445ed8be5176a024c48a8b9311fe2e1c7fd87d3248a324c5588a7d1943229c8664c938fa6024c5da8be50cb231cc38b848520d9323e4e6897b01aa1afc2988c8f00de059462686591ac21f4c4048a8f0cb211bc65c8797004e25244a78be50126312448a8c731eee3fec38b8e5b14f1323e62682a70cb235843e9880914f22a3c4e88a0913221e5c4a48bb5012641424e6c659064e035435f89cd162b202454645318a6240ca4e6ca9f141a27544ca8797154625244a3895117b6447c5da8b9311fe12124bdc6bf015225ec5558ab90f2e254447f894717262b5c0ef865919720acc51489f113621b8406a8d610f9e2c543a68acf1d1e1c6c493892d112220cc0cc8e8292f70354054897b064e1afc4d28a1d13ca2acc3cb8949128e25445ed8bb5172623fc3e984091d861354390803f202a1214564497b81aa446c35f8659139a2c543cb895111fe49144bd8c51823a2a3a58ac6bf0f2e25244a38be5172633ac3e9901521ed25ee35f865906360c9c65c87970406009c4a4894f128e25445ed8be5176a) (ReplayFast.packedGroup 6 0x25245ce8bb50c422aec4a38c2b129e24545f28bdb0c1627d44da8a2d05ae29dc6408c6b1bd6150c7c891c085af152432c838707ea0c6c60d8fb71ab6387c10c82d715bd18862ec846f19721efc2b18203079e033419990d314ed17ae05780e285af33044a2422f8e862d12051c71b0ffe02a40308ad90cb22b8c35f8ae5045e2a2c05185490f2e25245f28bb519d617ac53b89bb1a221c246ff85c705ae34cc86f45eb8152018456c86590d7e2b8c11b911b0f2e25245f28ceb129e24545da80a30a922b9438d853d93c60fd61c385490cb2171c2f990711ada0fd48a28adf198242a2051c061045e2a2c572871b01522b6432c8ae30d7e2aec11b8ad10bb21e5c4a48b9d176a34443df80a314ed0f5e1bd8a488633196445a831706322f9473a85e318f223244148b191bee20fa103cabb1e3a4692051c3cf040e0e1c051420795a22aec35f8ae30f2e25245da8f4d15b219645f28e75136a28b41eb8c790f762e744a389f514c2081c88e8469076a0c5c29b8fe2876b3a448638b18846f202438d422f80c21c6c0548ad90cb21afc1178a77046e14f41da8abb0a9216f42588809155a2b645728adf111637fc1d0865915c626d45168ad1225e11b43cb8cb3129208245da88391b66377437985bb8e8a0a1229ec9530a7a110c84789450b5f1c842dd43b595ca2b6457186bf1bfe16ba11bc06115ca1c6c0548ae30d7e171c11b8abb20e217bc1da83e50e460a4c13580a51ec618844a2821720820f2a11bc5c700c208bc57280a915b21afc571879712922ed432c8be51cea29dc4fa89b5145a3e443b68aac845f0184572871b01522b64571831b07c608bc11b853d1bfe2b6432c8ae30d7e1b7c1c39039069108de32c86bf0b8e17cc838880f1292253c5f28bb5122a33ac6b68adf12f624141498621079508be38d83e3064e0e840308ae501522b6432c8ae3136a28b435f8abb045e14f46ff8adf189e2f945da8e750d0e35b465282b10bc63ffa117c06115761c6c1f18ae501522b6432c8ae30d7e171c1178ad117ee1e5c4a48b9d046e0dbc051caad014632e211bc0610b8e02a456c86bf15c61e5c4a48bb51ada2b7c32c8be51cea0c9c55682370e2e32d41d089b5145a3ffc0b2890504d6171c0b2817500de31a427685bb0a6a17aa117c5c715ca08bc1da482988d2155445a8319062e2c6238dc061153918862d9815d243a25122f5cc13128916be6388aac8a7b254c221894505360c846d283cb0362055448285fc876b37fc57c422f8bda27ec482822f052609ac3a98755014a42e44a2815b05470c841e5422f852609ac75880a51289084e17283c683bf0c2c41241d1819a32a2090c0170c41035648287551c49019e5f28beb1d2a22d2030c0611d8a035403080670c161afc3ff920480cf035405480670d7e084a033c1df00c2019c3a087ff101a251c5c9926e80cf08bc06a81df0d7e02a488d806100ce2a140908c63028620343b589490f92228470b4121950a39741268ab519721e5c4a4894717ca2e4c63982b31be62ad44d48a210f6e16643fe8acb02420742117c0d50d7e01845538d4f0ffa0aa20efc0610d7e02a488d80d500ce254c0ef822f0a7a152463185bd02b61dac3b187750f920fc484683bb076a1e5c15184bf128e2e4c6d489431b5a005229ecd4f1cba1edc51089e913522ad465c8797129225445f288ff18e61c241598c0d14e21ff45658e8f0e361db449685db106508be35f8d4f154d077e03086bf01aa1ff43cb894f128e0aa46ab89150f9a0322090c5db0bae3a2a033ce5d049a16642e385f5164617ac2f882a70f2e251c5c980672462254447f89471726253c48a87b7049a16647fd81d1248a36a43e98c11154e2b2c55a8a8502423c820e8c2a9045e253c48a8c49129211bc65c8f771a7207443bf8ffb17ca2e1c4508acb150a077c30b8619064e2552033c797128e2e4c4a78915129220e472e83a100ce28748958aa515a62b243e891510d6a36a430b82d9091e34c4293c87911963e64648406792a223fc4a38b93129e24544a48b9d17ca2e1c7fd8067248a36a45538acb156a3a3c2378cb90eda158c1018a71019a1f8a033c2a900ce08be55a8a1103a1019e4a789151ff625245f28b8718922e742378cb91eee158c69c8203019a1dfc03381df03a31d040e841df973a11bc2b18acb14e21db406e85af0a4e20a484540d581aa3b1403040d583be018405480d5111e08bc35f8bf4845f1afc1178797128e2e4c38f803f0f9e1f4c39f84090a7a439c418c4c70ee613f229ec78b0e020edc3e4422f8e3e2c8c2f885ab0b5a1e5c4a7894712a224545c988ff045e1f3c39f89ab0cae3fec418422f87e20a4c8ee878b079503560ef8061223602a435f853d139a1afc29e822f01a9313619689e681ab1e5c4a38c2b17261f3c39f87d3081203545fac797128e2e4c6f987ff14f1035632c844301aa254c70c8535200508be3cb895111fe251c5c9894f122a19647fd822f106317ac9228b23054e171c37087b70fa630443ff8a8d14f23c845498a8f0243211c473812083bf01840ef87fd221116be5f288b51fb61a220efc0a900c23fb430581df0a7b1c7c01f85490be2318c2de87c9088622a426387630c0a48441f8916c83bf1ff435f81de8a0f2a041858a6c8553184c55141df8f2e253c48a81df01923cda117cb230e3e)) (q (ReplayFast.packedGroup 6 0x13344aa42c980c21fd4418804100c21afc2cc87e90fe61e5c4a4894f128e25445da891518562a3416482e50c16207c1779171242a44048e787bd0e2e0c6454742efa36a2ae20fcc671099e07e2172c751109e1e0c3c2878711ba1bfc26384cf05ca16fc9088b4d05dd0b9626784c70b8e16cc304818b030e0b9408080cb03760bbe2fe895c85cb45c466b8ab885931afc02080610fe61e5c4a48beb173a20c43f484010ee600fc3a887d90fba24b47be8443059217f43398eb1242206ac6a185bf031e2ba47e78535019a0bbc55c8a6914fa473c19b42c980c21f7435f80410dbe20c43f487f30eea1f6449684430ee600fc7be84090f2e251c5858401080a1f844ae912105ca16fc5748fcf1b6e054c77c806f03ae0b242c8826902722cc451b492d88121e5c4a38b0b0ea22fdc4968bcd12ba416c82c8551098e16cc380806f0f16062c065810115d23f3c1b3483180c21fd403087e9008201843a887f31366276c70c89fb10620554410829915f218bc3188e0f002e257257cc84f0f0a427a4fdc7511c3237a460a829913f618bc31882fa93f71d4470c826b109e25743c2912293b71fcc21284270fb21f742fe826b13b6194c4ae49db9bd225742a883230f1e27363c4815d1ace02924d9c75105261c0438184cd067e25ee2128955884e339a496c6730e021bfc0fe8d6a91772524447cbb5107f45c454d48218e021e2c1e642fb802e0bea3f0c443109e257461c8de4867f1e0c6af884e80831dac03080410d7e00fc36f87970c9e1fd419f464f80d2193219fc03f00c20cfc03685ef10610cfe2a4875100de165432789e305fe088c2ca87511d62251c58585490fd2171c19f83cf05762c5c58f870312ba1e2c2d585b301e2032c70489ff0202102484c8bb910422a2219fc2231d620b24146824b0fc20cfc1a7831f1176381a19fc0f701e201344ae826f067e36123f0c7830f0e1bfc1a784cf241d0bee009895c80831dac02040e58026005c07241d18f0e0d2a072c01f236a2502020c0610fea0102068c54f136501060e8883f00c21fa43a886bf111e010403580691ffa034438080e50f2e251c615825f063a08642fe8631242216fc29a8a8f0f2e25245ce82ef019a0d3c1e791bd0ab6495a177cca90ac22e3c2378267a2022b5a12fc95d01da01a414e924712ba448418f85bf0196182c0808eaf1eaa1612072c0610ea20344380888f008201a47fe80e504be099c00c831d073e3622133c95d063e099a12fc04100d201843a880d10e0203944478ffd00d6074435f80f304be0c742fe8631242216fc3c29083109e10244aa425f81e601a414e9247224202242df831f0c16032c0808797128e30ac7578a8e81a3223c02080691ffa074403087510f121e2c3398b0501a2257407681530b7e170c06586310dfa004c17c87dd05de097c4e6811481a303444ae826781da48d2068c069045a1afc07989bf069e25741b7817f0f2e16fc0658949129e251c3058101122a2c2c6158eaf0b022acc529877f13b501060e8803f04ce1afc03087e9107e01043cb895117be251c6158b0b129e24544a48bb5111e07443a88599054e3ac449686570f061e2433886df160a257411182ff01a2213c305863100260a3417782c9046a42648cd83cf0fc2322c3df831906220bea068c95d054e166420280130596478c1e78a8f0f2e25445ef90991916251c615894f122a31244a48b9d237a2e3c25e8ffb092a335c61191b506321ae40d1850f148e2b3c12080d0925b1d44758897a880b18c461c4041911e074403087e90dbe01046a1806f080a1e243c584c7242645ea020c7511d62088c17f89cd11ba1c0437f92270576133c4968040939b0e3433890c501d235024bdc8dd0e021bfc91382bb0572133c4ae892d8aa22fbc00986310b7d0c6629b825d2202176490a8a190631223e0e880610ea20c6c447806b00d20554761904b0042109c8ca829b0ca622ee267895c911f074441885950dbd20c601f8267906201ba0e8c0610fd21fd4547883f17ee01843a886bf0dbe1e5c4a48b9d125a223c7fe81d1031a22ec380897b063a099a4bdc18d053a022418f8266917706343c5826683a32fdc7fe86bf0f2e25245ce85c70ea2350c30487830f121e2c33984c720b61c0c427829d0b5a022470281d10195223e18d888f031a099a447cbf70ea2350c30487890ce6131c3818299111e350c33886730f0622ec427860b0c623a9c00991c6925b0e344bd892d031606340c3835104d216440a0492d97ee3ff41c687511a861824202878b0ce6131c1a4917b0e0624b462d497b863625ec0c5818d22f525ee18d838d17ee171c3a88d430c121e0c3c48673098e1c0c4bd81d113fd25ee134888f109e18c46978591027d255653c8f35149d24b60748088911f1f7484285c4907f1fcc0304829a42622a20fbc2e303ee092a3b6c15d01151c6e67087b08c431dfc2af453d898e42321facb070f910b5e4d590a0846f337c83840a985360802051c183030a0d2a030c0610ffe1c6a030c0a30c1602a40308ad90cb22b8c4fa89b5145a1afc2cc8ae522362ab411b8ad10f2e25244a7894717b62f945ce8bb5114224546158ceb0e36188455d82d7151635941fa8a7706163e4445a8f4910aa32046c88deb0a8602c458c81e724410fd62a4853d15b10b5e5718ad90cb22b945568ad10f2e) (ReplayFast.packedGroup 6 0x251c5858949176a2e743c387bf03a20f3c0668aeb19522c3a406c6bf00c21fd401786d9054a213c5ae879712922a6c3f987830d2e20347159215167a29925aec061054a213c3fa8a9b00c200bc36c86970f0a1fcc3c1876b0d4a2c547158fcf04061fd435f879712922fac40685c71152033419c8a64962b08a483889e28c9b00bc34b8061054a213c3c1876b0d4a1d8c3fa87870f0a1afc38086ff16ba316c15c81f1099e350c04492470c9a03b406587970202251c6158a8d19ae2a3a4aac947161625244aa8b15161d2ece3308a9683a30c9c3cb8949176a1efc5d983cf06de07425f7c4ed0b892ece3cb894f18920a14622879712922ed43dd87bf056a251c5858b9d12aa1c443308b0f1fce41ec1888ffe961f29f41318e2692ab255452d877d161d2c5629b893c854b01843fa8a9b0d7e018401786970db21dac3f987f50ec60a9458a8797128e2c2c2048bef05962ecc90a908706220d948a785d904c52ece35f879712922ed454689471856253c48a8c49173a2a4c3df87bb056a2a5c38886611ff62eca5f7cbf5054a1afc030802f0d2e1b643b587f30fea1d8c58a879712922a344a78c49050a2fbc90a8c13085206c418885bf0a6a24f25f7c6bf0f2e253c48a8c4912922ed45ce87bf0f76125461f82b5152e1c44330882b1ff62fba5fac2a50d7e018401786970db21dac3f987f50ec62c543cb8949176a2a344a38c2b129e24546248b9d0b8e2a4c3df87bb056a2a5c38886611ff62fd41658bb3850a12546118c3f17061ae43a186151766098a5fac6bf005e01841528797129e24543308ffb0fea25245468c49173a1b641428495184630fc5f7c6b90e8a1d0c214826303222ece7f38b1c854b01843fa8a9b005e1a5c5b690710b8e1dac35f82a5101a08a46a291e2901b01843fa8e8910190a96030802f0d2e2db43b58763162a1fd435f8d2905492db663188a9036245b2152c76b0b8e41c48b887bf04520f3c35290a50cde0a9258ac66b22be1c0462d86a4867f1dac14c8759084a282c19f87028e1f2f945da88390e1d27c626689cb16da2c1216bc4cd05ad00be03087f5005d275e2a186151681272e48288dc805f00bc54c4955956a1e5c81f8a84927f251c585894f122a25241bc823d0622275a3bac7430d720c4445a85410a862d145a086151b2100be03087f5005d1dce1bf89ca850b12f45064267802a005c494404186123c0a017c02f0082397403086bf0b321fa43f982670c161f74142831b0f2e25244a88be5176a20e447f9245152e2a6c54a870f9ada37dc652870b15ce00a427183cf02f20ac41e28c7904f6232437890070de51b7e57c8aa48d1f16b4347428580c21fa43f980410d7e255403082670fba18c4317860b0fd21dac3ba87630ee61fcc0178041101a254447f89471856253c48a85491cba1afc922870f050a26945528c23092a37ac6c8874316290a1635f8a9b15d225245da803f07422fbc14285c7096213f42e186df18dd20865a086b88dbf1b7c65283cf232e339a387c95111fe49144a38c2b129e24544a48bb517b639745698add14e227a44d48acb154e12547c88deb18d61ae42a191c08e1b254c5fb85a884cf01843f4876b007e1fcc0208e5d0d7e20841338327127e20344a4894f128e2f945ce8bb5122a30ac4f8870f17662e3c5fa870d159d2fd66fb8ca515ce329c014846f02f20ac4508882f092a21b482386b88e1f30ac5528ab3092a14dc66b83b98d720d8441242679042018401787e90fe60e840208e5d0d7e2ba43cc894917ea1c3c60983b909620a1413343b980c2254c3b187730b7a1e142a7884f008614848b483b898271eb456e4bf580c21fa435f802f15d220841d080411cba15242de84b1152e2a54142ca650f322fbc4a48839176a2f9454d87291bee32943858b5115ce2e1c27183dd0de61d141048a0905092ece6b68ab9155611bc8ea49f195a62ad4553846f24e11c3e72e8a95152e2ed45f28d6d136227c45148ab915562ecc53a870f21a12fbe4a48bb51ada2a6a5dccd6d15292be68da8ab293f729ec8a68c6a93b71cfc3ac80150026005c4a080c9125126ce8f58017195925563cb8949176a24b454d402f808201843f487f31cba00bc4068949128e2ed449688d795122ae429b88d68e1b2ae429b8b7f15ae1c3451489f113622aac5d9920b092a308c237870f0c2a1ae416d923d163924b61d891010f5a2a3c5e98a92805f208401780610ed600fc3f9893e9043171c02080610fd2438c406402f80c21fa43b5803f0fe601044068949176a2fac410892d15360ec490a910105ca1c2c5388acb005e2ad2496ca9b076222a406682ef1f9e223e3dc88319e3e48b2410cbb50fc3171c83f40418ed601022dbc01519b11016317863119cd10062128e1901110c664a48bb505df29e4172d1cf0f79010603087f500810b262a485bf22da15d2020c2c9007e010403087510fd21dcc17284010dbe0bbc31786310fba17f420281f91efa339c044831900de03bc45443198eea0c6414685b6880b18c431790710b5648bc17d42ef85ca1dcc1648549007e01843a88405088616fc7be82ee880b171c35f82e5008201843cb89490fd2223a18cc28d21490bbe908916d11510b9603082c90ea20b9431786310fba0bbc70781f922710bbe83885ad05262082172c75121423f1c14987031c12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x380257ccfcf138643b48b849c392be25645c992811e3a402c56f4913951e2a4c2ec8af9122619ac38e877b0d3e117c4e14af98bb22ecc48949c3980645c24d9c18f035607620f9c78f03e61a8245fc803117d25be1b98a36917f1fb445f417d858601ba07ec0bd02fa03f245fc805117e2a4a48cc3070efe2cfc1a548bf900a22fa489ca6506162a6c8b88eab12bd236e5958aaa8d33196434c48bf94f22a3c54d8a9d081e2fe454a899114122c4a3eacc57154a1b2c52c469988de4692214c01b0aa210a42e2409f813e1fe40174561881224e2298cedd1845137e174824a889f021c045808913650aa62378aac854b0afc160834e84cf0c442d842078026099a04fc02f0fda1b7402786d70d7e0aa45568a8b013e0a9424a915b14c21f746828311047a292448c81cb86ee042c802409f805e1b5c0e587ed05522b6432c8a8b155a1b7453086bf1576081c2988f1d013e158453b409f9e3a2aec56c8659013e2a72103c02f0fda0aa455d8ae515a2176455686d715b211bc32c8a8b0622081a154c02f0dba1b5c1548a891556113c1528495159e2b5c32c87d514bd113e0178803055200bc36b8ad70cb2137a154c02f0fda1b5c15482a50d322a5436e86d70cb222fc5268a7b15021254309844f1c0122fe02781930fba2a345278495081e28dc188837711322a4a3eec0f7072216344e14699900a00ba154c02f10060aa204fc38b2146027a2b0c30b041e20944818b64813f11bc34c8307104a240c46a8b65013e158234cc46f06960d24066820317c50e8e24a8c30855300bc1d182a914fa29ec540921516510aa634c8995141a2a8c54f82a9162637ca34cc6590dba1f7452b8ab1092a14dc34c47dd8fba25ac62147dd8cb21b747248f61092a1f56621844f99c641521d1c02f0dae26944f28aa5143a2a0c5649101220a2be44708c2d176a23f44b68d651e35072e48987dd005e1b5c72e86bf03962b948c191150fa9072e48987dd005e1b5c72e86dd0d7e236c0e58aad15162b7c6ff8ad1092a28b44fa89b514c2341459e831112222454236846310862f945da8543041a177c86541cb8d7e00bc36b86dd0fba244c1d188db0a9239742cc81cb12de2a144d489e914422b2c3098d61089e064c6fe8613092a296c51089e91352290c45f8f8308da240c4ac8d4d19423d345fc8c7912da30b46708585204e0424448496f8b321afc01789130dae1b743ee88db1cba072c3a0896f236e48620e5c2a9039525be3a086bf005e1b5c36e87dd1226236c72e896f0e82064c1c58f11122203224b7cc23122a25bc93343a392261f7401786d71cba1afc1d18ae515722aac8c191152055236e56c916515050e8e35f802f0dae1f7448983a311b62a9c5568aa50866273c1548cfc91b7397446d8ad912f6441481548db88de236c7f08acb18262ca63098b2a91b7443c46d8dfa874739745588a7d133228444ec8a9f15662aec4aa861315ee35844b583a316512cf63858df71852240c3a08b671a09244e3ee802f0dba1b5c35f8913054b15242f38ba90b12367c1528570922739744899269167a2d748fb8c23122224545f28fcb170614dc2378b4d10852e0e2078a7c922739749348b3d12262d765288aa7153e29ec29b900f1ac5244e4898c22969b0c445414b3d92aa273c07f87410a6e125434c8a5a965339746118911122a2f944b787d123b211bc6fd4b0fa09229da4e7caa70e822ab24bdd12b15b1255655a874115751f763f6802e8e1b0dc4539469986223b7482a464d82160ddc1b445b18bb23e22264c73b043e1a92214c51909a50cfe5e487c882bf023c00d84c902be171214bc4e3203d09ae3ad8de284bf0a5c5a6808883df13344d541d1898e2ca2072c091011e10a2017c061140e00bc03086bf03a21fa4135860b0c5e18c412f8797128e30ac0f7871d067e450c072425f80c21b6434b825f03df01843f486970ed61f7434c81ee84d700bc0e8864d00c21b6435f826b0b62018434b876b0fea07bc336866f0d32237c2128ce68b631afc030802f0db20744326826b0c9a01843b587f303de1e24336866f0b621c34045426b8cd61d4438e8fc704d61c042da829b11be004c3cb88ed0066250448e88af003e125411e8379129e251c29b8ff5122a2c2c6158c6b0346415435d877d0cca3ec46eb850f1075237e2138087101b1544891464d80c21fa4030884f0c9a1a5c0f78699101a220620f897a909f1ccc43a81550eed2036030864d0cda19bc2d888810115193633587510e3a1c0414990a08b6b19ac46e41d180c21fa40e8425f8a9218ac33587510e3a1c044e3864c83a301840e8802f0c161b6434b86bf0ed61fd43b1825f153616d43cb88df129e251c48a8c2b151a19845c145b5805e152435f80610d2e1b640e8876b0fea18ac3cb8949176a16d44f18b150b8e1a943df878b079e33d22dac949176a38bc8b883191f9e171c3dc8f0314c9097e31586310c5e19ac38086ff052e133c2da85ab0c9a1e5c4ae8947002630ac1468d4304be273a326c9e3139d074603087e903a10a960d3916c83a30184152884f005e1b6435f87f30fea19345ae8a9b0f2e25244a78947173a2ed4624891518562a34142880d03a243bc8e28a930f761efc014849509ca0ad454b866110563fec35c8b830e8a098c6928f0c83a31e5c0e892150622421c4aa41d18f2e) (q (ReplayFast.packedGroup 6 0x24ca57cc94508e22f2c36b87950bb62ea457c89ff0f06164c3da4af986363f747ef834b045203f449949ff8e622f0a4a2ca8f0f2a176c2388af90e621b5c1c88ba91796102c29b89ff15a22b9456f85d90cc222fc48889450d4e089c5308ef315592516275847b09ee408c4a249ff8f2a176c2388af90e621b5c1c88ba917960c6c5e186570f061ed44ff8d591525367e45f896a9ab3184c54b8a4f151a1d04365902a93ff1b5c1138bb3026627fa5e1c69f09d62f0a5e5c7950bb611c4205831b0cd61b5c2da8d670e3a282c350822104522f2c7618fdd00de47342178823010e154407681ae9797131c5e1c47b09ee408c4ae4af98722221e18d8fdd1fbe0d2c11480f300dd102e18d83ef0fce2be444387c30bea17dc5918bc308163f7c2a8815d014a1ebc5e5828b22c61a9a443c3ef181a2ef439c873b02aa412c5e58887052a10bc0dc808f08b12be63358725178620b6352803f0d411abe2d983c888e311c43ca85db1ab21fe4357882d0fda2b42416c73f0dae1d047688acb0e3a16d43508a0b0dfe1c0409082b902b620b486d855106462be441181b722491abe3ca85db08e235643fc8a8f153629943f68a0913221cfc29b8677153a184c3a687411d722a5c335871d0b6a359c50586ff0e02300c673845f11c2064441680b90afe029c46a86af1cc60c344124d599ab225b45498af70fda2a726c4cf9b053d3566547853708e2236453287f924ae117c6b38d59152d34b624b8d2c9ad72a9c3658a5a9acf1b5c26b4d598cc2449a200c4271ab10086200832302ba00826acc15b0f56023431888df1a83133c06344018eba0a64200867119ab133c38344718ff211c2643c4cd0ea62f3c5aa808a88e3299454d8a8f0fda2a7454a847115252cae3e987cf08121cfc70c44718bb226444e88a0916262bdc5fc8613165614dc617865906123a7c43188250d56105447e890308e12f3e3388bce967f0c247bc4af9811a056c2df85c509da37a45fb86090796062c0d7882d09a6007414f482d899e0a6c043463d821e48e22edc5db105a2adc5398acd0a6e2be4571806122ea321c32b86590cc22b5456d8b3f15c21764601863d11c239843e74c87905a2be45718a8722ea2adc29b8c478622390a57cc7f515f1300e2ec8b9d176a311c05c4b3d844e2cf259fc7251ab2300c34b86a495f320b454c44d78cd6135a489c6d70d3d20b64028a79105a1fb43fc8a8f0cb22a5436b865715262cfc54d482d94f220b454748bf973a2ed445a8cd5123120b645f87ed0c1614dc54e8e571b91176e2ed88091225176e4168a87156e166457c89130ffe2b344f68a25135a176a57cc82d150e2adc29b89130ffe2b346438ae092272a64416c913105a201c19386590cc22a5436b8af9152d2ca60858a38922720b440287ed064e244c3fc8b291511244e3f686590ff20c9c0c986dd064e2a544898a9a905b20144164c758ffe3a4a62bc013002e00544a0482d94f220b4305830b151e14dc8448a8c916f150424b8d74905b20b440488bf156e2a1c6b58c570ffe2b344f68a25135a16642edcae10bb20f5433286630cb214dc3df895f12b2258c46c8c2d113e23fc05c85db1dbe2c6440a881110ba22dc42c8c7509ba350423a85830a4a02c486b8c1898af22fc6b5866115b61964543809f064e359c3db8c569ad722fc55b8a871ad620b22edc0df0bb6157a6b9c0df0abd35ae5668537190e1ffc5704d6795c22d7456a482d917e2a62106c6c504191d263a4882c96d31b1c5b44d5b8e4a469a6a7c63f00ad032636180c88b4b14e42d24d4b86ce043c08690e49a8b394478d4d439ca23ca2106cf15041924fe364893e962b152458a41af82ba06ba6a0c03b1c8d30be24c8c2e85e3026c1784933863624ca699c31b214d34be11e90669a531b0447848878636221a4f8c62f13e13496362902699d701b47b142af80da0aba66fc56b244530e60dc8c3899bb19847b844478616111a06ac06901a910063ae840099b30c2c9104bcd979a110a66bc6c10f3933062a49062996b19cc70644c98cde1322656c3271211328618e90aa89b3024482944b989b212e264ec56b1fd1325618d904e9927114c6b9405d858e0172643c30b0bb23ed46884c758a6e31d4321864b0c2a070a640c7251d9531c63e786af20f531be32c8ff9101d31763a2824322a1315e45f8a8f15262a6454d8a6515d23bf22dac71d0b693116574879a987f02ac9254c319f6a45c2614d07b15312d7633587250d3e2d743504c038cd61c946ac86a0917f1fe445f4bf5850632425f1ce8104ed2f262a18c9c975308847ec48bf900a22fa57ccba915f12ece113838f167b3f6413ac27904ea0be412548bf900622fa57cc66b0e3a1a7c35091ab1e8d27ee399869e917f22fc54d49c384060d4245fcaf90fda22fc04f8b3d13862a04545861325022df44fd49c3813e22fc57c87ed167a2a3c4e1853706222eca59ec66b0e3a1a7c35091ab0452088483049c3967e17643c5866b0cda19bc4e18b3d0f7e25741c883cf01d20d2a57cc7ed117e027c57c4bb395a24a04565893d12d52be653c8193151e2be45d4c66b0e3a1a7c35091ab044a086c8304b8384422d5a5aed1ab169b0b9c62d8704967f176454e85370c7a310a59eca370a6e2a5c54e86610c2632524e1c31113852ca65409215151645c430989591726) (ReplayFast.packedGroup 6 0x166414a831b0f1e19d480c8cf90eb21094278877905f21f543cb894f18920a144a38c2b122a252472e8ce5045e1c3c712429582aa117c3f6802f0fd218ac318862f0c162ba43cd8949129e251c4a88be5122a30ac47f89db248a08bc14a853300de120c3b682f70ef21c2483a8a94852b117c23c8bef052a24a44a189410d9a37da5f1c7ed005e18ac2a48be3139a22a42b6859701ea03ac43a8bc30d3d276e3ac89db0d82081a117ce5d13622aac56e8ad7092a1b1c6c88c231bd608bc5fe4be38c561fb42a489e3005e1fa4318862f115215b42cb80f5026a04cc54d8e270a6601bc6588e8d05fe2f8c71e4cb19c4e14cc574879b129e245472e89db196238f617f8279058a1de2713cae90f36253c48a8e5d00da2fbc14a823119633394712870b196138965538ef314b50a561908015052a45a41e24e17871a3f5233ac6310c5e1db400a8674917722ec3cb4e0f95ae29d46fc8a5e82b305643d74e0da1321e6a704c79b161a1b348f04dfba06215b26f8c5330ef1164e2c98a949bd32b6c56a870b15c132c654c8a95152e29946588a4e9bcf0c6c3f183eb05720f2a6f1cde3027d1db63178631002d0b5e2a4862f0eb6133416b85c50ce21db26f2c013002e00f26f1c1d70306061c2b84aef81d615ca11bc58d0a92403407b8391046e16341c88aef007e1ed2411cee90e063ba467c87068b5328dc5468a4f0873125411e8377021610e482a415f8b8a16f40c0815e88b3056c2138631011a023c2d48d890a9e0c6c2df845917ee208a3edcbef1bd21f6a6dbc08d010e0c8c6c44d019a021f3a6d6c8e10afd36266c483cc9a330a4c391870096472b9c5914b4b82ba2d2c4a944599bd211645f7c06b1bcd2d2e5f78d1896871bbc5a187d096473aec553472b861229ba2d8c5f5211a2c8c2fb8b07052616c22e0cb4b0f1a439c39584c70f9241742e04b4b8f1e3f445a5872d0f91367e33086f089fb130c27e4d5f8426029419080889a9319b433780889a8319b4337808a98170c8c60540c79006031a672caa51de6296261cc7d317e730d43de47a988421ea42df4bcb8f0a3e942df442192a60a54145842101112ece33582930e4e1c12593c9fb0d3e13bc0374af9944e056c40687ab010d289e046808f1a8127a64d489e914422c724f2c9a513ca287458e49ff99ca380246fcad70cb2237a4e6c66f144d084e10983ca9397293c36586aa938b1c2c53849458f7e1ef4609870b2201237e3618b6491bb2f4c54a427586423d12118c23104e9236e36d8bb290470a7c1e447af8b8a3e9c2df46afa2f22d4a355ca4f22322a5a119c2c30465194e16384068b631abc8ee4515938a1efa238c5d90c261f4c5938ca8881713348be85c2818f2014063420d9ed236a20d7c5c502aa1822007c8d910c6157418a8313001d031e54787ed0a2a102c23887f9018e1e542ed831b153614dc72e8a93035e0e4454a85d91e3e16c43dd895f12b2241c46c8c2d172602e471e8ca904ba11a40568653145a298452480db0419194e50f8a968a2b1fb428a8a8e8b5f342c345451588e21fe4063838f08161e542ed831b152606be29b8e5d035e16bc54d85d9117e1eec4b5895f120e236465480cd069a080c3438515153916be0d785939e3e2a6a28acd490d562bda0d7c5371cba2b2456c8ad712f617646cf8af682230c5440a40c78f2a176c23881110fda031a088c31b0ce60a6c4e590d90ea600540ad83cb0b5e3f72063c4710f2a176c18d80c70f062be42c98df10f2a176c238831b08161fe4063878302222be441190810b26182c0ae842f0026194c7cd83c70a2a171c02e8305079e1de454787af035e26fc0668bf31951208e2c9831b104606e479f83cf1abe033461c459382ba1e244e689450b89044606387890f0611c43ca85db0636165457c815d022237c414c85c5098e412a088c7950bb611c418d840b0ff2031c3c18af902ba0e3c088842f0ca620341e385c70c160f3c5478593218a03345e545938f12195c1a380cb020214dc75788e1117e06be46d8ad682231e542ed84710636031c3c18af902ba0e3c36e87b50f1204442c940c788e21fe420587950bb60c6c46f80c70aa227fc3c787a70636272c46e808f0aa2057408881af019a3f7c1a484c7079e30e661c902291bf1e542ed847113960c6c3fc838f0b2a031c2a8815d11ba023c08888df035e445c7ef80cd079e1c84263910b1873171c5478bcb995223644af91b891bb057421780130ca60f1c02e88dc91bf05742a8831b011e04440d78347014a208c46f41af82ba15440658e05035d044607481110195031e3ca85db08e2272c18d8af912ba1e1492080c693971d5414c90d8818f133c23887f90f2a176c18d89cb011e23d406385c70c16208c1e78fdd09ee0344245857f237623824e5c017085e272c0358ec295f32f3c6438089010e339a4ffcf41045a0b0c0524945898e3f7246fc15d0aa20c6c84f880d0b8a0ecc263905688171fb420545a98c62237a054c66b06360884054440b8f2a176c238840b06362f2c36b894515f227fc3c4866d0cde20dc0ae85a91f361ccc1148bf707d630e48f18652978719b44ae45a9863616a40ae8e0512660d1406549ff863635644ff801d04422d640358ccf07da05548258bd5052a10bc04784d322b127fe6ac89ff17853566034822916b12f0e7ee806f02aa))) (q (ReplayFast.packedGroup 6 0x35e4350870108061ddc12f8c5a857f152404784290be641c42f789051d6214cc3bc82b705820afc58b8cf7010d057e14a82d7001a1d4405a82c90be641c448282e11d62152404884cd02be022c3818e0701e2316c4a54295801a1d443f6802f05ae0be405a854905f6023c21187e50f0610a42f990710bde241429982950e0110a622185bd0b7e131c0a789052421108e00687510fda00bc16b82f9058a0bec05a87e90a92108c0d885bf0b8e22ea17cc66b0e3a16d463086a10e021de462d82f9133d0bee214800d05ae1524162879712922ed41708b050b8e1fd48b842e185ae1fb4017800d016a1d4416485f320e2241475882e10fea0bea170c00d0ea202d417087e50f06489a164c549088647cc16442e18a922f3417091f316da17cc2f789051be110a63f487f515350b5e3f6802f001a02d43a890a105ae01b43918d190fea14cc3bc87830f160b0415f82ff0fca33d4244442184523a8a202c7091f2d0c6633589fa85af1d6c2668b5505ad0c160648ac885df198c45b40b58fea02d2142d253075902d63f680b5153107ce77484830e0613c40f940e5858a1b1c364866b0e3a3e5c52840b5816a117c3058a8d0d8e1e5c4a78c49050a264405240b5801a18bc31587510fda00bc17787e90c6215244f180b501c90bbe2f990710bde16ac48285330e060a5615b877881cb00bc2b782c50f2e12740688a9b06321c242fe8ce701ca02220f9c2df0ef103962a48dfb115102d60108ce6814b1b1c3cb89471856253c48a8c49092a36446f58c6b094e3d3c05a810f0ef61414410400d8fe61fd43f68a990fea0a540f980a5013e03942f885ef20e20bbc182895f17b600321d8c2ff044609e2006c79b06de1e5c706800d0f16356416243058bde41c42f985c70a920ec43df8d59045219bc33683cf19ee113a177c0e50be2029455582ef15b90bde2918cc485df1984363849515122b3c51489b10f2e25244a789150eea308a14ac0e50be202942e387f505172a6c8b8895f17b607ee3cb80c18d8e2a32052c7f501ca17bc83885f30fda07ec2b3856b014a0c6c7ee82af1bce1f8c1a584270182088c0eb804f21d5029607281fb0fda17c42f790710b8e07cc2a4802f048a213c23e820712ba05745a584290b8a14443bc82b7058202920fdc7ed01ca17c42f790710be6171c0f9802f03f610241458fdd052a213c58a86a6852b438c3cd8e0d06de3d5a145c7ed005e07cc122884f13f61a9c3368641044a0ae4052866f0a5d09165748233a1c61e6a0fdc7ed005e07cc2a48599101a07ec18d8fdd055e0f1407b828b05720adc147804d204233d20fdcae90f36253c624894903f61e0c3c389fb1cba2a6c1628285152e1c3c54a4217926e1d3a0fdc7e50e7e07ec4fd89cd178507ee4a7891512922ed40fd8bb9154e032456941fb95562b74162882a81cb1fd40fd87ed005e09142a481f30b7e16f410b8cdf1dd22e346bb84eb011e14442b88597046603943c187871ab2385c037830502a61de434e8baa84671fb40fd82170a9207cc2de8ee91aee1fa401785bf028608cc072c0e5244908ce3c18ae91f9e1e6c4a4894f176a228448a8a9b0466299c5318a710d8e41dc17286e5105508ce5748beb176a29e41728d1316d5085e3f687e90a92278c01781fb0ade22a40668a9b15d23f3c3cd8949176a2fac1d8888f05dd07ee3f6802f0a9207cc2df85bd02aa085c3fa81fa842f1524774918d199221d4103c66f043e1a820fdc54903e616f412285bf02b630240aa89530fda00bc0fd8813164d07ee3f687e90a92278c0f985bd048a16fc0ad8c0902aa254c1d0802f0962081c1198409077e339c25f8b3300de0774153829505fe085c3ec81fa858b1b043638aa483f71524454856d0f1e3cec0fd813304e50a56574879b129e2454624894910722ed45f28e5d0faa339454d90e9050a0a5c5c38cbf194a1c2c5a886f302f216ea103c73f0eae276c00a82071d2624446d9894284671fb43f4854903e616f42df815b181205544a9802f0b321f9457487830f0e1e6c454856d1292253c79d8c49026a04cc14a84bf0a222ccc037828f1c7a0f141199110852b397462b8015040e3a4c36384bd0e1e250a122c7f50fda00bc3f4854903e616f40488d77011a16fc4f182c90eb20244212815508421f943c383c50ca6101c5f782f71be107ce3f68a070fea1fb4017862b0c5e07cc2f7853320e217cc2e387e9080a1d6417b877900ba21d416290e30f2e1e6c1b78e091c1a08be07b835083e71fb450387f50fda00bc14a87e90c561524117856f19be433c23e847f0c5618c4317860b03e6004c62b801520be048424a86c7128622bc47687970cc225244a78947122a1dd47a741f38c5618bc29981f30e1221d434e8153011209140bf831d069d091654d83190f360dbc717824505f209c20f9c7590ef21f5c17b806f02a635240f980888adf1524454856d2426165c07a80eb106e2c9a117c2950fd21fb4315860b0a9215bc22f822f152a2a5c3858675901e2d2483a422f94522b5c407894f128e2454615822e8adf2a6c4f18e5d0aa63f3c574879b1292254418c8bb517d622d447f91710542491427387b9106203340bb80af0ade165c08c80e31096205c38b871315a50a563f68a070fae1fd42a48be31d3a433c811829508fa27344ae42958fda00bc3f4860b0a92) (q (ReplayFast.packedGroup 6 0x212c45e892f0b4a0024070832b0a02141445a4009801202b460245a5973a14e42ae84e5116611bc23087190a02038405680ab116a1b9c2d24501973a15742728edf0a022c62354d02d1845199e27b86068ca33e547ce464198f6238231eca9b0b9a2a4231dc537156118d678e800d0bf918c638487bc8043008454b462f860229e2315cdff15c9185655f8ac50e162b02304caab08de2b5a2fec5371b35176e54d85cf151d17061c58a92888f111c53c45bb9f363b4c1e345b792be23bc6f989911412173429f85a10b3e16d63dd87bf09b605ac83e45b1a28a01ba2d6c58d0a9a2bba2b7c23d00bd14ce4028a9c8a5f123c2498afc8a0f371c5628acf0b922ae2282cfc30cce1c62280cf8f061a1c6427ec6691169138e0db84bc89bb1e2c3c6845c897f196465944bd8c6a003431d449997ca2b9c1048729176a196c6b68ca5052e0ca41ee88b5105e1514784414181f20e442c6906f028111d67008c3522e10b8e543844714e50aa655d82a915b107ee0fd8ab680830f3c020429584521a82135c14b2495099e1128b58848b1c44389882e8187005c0098015128500363f9800c8043196c54a400d801a031c010409f82b61eba010c00d0042027c2ed40b9829607841d6409f8fea02e4122866b001a1fa401080c3151e027c133849908122a6c5498a79062240248d98a65149e1c747cb4267801a030c04f8a8f0cd61e1c54d8a93180625243cd8e0d15d2385c8434245801a00843fa81d1951e14dc54a8a79062231ba010c0b90042030c006826b048a0a543ad84cd16aa45f48bf85c517ee05540ae806f03a22532122c2e3048a121c513842708ea099a0e8c67103a109ae05c80c304d612fc3c187850fbe12f426686510e0d12fe05c80c3097a1d6c2668b5522fa27c42e2878b02ba321a25ec88104d702e425e87830f0a1e1c25f875b04d62c1402e81d10d0512fe25e87e9018602e400680210ea22be474987870f0a1e0c6ca8293213e16dc0e88608897b030c05c84998ea21f92122c75b048911d60ad87ab08ea021c37c8c0a88eb16c42e042e38f0a1e1c7e887d9213509162668b5522fa45fc7e887c305261c0a05cc7f50171075e1ba82e281732a6400687e9005e091454b8a8f0a6e075c54d8661152629e42ec80b906221c2461491a51862421c22f8459844e1a9a122c00d0fd200bc12284bd074200840618a9315362a5c33085d908ea0dbc5749099210e2ea459e831b1c2e11646f288870f061e2425f849888eb28244c8879b185225241848b9d176a1efc3dd8fe708e912f65498a9b152e2a545e98bb7101d12663c784990b8912e615c829e893305746a04361844e0e341a442df85be160a171c30920f5099e0ad84270fca1e145e585f50b7d07ee554846f15a906be5588aff1591008600680c7004102e61338a9a8043281c00687e90186008404f81af05c614dc3fa8a9b15260d840fd8949173a122405c871d0cd63472244cc97152d0d863fa8a78835f00843f483610fea2a6c22185370f2e25240d785d9152a29e41888fe283af075c212c80f152906be5408ac90cb23922010c00d0fd202440618021084a0d843ac802f0fca1e0c3c28489093212e434f8d7709ee06ba25cc8750e6205545e5449981221ea42de81551aee2c9a244c2c500421fd454b879712922ed43fa8a9311ba2a6a23ac71120f90d8600682e38fea2a3a16fc3610d710b2e30a9000818718c431780c304bb1fd467340c381860034063411b8bb214dc4a4894712a22f6c5ce8c2b11fe35946548ba31d5e097432186450a02046a09fc5371292251c45a8c2b0cca2e8c31e8eae81871fd400687e90c16030c01085db005e2a3c1658537152628244e88a7915360c4480485d914ca0bbc09f8949128e2f6c25c88b51fc630ac6b28499092a1aa423a8580827f03943cb40c38fea003406380c28237065408d8d1a8187003430580c30bb62a3c29b813f03f50a2e3638aa2827f251c6158c6b1519030e54c8245027e0c6c21283a1001a1fa4193802f0c6218bc3058537051612243cd836f1752030c60583c5079a35240448fdd0b5a3184398847b09f9030e21282e305be38345cc80c2891314dc4a4894712a22f6c5ce8bb5185623fc5e38489241649142ec80b91aca1efc3dd82c920f90a2e14582c50f2d0a2e4a48947176a30ac48f848924162f4c36f4245801a2a3a09fc00d0c1604fc2ed8a8f0fd22a6c1458b8f1826176429b84950cc2141c6ba413f953231143178245027e00343f4860b151e00bc4a48947185612f4244413f827e352225ec60b0a6e300c9054245953200343f4860b151e09145748b8f13921e6a25cc94718562e8a0ebc949128e2ed449682c111ad04fe00d800d02ba0c8c3f487db0425030e0278591027e075c0bd8183030a3f2406183c688eb1e5c4a888ff128e30ac65d810f021a2bec4238db901c2279c16484748187030c5cd4489956246d4551444f9d1a1e62119ca9906de08ca221c6c1152910a6924877688470174835440198022b5a17dc37506f628ca17cc22504e10b861108f6685af342c5ad84b88593138c26e864285832b7432d8ad6857f1a843bc82df18b500363f6800d140d0a562008486801b1fcc006425f9a3242820afcaab17fe2b5a05aca7b01922a0a006c0b5001a1fb43a8802f05ae0a5415f815f0cd61c742da84d71ab2) (ReplayFast.packedGroup 6 0x146438248298e021c1c27784d0904313dc2b9481381ea06342b8413d8b1a0e4407b813c901b22cc5c988008fb70f2c1e281b1085d1ebe3078cfe81df03bc04341d5a11e0f1a051c0a303a90a8e14d82a28edb1d3420887d08eb317344b28db08eaf198c74246a18d421a7c114847f00dd1b9e3c68e7e8d073c544d245b18f0e0d222bdc41d078915e620e80128a9f15442a78086811343ec3cd4087810e02221d8c3871c3e428c2d8408b809a0ec2044c08b0112004a294c7bb15c90aa6154910e829f053c2e1450b8d92293a27cc60f1baa068c6a1448797262c2c6f9857b1ccd11965c28e00887703dc2c5876c87c325f45be898a866708240038b9f066a05d47804325953a003454842fd8d9a1e5a164c5cd0ef62ed445987bb04e71b9c2cf425d8c3a2482118d0711051068e3e782dd0fa5051e0a3924a826f18745f441078ada15c427c860480c30c6c1f790931b4500f638887ba80670ce419a8175056a0f8200fc2c90ab9005e0238dec8027004c673401586f23c1a009c015002e004c3d98487007a14a4364825d21721e5c4a38b0b1726253c48a88ed115e007c03087d30e9a0de411e91b306d608c43be831506260ee40d18e62803f097485c87b3090e00f429486c90f2e251c5c980330f9e1d3400a80170026041c00f88ed115e0de47b5835f027d00ce00a801700261ecc243803d0a521b2412e90b90f2e23b445780330f9a012a083c7b3090e00f429486c904ba42e43cb894716162e4c4a78915002e005400988ed115e00cc1bc823d04ee04dc3be830906220c54189881b1e2e24043a692891d4e09cc40a883b082e041c1b54273826e1ecc243803d0a5208f43648797129e24543be84970d7104de3d98487007a14a4364825d21721e5c4a38b9306f204dc5858949002e005400988ed115e00cc45a91b3082a09ca13bcc110e96142c35d4273889a39644d1883a84631dfc3bd86c910361f348d941378ef61ecc243803d0a521b2412e90b90f2e251c5c9894f122a005c00a801311da22bc4d185430a8204dc3138579243d04de12e87b30026005400b85410a86121c85c803d0a521b243cb89471726268c4a789150ef623b445787d318ae1b2424a8d910d72068471041218d92358a025c947161608f41bc894f122a1b2435b877d06d20d940d086630d763bfc615887316d2042c0868e631632012c23240c38d8e30ec695403d807a339a030c7b3090e2e5c3ac403d8f5e048413b90b90c26005c00a8013007a030c4808c5f12520c9c64a83e300c21ebc09087b3090e09dc85c87ff1d261d644a38b93070e1f4c3ab84091c3e075442040c38f66121c3d7812104ee42e409b875880c31ebc09087b3090e09dc85c8013002e00543ac8947172608c401e8c570026005c00a87ff1d261ebc09087b3090e317c9448333125100f63d984871e2e0dd478b80c3007a1ebc090827721721ecc4ad8486807b1ebc09087b3090e09dc85c879b128e2c2c1848dd7002e004c00a87db129223dc7fb8beb17b623b401e88af0066331c17e87cd06061ffc0308e930e9609cc4488203066a0f6c7a48c5685fb1ecc2438def0f3504de764894681873c5c3d984870f360c240098015002e25245f5803d1c66331c75380c307260f3c19a833704060334137843b026d030e00a80170026263c3d781210f66121c13b90b90f36251c5c98daf04ee42e43d781210f66121c3cd89471726005c00a8013018608c662189008187030c7538393002e0054009803d198e0f14118829f05fa0ae41374231802a005c00980c31d4e0e4c78b87db11ee09dc85c87af0f6600f41e286830526135426383250cd601841184325852604843d98487002e00540098325097a4282192c3090f36251c5c98b0b089a25245da8ddd12a223fc47688af0066007c5a78a230f7e1c241ed86ff1dea1cfc6e240c38026005400b8f170fb623dc3d781210f66121c13b90b90f36251c5858b9312922ed447688af00661e2c183832518ea2fe42268415097a184c57b811b0e7e1d2400f825f01851f6e3d781210f66121c13b90b90f36251c5858b93002e005400980330c1e2eb43e782dd061211343ed898f0c1e254447f8947172625245da85cd1bba1fde75e87df9a3619123edc7b3090e34843cd42778f5e04843d98487002a005c009803d198e003450b87db0d7e0c0c13b83931d4e34843ac47db8f66121c3cb8c57128e30ac0068a170f5e26dc09047af8f5e1fdc85c47d786120dd457a47af98ae1ecc24387af142e34f443289510eb11ebe62b84950f66121c36387cb002e0054009803d198e01843ac894f128e24545858c2b060609dc1c383931e2e3a9c70e810b12721f3443547a9931618746b4477591b239b23b6c5fb0ae11d663cd8ce70f2e1afc1b78017002a004c01e8cc70d922e9c48e43338d9a1e5c4a48bb5173a2f9431f8013002a005c00f8b4f08de1efc69c8563079e03342ac820306663c5c4ab83508eaf18fc0098015002e23b44578033003e2d3c81d87d31baa1054407894912a22f6c5da88ff1aca32ac3df8ebd21b91c3e36e87b48de72aec2ec8ae48dcb0f3c03245a58f0e261a282c05d031a19c427b84531aa201ba280c54b08fa15d402e86a485e71b3c3ce8b4915cd03861c382f2815b28540068a2c80132ed45ce853900ca1eec2ae82b502ea139463c881700b6)))) (q (q (ReplayFast.packedGroup 6 0x12ac1a7878b116e1cea255cd8f045218045de856b0d4a132451544578b9a115a249c06d0e72283a16dc1890791095615e83c884a7175441741c192be25b46ea8748832b173429f87590dd63de20bece5d12f62a9456c86a91591042629f861f021216020afc6b905b61ad2094c129250904f6184820f04ae22d429a887082531edc09488051bd104a672e8c4114421edc4048593058a1e5c293813d02fa143c0948b15058a1edc404859304a61e5c4a38b93129e24544a48bb5173a2884315897b1a5218640af85df1bba3d343df89c5164e05d49448eb704a905f672e82c51722094a09ec195058a1edc1298797129e245472e862b15f20b143db88090b26094c3cb8bdb1aca18ac0be8e5d129e24547fd89471726252462084ab058a20242c987971392251a094c2c50f6e20242c982530f2e253c48a895111fe251c5c98bdb167a1c2c24981950c5604a46b2891882530b143db88090b26094c3cb894f122a251c5c98b3d032a18ac4a888ff0e16124c72e8ffb17be25245da879518821c2430786190c2a12ac01785df03821efc32581750a4604a439f8779060622ec09e8c5882531ad4251837b025106565108c411cba20242c987b7001a0b140ca87968927164c72e87b715f2124c292862b0d6a00342878e030c852cf63db88090b26094c162817d0c5628846208e5d0f2e149e0068195813218520becad30e2628743cb89471726253c48a894910722ed472e8c4114422be489587b116a636a44cb8da705b2123c7c68d311e9a149a059c35d1169026630685cd1292251c4a88bb5185623fc3df82b5116614fc2c0817d0c8a026445a85a1032a02cc63c83a5217d2cd62ea8dda966714fc57a4b2982b62c0a48cca211baa2462593ca850e162a0a510c7150e222b4a48cc1a302bd245e3cd8b951b79237e2e78008918f064c4f844fd862613f236fc27f1921164e2c98ac882bf057c569871713d1057e389870b13c904f60af88bb027a0de46f445938e162b2a255c70b0e2e28844b7424f8c4e32da09ec4ab02be164c593836f04a639743ea811704aa031c30a85cf100e031c127831113e20f8c48c8b9d0279093e2fe91a50f0211bc432824e8957057c45d83711389095655a870b1565094e553870b1549093e72686de82bf297c0af837114e9057e52f8b2706f237a408b87d515722aac24a8ad70c1209540af824f04a62f9c46f42559222245c5f288c70896095425549c5938a29ba593cb2714be0ddc5234b2791760ddc58aca430e16290218fc31106f20c7a016cc110e9600b2257c46f0d9a1dec0318c73041e08441048e91104e31e427384e10ac612bc06e804888ef0f6c23b87bc960b1e5c5db8c8295ff0dd4184844c95f31d2c5c44af18c6e021a577c58d206928ae33680869453173450bc60d1a1226da4f8c80514f127be2c687b493b7154406340678412019c7c749c9972637524cfc73b069d263e5ac83f7115d261e36682fd169237d22b2c565044203c206dc5e301b631a2191c79b12922ed42f08f5f064525be0498d291639259630c81990c8900265ce80090061019e3bd877f00cd119e76a86870d0a082423348a59376229473e495d8b1615c46b880ea92af03c43c745b78c2616da4a9c77d1cb125363098a2a83e71d540f942318a9208c248ec01d1239247e0ab8db68a9b153c8c64163863a247a078c54b02c5021e078808682a30544043415782ae021a073c0e7010d03ae075808681d303a4043415d82ba021a05fc0bf010d058e2a68086817b02f404340a7814e021a00dc01b02c5058600d81608227006c0894019803205824a5cac50c1a2b3a0c2c321184105ee0c2817b054503160628112928703d42c68138928316046358b28927328dc1bb8a4e926f27bc6c280868d9f47dc734415382a6021a2d6c53716210c8e29b8d370f350c86190832280c3062c6c785f101e20ae403045558ef61eec2aa8684863f1b3c821411b928e046c5c981a285bf1e740d4c379129e251c0258915161630ac6979055021e1dec3be8e59166a375c41d417d82e205e4322413d8efa125429c88e112220b7a09bc4950a7e198409b411781ee0e442c6804f0282340c09e81a90b5a045c3ee831f08fe3eb40be834c8b5b04f41c8858d1a0606a42d681168f5f17343d7492f8bba1eea438c3090cb20dc43628cf284af1b1411e8871112624444b58257089a349413b82f0925b02343ed47df8c2623545ce88d917262c4447d8d6516f6068c3ef4929980e0cd2490c0f71f8118e67678ad08aa30e3c2a482370b1a03dc806878722f618e41a64159934228644f0925114da126448840fb8a9205642e2918901f505662a8801b011e056248fc38f15e11d761e58213053d0ba617482488eb71d6c3ae8012923b19bc861490192de299247bc60f1b5112ce25a84b291db12547d48c6a91bb187454848b992f622e221cc77f0ef614fc5508a55087228f23afc08f011a1d7a46bca5b22762942065c0cb010d22ee52d870b14b122de23e86a4915f0e3469a442d885a184c0068a76911f00743378b82910306e425e473b863a0c7c04340ed81da021a14ac73b052921ae335871d1cd507f66af821303fa0c8e1918086909f0a6c335869f1056324c68b48478cd609d46108e79064611f404348378ea61d5400944679022119c58d483186360f2a415c7890e02) (q (ReplayFast.packedGroup 6 0x14061858bb5137604a43708beb07aa0cec6b7803f064e14048f08ad490bf01940714501976a0f543df81771376139c01280ad11420c2c7c88f8f102e20cc42d884b10fe140492585cf10bd270631f8f08935b19ac416485f976a320c1ea87bf13762284185855701ae22d40a5819d1cfa306442f807a90df2ed41ea87bf0baa26ec27380ad11420c2c43789ac93733dbc73e49ad838a22d20a2c0ad176a0f544dd87bf0baa051412246699dae22d2093cbb51376154c38983d5194a1efc2e384e70c7e02b45f5830b17022dac19b8dcf1e1203341228e870ae221b42c58145000a00d44e081270429051627380ad11420f54185814510de22d20a2c6690e2605124bcc9ed135a2bf2493c5cf156521ae3f9886a90fb19ac752414591423a1c374814490df16742a281e119b121ae0068bb507aa1edc4358abd0f7e1fd431e4145828a0eb2435cbb507aa2e2c33ec7f515250f4629f893c807f1fb401f41c5856642d40e2403f8a66200c0f583d1015a22845da83d50f6e0c2c6ee89bb0f7e1c2427385c7007e19dc33e8203004e0acc6be886b106621bc02b824d100a085431e81e11dc6433a33ecbb507aa1efc2e38b8b07a22fac1858d6f067603340f983270a9215c42c68805120100fe5da83d50f7e26ec2738ddd015a228418581290dc200fc4d28ee1053b103c791403f976a0f545c5803f03e72014548403f976a26ec09483d50f7e171c38483d117d60c2c1d0854903f219f419d80cd0aea00fc2418ee903e647cc035806d138a330447a851f19da0a74411467d976a26ec1ea87bf0b8e0f442a48f910dc2139c6ee8b8b015a22841858027041219f4419881710fe216c92581430b7e182c2078c471cfa02dc7b7885f80f2052a1e8c0c7176a0f4454888070f6e141c68843d187a22a3c785880715610f465da83d500c9051e3da857106de36ea056ca09015a201451240ad97d60f5418580ad019a48aa056c375176a02b450a8beb00aa0144039807500a601c40a389e506162dac760867d137502b602a805100e601d40298071028e27940568a1117d62ed41ea89bb0f7e171c454845f06ea2dac3cd868106f9051e3ca80ad14222fac5da83d506160e840a38a150a9226ec3df87090b8e00bc1e8857508be0dd43cd8a0d129e31243638f7687a3033419d8203105a1a9c3358cde828f14fc5da814713750df64a78c491eed051e18588b50cee26e402a897900a622845f583d506ea2dac0f28757127a1c644938877028e2c62056cbb51a22154c2e78a15015a031c51240ad97d60f5418580ad0aae48aa056c0ad06160f542e78bb513761c243ca8a1517d62e7445a837d01ae0cec101867d143a00bc74d86a686fb0c2c45a8bb5137601cc038805111420df442c887b029601ec66c437d861622d40298beb07aa21b40e283751add071633e8f6c815b2ed42e780ad137601cc038805111422fac1ea830b06fe103c19b8e7d1832035c2ab814b116a216c43e807a824f0df41ea8f85190a093419383d11dda217c4ee812719a62752093c077006e0df44a88bdf038a049a4eec63f03262e2c00689dc969f1754657408b8dba15440454b4b9b0a021a369c6d315592d260ae83ca945f117c5174b3d90122a7259bc3210795099e83885f304cd2c9e8c78a20962b154c0634a2b8a6629841bf8ae2944314cc571462186f229822a6c54f0a9a3a742e1432b86561882507cbb5190522fe33588bf1059271647a84bd0b79267e32f8317862e2092490c5710ae61414241414f8a9e06340c4814f099e032a48cc5e702b618b463148dd803a19cc28c48bf8436089403781530eed14f62a7815d0b8614f42d448bb91ba1f3a438c3210f1d214623e81848a97152c2b8856d01ea2c1c42844ab81ee12aa3aec30912511ce607585708397042c24a823d18fa3eac474877d03951bae45f89108d3b06c400c4691863624dc14d8b1f0545146638087050a321342320c64117451896043834a872f0e5c4f7461f91aa30ac4c54141872216340a089208c2b03b406545a98b52084c2df85c30a2e004a2d4c15b166d13261ed8f3d1f25111e79d85ba8737299418484c9153219bc33687890cae15b42b989f3019a03ac05e89010736111c35386db0b51111e3c5870900ba13ec5de806f15360af41e5844687371e0c2648a990cda19bc3c4857301d6240405e856d0b8e27cc532866b0f16080c34887b5073608946c78a9b080e277c3ae89f0899303043ca86150f161e2419f8527095615cc2b8836f0d2a13241a746158cd62a5c32b8a6515d20c2454684950f3a253c48a8b53153a00345998a9089570d341148bc50ae60d2c23e873a869b0d342558350864b183430983248b2714fc91d450181c6001c61f436d8a020db44b64501801a2a7428080c686db30b40068a9d018e0db42f38a930c26031c5468485146e276c08b436d99c230b444a800d153a031c2a48991141237f451b8565021618943138a8d092a123463e877b0efe150c5a0836d0f9a1af22b2cc2d146e149670e8495151914062a492011c021f4c59584091d86131c39085ef0b8607e40ae44c995322a6c1e785c7151a1b1c65744ab8f16140439d433f867e0ff66c783fb09550cfe2b2833f177a03e41fe85750d3a11f44cf433f8a4a132419f85278cde28aa292c5650aea132623f8e52895718046c78bbd0452) (ReplayFast.packedGroup 6 0x5f40948e5d05aa27c419b85c70f76257c4ac8b9306f90cde3c885330c261aac09487910a66184c72e8787066e1f4c3e7840906fa257c3de83cf078a3d046d08b0f0716240c5b383688717014401b81290d0e1a0c10781c114b50df62998ce106d3287c71243378252397406387910a661e1c3c2896d12d6241c17a8bb50d0e117c3de8203115215b41e78da10b1a0b7e79d85a885ab1e440be85330c2639743c38c43032625b44b586ab120e33845da838b1f6e3892160c01d1ba1086e3c38785117e089410d84e30b7201bc07780ca85671b2c61142ad87c615ea14acae715ae2ae416086090d110a1668b84ed11b909ae0288037092a421c16f425386222a1a111cae3150e2b5432c8c46840b1c1c28b882883a71cec0e941e183ea03a4336822c83a703a41a541c5806e068c6b287f68297007483040b187520ebc0b580b0825f262c1ac897c81db1a8c353878b0cde19b443a80ed069d00ee113838706061b645d4827904e200ec86a84df009a04bc420403b870e1b64113830304f22ea41fb8b590cda4314074804c807301442e68db10f7e167c2d082b509b605ac7704037829627b44ea8039006e00ec3638797129e251c48a8c2b0d721dec695414b900a2742088c313022104e60288c2b1d5e04345c985ad0fa6068c1af8f5a824f153c0a980ca813b10b4536409b85360a4c0ab814d098a01ba04bcedf021a187a01fc9f1160225b44b58895007e1b3a03ac5e11c7500d6085836906d61dfc0d28cba804701440118035163901460288127144901460288a0c80e7000c5d0407182a201ba028c0510d8e125404e40558d9a1e72029c14501350146504805106ea2802028c7f500a20dec4fc4051945a052c50c8051140a103c50686c71bbd014604b89fd141a01d4039807100aa01440298c5f2512279409c8a108297202450441459406086407841398d9a1e5c237837c813703dc50182232159025e0938a250d92026c04b8379047a2dc412d4127900a2822069cc81052a1c9434f8b4d09d646ac6c78e52813b025c04e8b73095902be1ca8644815b0a4c1e54081870e306a03dc90312b21a1c3de8203079e445a03cc39901ee3eb4806855100ef15cc4098666800f133c1904005892a042c1b98b0b1856017c63e848d090a02044eb400387aa0c2c1938bb517d62284056803f10d602bc013800315c627d40028a611456064c1028337019a001c03b8dcf190a3aa40b480d30f82292455d83ab19b21b4c0e9858b05aa3d74556804f158e04e408087570ade08f42068815112e14bc43d891500f61ae203bc03f064e21ac0018ae3000a064c31f8beb07aa0c2c5158337015e29841028e970ee627d401380ad176a26ec3df84e7102e3b8447981450bca035c280400790d6000c54e400590d6000c59e8077049a21ac00180af004e02b44508bb507aa0c2c5688b8b13761efc15984e7102e071442d88b500f2001400381e1050902e62978bfc80ef21ac001803f15c62fac5da83d5064e1efc8c78dce800702e403b8bb507aa000c3df8beb064e353c7178057055a049a05ccbb507aa00fc00187bf17d6093405c8cad1b9d02e65da800313760f543df84e7015e0acc01380ad11420c2c40b81c510b622d403c841313a2094c0028007017101e65da83d50f7e02bc4508e7d183207842ce800480ef00fc54c8003807e000c4f680af004e02b44508bb507aa26ec3df82b309ce01dc2078e7d03c201e4126820f1dc21ba40578027176a26ec1ea87bf09ce0acc0568c7910d60c2c1938145116a064c74889c080f32ed44dd83d50f7e139c05782b3004e02b4417803f13da0c2c0e2886f000a22d203bc03f0bbe163a001cbeb176a0f543df800306ea373a001cbb513760f543df84e7015e0acc01380ad11420c2c40b882f1066216c436887f1012015c12681c5116a000c1298005000e07841d483ad0826052a002c0af176a26ec15983d50f7e139c0568027106621fc417886d102e216c450830b042a329492580b7029601e40ce89b88007000c03b800513c208545c58ca504d5049e6e7830b015a02bc0138bb507aa1efc4dd84e7038a22d429a82b3106621fc31f88a117d60cdc2ab8f0904a6167400289d9024e492a156c0af176a26ec15983d50f7e139c01380ad11422fac1858773081e0dfc60c83371b9e3b8445185570559094e0578bb513760acc1ea87bf09ce009c056886f04a5140601285e10aae19a441742ad8b3a3c22057cbeb06160f5419d80251ade02b44508bb513761efc27381770a0219dc05782ad102e3b8442d884b10b20e0445a86e907520eb40ce80ab10be052a42cc0ad176a0f543df89bb09ce2fac185833b004a140433b8177055a3b84057886b007e228442c8ae291472ed44dd88a10616216645a840f0dd239f2156cbeb07aa35bc1ba8bb5007e0c2c4508f2310d6103c57140af97d60c2c1ea833b176a1efc0bb89bb1ade02b44508557015e228c1568f23075a06742ce814b10b221244ee48a3815e155c0bb84e7004a205c42589dc8a032fac18583d506762ed43df8177004a35bc2808557015e228c4eec37301c5228e5da83d50f7e26ec273886b015a228418588451096215440b8f91055a3c8c56c83ad082616740a5450197d60c2c1ea833b176a1efc0bb89bb09ce00946b7803f015a22d42808381019e27b456a8fc31145))) (q (q (ReplayFast.packedGroup 6 0x15ac334815b03721ddc0da85490d2e42ec23e871d0642081c065456b82b606e463187770a9215ac334c02f0633023c4fd83190cda027a333c54f02ba170a327c1590fa5187e389871102f916de56691750c1a003456145a99c561c3452e45838a9216a21dcc2211f150e563be894716160de402583951bae097a04bc9471856253c48a80778772160a008c7f9100a2a6c4028803152616dc08c88030f221fe4402803f1c5214cc4c88a910c7a14fc0088a8f012e155c61689b71519004601f8805152226442db811910061e4471485330aa601dc5328011151901de2db858d0ff2200c01f87870f0a01da2dbc8030f2220143fc8a9b007e38a429987950c3e2a442db8a9303cb17340f28a648c3f201451b45b7864e200c3c88805007e14cc0858a91152625d4616896d0b6d01de7d780f700ee37f227cc5530b1a28e451f898100210796184853f1cca347c30f8bb111c219645da88b3007100462e6801111c230b45da88fd12da1efc22b84f880230c242e6861f0a7e37ac0088975059607944b58971176a23fc6ee84570b963ad20f2c10d06122fe40d181c506b2097c444884905ca07947c9833907ba038a0e2c8fd0389025e04b853f185e0c24177861f0b1e2eec332865902b20b945bd81a304bd187e29f8b3b116a218c20b88e111f625ac68f81c48017002c42d46058a7e29aa2abc8ef12be25b42d0859f1be6155a1b5c2d502f9072e36581ca82733ecc3ed411182160ddc1b54037806e0442028c037027100160288004817300dc02880b88bcb01444bc45c180a23b822dcc05110c112be01b8051095d16d601b805111bd04f601b813c838300dc02881c08967014401b84b288cf014401b846684af00dc12b459d80a200dc4b7458f806e1f7a0d4c03700a206a2004c03700a20022199c051066513e601b84f88a5f00dc028852e809700dc028804a8adf00dc0288fb88aaf01442da449980a200dc24c403380a200ca00bc03700a2005a09fc051027d1546028923e848b014412240a580a202922a2c0511a95149601b8bc88a030144745400f806e003a1dac0370769137e0288ffe85e300dc17844b780a200dc6f644ad80a200dc39e442d80a200dc86b4103806e0144081442980a22c4a1f4c05120f90ebe0289078875700dc2a243a9806e350a1cac03712a50e3e0288e62871700dc766437d806e3a421b6c03700a238d21b4c0511e110d8e01b80511de90cde01b8d1a864b00dc6a242ff806e0144786400b806e002a17ac03710210b9601b881485ab00dc58c42c1806e014457d425f806e014441d423180a200dc4484225806e014440c407f806e014403f421f80a2205a10ec0511065016e028805a84370144417420180a22c6a0bec05118f1056601b8e4a82a70144710413b80a200dc3a44127806e014425b410780a22d12068c051168100fe401803e819301ec1b6408b9726480403dc325152500fe01f80c90e6600fc3c189130116032401f8783105a0894027821f045201ec06387870f0a11f42b3856b01a2032c3d381071c0a03ec08a41078f0a40744028de281a3031c01f847d01921e0c4168225043e08a43c8815d118d022e064803f0f0620b410f807b018e1e1404590cf08fa02f406840c980f600fc063878520e2032404590cf08fe1814068c7a50ae1032603d80c720e21e1406490cf0f4a041a064c0c720e21e143d2856c81171e143c18edb0d3d01ee01f80c70f0e1e143c1871d135a01ec83881f912162714263806f011603e4110812702a6138c3bb408b818e00fc3c2871d0f0601ec838890b138a131c0fc89ad043601bc3c8822b118e42840aa88810f5501ee01f871d135a1e443c3822504520ae410f82c3162e2d24463403f818e1e443c387850f0601ec0ac8753093a00fc391808b138a4774382921d13e22d340fb82bb056e032402781930fba0d3c64e80d1010d032636e87a704e1022e03d8159106e1cfc3fc87910a661e1c3c286fb0116056c1e683cb081206e41e785bf0b8e40a488a8ad715561f3c67180c8811701ec0ac86fb1dd2133c01f87550e7e1fe406387910a661e144f88b0112d62ed43d2856d0ae6171c0458805107d022e06387870f06021c10e820104920e3c045403f80f6056441b873f0ff2031c3c885330f0e41c493084c71dd21bec09d806f0852193c07a90e10c1627c401f8df314ce0b7c4b6415980f6031c3c2878302b205f4838825f138a16f437f82310582357212fc78300f605f486d80c70f0a3ba43d289f282fb1e1c3c287830e4626ac3808f19056e1e8c3bc4159818e1e1c3c2878304be34644e390db02aa170c2d48189027501ee3fc80c70aa61e443c38e5d00f62b3c5518ac90c722b2c36180c902b224442e08efa80f71fe43c885330c2601ec56b8aab23062b7467486c307d2425c1b186ae80f7014401b87910a66184c72e80c70f0e1e14094807b0d7e1f541268805240225b44b58907185a2ed416a817d13b60e6417287bb0f7a27c42e385df0bba0f3c54a856d08be3ba434589c50406009c158809118f21f6c0fb827105fe0a7c0ee923f1792393a16fcce1185a12140648a4085ab16340bec17d14721b0c520417d8c26149203dc1290f2214cc3098e5d018e1e1c3c2817d05aa2014900896d12d62e4c17a8bb500f6117c3dd87bd0b8e0f3c454856d0b1a0b7c5bc42d58f22) (ReplayFast.packedGroup 6 0x42c6e18899110a21346168243082e051c092896d07b630440114247801e2a3c36e87ed100607940f98549064e0924123839b04ce15b2124c30915262a340078a8f0dba0e6451b8533064e24044c88a950cb21b0c3a486a9092a00143a6889912b223e420b8f9107521efa123c00f151e1524184880315262a3436e8399146e14cc19389011322004423e874908ea12540028dc3030a22644ac88f904862a5c20b87bf0dea0ea20f2c00f151e200c36e87ed0a660e6451b8a93064e1e5430781e483eb0a6c6d28bef11b907ae0078a8e837f1874900419d85321d9a007c803001d0526123824905d20bac70c400f8fda003a063c2f104b5003e2a980c7033a25c447f896d11b225ac29c800f03d617642ae86d70bb214cc5da87bb0c1e14e4459859f09b61efc15a85a102d61c2433b802908be05f401c8d7d0d3e215416481f50cda218c05383a5029206fc2da419d83d614cc3078539001e17640ce855d08be359c4029200815702ac0b48148833b14cc30785390bb2235446c88b112be1eec3df82b50b4205ac384859f09b612c43e987cf0346067439f86e30a12082c4f4400f962a07cc0f585330c1e14e42ec800f12da25ac46c8bb511661eec04f87bf0b3e168426d86e102d60ad43c18b2f132a087432c88ab10c6311c18483de801f07ac299860f0a7217643e987cf1be6102439f89f1001e235446c88b112be167c2d087bb08c2027a007c53303d6183c6f989f10f9e1cfc3e984090a7217643c8800f11de257c2cf85a10f7611863df84b102861c241e78d0e801f07ac2ec85330c1e1f3c3c886e11baa068c29c800f154a31b4509855d0582118446588e70976167c3ac88670e32258c15a87be801f375430781a30a722cbc4ca86591426003a3c8c9cf165e44aa3c1c9a50b81003e007825e8eef2e4c4588800818f031c0f947738306076a3afc157078d1d5618e88348e93201403d473d81ae037c1b547379f462444399c35b17f9160e62e838e87eb1b24025879c845f0e241174305860a2a8a003c5490be20fd40aa8f9f000e160a391c5ff1b1e17c414888dc8e1b1e242b8424b849607dc3aa870084af083c1848371066a25dc5f5871704ad1ba61f487be8db71b741cc46d38a4a05f21ccc011073227ba2c7c58f19851b3e83287d08d2719b4337878910ea1a4c07781510aea01741e34217844a085a34bc4dd06411a3e18d8fea80ef1dfc5b38c2b00ed19a62d085ab91662382259c28104fa12ca2b5c5df0c891536008831b0536255a277c58d07220af215bc2b70975134e550860d154512ae07b8d8f0f8e0c62203c0f10ae90c661c68e54858f021c2b842bd81ee12ac65080f085731e340a242b791960b02119c0f7071a089c1a6414f88fe053a105c66b0dfd081e3c48e1101e1073607a818e835b1cec5af40e98cda19bc074414f8e621a9a09dc20b07b630f2095c219010103ee7ee8212811305e41b4403f901e0222017c549011a056c103803f003a00bc09580fb063636240dc8c630eee17142e385f107d6116c418878f0572004411985b081f704ac01f801d02b6152407d85f111ea318c2a684c30632423439b87c881f704ac017803f003a081c0ad854901f6053c30581ad027625ac5da87e10a9a15b20d6c03f003a04ac0ad808d029e06e46c4878b01f6023c2a4858d035a23d42b38cda835b04ac01f808f0a9216ac6bb8575063201a481a414f82b604ac07d802f1232081c63185c71536027c4ac8b9300f604ee00692010a6503ee07d812b807e152451384cf0ce223d4838829323ba0b1c7e640fb801a2464103802f153224240ad819101f6182c88a8c630b8e319c04f40fb95362a644848b85153a24243e78a9714ca1e6c4a48bb51526264409d402f807e007448c815b083a2ca40a7802f0256073407d88050b2d04b656d837514e104ae20e815b005e318c2f78b6f0eee0adc0a7808f0a9217146bb83e5007e00740468d890f0e1e2c0dd843f018a04b40958572805f053c20e8b29007e00740ad8549035a00bc47a854d098615d42b68319211e2dbc03482b7206a04d421f402f829e10740ad891920e217bc5b782bd056e023c006875f100a00bc6f841ff9d1a351a0a7c41d007e056c2a484cf11ea3304838829316dd027e09487ba807f056c04f8c630be2246419087771f361074006880b02b6027c63185f10eee00341908f9b083a00fc149892d079e246420485c70a662a6c3df8959172601ec3e9409f807e0c842a481b9036e1a3c0a788f4807f0c840ad808f0a92027c0dc83cd123e07fc203803f0f1d101e2a48321011e027c0dc815b079a247c0ff878f001a1e4a12acae1194a2b52103c15b011e152412a8207080e0c842b58f9b079a1e0c838877711ea06dc0a784d3123e13bc0f8882c829f056c1e38f9b098e1eac0a7806e880f101c38e8b1703f20a4c838440788fa19b400e8255040e056c0468d890636101c18c8776880f00bc4fd4319803a02342a49071053e23d42ba8fcd098642340c4908f080d09560ad808d0a9200fc4e6825520e21ddc47a81b9063215d42b584c3099e01bc14f81891f9915ae4e68185123d0c662a4847d030a433a12ac03f02b6152412a847d0642061485d8f9a84ab152401f89cd02b60c647cd878b063627ec36d82cd0d4a0b1c12a43198a9206e436b8318840f15240dc815b0eee)) (q (ReplayFast.packedGroup 6 0xa4c6c741f384120b920eac30f05c901060208a90827b375416040c78db22d72020c367027a29ac0208a7f00062524192404183e60ea4561813d14d62af44ce87f5158e0c944a4894f128e2ed448a8b931bba284c0208abf1f2237542ce404187522af43fa8ac7088e18640f983f9155e0c944a38b931542284c09e8a6b12922ed46ee895111fe253c48a887307362b0c4ce8fbd058211dc3e88409018e295436c8041158200f437a820080830104335871d09ae11f423f832105da05440ea40c785821b1c11e813b018e1aec10084a3008e177419b864a88ef04f4535830903e62b0c1d4873f0f9a1d048d98ac114aa19ac38e83030db211d637f8f190ef1111e1d487f5064a251c5c98aa1158e2af4509813d14d625245da8ddd12a223fc5858beb073626740d18e7b09760c24160847704010fe623a81f315860ea455e813d14d60e6c3cd8949173a17645da83f90aa626743df83db0bfa111a23ac1f315860e6c1d48abd0f3625245da8b9d0bb21eec2728cc2888f2e7445a855f0cca198c39e43f986561efa09ec7f5027908b61f1831b069e0d2c1c3822c827b2b1c3ff8ac503e62b0c1cd879b128e30ac5858b93064e0ea455e8e2912b6310c2238a7f251228f409e847486cf1ffc562431d8bba1c446a340e595221fd40f98ac307521aa4562839b0f36251c5c9804115822af450f8ac68083010429e81f315862b141cd879b158a010435883f9157e0c740728a7e863b251c5858949073607cc56180410d621024435831114d646cc1b3831d0442295450189ea87f3251c5858949073607cc56180410d62102432c83f914fe21ac535831d062224fc1b38a5513d6086450143f980821ac4072c41f1521010635884090ce60ea455e81f31586267456380e50536010456283251292253c4a38bb5122a2e4c3e88b2b17ae1cfc30c8cb50e020594384871d0f7a2afc360859d056212fa192c39b0649010656386b108120ea4020894717260fe478287d287f307cc00e80e50ce61e4c438404181ca07cc56184d907f2010466b8abe80830fe4358867303e62b0c39286ab0e461f245358d5b008113660f98ac3101e1e5c55f86bf0e4a213a072c6b108122b1c53f80e5157e136456287ff085513660f98ac30d820ea455e899d073613643cc86190c2e25244a78947176a24545c98f4d0af11ac61d48abd03e62b0c4ce86b1157e1b043548ac507361e644a4894f128e2ed448a8b930d662b1c50986d114d61b5c53f88a71ba63d342ce46d785361a3c54846d183e62b0c360839b0f32251c5c983a9157a284c4a7891512922ed44ce8f910006377453f859d0c322caa358c6b30d611aae39286aa8d671fd454846b18ce600740f98ac301ca29fc14d8da50f560f3c0bf872705da0a14036847f080e384c26b8a6b04061afc61e46ab8e460884729847f0da1039656380e5158a1aa63ff8a9081cb07cc561839b17420e6c0f98ac30ce6000c53580e50f32251c585871d184a005452a4579976a1566453859c81cb07cc56186bf01c906ce6d287ab036605fc00c453d8fd62a421fcc1f315860dec1bc8375152228f452a8a6b07f2086411744079fba11fc3528221068e101a28fc4950a1308c44c184b689b307cc4b38ac285db406c28c41b985da06e428f801281370c247f8407185320a4c04d80130982136403844bb83e62bfc561441b883615e204bc0970f3911d651e89eb1b9a32ea230c7150401111e0f98ac307361e6c5ed87b7133a2af4283824887bf03c45df827287370e6c1d4c80915210e6e0f98ac307360de452a439b83e60e6c1b78ac30f6e0ea4557850707be2afc113837b152228f4074844712922e745da87bf0f760f3c38490d5145e1a92223c22703e62b0c3cb86bf131d0f7e0f98ac307be1b3455043df83e60ea45578ac30f2e25245da8b9d17ca1edc283839b06de1efc1e78d810aba158c06689c30ab10ea60f98abd07362b0c550837b152228f41199289157e29fc17e89471726310c3fa8ac6874b1964016859c87370e6c53543a38d0e0cbc3de439b83e60dd4561439982ea137a1b8c66505c90c960f9879b15850bae55f800d15b10ba63cd894716220b1e118832302f909ce07882c683f300bc0fc832102ba0f3476c82990025001e2f88007064214f2133cbdb03ca071204cc94911662ed42e68db104e6026212bc73b126d001e2f880070f8a07e2124c8fd12be25b46b286430f761efc19284e107d1091e5da88b3189503a607490c481e703cc0748b5883cb254447f8947172625920cbc771087d031e09d823d018d051e22385710ae613dc3038181167100f62ee803c827b1acc70e40238fda200c2998a8d001e2a3c01184950e92163451b8485146e264419388e9185a226c4b68c110f9e2404184844d1b860bbc35880d10a8635d2011c7ed0046293c546899110062a4c3db8533027a07cc31e860f028e1b8429f89b714520e8c47088e5185a065c5da88b3122a23f422b87bf007234941d4414790062a4c30789ca827b008c5468a4f0d96003c5478549024b200c299805713e2293c0078a8f064e04f40a38a9504ae0f6c092414780221b5c423413d8a66200c3a486aa824b0dc432c813c80472a340078a8f1322200c549832700221b743f683990a6628dc480830903ca07cc2a482470b8e17742ef85710e92033424a8005090a) (ReplayFast.packedGroup 6 0x1cfc29986331c5206043e4818f186606f441b81c90f9e04544b841818ace061c34b81bb0a3a1eca092c01104ea001c00e80ef0ce21c1401580690ae217e40c3812502f71d4431981bb106d0496020801d02021d4439f812482a31d8c3da41258f5214ca077c32119de21c205cc78b0642114c8ee402f8dfe2bcc26289f300dd007600e80b907860c843c58011000e38640158299052603c401786ff15e61314265806f0f6627cc2c4858d018a1fb431981bb030e060c2ba402f805e03bc24e402f803a0a6407787b30dee1c2440280b907860edc190831b0f1600440038e1900560a4c0788cfb09ba11e403787f9186605442fc8567030e0494062802f0375049607880110db6013c4a187d5036e1f940928a6482a305440e381cc82a3010400880c502a2200c2b887ed030605ea0a8c5890ad21d240c781bd0af2258c08ac8ff17e22a4a077c0ef100a02e4190831b003a0a4c0038e1901e2045422885751b1e102a08ac01d0dee201400880071c3200ac62a88030fda14cc02087090c6614842bc852312c623fc63f8a9281df1fe400e86f7100a02e400880071c3200ac61987090f160104705818b030603bc40187ed0ede18cc29040ef8022122c28d85130fca07f42998dcb1b8215e205dc56d13ee13ec27686fe817300440038e19003a00ac14c80f11b0a255c61086fd01de0f1c0a880b904e615b42b8901909e202ec02187f917de1fc421e81ef0a4206ec3d940b98ff2162461987490022001c70c801d005601044ab8d8502a219fc077865701e202e40658af10b761fc429981150b12042c27c8a32822b162461987490302010205cc58918661d2400880071c320074015804112ae36140a8867f01de195c05380f11842040408a81b703221f9405c8b03030306c42e681ab14d902e6299853f0b0206341f088e511d20c4c1ae8353082a24544298c8b152a2a3436180b882a3001c07783c7079e004470c80f11b0a007401580410526171c6c785f9186605440c080cb0202138c3f285330bfa1efa0d8c53318661d240208007160606ac4c4860511c6155a0d5c309031b14fc7d085808303007414c81510f6600440038e1900560a4c6c780ef078e17e40788d8515e202ec2dd87f1087a05ee31981ba82a300440038e19003a00ac1498d8f01de0f1c0c6806f0bf2255c37e80f11b0a023c0a88af10b761fc431981b882a303c420380ca81df007400880071c32255c37e8d8500560a64149815102ae01bc009817b0bf213cc077417b8022001c70c895701e2361405e801d05260544037829902ae004c37e802b0e1a15d42c484f101df010c290802f8fda18ca015c299052600bc85090710026145c76c866707862f3a00ec0071c32004400e802b0f163354190402b9b0a05741e6401d800e3864008801d0056361405e83cc805700ac00e80071c3203c43c5831b06421c1c229856d0b1a40d479d82da805700740038de102f603bc583802a81df386460a87011fba4234847878b0ce202f42dd401d81de00740bdc4fb09da1c0a00ec00701de378400e40ef800e386407880110aea2144411401d80de3464003806f1c3203c43c5866b21360074015c8030c0d00764118574800f201400383c100220efc6c280ef01e2057405e8151036200ac4828703003a134464984ed0ae903be0088007077e36141e082750ce6152434e806b0a321d84008827501de107c2a48533000e1a741df841b030205ec07285350ce636141e0814316aa0814258851103fa38a42d388b312d62caa077c0070782004413a8549077e361433981b1005620a400ec7ed2281001e0088007035603bc13a829b0546007446e882b08361fe45f7401d81de0a8c00e83e71209007607782a316421c241e78409003a1fb46198749187214ca00ec0ef000e0a6c339801d0fde45043b0882880bb0a6c02e828481df1fe407781ab081730cc0118a6481df102c21a80ee8817106c0088d850ce2132c1de87530e0d03be20f80070ff6107420d80f100220c840c2887107960a4c37e86f901de032c20381150b1a201c24189f6880f03c408a858d104219fa077c0ef00de06e40f7c8070c6506e629690f48357004418d8d8503560f8c8a582a3017e2bc20d5c00700821fe46198011081206e43c4853501e2153415183cf1fba0fb4348873f216e00ac0d584270a661f444b6896b19c22ed445981ef050a345c20384b109d207f43a4859f0b9a0c120fec5890ca907be3188c328373004418d8d8504ea348c69f8af1019606d40dc802b03de0a4c1d98bec83df20c438190691fb900ae3ad802a83731bf44188fdd09da13ac2ba40078022152413a80070a92106c20584cd0bde41c42e2908f052606e41e5878b03dd001e017800d08124504217802b000e318c401802f0979001e00685330022152413a80071866171c2f390711ce607f41e787bf12b22e4c3a487d285af0b5c34541f58ca607d233fc0f10b1a1ce2325c521002517f64af8c2d131515e66d88a9284bb09744be453d8bfa493219dc56d15de15d2071c0e3067513664f88a868977386418d8d950e3a101c37f807117a9128e10088d0812b19cc04a44939af21b642494477a02e24ba223c5270d2a2f82143c77b0cfe279a058c28701610fe607b917a81cb039407843a98f920f3c781439b8cda22da192c7c306490d9e3e48325982a))))) (q (q (q (ReplayFast.packedGroup 6 0x34b2027c0f1010e09cc8df8572801b14fc7bc4009800e1fa45038009001a1b8405f87f5152a2a6c31e804f000e1b0432c8991001a01043e58cad061232bc6a3879907ba0f6c38a8949129e251c0be821b116a24545858931075609046d58bfd0a1a375c3a740bb8d9a11bc69c404f817e1fd43f98009152a013c006804107422a6c31e86c1132201ec5e0880f12922f6c8578d650175039e251864281871b043eb40bf8fe619f2027c7f5009d02ee38a83e8809f0024027409782be1d3a027c00d008229e454a83110d822a3432c853f166612540274071892a025a027c8b50e6d00be0039099153100263f9814d0fea00bc08c87e901de0a643a8871d012a050433586ff09620034020804f084e0ecc1de8aeb0026132c3ec88710a6a03c4283879b12922e74459859f129638dc5ba8008809f001c0a687f5005e03bc3a8871d012a19ac37f80710176135c35286d9009e0b345ea83431fba0fb41a384ed1f8212ec2c840bb829a1fd401780ef0ea21c7404a866b0dfe01c40a0800d0806324c275832105da145c85885a501ce1e140658ae90f3604044a38c2b02820034020853f1c62030c269402f8fd2050433587510e3a1bfc258800d00821f2c01786350a0e38344a488b300f6167a017c007005e1e1c3c280ef0ea21c740a680950cd61bfc03887e9001a165c3ec80bb078e051c2758fdc805f001c3a8871d029a02543358d19017e03c42cb802f030902fe3a8866b0e3a1bfc0a687e901de02540388299001a180c0a887e5084e0ecc1de801303b2308426584c1017e063c17641518fd2003428387cb0c6a050433587510e3a1bfc25880410c16145c2cf8c9311de1d9426b414d8cd61d4438e86ff01de3c6415f87f50d7e1d44335871d0dfe050425887e9029a003402087971292251c4598c2b1fa60034020853f241617346358aa2829b0034020860d152505162e68a92828319ac3a8871d0dfe1fa40038aa90962003402085b70a7e31ac2d58131800e0034020853f0b6e2b84711859e81df1c7443e40c988be40da05cc3210ebd017638080710dfd00460038ae1222a15fc668880e800f2014003400f892a14fc6ba40078ff230cc0088533001e200c00389f10e9229940778dc88023003c546849501922992007c7f9186607ac0078391100600440a089ef0b1a03dc11b804f04d2058c098805d06a203c439d88130301003e003800f0172013446d8a8d092a2a5c54a87ed0d8614cc31786ae822f003402040b99006003c00389f1017200343a484391282122447040b990061d2405c400f8fda14cc4018749001e045c2b2896c822f001c7004115985a092205cc533000e18bc49c89ff017103961a08b4a801f200c00380110722003c072814113de163407b84ef0fce013c134816306a203c45e8892081cb1fe408a400f800e14cc072811713b601043078e0112da30b43fc800e826303dc0b184ab01e237f2007c0e50a66276c020860f00220e44619870f001e163429e41178ff230cc0078117151d049637884b30ddd04560f58c3281df000c4b540e590062a4a064c00d008214fc401800713e21fe4619807b000636b2062c6171ac102e600389f106222cb47568e66804725b40e08af6800f2014003802318a9001e401880514ca03245498007152e26443fc8c330e920e84020863d0a7e2a344db8a1711c22ed445990af0b421c440b386e8814707c425c40798262028a02ec14500f100de01b821a8057347c51b4007900a001a00ed0af12d5001e3fc8c33001e001c5474019951e17245494007800e007439f802b0a6a152407280f11b4a1eac0bf8143018a00643fd87e7160e14cc7828d17117612c47a1896a80330314003802b01e21eac2a48da502860f3c0728535003a30cc3a4801901721fc429980ef00ba345a077c70917e62caa02ec5330e921cfc25880ef0b4d0066003802b01e236943d5817f120a001c01580f1018a1d242a480e50f56050c29a8d170962169c4778c2d003216344a04019800e00ac07887ab0a92345c6d2817f0032023c649805d003a00442bb834502a10316003802b01e21eac2a48da502fe00640d3805d036616243fc8655100e02e47ee84f509d2345a05cc7ab1b4a05fc0fa402b803a004413a80b90056055c41b402b8172001c0088d850ce20f0c062870508a600ac6f08f38805702e40088d85078619c4062870508a61314258827500560c6c0a188030676010400e873f0b8e181c3f385331c52168c077cf7b0f9d0316482801d0172053441b40b9803a1d840088007003a03bc6c28275018a045405c85730aea05ec2c48124817311e405c806e824b00440158d85003a159c30384c5024906062b8857308f2181a08ac01104ea001c00e80ef005601040628d8506360c1c3388441206a163440181810e92060c14986fb00de135423c86970ada2c942e3875109161cfc00881150a6614fc61987950f9e25b44b58cff1a0230b443188b3056a2a542c385a10cbe2ec4086816b06d5060e33883c90e0a2d84229856c805700ac58b41818a9605ee3e38d8f05260f2208ac763072d03160088007003a03bc3388275022a062c07a818303f20314401817a824b1a5c28e849c822b0044003801d01de045422986fb1bc215d208ac01d0ea20044003801d01de19c4092858d018a162413a8705005601046c283b705ce) (q (ReplayFast.packedGroup 6 0x4b40b2810117621c2412684310836136400183d513764304452896b1872257c0cf827d05060a043e88bd7111208c416086ed108a21a44318215071602dc0714431839e0c0c384843f10120f3c0e08c3885f71fd40e441cd923a0bb2048c70903921cbc43a87310e3a1fd404881cd101205ea0e6c1c906ea06564048a6c81232c9c09681c703920c0c0ca82fb06ea29d40e481cf164e0244047836f096625ac5da87bb0f7a32ac2e383cf03fa073421f8431215e0552259cbf918861024531908f087d12ae4c490490d8e34344a4894f128e25445da8839122a2e4c47f803d0f7a367c62e8dd505560d8a0cac36f0282055c18483730202073c0ca833108e31024207843f211e1362198c63f03821f4c61c896b079e0cc41ea8bb508e213643dd814702aa171c0e641958c1e06543d7449782d60bb4245c34106a607aa244c9471726183c2e6826688f70ccc0f5437f82aa01020f7c32706fe07ba205c2fb02820dcc08043b588360f1a1a3c15d07790c5e30e91b4831b0c5c1da416b868a0d1c037413782a21b2c09b41319012059a073c4d91442103c0b181b31c8101ae0b3880900d5003e0e0800f02a101ae0e0818d1442045c29f818d1442059c3f5815702c61c44389806b022e05ec0ab85cd0cc22ec4412878112b223e443288670f7e26dc09885a102d612d407343cd8b3e25fc32242b386960d3c1138182844b05ec5d881c10c9d0636035818d02c60acc0a341b1844a06c44668bf485670704737418d831a02fc0b1816708160acc26c800702ae0f3401d81410883000c81e43cd830249e436581508567102c0ab8167031a02fc035817b02c6001c0e08a1f12da2254159928918be04040c083c3847a1932159ca1f12d62ed44b68ce1176205046ee8e650c3e091429288eb051e36ac36a849504822f72147ca1f12da338433082b302a109fe3378d7e83a719b423e869e822b1b641138c25088e1a9a035c16703660454183818d017e1c2418481411f160f8c1c483b9110e074c035828f0fd61f24228827f08a50a3e1848141031a02fc08a8f8b04520e241f183070696317c0f087090772074c443847b0d3e060414781470efe1df40bd816302ae17643fa8a210dd60f0a147c1b3022a4a241848140822b1dfc183818d017e05ec384810103660c240a083e3022a11042e3828f079a125c22943cd8e12063405f81b30612050408a844107fa0a3c1838ccf079a1c240c680bf03660c240a0811508820a3c2e383e302021dfc0bd806d09ee0b8424b8932851f0edc1d9806f045233ac14787e30736021a220c115031a02fc0d9830902820f8c18a831302020c1c0bd816317621c2460681570916045c1738a21038212242ef861f05aa110425583c700820ef428b841a895705540ae866f0442384c1478cea89130c243bf817b17621222245c309028206cc3848c0d02ae04043bf817b0b9a122c5d784978382050c3348d1e891706cc18481410e1230340ab817b0b9a04043bf8bb11442183c244cd2704910f0e35f8d62822b051c0bd8309028206cc38483c3181a055c2ec83e302021dfc1838489028e05ec18481410e1230340ab85d9022a0402244c489069e07042298ccd028619a2244c14702f6055c2ec81410efe2ec406680fd0abe2ebc46c8a210907183c12443c38786119e3ff81568787171c0a381010f6e0f0c08ac11714420c240bd8bb10382045466644539062084c0514451811a028c142427f82c20daa11fc65b04fe082411f883c887307ac8988040886b3a746bb91a90779063633b818d08171ffc0b343f587ea2992203c6610e862e22201c6c700e1091e2e78539048d0fd61fa81411a1a299a1fac809022e002453883f50ffe29d21faca6d1312027404c43e1a03a004a04cc53f1292026438890ae852b1b8414a4001861a000203bc77d00ed046e309811a835312540d4405d812a0172034c06917650f362cc86068037166400d41618b3205821e1c5990c050f062cc84d0877f166431940418b8601021dec5bf008105760ae8040876f17bc02043b38be601021d5c5f700810e7e2d9804082ab0554020415b82b601021cbc5f100810e46261804086d717d4020435d8c5a01021a9c62900810d1e2f68040868b17a402043438bce01021a0c4cd00810cee26780408667131c02042ed8a9e0102173c54900810a5633b829480030004199409b86ea026a171c37907e90b6e78a8466859b1edc4a242c98f161a4a15fce0f02ad07e60fc8d04855b0e0c62c428b8d8212fa012c0250e790a162bd892c84eb183c164426d805215ba013c0270aa109a60368de684ab1e5c0ab40d38cd6034a129c31b055908de145817a84472c340a84205a3c202fa0fecb09028d07ee6aa84d883f3385451041f5974a2ec20f8c973176107be715818083d716f402041d98b8a0102003c007225904b6003812c8393001c48441c7800e16a20e0c0070b6d06e600382548143001c05041b7800e48d20d9c00704a506c600385e48357001c11141a7800e3cca0c8c00705c5063e00381fa831b001c6f4418b800e278a0c3c00704d906160038cf48307001c1cf4181800e29720bdc0071599059e0038a9882c7001c56d415f800e202a0abc00715c105460038aa8829b001c2cb4147800e2ada0a0c00714e504060038a4481df001c3c940bf800e2b5204bc497012e) (ReplayFast.packedGroup 6 0x17ec0a6804f0bf60e5c1df8d8f0c0209bc0ed83fd00c2044c215801b037509be33888371c162434265828d002509463f4825084bb109c0b04251821a0ff46c783970bf6171c0b381fd04a203dc11f8e8d0f4225244a388b317260974317897d15be2b645458a610a7e0c7a12ec269055e050c204897d182e2b42128c10d0bf60ff41cb816703fa1e6c4a78947122a30ac128860d0a7e2502128c6390609043677587e90ffa0cfc0b387c90e12043456c8aad15be196c36689871966117c101825c821b0cfc3e4873501f209443848167021a424415c82031d1a39746598a94821b0cfc3e487350e12059c0fe818b08be3ba4138879b04de251c5c98275021a4802128c14d04a109d63178bad0c7249ba137c37f0c1e09ba138c675159109be5c2920084bb062c848873484a302842b884551ba106de6c28af1069d018638f87230f8e363c18d8595030a01840db4243906e41ca11fc3fb063107f60fe87e9153907f601781c7057210ec1b781fd067e059c111c7cb040b18bc03d8a95151a1b3488341fd87de3d5a0f9c42502cd071e8438166824f183c6a94125828e14e4370806b1762210c4319013124a23bc20986f1024a174409341c58db21162026c04d04dd04be39d9095010d04b63c586730ce21892071c78d212a03c2022c3330e0900763aa834b01e2286c39d400f82aa085465a815c801b003c08b8b27008a003439f8151025a038c0e0801c801b01140a8812d01c607040078117164e0034003801d892a365c6168ce1025e1612006c0e3001e045c02281c90ffe055c0a8812d038205ec5938141176200342058119038e0dbc24a81f30d7e1b6410281fd038a23f44af896d1aca3e4400e8bf8838b30b467087330b0904b60e381c504461b64096422381c6003c08b804502a21dec0e08b270e7e1f3c4b68c2d18d504b60e4800d038e038c18187791e32195c37f86610259071632c8204825f0d6c35e400f808a072423381c9008a050420581190fea2c9c00780e302f6173430e853f1762071461682cb025e25ac4b88bb5116609d485788ff1bba115c01c87151d6907164b6861d02f617346ea81c4801f01140e48141061220240074215867619c437f420b882a1d3412186ce83fb328c1288ca683db09040f641f386061de41818f190ed21c0c0fb8271041625a20e7c78b0ce205741e541bd8526477420d839f16dd067e1a0841a832f36ac35b86b5048614ba0cac34100d2345c24b410d8c1607aa022c04506ea0fd453b810d025a2c3c3cb894f128e24545c9819f22a104360e3837507ea29dc20581c9101229b408c824d021a081436c8797129e251c6248b93142637547de8231104e012426b822308be2dda086c37507ea29dc086840b03922024536898902321ffc3cb8a751292253c4a3895117b62ed40498915172623fc6948dd5032a065a0cfc3570fa1065e3dd828b0bbe0ac41b1419594da04643dc809d0389043e37f8d19066601ba086c10d040a043c1ba898907ea29dc0e482230e961ffc53a819505fa25244a78947176a24545c987bd0f7e375438b85df0b3904360e386d90816043400681d3038e09fc07580f1008a043c39f837507ea29dc0e4836f06061de440487ff0a4629b453a87971292251c4a88bb5172623fc3df85c70aea11fc04e8d9d0965043e02280e306ea1e5c4a38b9307ea29dc57b8a6c821b0dd40868a750ffe0722086c1fd06ea038c53681c707ea29dc0e48303001a17643df895f12b2258c5ed8b9311fe1e5c35f809d01231f3c17b8642808b1b1c111400d839200341ba8195001a071c1ba83f514ee072420587ff14ea2624048820504461b343848119049a0bf44a4894709122f945da8b930f761ef46518cab0b8e177c0fe82e70046117c0228905025a2b9c1588c4309bd011607a857480471a14346865f0562009a00ec415082e0d8a006c0e302f600340e481c708161ffc0ab836f01220c0c0a8814106122ec410287090fea1dac59381c1003a04b40d3802310c6241c46185410a861a2c101832f041209e461c82f5008a105420b84a905810076384836f0e4224140e78471066200745fc40e390120722006c1c9101202440e487ff02ae0504184870902f6038c08b80090b9a069c00640e3964e0724048814102f60544102846d0ffe055c5d881c101c623f447d88f9185a2ed45c989c91f2237745fc81a304020d6416084910b09038e0e08b270392102c0488141061205ec0a8820508c611b43ff815717621c2407181bd039e15ac3248905094a04b40d380231116218c483821b0a8607cc34340e38392102c04882050ffe05041b7815102ae05ec1848b270382067c071846308da2ec43848119032e102461c8bf904ba25341ed83dd12da0cc4087810d043605f448285b905ca04b477b823f0461038e384836f0942127c63f8649037a065c2048bf9066225ac48281a701c5067e0e08b2706de07240e3840b01220504181817b02a2081423687ff02ae2ec43848119079e10f43de8c3908e2257c4ac896306b2105420b8721120e30b45c988ff0b0a04b42508d830e52177c1b140e397ca2ed41d1409184461c74096809106f60dd40e4819507ea29dc3978a7510ea059438484aa816f21d40e783e7032d02460488677038e07241b7814106120dcc08082fb164e0c0c39788750e621c740ab81cf08e2))) (q (ReplayFast.packedGroup 6 0x2e4c12782e8851b30ac5858b930a6e0c8c2d6824f0402026c16042878b6a2522142c00b157204a4559815b1bf2294c6c38c5114f90a0e085898a824b04940b142819dbe09b213cce5d117104960038661024909d63ba88ee84d339741628af480171ffc0054251927a2b2a0dec47d089101a633581bd068201a2106c43705f108168828e5e83bf14e42e48776838f345451f40cb9c0a032a069c6c7153d031e3ab8371116900960128339015719e414340438f36252472e8e4e8037198413a400b8fd2002a00cc5c90c1e14e44a4894712a207945ce88b3172623fc00f855d0b3e068c7bf8445056d002e0b38a9d0086003406387fd003626445478a930032299429c860f1d7e1e6c1848e5f1292079445a80ab0cca198c005404382ce2a7413480c70ffa006c0218a8f1526006453c8539038e0fbc18d8949101a251a021c0c7041a09a43fe83a10602034c35f8043220d031e00d820d03be094410287fd14f2031c0c942058cd61c7c0698db5066646ac72984210409077e0ef816684a3083438f8279041a1c7c007908d05460bb4128828117b20a640e7915e850342341e48293040a1f22128c71f001e423412881d905260cec59b42178a1e085a13cc36b0666090c68b82ec84a309441de8205875601ba0efca9d0ffa006c10281c9047e1e6c4a38b93161609e43178fcf151e2a4c54a8a6514f219641b281df1ba6284c1d7427980361ff410281c90f36251c5c9823f041a2a3c5498a9514ca0c2413c8415082e1964360879b128e2e4c4a48a1300ce48ec1c582c084f31c7c3e887d30e7e182c10a809500420eac1b5806f021e423414981ce840b08343fe82050e3e003c1f78c0d10620eac1b5901a803f175c00f420d841a059a055c539173a02aa0e3c72f0f3638341b781c9038e34cc44384f70389083654b8661153a09e43fe820c84fb1e6c364910d129d083603d92010a6e08344b6896b116a0d5440e427980362a3a134c269153909d64a488b5129e24544a380770cf613f42c140ab9166157c0558f7484e336a45654269952a09a40f987fd1526006c5478991128e09be5c98dd500a102ce1d780b284d3184c3fe8a9284a30dac23d423f83ea26220eac30f04da323c34441bb8a7217446b941898d8229ba0b7d1930f35056e55a865b156504d60ad835d077904ce30e8e5e824f2f945ce88b5191e2d92028c53700a1015e1ae801280570a6c05c402185da0d1a00dc1670ffa2a4c5468021022e006c0e4879e80431ff400d8a9d00562a4c0e4879b128e2e4c010860f1c0100860158a790ffa2a7400d8a6503921e6c4a38b9312922fac02b830b00420e5c39786d90f920f3c19a82031902103c7df402b951a1ff4010872f15262a7400d81c90d8e34344a38b930056049c5d688f70e7e102454b8e1906ce19ac846847f092500ae3fe8021152634344a38b93129e2454363872f153a006c532899103920e5c173802b0f922a5c7df908d14261ec46d48b5305b2069423f825f091e03d41d4410d9a762a9a07ac30d03a900863f4802080c30824031402b872e1c7c3e482432119008600d87fd0056008454e816700c20b9a010ca9d02ce00ac17387fd1e0a03c400d81c90f36251c5c98b2b14ca2a5454686cd06120084599406183921194021c60f152500ae54e802b0036010c0b381c90f36251c5c9861d1c01010e0308043153901861cb802b0ffa006c38f87c9079e36340c483ff1af60aec161823f0aea15b40668439029a0cec099813501d619cc58f876304f2064c7a984d914c6072464d404382ce1ff4015839700c2053400d81c90f36251c5c980430aea3ba47f281ea8087006c3fe81c9072e01842b480f50e6a38041cb809d24b60c2c1d4402b808600ac54e8167072e363c1f8801b03922e146de897d0e7e1024192402b953a059c02183971b1e0a9c2e387fd003600ac08c81c9170a25f46de87cd05ba1e6c4a888ff14ca2a5c5468a93021a07d43a381e50b961914160816f040104360e48b8512fa36f43e6879b12a223fc5328a8d04a207d454981e50b9619140b885b880871ff400d810d0e3e1f2484683f302ce090c1df81c90f36251c615804315a226dc556404383921e6c4a38b93048625f46de84090e7e38641348321037615c42ba814d1dd213c441182990776010c065852107c106ee70c80eb037509a633884c50dfd06ee0a687731e7640d47b9856d03763ba427888230532010c325424386660104007c00f02b620da086c167153a090c086857508be006c0e4879b12922f945328a97152a196c54686cd0d1237d438487c9079e09441968592821b006c0e480cd04d203d408683cf04a109a63fe801b048600ae0e4802a8487006c0e4879b128e090c2ba8ee903d6182c90142438ffa090c08683cf003603340e482518f3625245f58ccb14c9090e0aa81130aea15b407a814c831306240bf85751dd2010211fcee920321c120fec73f170a49ba0edc3091665006e3f4801a80572a4c3cd8cd10055006e00d83ef0c5e059c0fe87fd0f36251c5c98a9317f22a72030c2e700c215c2089c0411d3a0ef2086c7350f9101861738439086a15b200dc7e9021a363c12883fd0bfe18041cb816703fa006c07b823f1d1a018431787a1128e2e4c4be8a9c80c30c6c84d829304d20a148a081610782090a00dc10d04a2363c396872307fa) (q (ReplayFast.packedGroup 6 0xce0058157028213641ea8bb10066018c3de81910ca2257c0678211120e0b6a031c71708c100ce1ea830b0bbe036428a4001800200cc0048e5d0e560b14599811680b3002c56b8db1159100ce0008a95058a00040198ad90f32251c6158d3d154900ce019800114de0094162800b06862b5c56c87991292253c0018915150644f401cc2e7001e00440cf80408067000454a800b00022b2456b8ad914de269401291050f36256c4a4894722561d045da88b300062e4c54187d31656102407880110a7e00e2008c19d001e423c5b783c705260c84037833b07660102002c60f018d0006000811703ca0fd2000c00b0066009400886c10cb21e644a48be5176a309c0ea8063013a2b446ee81db02fa000431586870f7a082406e4001843a24d40be821b0d821e644a38c2b129e24544a48beb0cb2154c370809700b214940028000812f22d45bf809701e9076e38a85dd1a8d0276360879912922f94613809c833b0edc3908242813b1b043cc894f122a251c5c989490cb22f945da81d516160c24030826c80c7004436080330f3225245f28c2712a223fc4a38b93129e24545ed8a770d821964016809314da2f945da81d5013a35941d2805b0332018c7634011801600cc53a800b15ca1b043cc894f122a251c5c988f10cb200b46158b0b129226c400885410a862dec068819b93a6362a008c659116a3e3c187800b15ca26c4008824f071d00ce01983f50012397408b82c503b500ce019802510121b043cc894917ca309c54e86c10f32251c5c989490c7e154c0cd82e706862994001849914f22a5c09a800f077a0104305835306761f4c00983210339066e3608799128e2e4c4a789150cb200b44a48be5176a0754585819b14c9079666b89470cb201220cdcb350335075638b87bd05621a1a061c6c10f32251c5c9894f122a252406183d9169d030e5da88a70d821964016859d081e269a024c53f127500ce0058a750066002c572800b0cb21b043cc89471726253c48a802d11e23124126863f19d22aac20080630a1230ac58582651c3900ce59e803303aa113c4a48e8d17ca309c012880901262ed47c8863f0aa6293c107833d0cb2012402c80c283ab3a343cc8a4b131206a453341c9862a0c4c1c740338016196452f8e8d089e0afc4a4894f17ca2fac48a81d5001629d452f85030896139437081c9136200ca0e4c00b1362072474b850083ab002c32c8ae52306206a0e4c3d31d41063e4a4800314f1054e104867901bb0ca429288b480670c2401940c792a223fc4a38b9312922ed46d885cd0e12024205cc0b9002502ee58086f10556137a04dc60f1ac9019e0bc8687052e0ac41b440438a72031a012c025028e02fc0a88153008600945108147031e0504005815702f6176403385370b1d019e005815702f617640e08cbc804b002c0128a6915662ae454f82fd1292000c53e81c9004a29a4559804315622a7c142800915762a3c0058ab914d20bf44a48bb51f2237744cc8ca30402220c10d800314fa254447f89471726253c4398beb17ca1b3408e8a53137a09641678993008e0d8c07a81e5066a1ee46784025801a002c0218025134a2b5c8808ac914de2a943cd8949128e25445ce8bb5141e2e4c58588ff013e1efc3dd86e100120f6c2e08ad908d6405c0f28ebd0ac6037404d8336804b010c05d8025022e002429c806704d106ee0058a9a83131e6c093c94700a3002c5678ae5172637544d8911500a102ee00583f514ea26245368a7714ce17643cd8a230d9a11bc05d8949128e25440f287170e2a32bc3bf8b9d17262c2c47f85631d7a05d41008ff10581019e08b800900ce002c29c8acf15ba1b0466b85c912922f945ce8f8f0e5206ec140855c80cf1e6c4a4877d0efe1b0403340258086049c3cd8949173a2ed45f5818903aa3e4483d877b0cbe00920eac18900861e6c4a48beb0542002c5678ae50f36251c88a826e804b197403a80248313010c184812794da1e6c0058a7507ea046c53b4043808602fc0a3814102a2063c1848153001a049a0a9c00b02ae045c00485390b9e01ac6324127801618fc5d88157144214dc3618659024e1a640c488251cee3d9446089110bc2240c38b80d715f22d94104815281bf0f742f180df0a2906261ee85e301be2232033cbe5173a2ed403388b51f22320c0ea4043808629a45598dbf03122aec004800d050907260e4811d03dd0626005863f133229a455c8049153d054e02d817d11a60b542958463091e129a024c6c10f2e253c48a8947172634a40168949176a3e446248495018615042a18bfd0efe018c2ce8231096e054c030882707020122031c6271256441a02cc5410a860162030c3dd195e05dc5a3405980b605f445e82d508e60182021c059001a045c00483f50a72010a02cc05904c1003e0aa8905001d01660c482c500b21e5c32c82c512922f946138063001a019a02cc00b058a18fc4d88aab0c1219643cb8cb91292253c107820904222f945ce812718921dfc257837d00b2209c46784ad0b3605e463b804884db1964016819b95fe1672031c79712922ed47c88be5160a39d40be837d24760c3c1368c4d00c506265378a770312066a143c2870f2d066e0058a75131241343cb8c2f1292253c4a38b9d176a24545c98c2b1e4e093c2ce871703360a2a15bc3cf05a50abe3cd89471856) (ReplayFast.packedGroup 6 0x176204873f0071010e021896d12d6236473685b48087183c2ec87cf01221cfc12388fa800705ec0ab85d90282000436c84d9030e0c2c1ea800313be257c4b0851512d6080c49280d71ba6284c60e8163000e198447b89971d6610440d84011800a000433b8011157638b456889b504c229dc77e879b1d7e2a2c4a4894712a22a745ce8bb51072283c58588ff04d21efc15a83cf0656012456f86610c3e091449e88ad11920df4021853b04820d9402f81a1083201f43a286de80931b842e084e109ca190c2ae860b0a6a14e4012401180222a4c0028011007b2a3c0dd803382361e6a008c005002204743cd8949173a2f1c0198a6d1e6218ec3cd894718562e4c1278949176a320c5f58fbd03ae13241744033800a1e6c4a38b930022047418180010db200f408d8032807b1e6c4a48b9d178e254447f894718562e4c5da86e10e3a006401e825903ca2fe40d1835f027d00f600785d90f7e02441e7860b05460bb40124039801e1eac38086ff021e085414c834107ce02e2012c00f03b20cec1a083210769004600280110f36009401c8a69023605a201cc79b128e30ac5c9830b00e6096407a8c711745009653e811b018d00465368f3100e62a02002c00502ce001400081410022064c26c818102f628840e0802502c6001c1474025830219ac38e802512da05446168ce1136e1b2c7a880390e7e0ecc08740258e3a19ac3e7805d0fa500460b3824d02f628845d881570cee00941d081c10092058c0358007143e19844b6896b19c22ed441c8ddd007a1bd400886f1040221dc48d8f99012e2f7424a86d4809303bc02440119bba00f4008402586061b640bd815709b2000c4b58a1f15ee058c39f8024800b057c002879b00c229844da81a91559018600281930f3601844d08aa30352295a030c0010f3601c44a38b9300c201fc824895a80ff1e6c4a38b93129e2454509807f024207d46ea83951c4901fe50f8a5a80c31c7403082e70072067403483b300dd01c64c68a4d035229ea031cd6303210186307871d0cd62eb43e7805d9656102439f8d1900ba08ac1cd8e1306420f9c1e34005800a057a024c6d90e3a018c0e98320806709646d48190800b000436c8303000a29dc536895b0e7e4124012c66b0049001618180010db2001471682590f36253c4a38c49172636a43e781910e7e1c7426b877908be148c06e826f0d8e129a012c71d08e9001618180010db2009407781f50f36012423f847d0642018c0388005006621d4173806080c71b6438e8c2104fe03c2024c79b128e07d4000802506061b6426b80710066355c03182e70812053402482c90ada19b41db800480e31e6c4a38b0b129e24540fa8ad115be2ab433086c7092a01c41848c5d080e1ae42a185410482151408382f505fe3642031c3930db2135c3cd894703ea03bc01283030066355c1738409139a02dc0e9800501d60edc2ba406182aa0182002c321211e0c0c36c827f014e00140ae83cb04260f1c0fb820d053d00164a38b93129e2454002863904e208dc5658aa30c4619840cb40618766044a02dc3b3076e01ba024c79b12922fac5da80010d3e1a8c38482030f76171c05080cd181d00ce3cd80050c72245a012c6d900e626345458a7b004a135c22f925b01490096184898d15022a2c5428a7b01fe19843638d0d1aa60314030831d1292251c30c8bb51726040c008c6f502f900060128809000205ec0ab8011022e17340a0800900d6069c0dc4011802200960008166802300cc0008141004a0704510817b017e055c5d885530cb21b0c008806b02c6001c50f8cfd12da25ac2ee85df120e2ed441c800b1f222d440be805b02a622f42d740118092136432c81c1144205ec0ab8bb10aa6066438b87150d02018c4b6896b111222545da8ddd043e212c18488b5067214d429f85eb0ac20042031c7d30812018c1ee85df0eb90126510807f02ad00ce00081c1144205ec05f80250282055c5d885530cb200cc1d080490332058c0038a1f0f5e25ac1738bb5013906660cc895917261f4c595840901e200442e681b98a7e2cfa0ccc7bb1b62171c01c40498cb201ac0cc895917261f4c595840901e20124008419982ae1c5438b870b074219645d88ddd02fa21dc184820b051206644b6896b10c6149410481ec8333284c5bd823080c71c5438b817d1426068c595823101e206640088a2900c500ce0a0815709b200cc3a084408207040c6e2823080ff000c44984410d5a39c2031c0630c1e173438a87171426068c251807f058223e4323400b801606e2137c00b19d109b6005829484d3002c29442658016176a130c00b0de5097e0058ef084b3002c88a42558016455a10dc00b230508460058254841f002c8a341ef801647da0f2c00b193d067e00589b08323002c56e415f8016057a0abc00b02ad05a60058a74827b002c52340f580162ae206ec00b155503660058ad6819f002c52f40c780162a2204ec7af111619646518d6d1bba171c10e820110fe025c30586170c3207ac16084b116862d4416c871b1245025e6d4909712d63e64644407f9726018c09e4033801619640a0815717621364185800307aa24444b5802d11e2374c12f807f0582212443f8033012e1ef40c8865112be25647b78863113e33640b485ea812f0f54185871700c637742ef89590a2a24a444f81691dc9)))) (q (q (ReplayFast.packedGroup 6 0x5432c86c10f3225244a7894717ca2ed448a8b93184e07540028a79001a0e947a58a8e800b000400a86c10f32251c5c98659129e24540168d2912922f945da81d5184e25445ef8093114201f4061800505ce0224385800d05820e9443c83d9195e171c0bb816d02e62a4c93b8a370246041404d877f0afa492c1d681e717f9026e61588a10cb222d44cf81e9071e0e9c35a87cd0afd01f653c8015802a031c71680d90cb21b0418887991292251c24388b480ef0c44085879d1292253c4a388b5122a2c2c61585430a822cc464c8f87081a0904068838f0d6a38743a18216802b005456c8a831012081200ac099002a26d454586590d820c443cc907b1292251c49f8abb17ca2ed445088b5161629840ea85350a8614fc2a0819b04821494172886910f6411c5b18ae70e1204a438a80a102fa0f3c3df816d2495005600a86590d821e644a4894f128e2f945ce8bb5114224545c98c2703aa34a4016809b229a01f453e4015802a202404c879b128e2f6c5c98dbd12fa1f3488181f10b9a092200ac01505ce0d0c32c86c10f3225244a7894717ca2ed445089151726309c0ea802d00ee026e006859d07b202943df4077800249dc51a91d718562c2c53d80b5090a125424687cd00ee151200ac00105ce00541c3809b0f36251c5c98b0112922ed4453894f122a0b9c07786c103e21d040538005159502be04c8065073200c2044c6c10f3225245f28659176a07544a38d470f7a41d41ec808908d205f42aa818c802b3a34227894917ca309c4a38b0b129e24545da80af002a2b441758a6103f2196418881db1e9a353440d8b2d0402143421640159d1a113c4a48be5184e251c5858b93129e2454058801514b102c65da88a7000a005452b40af80023a34227894917ca309c4a888ff17be251c5c9894f122a2a2c5268a8115063fbc105823d1a9a076c6ea8a13121e1674118873f02ca177c4678905195e08541e7817102ea1cec53c9133146a0ab405740a78dc21e644a48be5184e251c5858b9311422ed40538ac90eda284c6e983111ce2399c20782c104823c8c42b88790161029e0008553014e0f3c1ec812d0f1e0c1c3cc8949176a229c4a38b0b1726253c48a844d0749029e3cc8949176a229c4a38b93129e24544508caf0f7a139c0028369014b05b46c9409b94f226345458a811506196436087991292253c4a38bdb17ca2ed448a8b9303aa00b46ea859d02ca177c657809f079e241404d80a180020e1c09680a10f0e16c41d88333169902860008387025a0c0c3c786370e76092c19d8b4d045e013204ec5cd09050266193800080ff0f94462407d9e4e0aba039cdb1205e2ac200cc29302d5004e09a848b0025003631384130fa500060068000802334f45514005976a3d346e983a4800301f4000816680072a34527804904d5000603f807d00060fd400480010f36001408b8073032100163cd8949176a045c33b80190af22cd4389823f000a0c2404c85470022094204cc3091d0e0b5429f84fc812f1734558409181ba1b1c599406393522a9c6b5806314b501fe3f9800280fb1fd4001407392920c241e84019959626a42e6860d0a7e1e6c4a48bdb176a22cc8578d6508ae167c26d85c08023183404c40038032000c0088a9d00be2a32034ca610d922ab4031c1a90f39011e00b804704760b4435d403d807a048430e810c80c3037402fc6c7187634f2019c79b128e2c2c93e40038006006600881668007000c59e80031b3200cc0088019151e0e7454b40198006000400c8011006606ec547879b00be25245da8c83173a2f1c4a3871d032a19ac505801306ba003c36c81cd077a05ac153828c80bf1e6c4a48bb519062e745e38947149e0a34364813a807b00f446b405d94a609f455a40398cd61c740078195083600e43d5883705da04d41a2806902d500660018019026100ce008816700222a740088003000200643cd8947172600cc1a182e701de48044e6860b12ba0ef40de802080931b2401ec6c714a100ce1a182e7026a19ac38e883701de0854438401980221e6c532818f037500464048002800b187c0be85d30f75000e00080050006064c00881411442059c0a3817b02ae01840bd81570bb213645d88677003225b44b5897111b22ed450788ff19561efc1e783db0091006626c871d0cd605ec0ab85d90cee284c1848dd501be0064112805d15ed006629c860f0f9e068c39f86ff09620f342cf8275066d00460088a9d00222a4c002803d0023000c00280010cee004455d8e2d15a226d41308a7714c2456c3cd86c9160a25244a789511a8e32bc5ce8873122a23fc15a83cf0656012456f831d127a337430f820106fa0db444182388023000c0028011003229b479889a114ae1b243cc8949129e251c5da891517262c2c641914f1f7a2bfc09d8277058d00660028003002200043cd894f122a00cc12a8169019e1b24031879b033e1b84335871d00320c248d9840900721cfc1714033800a000c019801080870484518401194d203d44cc8ab114a61b243cc8949129e251c4a88bb510e62e4c58588ff1bba284c1318fbd15fe04ec02f823102fa0bc442e85dd04b6351c80b811f0385000e00280111442059c0a3817b02ae05040008003008601860358007186d010e181817b02ae17645d886d90cee19ac38e83090086070411281590f9e) (q (ReplayFast.packedGroup 6 0x106000831b0b2a003c022816b00270bb40208013066603ea02ac01100fa2a7402a8443000a0e843cb894917ca2ed40394055800a01142218050808b0004007804480a300043cb894717260014007831b05da0144418821317aa10245ec842f0fa207640da873f00a901f6000838d0022001418d82b91f5a0f3c7ee819d02520186221808280ab1bf419d86f7013a043a022c29b054619cc7ee872100890146000879712922ed400283cf1fba2f0416687210b8e090a008c7f500020154716800500220c6c1f1836100a2025c0304055800200441c4800506360f8c1a580cd06c24a2408c804900a220243cb894917b62e7403e8031133101460008011000a0f8c18d83610712221c1a583b900da0d240f082ed01de1e3a019cb9d176a02ba008c03300a2004404b4051800200149448809023a1fd400880d901ba049c17e40118002001440487f525120464162879712922f6c00840338002001494487f50066036406e8055128e202402880f48067000400280330fea4a2408c8e8d0f3a25245ed880900232ed45ce8be5000a0e84039801118a601f61438089157501ce04c8129013e0b343419101086605e43d6865b03aa329c26f4033800200149448119101204743fa8093000a047412682c50f3625245ce807300660042039c0990f3625245da8be5059a04a404f8a232202178c2f081af00450046000800507c6003c58182a30552102417691070c160092002c005014e00bc00280a7210e00040398233000a0dbc11380e9014e004408b86d9184a06ec5ac8aed0e1222bc22f83cf00fa173c3e0895f11b23bba03ec0a7151d01ce0538005210e029c22181bb002200240398001014e06ec094807d152e110c07b82b90b1642b42b885730632171c22f83cf0f82257c4838df5152901f605381bb0022045c2bc807d12bd01ce0538072816334e40148286802b00543cb40a78fea0042052c00101063e0465940a194a60e0c51d409d8c2a000204bc379019d02262da8071156101ee067838302790046000800506de0044843802f0c5e2a740dd807b0112074436c8c1f044e03a47cb8aed1ab22d64079835116ae1c2422a817f079e097c61c861d0225022600081bb153a00bc8438053057208cc07b858b0e7649dc85682c50ae6171c18c845f079e14148148a97233225ea03dc001000a06ec54e862f005e421c1b7807b1c02441c4b586bf176a022416290f1044e03a420240898002001401790870466088a03ecbdb03e501ce0398c4e80b70dec09e4011802238b406e81ef10121b1c7168259220d015e69e8a9e807f0d4c02b40119012001401f8621002200fc05080051c3601243cb80970c4204640fd894717262c0439f80ef06de007400b809c803b000417380f7069a08a402d800100fa00741fb8088814300143108e1b06f2028201fc001049a00ec01f82c50f2e25244a78be5176a24540508aad184e2a2c5688ad9092a3d3418886590d7248ec0ea8ca704821b4a050c2c50f2e251c5c9894f122a312408c80a11592440c551830511e22dec287851e807f001401f837b146902864a38b931426254447f894911422ed45f28119058a309c0508f4d0eda374c19b847706c60c4414e40a1800a496c53d910706b23642008c0490f2e251c615801117b6122403883831309027630989471726099c3e785d912a9025e1bc8a56807f00fc1eb8949129e251c48a8b93012e0dec51f409786f6374c5da8f4d1302290450985588127062406c409180020e242c582bc80fb00042ba85710d3611f40d6407788121f4c91b407382522f9454b8a8d152a2a3c32d8c7280d3173c04b406380020bb410c86e6802b2edc0394005802a00140638311001206443308091022d005603480c100d2001400481170f9600543ce895117be322c0318a850cc2024a023c4950c36011a031ca970cc201da00ac069002a0014004809d00c6001408b866100fa2a3204ec001044e1b641c680e916b23e5c15b88ae8137432400040698002005401d804900d1011e084804680d3000400a803b000a002408b80630f3a19844a4809306223b02019cb75050d00561628005001200540948033000a045c1328d4680671e7400a803312922f94613800280671e7400280090252397400a803300d2045c3e5894917ca309c03b809394f601f629f840280ef01dc51b40698002162c15c900d0b8e351a019c005022e0b1409481451a8d00563fa8004801b075426f4005802a2a7400a862f001a0014019800114f22a3c1888539236639045278c1f152d00ce00080150c5e001453c83112366293c1198033146d003600a8a9d002a18bc0b780ef001a005400281fd002f000438e866b042a1bfc39d878f05da46ac170400d802a2a74000801500d20b9c1a19277000a1e6c4a38b93001a307c317926f132e03fc0198a42801b0054024879b128e2e4c4a78c490c7e29e43b68a4f146e2a344d1800d092a005a034c15f002b000400a89b5000a00ec0344015802a04cc00080050076012403e4089800221d435081d30f1619bc29382730aea1a545af407d800203bc3cc89471726001401d801516021cfc3a080630cd61c7410a86ff0e021cec199878f05da0b9c17082912356052c24040718132027200ac005002a1e64000803b00e1005600086c900762932002c0150376005454e8015152a) (ReplayFast.packedGroup 6 0xc5308a49008e2ab2015c09705ce067400780c501ee3d040684027800600040028e1b012e113c4a38c2b01de36140158837004e07fc3848095010e02dc086843700fd009e07780270b9a2024019402b80fa040c20e802a8067000c0e3861d15a1009e00280971b0a01f400182e7001e0114012810f0195000600080330082000c027802f022e3974126879d1292251c5f28bb50252027c0138926809f00240194041800a000c04b807d003203ec07e809a8067010472e8129006600041268003005e459c6a3894917ca2e745da87bd152a2a3c0bc855500ea0754659804f247501060198001008200a45474041800a00cc0008041008a014454e40338002001408e80631cba04a400283a10f2e020c4a48be5176a20e4613809f0bc617840194063800a000408e8797128e2e4c615806300531e5c4a48bb50b9e00a43dd4063800a000c00c807d00c6003c01280a90c1601da019c0eb03aa0aac56c8ad32256367a014c5390b9e00141d08797178234e44a482b500521394019400180ce045c0008085049a000c0478e5d005e459c6a38949128e2f945da8a95004f17542e9868703aa009c0f18fd6811f0024033c001010a09340478e5d0aa6000c01791671a8e25244a38be5176a309c3de8179152a0a5c0ea8687004e07740f180f1104a028c31f853f00cd028e001802f1cba2a54001814d0191023e00080e300dd0006002809700fa00640848081018202ec096808f0002045c07d841f02c2041404680a28003000c00c800500fa000404b8085021203cc05d812d011e03843cb8947185639740528a4105062b62070ce5d000a025c1db839103d6182c3cb80a5128e2b649048ad2811f001404b80f300fa006408480bb025a11e400080c10ce23614262845d01de045c07d8161011e1272064cd470f32171c4a480c90ad902160948009010902ee070810c810b000c04280bb005d038e3cb89471856038a042c0850f32251c61580bb01c7000c54e8283146d02ee094800501d20424040810d01de0392042c12900df0b9c0028003012e0104074819d001e0314079806f078e02ac1d989b2809f078c0134023876e0ecc06a806100dd005604b82e70f1d004633981ce8007000c3f98003022e004429f8f310c1a001404b8015009e033c00481910d92198411e88ed01b9004600187f3000a000c0088097002a013c843811702321e6c4a48b9d004600540028097009e012400880851342295c1358aa2810b000c08b80050012004404b8015009e421c3cd894911662ed42e687bf079e021409c8143182d026604c80ba8003038c000413988a6000209ac2e10001045608a80008267081c0004131838a0002097c1b7000104b6097800082570acc000412384ae0002042c08500010396072800080f301e40004121983e000208fc4470001046e1ef8000821f2bc4000410d845a0002084c12b0001041e2108000820b1a3c000403b80760002040c081000103b607680008207094c00040ff8a4e000207dcbaf0001021e043800081f3223c00040f790620002079c3b1000103860708000804f026401340eb8132137a074c5950001037e0c5800081af4a2400040d58fc60002068c1850001031e04c83e8818b3f7400040c39fbe0002060ce1f000102e631b8000816f26fc00040b598be0002058c841000102ae07c800081532c0c00040a781320e1204ec34f0001026e1a58000812f0c6c000409387d60002044c3ed000101f61f1800080c308a400040598442000202ac227000100661c38000802b000c3f98011037600440018009022e04a400a8001000600240948011000a045c18d8019210e37643cd83cf129202145da82031b62016452b82f3159500660008011000a0c6c1fc83cf00c100562218014801b03bc02a4003802206ec0448001000a0c6c006804f009200040018005063600340278011210e1e644a38b93003203bc0df807380020c6c3358149015224da001c001000a0c6c006804f002201cc049879712922e745fd800280ab015400040738002003400880050f2e251c077808b00ab01141768d3e809f00041c6822701d2026a01bc16b0025008e5fd807c801b00dc02780231d1a0154006801980e60044132400d80023a3400890870f3225245da8005001a0064657400d80222a547468011210e1e644a48be5000a171c0098129176a00343de404f800200440118e8d210e1e644a48bb517ca015400280f70b16025c000831b0b8e17e404f83eb08460a9414991130fb604e4027845b01a9025e000858b01ee004400292770aee03c422f8ee908aa374468b899a812700041a182e724ed00360068a968033027c1e7800f0032004e000831b001e01140094019803220c2044c01115390156008815e801b026432d87bb02f200141d08f15052e0032029d0871d1a2a3c029812914462a4a029c005008a0142011c023006f00440dd40238046015400884430232014c2e7803680a70004002831b00a60044547407d8b6a2a3a02ac0110886008c02a806900e7004408c8037151d0156000838d0022001418d8fad079e110c0a28bc0806f14e40584023802206ec02a801108860004002804102520c6c029863f049a0044041879712922f945da8683013e01cc54a80990bc2020c0bc80230aaa2c8c234855b01560ac401b923a80e71a0c559815b00cd))) (q (q (ReplayFast.packedGroup 6 0x2c63540078002059c000800f000a288401d8181000e00240b180010cc2051c29b823d02a21b2c24a85310d5e0d7c7d54009801200340024007800200240028a21001a001a007c0050046002600081670002003c0a385370012039a007c0011442002400380050076060426c81b3081e08f4646800106de0ddc00e810080130004004873f000a00ec0c084d9144205443658495047a341c58040098012001407780168013001438e866b05ce03bc05c812308fa0cec0839060800b00040b388090006207c0008009017e28840bd80050742025c03e800f028e077c46a89591956328c38b80ae801f0004001881f02f6035c0808d1f001730b403840099012207c0008003017e28840bd80050012051c2ec842900fa002c0078daf0151002e0008003012e058c0358007013e265c4b08409124a0f1413d8d9e80130004002817b017e288400481810d8a00440b18d6319c225b4000881f000602fc4af8ca3124619640b1806b000e027c00585df01310026000800505ce035c2a9807d012e02fc32c8a210032042404080f30136080c1db819d023604b40b1806b000e114403c80150162182c204841b0fa62d0c27f896d120e0b7c16b4005800213640bd80bf144200140c086c5047a070462181ab12da225467090250afa2ff2002c003103e00040d984d902f602fc510824d0382310c17781ab12da25ac2a18895176a328c4538f4d02fa087416a889d048239c4812810b014d000e0ab80018012000400280030d92033c05a81ba8007004c000850b0026006c0048003000a025c01080250a72173c0178e0d18d225240668bb50dca04aa012c0d30001008600480550036000435f8003000a00840e680f9004a0d1406280d5193a03b2012c0550006001404b8025013a03f40134025800a048402a80010d7e0314044873116b204c4336815d02250086001801b0012015400980010d7e001404b8e0d12922e745da8a8f00421efc1e7809d145e03b2010c01321de006e009800900020014012850a802700240008005016a0122004c2c50003006c0dd801b00060014009802f0012045c00080970f3a25245ce8021025603340188a8e8043004c00483cf0fe6004c08b806917810026004801b000a004c000802500521fcc001802f004100a600280010026000c0c18029022e025c09580d101560164015813904ba02f2015c117012e0f141e3829f017a02340b04021800200141e780c5195e11fc39885c70266037a004c0090025006e3fa8013802606ec0018013027a016c3ce89471856253c48a8e2d0002001405a820f05060032009c0130002006c001802e8037001400180b51c3500561db839103d5004e009801500422a7400d8798804300ac00a401b928e2e4c4a789151292264454b8fbf0cc21ec40168417016500560098a8f0036004c3cc894718562c2c4a789150002000c0028025030600a400a89b51492298456f8cdd047a0f0c24d8035039100560778799128e2e4c00080052402182c019861d0bf20b9c00a89cd0cda0082019c7990116251a014c06d00c2030a012c0550db204540a788750156035200dc013000200140908025151d004e3cc895117be251c6158b0b0002000c00280b50052154c0198013191600dc5308adf0c6a08f401a801a806f1e640008005016a00a4019800312a22f7c0098c8b128e2e4c4a78915129200dc6d486610f62265c01681a5016500de4a38c2b1616296c11e8ccd00961f340884033805200ae0028001001a000c3cc895117be322c4a48bb5173a00141d085cf0a7201941438d471dde036c27280c68053000400280b50f32251c615894f122a3124439802b0052004c0118d210066251c615894f122a00f2011c2e701de005408f80ff004615d2015c0030f3225445ef8001191600144a38c2b00562aec01b8ab100ae00e201bcbdb000a01c4006402b8002001405a802581de01ca009c94f122a000c5248043148500060018001027a004c07a80250012016c3ce89471856064408b8539033e26bc00d4025800206ec0008025032238b410d801301b2000c02d8cd71292253c5f289152022083c11a801906060134101826c804b001400080d900fa38b4001813d005600dc02d802519ad00de04b800f015a00da015c001002603d406c81270421004e00081bb0fea004c0008e2d0006037402d805e802700040dd80010026045c716821b01b2000c01580cf00f638e2015c00500fa000400981171c5a086c1738003012e006408480f301360edc043839103d6182c02d8d528027000c000813d001238b4009805b0f320096012894680270024002801300de0042013c097042600fc1de4013800a01bc0154001802600240948001000600140098e1b089e25245da87bd17ca309c4a78873022e07fc2ea85d30742009c0758a59047a1842014c0030142017455d4013802600040018e1b0f3a253c48a8279004f1e744a48be5184e2ed472e8129000200141d081ff0106075414b817901d50046173809700fa03bc00a812f1e820042009c0270026000c3cb8029128e28ec55d802598560a0a009c005001e0094009804702d50096012804115390096002804505da003c001800100fa0094054860b1c3610242279107128e29845248b0b047a0442023c093052603da020c0270002014a013c0050002009c071802a8067) (ReplayFast.packedGroup 2 0x288430e800503660492002c0030002001c510861d000a00240a385cf0a7219ac38e8151062e125447086411166117c2cf8107026a12c483040098002059c0008007000a288401d8009030204dc0b14009800200140038a210a7e002400081510242060404881cb020100260008003103e187429f815102f6)) (q (ReplayFast.packedGroup 1 0x59c0028009000e20240008003103e01f40a385cf0a72025c1d08a2102f6183c0ef88d512b223e400f8cab00ca19140b880c6800b000400484d9000e) (ReplayFast.packedGroup 0 0x40b387f50002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h51 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3306 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z840,Z3983,Z840,Z840⟩,Z1529,Z2374⟩,⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4082,Z1019,Z1019⟩,(R Z1741 u100 100),Z2554⟩,⟨⟨Z474,Z3763,Z474,Z474⟩,(R u120 Z1204 120),(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3903,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z880,Z4005,Z880,Z880⟩,Z1569,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3591,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),(R Z4104 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1802,(R Z2589 u122 122)⟩,⟨⟨Z538,Z3803,Z538,Z538⟩,(R u121 Z1260 121),Z2005,(R u120 Z2782 120)⟩,⟨⟨(R u7 Z703 7),Z3923,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R Z2299 u61 61),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4025,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1640,Z2437⟩,⟨⟨(R u65 Z405 65),Z3653,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4135,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1881,(R u51 Z2649 51)⟩,⟨⟨Z579,Z3839,Z579,Z579⟩,Z1303,(R u57 (R u43 Z2078 43) 57),(R u51 Z2817 51)⟩,⟨⟨Z752,Z3943,Z752,Z752⟩,Z1468,(R Z2326 u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3472,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z4047,Z986,Z986⟩,Z1695,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z442,Z3718,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1921 6),Z2700⟩,⟨⟨(R Z628 u69 69),Z3877,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1336 27),(R (R Z2141 u44 44) u58 58),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u1 Z798 1),Z3963,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1505 u32 32),Z2346,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u120 Z3310 120) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,(R Z3989 u32 32),Z854,Z854⟩,Z1534,Z2381⟩,⟨⟨(R u71 Z309 71),Z3566,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),Z4088,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1745 u100 100),(R Z2565 u58 58)⟩,⟨⟨(R u43 Z481 43),Z3780,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1974 7),Z2753⟩,⟨⟨(R u70 Z676 70),Z3907,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1413,Z2261,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4011,Z889,Z889⟩,(R Z1581 u91 91),Z2410⟩,⟨⟨(R u1 Z370 1),Z3602,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),(R Z4110 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1821 u44 44),(R u51 Z2597 51)⟩,⟨⟨(R Z553 u44 44),Z3811,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1274,(R Z2034 u56 56),Z2786⟩,⟨⟨(R u71 Z717 71),Z3929,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),Z2303,Z3086⟩⟩,⟨⟨⟨Z162,Z3415,Z162,Z162⟩,⟨(R (R Z949 u91 91) u115 115),Z4031,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u1 Z1655 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z412 65),Z3661,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z4140,Z1105,Z1105⟩,Z1889,(R u51 Z2656 51)⟩,⟨⟨(R Z601 u5 5),Z3859,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u121 Z2096 121),Z2821⟩,⟨⟨Z768,Z3947,Z768,Z768⟩,(R Z1478 u125 125),Z2330,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z4052,Z993,Z993⟩,Z1701,(R u57 Z2506 57)⟩,⟨⟨Z450,Z3724,Z450,Z450⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2707⟩,⟨⟨(R u6 Z638 6),Z3881,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1346 27) u59 59),Z2158,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u1 Z809 1),Z3969,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1511,Z2357,(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3993,Z863,Z863⟩,Z1549,(R u43 Z2387 43)⟩,⟨⟨(R u71 Z313 71),Z3572,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,(R Z4093 u32 32),Z1037,Z1037⟩,(R u43 Z1751 43),Z2571⟩,⟨⟨Z501,Z3786,Z501,Z501⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1988 71),Z2761⟩,⟨⟨Z686,(R Z3913 u32 32),Z686,Z686⟩,Z1417,(R (R Z2270 u100 100) u107 107),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z4015,Z896,Z896⟩,(R Z1586 u91 91),Z2424⟩,⟨⟨(R u1 Z379 1),Z3620,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4115,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1852,(R u51 Z2607 51)⟩,⟨⟨Z566,Z3818,Z566,Z566⟩,Z1281,(R u120 Z2051 120),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1455,Z2309,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3437,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z954,(R Z4036 u100 100),Z954,Z954⟩,(R u65 Z1670 65),(R u128 Z2471 128)⟩,⟨⟨Z425,Z3690,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4146,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),Z2663⟩,⟨⟨Z612,Z3863,Z612,Z612⟩,(R Z1321 u122 122),(R u121 Z2109 121),(R u120 Z2834 120)⟩,⟨⟨Z778,(R Z3953 u32 32),Z778,Z778⟩,Z1486,Z2336,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4058,Z999,Z999⟩,Z1710,(R u121 Z2531 121)⟩,⟨⟨Z457,Z3739,Z457,Z457⟩,(R (R Z1187 u32 32) u56 56),(R u70 Z1944 70),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3885,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1377 27),(R Z2166 u122 122),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2361,(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3999,Z873,Z873⟩,(R Z1558 u32 32),Z2392⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3578,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,(R Z4099 u32 32),Z1045,Z1045⟩,(R u51 (R u43 Z1763 43) 51),Z2580⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,(R u57 Z1235 57),(R u71 Z2000 71),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1421,Z2276,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z902 51),(R Z4020 u100 100),(R u51 Z902 51),(R u51 Z902 51)⟩,(R u128 Z1626 128),Z2432⟩,⟨⟨Z391,Z3633,Z391,Z391⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,(R Z1293 u58 58),(R u57 Z2070 57),Z2796⟩,⟨⟨(R u71 Z732 71),Z3939,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,Z2317,Z3178⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3445,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z975,Z4041,Z975,Z975⟩,(R u65 Z1684 65),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z433,Z3710,Z433,Z433⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),(R u120 Z2686 120)⟩,⟨⟨Z619,Z3873,Z619,Z619⟩,(R u27 Z1328 27),Z2126,(R u120 Z2841 120)⟩,⟨⟨Z790,Z3957,Z790,Z790⟩,Z1491,Z2341,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,(R Z4077 u32 32),Z1003,Z1003⟩,Z1724,Z2545⟩,⟨⟨Z466,Z3758,Z466,Z466⟩,(R u120 Z1196 120),(R u70 Z1950 70),Z2739⟩,⟨⟨(R u6 Z653 6),Z3899,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1384 27),(R u43 Z2181 43),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z832 65),Z3979,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1520,Z2366,(R u128 (R u120 Z3301 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u120 Z3307 120) 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z845,Z3984,Z845,Z845⟩,Z1530,Z2376⟩,⟨⟨(R u71 Z302 71),Z3546,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z4083,Z1022,Z1022⟩,(R Z1742 u100 100),Z2560⟩,⟨⟨(R u27 Z477 27),Z3775,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u120 Z1207 120),(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3904,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1395,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z4006,Z882,Z882⟩,Z1570,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3593,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),(R Z4105 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1806,(R Z2591 u122 122)⟩,⟨⟨(R Z550 u44 44),Z3805,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1261 121),Z2011,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z704 7),Z3924,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,(R Z2300 u61 61),(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3410,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4027,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u1 Z1644 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u65 Z408 65),Z3654,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4137,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,(R u51 Z2650 51)⟩,⟨⟨Z580,Z3840,Z580,Z580⟩,Z1306,(R u57 (R u43 Z2080 43) 57),(R u51 Z2818 51)⟩,⟨⟨(R Z760 u32 32),Z3944,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1471,(R Z2327 u125 125),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3479,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z4049,Z987,Z987⟩,Z1696,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z443,Z3719,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4166,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1923 6),Z2703⟩,⟨⟨(R Z631 u69 69),Z3878,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1339 27),(R (R Z2143 u44 44) u58 58),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u1 Z800 1),Z3964,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1508,Z2348,Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3313 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,(R Z3990 u32 32),Z856,Z856⟩,(R u27 Z1545 27),Z2382⟩,⟨⟨(R u71 Z310 71),Z3568,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4089,Z1032,Z1032⟩,Z1746,(R Z2566 u58 58)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3782,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 Z1223 57),(R u7 Z1976 7),Z2758⟩,⟨⟨(R u70 Z677 70),Z3908,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1414,Z2262,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z4012,Z892,Z892⟩,(R Z1582 u91 91),Z2411⟩,⟨⟨(R u1 Z373 1),Z3603,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),(R Z4111 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1823 u44 44),(R u51 Z2600 51)⟩,⟨⟨Z556,Z3813,Z556,Z556⟩,Z1275,(R Z2035 u56 56),Z2787⟩,⟨⟨(R u71 Z720 71),Z3930,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),Z2304,Z3087⟩⟩,⟨⟨⟨Z163,Z3417,Z163,Z163⟩,⟨(R (R Z950 u91 91) u115 115),Z4032,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u1 Z1656 1),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z417,Z3663,Z417,Z417⟩,⟨Z1110,Z4142,Z1110,Z1110⟩,Z1890,(R u51 Z2657 51)⟩,⟨⟨(R Z602 u5 5),Z3860,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u121 Z2098 121),(R u51 Z2823 51)⟩,⟨⟨Z769,Z3948,Z769,Z769⟩,(R Z1479 u125 125),Z2331,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3489,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4054,Z995,Z995⟩,Z1704,(R u121 Z2519 121)⟩,⟨⟨Z451,Z3733,Z451,Z451⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2712⟩,⟨⟨(R u6 Z641 6),Z3882,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1347 27) u59 59),Z2161,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u1 Z811 1),Z3970,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,Z2358,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3994,Z866,Z866⟩,Z1550,(R u43 Z2388 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3574,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,(R Z4094 u32 32),Z1039,Z1039⟩,(R u51 Z1752 51),Z2573⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3787,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1991 71),Z2762⟩,⟨⟨(R u7 Z688 7),(R Z3914 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1418,(R (R Z2271 u100 100) u107 107),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨Z897,Z4016,Z897,Z897⟩,Z1614,(R Z2429 u107 107)⟩,⟨⟨(R u1 Z382 1),Z3623,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1860,(R u51 Z2613 51)⟩,⟨⟨Z568,Z3823,Z568,Z568⟩,Z1286,(R Z2059 u100 100),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2311,Z3098⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3439,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z959,Z4037,Z959,Z959⟩,(R u65 Z1673 65),(R u128 Z2480 128)⟩,⟨⟨Z427,Z3696,Z427,Z427⟩,⟨(R u7 Z1122 7),Z4148,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2667⟩,⟨⟨Z613,Z3864,Z613,Z613⟩,(R u27 Z1323 27),Z2117,(R u120 Z2835 120)⟩,⟨⟨Z784,(R Z3954 u32 32),Z784,Z784⟩,Z1487,Z2337,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4060,Z1000,Z1000⟩,Z1715,(R u121 Z2532 121)⟩,⟨⟨Z459,Z3746,Z459,Z459⟩,Z1190,(R u70 Z1946 70),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3896,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1378 27),(R Z2167 u122 122),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u65 Z826 65),Z3976,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2362,(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4000,Z875,Z875⟩,Z1562,(R u43 Z2393 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3579,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,(R Z4100 u32 32),Z1048,Z1048⟩,(R (R (R Z1796 u100 100) u107 107) u115 115),Z2583⟩,⟨⟨Z528,Z3794,Z528,Z528⟩,(R u121 Z1249 121),(R u71 Z2002 71),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1422 u91 91),Z2280,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z905 51),Z4021,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1627,(R Z2433 u107 107)⟩,⟨⟨(R u65 Z396 65),Z3635,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z576,Z3833,Z576,Z576⟩,(R Z1294 u58 58),(R u57 Z2072 57),Z2797⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,Z1462,Z2320,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z4043,Z976,Z976⟩,(R u65 Z1685 65),(R u57 Z2493 57)⟩,⟨⟨Z434,Z3712,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1915 6),Z2688⟩,⟨⟨Z622,Z3874,Z622,Z622⟩,(R u27 Z1330 27),Z2135,Z2846⟩,⟨⟨Z791,Z3958,Z791,Z791⟩,Z1499,Z2342,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,(R Z4078 u100 100),Z1004,Z1004⟩,Z1725,Z2547⟩,⟨⟨Z468,Z3759,Z468,Z468⟩,(R u120 Z1198 120),(R u70 Z1951 70),Z2742⟩,⟨⟨(R u70 Z661 70),Z3900,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1385 27),(R u43 Z2183 43),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z834 65),Z3980,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1525,Z2367,(R u128 Z3303 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u120 Z3308 120) 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z3987,Z847,Z847⟩,Z1531,Z2378⟩,⟨⟨(R u71 Z303 71),Z3563,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1743 u100 100),(R Z2562 u58 58)⟩,⟨⟨(R u43 Z478 43),Z3776,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1210,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3905,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1401 u32 32),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z4009,Z884,Z884⟩,Z1575,(R u43 Z2399 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3596,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4106 u100 100),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1811,(R Z2592 u122 122)⟩,⟨⟨(R Z551 u44 44),Z3806,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1263 u91 91),Z2016,Z2784⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,(R Z2301 u61 61),(R u128 Z3084 128)⟩⟩,⟨⟨⟨Z141,Z3412,Z141,Z141⟩,⟨Z925,Z4029,Z925,Z925⟩,(R u1 Z1647 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z409 65),Z3656,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z4138,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1884,(R u51 Z2651 51)⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,Z1307,(R u57 Z2081 57),(R u51 Z2819 51)⟩,⟨⟨(R Z763 u32 32),Z3945,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1476 u125 125),(R Z2328 u125 125),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3481,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,(R Z4050 u32 32),Z990,Z990⟩,Z1698,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z446,Z3721,Z446,Z446⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1924 6),Z2704⟩,⟨⟨Z633,Z3879,Z633,Z633⟩,(R (R u27 Z1344 27) u59 59),Z2150,(R u120 Z2891 120)⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1509,Z2351,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,(R Z3991 u100 100),Z858,Z858⟩,(R u27 Z1546 27),(R u43 Z2383 43)⟩,⟨⟨(R u71 Z311 71),Z3569,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,(R (R Z4090 u32 32) u100 100),Z1034,Z1034⟩,(R u43 Z1748 43),(R Z2567 u58 58)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3783,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1225 57),(R u7 Z1977 7),Z2759⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,Z2265,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z4013,Z894,Z894⟩,(R Z1583 u91 91),Z2412⟩,⟨⟨(R u1 Z376 1),Z3606,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),(R Z4112 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1824 u44 44),(R u51 Z2601 51)⟩,⟨⟨Z563,Z3816,Z563,Z563⟩,Z1277,(R u120 Z2040 120),Z2788⟩,⟨⟨(R u71 Z721 71),Z3933,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),Z2306,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3432,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z951,Z4034,Z951,Z951⟩,(R u1 Z1659 1),(R u128 Z2464 128)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4144,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,Z2661⟩,⟨⟨Z609,Z3861,Z609,Z609⟩,(R Z1319 u122 122),(R u121 Z2100 121),(R u51 Z2824 51)⟩,⟨⟨Z771,Z3951,Z771,Z771⟩,(R Z1480 u125 125),Z2332,Z3231⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z997,Z4055,Z997,Z997⟩,Z1705,(R u121 Z2522 121)⟩,⟨⟨Z453,Z3735,Z453,Z453⟩,(R u71 Z1156 71),(R u70 Z1940 70),Z2713⟩,⟨⟨(R u6 Z642 6),Z3883,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1348 27) u59 59),(R Z2164 u122 122),(R u120 Z2898 120)⟩,⟨⟨Z814,Z3973,Z814,Z814⟩,Z1513,Z2359,(R u128 (R u120 Z3295 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3997,Z868,Z868⟩,(R u27 Z1552 27),(R u43 Z2389 43)⟩,⟨⟨Z315,Z3575,Z315,Z315⟩,⟨Z1041,(R Z4095 u32 32),Z1041,Z1041⟩,(R u51 (R u43 Z1754 43) 51),Z2577⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3789,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1993 71),Z2770⟩,⟨⟨(R u7 Z691 7),(R Z3915 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1419,(R (R Z2273 u100 100) u107 107),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4018,Z898,Z898⟩,(R u128 Z1617 128),(R Z2430 u107 107)⟩,⟨⟨(R u1 Z383 1),Z3629,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4118,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z569,Z3824,Z569,Z569⟩,(R Z1291 u58 58),Z2064,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z729 71),Z3937,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,Z2313,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3441,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z965,Z4039,Z965,Z965⟩,(R u65 Z1675 65),Z2483⟩,⟨⟨Z428,Z3707,Z428,Z428⟩,⟨(R u7 Z1124 7),Z4150,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,(R Z2673 u56 56)⟩,⟨⟨Z616,Z3866,Z616,Z616⟩,(R u27 Z1325 27),Z2122,(R u120 Z2836 120)⟩,⟨⟨Z787,(R Z3955 u100 100),Z787,Z787⟩,Z1488,Z2339,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4061,Z1001,Z1001⟩,Z1716,(R Z2537 u115 115)⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,Z1191,(R u70 Z1947 70),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3897,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1379 27),(R Z2168 u122 122),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u65 Z828 65),Z3977,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1518,Z2363,(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4001,Z876,Z876⟩,Z1563,(R u43 Z2394 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3586,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4101 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R (R Z1797 u100 100) u107 107) u115 115),Z2586⟩,⟨⟨Z529,Z3795,Z529,Z529⟩,(R u121 Z1251 121),(R u71 Z2003 71),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1423 u91 91),Z2283,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4023,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u128 Z1629 128),(R Z2434 u107 107)⟩,⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4132,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1876 u5 5),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z577,Z3835,Z577,Z577⟩,(R Z1295 u58 58),(R u57 Z2074 57),Z2804⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1465,(R Z2323 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3469,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z4045,Z977,Z977⟩,Z1687,(R u57 Z2496 57)⟩,⟨⟨Z437,Z3713,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1918 6),(R u120 Z2691 120)⟩,⟨⟨Z625,Z3875,Z625,Z625⟩,(R u27 Z1333 27),(R (R Z2138 u44 44) u58 58),Z2847⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,Z1500,Z2343,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4079,Z1013,Z1013⟩,Z1727,Z2548⟩,⟨⟨Z469,Z3760,Z469,Z469⟩,Z1200,Z1952,Z2745⟩,⟨⟨(R u70 Z664 70),Z3901,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u43 Z2185 43),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z835 65),Z3981,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,Z2368,(R u128 (R u120 Z3304 120) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3309 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3988,Z849,Z849⟩,Z1533,Z2379⟩,⟨⟨(R u71 Z308 71),Z3564,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4087,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1744,(R Z2563 u58 58)⟩,⟨⟨(R u27 Z480 27),Z3778,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1216,(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3906,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1412,(R (R u43 Z2196 43) u59 59),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z4010,Z886,Z886⟩,Z1576,(R u43 Z2401 43)⟩,⟨⟨Z368,Z3598,Z368,Z368⟩,⟨Z1057,(R Z4108 u100 100),Z1057,Z1057⟩,(R Z1820 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R Z552 u44 44),Z3810,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1269,Z2022,Z2785⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1449,(R Z2302 u61 61),(R u128 Z3085 128)⟩⟩,⟨⟨⟨Z161,Z3413,Z161,Z161⟩,⟨(R (R Z948 u91 91) u115 115),Z4030,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u1 Z1649 1),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z411 65),Z3658,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4139,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1886,(R u51 Z2655 51)⟩,⟨⟨Z599,Z3858,Z599,Z599⟩,Z1312,(R u57 Z2083 57),Z2820⟩,⟨⟨Z766,Z3946,Z766,Z766⟩,(R Z1477 u125 125),Z2329,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3486,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,(R Z4051 u100 100),Z992,Z992⟩,Z1699,(R u57 Z2505 57)⟩,⟨⟨Z448,Z3722,Z448,Z448⟩,(R u71 Z1152 71),(R u6 Z1925 6),Z2706⟩,⟨⟨(R u6 Z635 6),Z3880,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1345 27) u59 59),Z2154,(R u120 Z2892 120)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2356,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,(R Z3992 u100 100),Z860,Z860⟩,(R u27 Z1547 27),Z2385⟩,⟨⟨(R u71 Z312 71),Z3570,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,(R Z4091 u32 32),Z1035,Z1035⟩,(R u51 Z1749 51),Z2570⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3784,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 Z1226 57),(R u7 Z1978 7),Z2760⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1416,Z2268,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z4014,Z895,Z895⟩,(R Z1585 u91 91),Z2422⟩,⟨⟨(R u1 Z377 1),Z3613,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4114,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1825 u44 44),(R u51 Z2606 51)⟩,⟨⟨Z564,Z3817,Z564,Z564⟩,Z1280,(R u120 Z2045 120),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z723 71),Z3934,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),Z2307,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3434,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z953,(R Z4035 u32 32),Z953,Z953⟩,Z1661,(R u128 Z2467 128)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4145,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,Z2662⟩,⟨⟨Z610,Z3862,Z610,Z610⟩,(R Z1320 u122 122),(R u121 Z2107 121),(R Z2830 u56 56)⟩,⟨⟨Z777,Z3952,Z777,Z777⟩,Z1481,Z2335,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3495,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4056,Z998,Z998⟩,Z1707,(R u121 Z2523 121)⟩,⟨⟨Z454,Z3737,Z454,Z454⟩,Z1158,(R u70 Z1941 70),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3884,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2165,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u65 Z821 65),Z3974,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2360,(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3998,Z872,Z872⟩,(R u27 Z1553 27),Z2390⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3577,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,(R Z4097 u32 32),Z1043,Z1043⟩,(R u51 (R u43 Z1760 43) 51),Z2579⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3791,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u57 Z1234 57),(R u71 Z1999 71),Z2771⟩,⟨⟨(R u7 Z694 7),(R Z3916 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1420,(R (R Z2274 u100 100) u107 107),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z900 27),(R Z4019 u32 32),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u128 Z1620 128),(R Z2431 u107 107)⟩,⟨⟨(R u1 Z386 1),Z3632,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1869,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z574,Z3825,Z574,Z574⟩,(R Z1292 u58 58),(R u57 (R u43 Z2067 43) 57),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z730 71),Z3938,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,Z2315,Z3158⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3443,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z4040,Z973,Z973⟩,(R u65 Z1676 65),Z2488⟩,⟨⟨Z431,Z3708,Z431,Z431⟩,⟨(R u7 Z1126 7),Z4151,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1909 6),(R u120 Z2684 120)⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,(R u27 Z1327 27),Z2124,(R u120 Z2840 120)⟩,⟨⟨Z789,(R Z3956 u100 100),Z789,Z789⟩,Z1490,Z2340,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3517,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z4062,Z1002,Z1002⟩,Z1718,Z2541⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,(R u120 Z1193 120),(R u70 Z1949 70),Z2736⟩,⟨⟨(R u6 Z651 6),Z3898,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1383 27),(R Z2169 u122 122),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z830 65),Z3978,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,Z2365,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z4002,Z878,Z878⟩,Z1564,(R u43 Z2395 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3589,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),(R Z4102 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,(R Z2588 u122 122)⟩,⟨⟨Z532,Z3801,Z532,Z532⟩,(R u121 Z1252 121),(R u71 Z2004 71),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u91 91),(R Z2297 u61 61),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z909 27),Z4024,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1634,Z2435⟩,⟨⟨(R u65 Z403 65),Z3652,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4133,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,Z2647⟩,⟨⟨Z578,Z3837,Z578,Z578⟩,Z1298,(R u57 (R u43 Z2076 43) 57),Z2806⟩,⟨⟨Z746,Z3942,Z746,Z746⟩,Z1466,(R Z2325 u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3470,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4046,Z981,Z981⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨Z440,Z3716,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4161,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1920 6),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R Z627 u69 69),Z3876,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1334 27),(R (R Z2140 u44 44) u58 58),(R Z2858 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1502 u32 32),Z2345,Z3255⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,Z4081,Z1017,Z1017⟩,Z1736,Z2551⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,(R u120 Z1202 120),Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3902,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z837 65),Z3982,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1528,Z2372,(R u128 (R u120 Z3305 120) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
