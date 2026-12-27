import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153052362061512880) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 12765561280206010400794)) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 14362001425) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 10268893331) (lf 3178801) (lf 10268893331) (lf 10268893331)) (node (lf 3959857203) (lf 119860189937736) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 85837127663781805736280084) (lf 3277151) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 1531274456545771540) (lf 68726792429613))) (node (node (node (lf 1089541) (lf 140754200232120) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 2031621) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 92369177608216) (lf 7315234859) (lf 7315234859)) (lf 1477224663142137864) (lf 1153043565163249872)) (node (node (lf 10330428896601853558792) (lf 3506491) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538930286643) (lf 125358687682646) (lf 33538930286643) (lf 33538930286643)) (lf 7449731143) (lf 1071983720075411622)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 990910679573102740) (lf 16980484269))) (node (node (node (lf 1368199) (lf 139104060407996) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 12483354682) (lf 11745419427) (lf 11745419427)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 14161240211) (lf 3473689) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443753096) (lf 106993846205060452603936802)) (node (node (lf 7969822186296669536392) (lf 3227975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447589) (lf 139653278580836) (lf 103916265447589) (lf 103916265447589)) (lf 14027448521) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 972895731106496662) (lf 16040943791))) (node (node (node (lf 1286277) (lf 17249067261) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 2031751) (lf 128105521160359) (lf 128105521160359)) (lf 8412670170696942895236) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3211559) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 128654940913716) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 1603340847750594596)) (node (node (lf 102815008776339) (lf 3473749) (lf 102815008776339) (lf 102815008776339)) (lf 104465954128022) (lf 6107586579) (lf 131407546245347)) (node (node (lf 3422904355) (lf 3506559) (lf 3422904355) (lf 3422904355)) (lf 139100905971869) (lf 136903762026697) (lf 17248936169)))) (node (node (node (node (lf 548899) (lf 679987) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 14227767301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1144019321196232862) (lf 121510733439131)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 15301640209) (lf 129204227498147) (lf 129204227498147)) (lf 127008023044291) (lf 14967087313)) (node (node (lf 14429659287) (lf 3195187) (lf 14429659287) (lf 14429659287)) (node (lf 3959840787) (lf 16644636744) (lf 3959840787) (lf 3959840787)) (lf 15906513101) (lf 1612345298024710182)) (node (node (lf 14832345243) (lf 3342691) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 119311307530437) (lf 16980484331))) (node (node (node (lf 565253) (lf 2072701) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 17046683653) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14161584323) (lf 68725718556749)) (node (node (lf 5570207763) (lf 3326223) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 116558433779736) (lf 7315234853) (lf 7315234853)) (lf 128107132035271) (lf 1153043564894748832)) (node (node (lf 101715094462613) (lf 3408193) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661834773) (lf 138552827412566) (lf 33538661834773) (lf 33538661834773)) (lf 14966989007) (lf 128108608659625)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 1540278906820018198) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 210015244632158) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 14228185172) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681079912863791333380) (lf 16980353229)) (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 15369789603)) (node (node (lf 50031738724379) (lf 3457353) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163571348) (lf 139653412798566) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432137) (lf 136904835670185)) (node (node (lf 10625473221738958618640) (lf 3375485) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094074909) (lf 119311441764553) (lf 17114718415))) (node (node (node (lf 1679517) (lf 2105599) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 10200743953) (lf 101716705222793) (lf 101716705222793)) (lf 47833655337027) (lf 14967070927)) (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 109963645616186) (lf 16040452263) (lf 16040452263)) (lf 1053962173398221003) (lf 130307766132963)) (node (node (lf 837756402579759250) (lf 3408215) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 14295916691) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 1089543) (lf 12013838499) (lf 12013838499)) (lf 1135011022429847708) (lf 14564270233) (lf 17248919785)))) (node (node (node (node (lf 1597573) (lf 1728691) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 4094042145) (lf 999920078253867210)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 15704342545) (lf 129205167055019) (lf 129205167055019)) (lf 8486466154191170060422) (lf 17248805081)) (node (node (lf 14429708439) (lf 3391797) (lf 14429708439) (lf 14429708439)) (node (lf 12148170915) (lf 119860995244116) (lf 12148170915) (lf 12148170915)) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 32439015923739) (lf 121510599237781) (lf 130307900350669))) (node (node (node (lf 1613957) (lf 208915598639164) (lf 1613957) (lf 1613957)) (node (lf 10846892702916925472774) (lf 1187975) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 15235342531) (lf 14832853205)) (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 7181475939)) (node (node (lf 119307280507017) (lf 3547567) (lf 119307280507017) (lf 119307280507017)) (node (lf 93089501971846011145191444) (lf 128657491050586) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040714443) (lf 136904835915977)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 119311441748167) (lf 69826438324303))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 14630838362) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 46731190542357) (lf 3490079) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 12175328519692063703115) (lf 15772442819)) (node (node (lf 10404224882845128286226) (lf 3293515) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819308723) (lf 16913465468) (lf 12819308723) (lf 12819308723)) (lf 5839167571) (lf 61030211084363)) (node (node (lf 10805813401) (lf 3473789) (lf 10805813401) (lf 10805813401)) (lf 68723570810925) (lf 16711885015) (lf 140203773485263))) (node (node (node (lf 385041) (lf 2105593) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687899719) (lf 17114587351)) (node (node (lf 7822230220957683957892) (lf 3522857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719401) (lf 125356808634426) (lf 3288719401) (lf 3288719401)) (lf 7315497035) (lf 125909316706469)) (node (node (lf 1946378261) (lf 3539287) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 14698569923) (lf 1071985919098699946)) (node (node (lf 15235080355) (lf 1089553) (lf 15235080355) (lf 15235080355)) (lf 8523341883) (lf 1794139) (lf 15906513073)))) (node (node (node (node (lf 1335443) (lf 141303956054201) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 15435874309) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 990912328639266970)) (node (node (lf 1187977) (lf 3260685) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 16912449553) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142154308) (lf 17248788697)) (node (node (lf 13745439023113) (lf 3522869) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466515) (lf 16644735060) (lf 1466515) (lf 1466515)) (lf 5302214727) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 3408231) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 8117540287063797563540) (lf 16980484325))) (node (node (node (lf 319495) (lf 140754468831452) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 11275395112) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 139648178307096) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 101715631349897) (lf 3457347) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464594523139899412) (lf 126459138850916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 15638241481)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 122609976631447) (lf 13503516619794991923246))) (node (node (node (lf 9887797121271134814212) (lf 140754602934462) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218129416) (lf 15436144742) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125908377215173) (lf 52232909938719)) (node (node (lf 83418980732527781374738436) (lf 3178789) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 117659824472116) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3342673) (lf 120407194837147) (lf 120407194837147)) (lf 12819308695) (lf 6107619411) (lf 59930564976683)) (node (node (lf 2885984291) (lf 3383707) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 136903762043033) (lf 9372022478413690945710))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 13422362641) (lf 58827831877675) (lf 58827831877675)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 47830836387863) (lf 3260715) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702697) (lf 138550948364346) (lf 11879702697) (lf 11879702697)) (lf 7315497029) (lf 1062977070778040516)) (node (node (lf 6241394717) (lf 3490139) (lf 6241394717) (lf 6241394717)) (lf 12416524441) (lf 51132995624981) (lf 59930565189677)) (node (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 52232909840411) (lf 1153052362330144976))))) (node (node (node (node (node (lf 286725) (lf 1153051262549885104) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 12483338298) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 12765570287405265141786)) (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 14362484822) (lf 102816082665643) (lf 102816082665643)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 118207768879251) (lf 3211569) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 1892455)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 1531270608053633044) (lf 13429720636300764741676))) (node (node (node (lf 73733) (lf 136904768684216) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 2031749) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97322144410151951708749891) (lf 51133398294557)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 98966247473176) (lf 3288703013) (lf 3288703013)) (lf 114912455614661) (lf 999920078052524192)) (node (node (lf 10330428900450345598984) (lf 3522875) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638579237) (lf 126458199326806) (lf 31339638579237) (lf 31339638579237)) (lf 7449862223) (lf 15638257893)) (node (node (lf 6375596059) (lf 3359083) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 1761367) (lf 139104127590605))) (node (node (node (lf 1630343) (lf 1153060608667254972) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 13422362631) (lf 127005338427555) (lf 127005338427555)) (lf 55530505183301) (lf 14832804045)) (node (node (lf 7748434236364146507923) (lf 3490073) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 117659019165736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 15504023779)) (node (node (lf 7969822190145161576584) (lf 3375433) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447573) (lf 128658296356966) (lf 103916265447573) (lf 103916265447573)) (lf 14027448521) (lf 16712016073)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 999917878962077846) (lf 17114718439))) (node (node (node (lf 1417349) (lf 17249067261) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 16912539772) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 12913148743045081579550)) (node (node (lf 117110136283283) (lf 3227943) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 16644472884) (lf 12819226795) (lf 12819226795)) (lf 129207314768067) (lf 1603336999258325028)) (node (node (lf 120407194820755) (lf 3490133) (lf 120407194820755) (lf 120407194820755)) (lf 101167016493206) (lf 14430150867) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3539327) (lf 6644129827) (lf 6644129827)) (lf 851282596235411612) (lf 119311307448473) (lf 16040927441)))) (node (node (node (node (lf 9518817198302440767492) (lf 203416228479026) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 14228168788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228358201) (lf 121510733373595)) (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 15302008932) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 17248805085)) (node (node (lf 10671546515) (lf 3227955) (lf 10671546515) (lf 10671546515)) (node (lf 11289668610479358230546) (lf 138551887888456) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14832738501) (lf 1612349146650951718)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 119311307530389) (lf 15906726093))) (node (node (node (lf 1122437) (lf 68726792364093) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 68725718556701)) (node (node (lf 3422740499) (lf 3490067) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 117657945423896) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 1153042465383121056)) (node (node (lf 119307280507029) (lf 3440961) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 139652339056726) (lf 29140480991253) (lf 29140480991253)) (lf 16040730831) (lf 16712016103)) (node (node (lf 86441664369572614550798358) (lf 3309933) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844221082) (lf 1540282755446259734) (lf 69826438324327))) (node (node (node (lf 7379382255801213173892) (lf 210015244632126) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 117111478853827) (lf 16980353181)) (node (node (lf 29139004465171) (lf 3277083) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 15772475619)) (node (node (lf 50029859659795) (lf 3490121) (lf 50029859659795) (lf 50029859659795)) (node (lf 828761849185206420) (lf 16644915306) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712333) (lf 9150634525732254580904)) (node (node (lf 88521357631641) (lf 3391869) (lf 88521357631641) (lf 88521357631641)) (lf 8389107765) (lf 136903762043093) (lf 17114718383))) (node (node (node (lf 1679533) (lf 17249050873) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 10201735192) (lf 128105521225897) (lf 128105521225897)) (lf 56629748359235) (lf 17114587355)) (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (lf 1053962173263995074) (lf 128108474425541)) (node (node (lf 981871590655615122) (lf 3424599) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 14698602707) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 1106053) (lf 15235063971) (lf 15235063971)) (lf 1135011022027194524) (lf 16711884953) (lf 15906709713)))) (node (node (node (node (lf 1204359) (lf 15168323762) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 14630821978) (lf 99517413499043) (lf 99517413499043)) (lf 11806195463340117327904) (lf 8191345281055680184474)) (node (node (lf 270353) (lf 3178765) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 15704662122) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489772093574) (lf 14967054497)) (node (node (lf 7895918115861830975622) (lf 3424565) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 125358553464916) (lf 12148170899) (lf 12148170899)) (lf 1695823) (lf 128108608413863)) (node (node (lf 14832345237) (lf 3506533) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 119311307415701) (lf 130307900350637))) (node (node (node (lf 1105927) (lf 1711436585126035516) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 10200743943) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14161633475) (lf 14832853197)) (node (node (lf 10403094675) (lf 3162391) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 128653061865496) (lf 12684992683) (lf 12684992683)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 88520954912905) (lf 3359043) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464596172608782372) (lf 16644784218) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 136904835915945)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 119311441748119) (lf 69826438324271))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377182403) (lf 1826911)) (node (node (lf 46732801155093) (lf 3522847) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 15772442787)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416606375) (lf 17047683198) (lf 12416606375) (lf 12416606375)) (lf 6107603027) (lf 61030211084331)) (node (node (lf 725166411895472272) (lf 3506557) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570810909) (lf 14564384921) (lf 140203773485231))) (node (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630151012419) (lf 14967038111)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 126456320278586) (lf 3288703017) (lf 3288703017)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 4093878299) (lf 3359067) (lf 4093878299) (lf 4093878299)) (lf 12416622761) (lf 14698569875) (lf 1941613)) (node (node (lf 12013887651) (lf 1187973) (lf 12013887651) (lf 12013887651)) (lf 8523341871) (lf 52233044189259) (lf 17248886993)))) (node (node (node (node (lf 1597587) (lf 136904835801273) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 15436128358) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969377509408) (lf 999919527894007962)) (node (node (lf 1319057) (lf 3293453) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 16912621692) (lf 1417261) (lf 1417261)) (lf 12101424440460528091144) (lf 17248788689)) (node (node (lf 18143619768329) (lf 3359035) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 138552693194836) (lf 12550824099) (lf 12550824099)) (lf 6375989323) (lf 1071984270166999206)) (node (node (lf 4228128799) (lf 3424615) (lf 4228128799) (lf 4228128799)) (lf 11584834533905444192282) (lf 990910679573217428) (lf 15906676941))) (node (node (node (lf 581639) (lf 140754468831420) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 12080021511) (lf 11745435815) (lf 11745435815)) (lf 46734143692867) (lf 139103053766869)) (node (node (lf 12013723795) (lf 3375385) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 6789122479188201341064) (lf 3490115) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363464596172608667668) (lf 128658162139236) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 15638241449)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 122609976533143) (lf 16040943847))) (node (node (node (lf 1286289) (lf 1153061708313116862) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 15704342535) (lf 97318121824421) (lf 97318121824421)) (lf 125908377247941) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 3227941) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 119858847760436) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 102814874558611) (lf 3375445) (lf 102814874558611) (lf 102814874558611)) (lf 12819259543) (lf 5839151171) (lf 13355938164705535475786)) (node (node (lf 3422855203) (lf 3408255) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 14564368585) (lf 16040960233))) (node (node (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 13422960712) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 140202699612375)) (node (node (lf 47830836371475) (lf 3309867) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879686313) (lf 139650460008506) (lf 11879686313) (lf 11879686313)) (lf 7315628109) (lf 1062977070778040484)) (node (node (lf 4093878293) (lf 3539291) (lf 4093878293) (lf 4093878293)) (lf 16711622825) (lf 46734814781461) (lf 68726792478797)) (node (node (lf 29139809902627) (lf 11275378728) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 12765570287955625001034) (lf 1153052362330144944))))) (node (node (node (node (node (lf 286739) (lf 811091) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 13422362629) (lf 55528894308389) (lf 55528894308389)) (lf 17114325167) (lf 122610379350219)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 14630469649) (lf 129204361732267) (lf 129204361732267)) (lf 118211393151171) (lf 9371950412022486253726)) (node (node (lf 10671562903) (lf 3309873) (lf 10671562903) (lf 10671562903)) (node (lf 3557187603) (lf 126457259802696) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 1612349146651181126)) (node (node (lf 10537361557) (lf 3342687) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 12544200348022960848916) (lf 13429788191944442740780))) (node (node (node (lf 172037) (lf 1153058409375531192) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 16912449541) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 68725718605901)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 102264782405656) (lf 7315267629) (lf 7315267629)) (lf 119310502125765) (lf 1153043565163249824)) (node (node (lf 10330428900450345582600) (lf 3350935) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638579221) (lf 128657222615126) (lf 31339638579221) (lf 31339638579221)) (lf 14027448523) (lf 136904835916005)) (node (node (lf 4228112407) (lf 3391851) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 1540282755446358086) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515811) (lf 13422878792) (lf 15503515811) (lf 15503515811)) (lf 55531042054213) (lf 16980353237)) (node (node (lf 1220629) (lf 3522841) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 58829979623499) (lf 15772459235)) (node (node (lf 7969822190145161560200) (lf 3408201) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 16644882534) (lf 103915996881045) (lf 103915996881045)) (lf 1712335) (lf 16712016041)) (node (node (lf 2214846489) (lf 3187075) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 999917328870719638) (lf 16040911055))) (node (node (node (lf 1679493) (lf 17249067257) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 17046683655) (lf 128104984289445) (lf 128104984289445)) (lf 8412670172896167501956) (lf 12913288357382577569822)) (node (node (lf 99516339658901) (lf 3260711) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 138550545711156) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 13134568224772871192612)) (node (node (lf 120409073901723) (lf 3539285) (lf 120409073901723) (lf 120409073901723)) (lf 104465954029718) (lf 14698586323) (lf 131407411765419)) (node (node (lf 11208532131) (lf 57349) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913260) (lf 136903762026649) (lf 16040927409)))) (node (node (node (node (lf 1204357) (lf 1859795) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 14362001413) (lf 95119098552483) (lf 95119098552483)) (lf 4228358177) (lf 122610245066907)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 14967087265)) (node (node (lf 118208171532435) (lf 3277107) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482931) (lf 139651399532616) (lf 1482931) (lf 1482931)) (lf 15906480325) (lf 13208364209366475784230)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 121510330785989) (lf 15906726061))) (node (node (node (lf 1220741) (lf 208915598770268) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 1187847) (lf 56627600613411) (lf 56627600613411)) (lf 13624729795) (lf 12839352759550854397980)) (node (node (lf 3422773267) (lf 3178773) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 119856968712216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107668906183) (lf 1859683)) (node (node (lf 119307817394327) (lf 3473729) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 13893198023) (lf 15638257865)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 12617996332616565440534) (lf 61030076833871))) (node (node (node (lf 7379454313395251101828) (lf 210015244501054) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 14362402902) (lf 26940786663461) (lf 26940786663461)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3490077) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 16644374568) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 15504007363)) (node (node (lf 50031738740763) (lf 3162443) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 138554169589866) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712329) (lf 1925227)) (node (node (lf 10805829789) (lf 3416479) (lf 10805829789) (lf 10805829789)) (lf 8389107757) (lf 119311441764505) (lf 131407411994831))) (node (node (node (lf 918828892453732484) (lf 17249050873) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 11274616849) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 14967070879)) (node (node (lf 6641530511650192507012) (lf 3457321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 117660227125306) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 128108474425509)) (node (node (lf 981886983952629915) (lf 3473751) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825639449) (lf 14430134467) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 136903761928345) (lf 17248919761)))) (node (node (node (node (lf 1335431) (lf 141303956185305) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 15301640197) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969646010416) (lf 999920078253867162)) (node (node (lf 401425) (lf 3195149) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 2031633) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 17248805073)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 126458065109076) (lf 1532083) (lf 1532083)) (lf 5436465223) (lf 131407143526599)) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 121510330671253) (lf 139104127639757))) (node (node (node (lf 73735) (lf 141304224522429) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 10201653272) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 16980353243)) (node (node (lf 12013707411) (lf 3211543) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 16644243480) (lf 15906218155) (lf 15906218155)) (lf 128107668971721) (lf 6778806307)) (node (node (lf 101715631349909) (lf 3391811) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608782356) (lf 138553095848026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 128108608430249)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 4094124085) (lf 122610110881991) (lf 69826438291535))) (node (node (node (lf 237573) (lf 140754603065566) (lf 237573) (lf 237573)) (node (lf 10920724715757726105608) (lf 15301927012) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 117111747322053) (lf 52232909938767)) (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 109963242962996) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 8634112179769926238370)) (node (node (lf 87421711769747) (lf 3178833) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416606359) (lf 139654889193596) (lf 12416606359) (lf 12416606359)) (lf 5704933443) (lf 59930565173323)) (node (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 136903762043081) (lf 140203773452495))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 12482723857) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 17114587343)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 128655343566906) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (lf 12416622745) (lf 8043744303020015894674) (lf 68726792478821)) (node (node (lf 15235113123) (lf 10200743941) (lf 15235113123) (lf 15235113123)) (lf 8523341855) (lf 51133398278171) (lf 17248886961)))) (node (node (node (node (lf 1597603) (lf 140754200363224) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 15704342533) (lf 125906229469349) (lf 125906229469349)) (lf 1441184869865881632) (lf 1810525)) (node (node (lf 1450129) (lf 3326221) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 17046683665) (lf 3020251173) (lf 3020251173)) (lf 1477220814650114056) (lf 17248788641)) (node (node (lf 31338296188951) (lf 3391803) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824083) (lf 139652204838996) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 1044962122311188646)) (node (node (lf 6375612447) (lf 3457383) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 972894631594852500) (lf 15906676909))) (node (node (node (lf 1122439) (lf 140754468700348) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 12080701492) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 14161207443) (lf 3408153) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 102265856147496) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 7181459523)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447603) (lf 16644866148) (lf 103916265447603) (lf 103916265447603)) (lf 1513254010252525584) (lf 136904835899593)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 999917878962176198) (lf 17114718443))) (node (node (node (lf 1417361) (lf 140203706269886) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 15704580202) (lf 128104447402149) (lf 128104447402149)) (lf 7822338331541218279556) (lf 69825364451359)) (node (node (lf 117108257235091) (lf 3309861) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3391829) (lf 120407060603027) (lf 120407060603027)) (lf 12819161239) (lf 5839151123) (lf 13355938164705535475754)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 16711885013) (lf 17248936173))) (node (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 14227767313) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 10256524826167014998022) (lf 3457325) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 797232803100295312) (lf 116561655005256) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027432139) (lf 1044961022799544484)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (lf 16711622809) (lf 51132995510293) (lf 68726792478765)) (node (node (lf 55528088969251) (lf 12080021509) (lf 55528088969251) (lf 55528088969251)) (lf 12819325087) (lf 12765570287955625000986) (lf 1071986469257216176))))) (node (node (node (node (node (lf 548883) (lf 811059) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 13422862408) (lf 55528894341157) (lf 55528894341157)) (lf 17114325151) (lf 122610379350171)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 14630920282) (lf 102815948431523) (lf 102815948431523)) (lf 127007486173379) (lf 14967087321)) (node (node (lf 118208171548823) (lf 3162419) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840803) (lf 128656283091016) (lf 3959840803) (lf 3959840803)) (lf 14832771277) (lf 1612349146651181094)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 1531274456545656852) (lf 15906726117))) (node (node (node (lf 303109) (lf 1153058409375531192) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 109961363914776) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 1153043565163184288)) (node (node (lf 88520954929301) (lf 3375425) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834789) (lf 16644751446) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 128108608659657)) (node (node (lf 6375596055) (lf 3441003) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 1540282755446358038) (lf 9298226494919463764140))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 15503581351) (lf 14227767303) (lf 15503581351) (lf 15503581351)) (lf 55531042086981) (lf 14832803997)) (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 50033081278531) (lf 15369789635)) (node (node (lf 1269787) (lf 3424585) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 138553901154406) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432137) (lf 15638012073)) (node (node (lf 2214830105) (lf 3219847) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 14564384981) (lf 16040911023))) (node (node (node (lf 1417373) (lf 17249067257) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 17046757502) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 14967070935)) (node (node (lf 117108525703317) (lf 3375401) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 139650057355316) (lf 12819226791) (lf 12819226791)) (lf 1053955576194228418) (lf 1603340847750348836)) (node (node (lf 120409073868947) (lf 3359063) (lf 120409073868947) (lf 120409073868947)) (lf 104465551376534) (lf 14295916739) (lf 129207851638955)) (node (node (lf 11476967587) (lf 1105925) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913244) (lf 16711885001) (lf 17248936145)))) (node (node (node (node (lf 1335429) (lf 1859763) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 4228259873) (lf 122610245001371)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 15436226662) (lf 129204361715875) (lf 129204361715875)) (lf 8486430125394151096454) (lf 14967054545)) (node (node (lf 14429642899) (lf 3375413) (lf 14429642899) (lf 14429642899)) (node (lf 12550840499) (lf 117661971955796) (lf 12550840499) (lf 12550840499)) (lf 15906611405) (lf 128108608643239)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 33539064422427) (lf 121510599237829) (lf 139104127639781))) (node (node (node (lf 1351813) (lf 208915598770236) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 1105937) (lf 56628003282983) (lf 56628003282983)) (lf 14161600707) (lf 12839492372788972978204)) (node (node (lf 82814444134824463330082835) (lf 3227925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 119311039013061) (lf 6913040483)) (node (node (lf 101715094462601) (lf 3522881) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638464533) (lf 126458467762266) (lf 31339638464533) (lf 31339638464533)) (lf 14966972619) (lf 15638257833)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 122610110882003) (lf 61030076833839))) (node (node (node (lf 237585) (lf 1720444884026638398) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 14630469639) (lf 31338833174565) (lf 31338833174565)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3522845) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 15504007331)) (node (node (lf 50031738707987) (lf 3195211) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 139653681234026) (lf 846777897163456660) (lf 846777897163456660)) (lf 1728595) (lf 61030211084387)) (node (node (lf 10805829785) (lf 3441021) (lf 10805829785) (lf 10805829785)) (lf 8389107741) (lf 14564384969) (lf 131407411994799))) (node (node (node (lf 253969) (lf 2105597) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 11275477032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151028807) (lf 14967038159)) (node (node (lf 7822122132367603810436) (lf 3506473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (lf 6241755211) (lf 130307497681093)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 14430134419) (lf 1062978719843958954)) (node (node (lf 12013854883) (lf 1187845) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 9150562459341049888920) (lf 17248919729)))) (node (node (node (node (lf 1597575) (lf 141303956185273) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 15301910628) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969646010400) (lf 999920078253801626)) (node (node (lf 663569) (lf 3244301) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 2031761) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 14832836817)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466531) (lf 128657088397396) (lf 1466531) (lf 1466531)) (lf 6376005711) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3359079) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455803985946) (lf 990910679573217476) (lf 139104127639725))) (node (node (node (lf 188423) (lf 139104127525053) (lf 188423) (lf 188423)) (node (lf 11342766243) (lf 11274616839) (lf 11342766243) (lf 11342766243)) (lf 8338874188302428700867) (lf 14832853149)) (node (node (lf 14161191059) (lf 3227927) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 138548666662936) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 7181492323)) (node (node (lf 119309428007061) (lf 3424579) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363446580124630417428) (lf 139652607492186) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 16712016101)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 122610110881943) (lf 69826438291503))) (node (node (node (lf 368645) (lf 140754603065534) (lf 368645) (lf 368645)) (node (lf 10920724719606218145800) (lf 15435874311) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125907840344261) (lf 69825364451415)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122169894) (lf 116560312827956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410282221763) (lf 1876069)) (node (node (lf 102815008792731) (lf 3211601) (lf 102815008792731) (lf 102815008792731)) (lf 12819308711) (lf 5704933395) (lf 59930565173291)) (node (node (lf 2617548835) (lf 3359103) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 119311441666201) (lf 140203773452463))) (node (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 12483436602) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 17114587295)) (node (node (lf 47830433718291) (lf 3244331) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702701) (lf 16644522042) (lf 11879702701) (lf 11879702701)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3440987) (lf 2214830101) (lf 2214830101)) (lf 16711622837) (lf 1744981) (lf 59930565189709)) (node (node (lf 8338730055520019054755) (lf 10201636888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705583) (lf 52232909905995) (lf 15638077617)))) (node (node (node (node (lf 873787397950718084) (lf 140754200363192) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 15704563818) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 51133398294605)) (node (node (lf 1712273) (lf 3162383) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 17046839422) (lf 4094009387) (lf 4094009387)) (lf 1477224663142154248) (lf 17248755921)) (node (node (lf 84626873552489231146975240) (lf 3440955) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 6375989319) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 3506535) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 990909030104334484) (lf 16980484301))) (node (node (node (lf 1237127) (lf 1153060608667254972) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 12482723847) (lf 15503532199) (lf 15503532199)) (lf 55531042021443) (lf 139103053766861)) (node (node (lf 12013756563) (lf 3424537) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 7181459491)) (node (node (lf 7969822190145161576596) (lf 3342661) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 138553766936676) (lf 103915996995733) (lf 103915996995733)) (lf 114912858317001) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 999917878962176150) (lf 16040943823))) (node (node (node (lf 1679505) (lf 141304359002361) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 2031623) (lf 128104984289447) (lf 128104984289447)) (lf 8412634141899923931268) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3162407) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (lf 129206509461699) (lf 1603340847750594628)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (lf 104465954128038) (lf 6107586627) (lf 13355938164155175485482)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 14564368537) (lf 16040960209))) (node (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 14228267092) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 140202699612367)) (node (node (lf 10256777031044682629126) (lf 3522863) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 1531274456545771588) (lf 68726792429645)) (node (node (lf 55528894275619) (lf 12080685108) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 12765570287955624935450) (lf 1153052362329948336))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27344c64c518f4201b2461c9871185313e4268a0517c22782626c74310391c363d5870c989711542cb48c7938a231a624c84d0a46212a623c61d076620f2622c67110b1310e1d983cb077627f45008c33861e0eaa450c07902a62284617c9c7119130563958248823b1694290884880073054001811d028e03d40138025144230cc5128871187a27f461783cb0675310612a89f8987f00a40128c30986703d4013802510da30cc61f89fd066e0cec17f8301076628045d2c9ef00422e9261fc86d187b00a4013802500462f641bb88210bba179c5048a050aa2160c4ae888711d2251412a8c3b893a27e4238823f143130e62a287fe986f19d45cb4c3588b601b2619c86d185f00a40128917111a258c61789f906f620842ee8a09186315442c14c2f9222221c474802700460952616c30d06ee0d82615c3bb106130a644588ec984f202c48789d91369309633c84e10c35308e18a83aa889f113c2cb4c218f4a01b260fc7c310ad307624485c4983327344e54c15941a2884001811d033e015400089e501fe22d443c88c902a2305460c89f89837172c4104c19804e009401185d1182e27f418083371222221c4748254982f0ddc60844a98ba2219c33886a90b7e170c2b68527103a12a42474bdf805200945ef4c1586f6304e2e88c1190e22082607c5d106f6279c010830d17b20d8411d823708122d6c33985be97db1cac40e491b8b96158c2e048e38ac6171c33885be866319f42e240578aca303a001c0f5033e047402b8003066121f644889d71095000e4fc822b004e0094510837b17b20d8c1b289fd05fe0c541f68a01076a0cec4888887128a21f40018a1890fb2fb401480230e662dac233847d093a2812001c05513da009c01280030002279419d890f1122246c4b38393059a08c447088e310f221f446488a302a62f6c03c4c0f8c62185248cc88f123130362e88bd291cb1f0c42a48818d061f2c046433180ae27e4115811d033e03d402a80030002279407f88b5117221e444088c911ca054411882d1059a302c4fe830117d6243c448891b0661302e186837306c530264468962980f1b8c602c583180726444d989609803258c5ffc987122d2ff64a28bfb939a25725fcc38110452fde5c5891497eb27644eb4bf388de1c125f8c6af0dc52e9641e83af1076192c2878ba497db279c0108319062e007a5f3c9ed0006279403c82331146103e4e088e286630ed41c9405780ae08ac08e819f01ea01544f68027004600044f28a210662096447388e91122221c4eb8911081e28040a8831517da23241b3851310f20fb41ff88a1145201e4169884a881f2f645f589fc866308ac20782c717b227f402a89ed000227945f38079114221e4464815106021044198839317df224448d4be78a262fb45f38a0097db0c541b389ef13ce0ff41fd808c97d70c045f4c027004a0cda5f3cbd913fa0c0420883311122103c48d841107252f762418bdc97c312745e5c88d129525063c7883a91f3219451448b788ee16942918704872325ac4e189dc871f27044a04057833e0b345e5838f072208ac08e80f500ae01544f680030002279447c8153116e28342ac8be1066222444b389b517b601e4450887911ea0a045f2c6b710152f6e2ac865508ee1692198c027004a243c1988bda97c31564166822b13da009c012800313ca286411988e310fa228c03c865514422f644fe8331121e2444448888712ce26d44a28be50e621694233871d0d5a202a45bc2cd045603d402b89ed004e0094001800113ca168c07f88b5116e22e443c887d110223d445188e5050201e411986b70f5a28845ec89fd0662243c48889171122221c4468997128a258c5f08be5979e28125f0c5d517c22f8e233870497c300a40128bdd0b8228242a7858297bf154c2c14bdd8ac617242e04bd18f8620025e7c02900462f4247cc2cd045603d402b89ed0006279446488cb10f2220445088b511c223e403c8281179e2f6e4fe8a2117b30c341bb836297af17445eac72b17a721c440e4bcf823a009c0128331121e22444cb8bce97a3127428a84a0979f000c00089e501fe08cc5e6c4770d6e1eb43824bcb80ae0154001800102a209fc46589af11f12f2618083c106652f1e4ec8996978b11143714bc38d5e1b825e0c8670bd620825dfc55310152e862808ba0977b158c2e585be97771bf437d850d0f3a01b25dcc6fd0df6143422e4bab8a6a2eaa5dbc2930ee12ed63dd877097671ac43ba875a97631ac43ba8b690eb62ebe4e48bad93b2268a5d5c2eb01192ea64328854974f140c5d2c2b500d92e8e4cb89d911cd2e862818838973f20441cf8614973b100c200808c9737218442c4b998d92204a5cbc861172b1f2442a4b93936626725b2cb6500152e460fc86fe971f218442b4b8d82ce18525c5c88b13212e26222857e970f2e044b34b858d96204a5c1c88712ba16025c0c89112b52db6005820716d92dfe31f806c96fb0f743ca4b7b8ed61dc4160850300d92de6430883a96ef218441c4b759142225602c8879112921ce439800a96e71b44271876e96e303545b7c00b16db016443989c511251e563cb879500d92dae4078b5696d30f2c4174b67890616f25b2c07910ee271c4504b63914201e25b0c82d16bf22244e74b5d8856109c3b44b5b8ada15bc00f4b59821217025abc23f0e39) (ReplayFast.packedGroup 6 0x1ac4670837719d22a0c2ec85cb14d629fc36f87730eea1ddc54d8cdb0c3a161c2bf855519c533a65498ce914fe2a4c35886df0ee61dd454d8cdb0c761644543834b0ab23362674c6b10aa233642c180c50695330604f809d198133866708ce78bce29ea672c3770695338e51689ef011e03240688b6e99c3111466fc5dd14fd33760f8824899b721ac41c4cd985fe202a66bc07d00f60f64204885f107133561ff8a7699a717542e58a7b088a29fa668c3ed06cd21de4e3887696eb2dd403c4bd1813e027402f805d0f862f443d387fc999f1d7c3ae84f10999333617f830114ee0ffc1b385b710b130c60698c30999707e454b809d01321d141bd827497a3027c04e886117a1224e449805899931544663c0d30b01331622286de90eb0fb41d4487390ea21ca661c4710b4933063b98802997f274c6048580997b0f2c4184cbb81a60cd25b0cb61131d32e622286df196f300c2bf4c258ad6309265ac27904fa17f42fd8149029e132c2628b6e99672fdc370494d938a25321f3c42709fe118a1f2c3e700ce0f92658c5650c2932be41e883b0c9f193c0014cad847e09ca655c56b0ac61942654c7c704861c6a63ec48b18f9329e287806d0c961e9a652c50b08b9328e2b684890e3217143e387c502220232650c5d11641327e2f385d115fd3276285846299371f1c4004c998136027c54185d10d51325e01f80430b8a293264ac05d00be027c3d3880296ff1b0c37e49a386de011409246418c822dfa2fbc833139222444d189b50eb617dc4054c938bd21aa2648c4810e31323e3978802991b153425f4c8b85f22002644c80305be1fe2643c23706c532164088360990726cc4a44c81861a0d2a63fc66f08fe170a63ec7c50e3131ee3b986f898f309141b14c7788b2168263aca1d0eea2852639c2bd00d931c61be882098db0e0c4104c67905a23b65fa89c880ab2884636800113ea319c506837d103e208447685e500a931be3de8ba898cf00044fa85d918ce2082636c8711441319e000837d13e931661c885a4989f270c4b54ba38e122e8c12a4c3f970e169261ec9d912cd23b6476896097d72f1c4c54be78e561cdc5f38a18800300045104be797d628525e7c21d0e761bea5d2c7a113cb0f7c41d494b88e21c12488c565102523be36288129153087439d86c50f0e1bea442c985082301e444288a88003000407a841110e22792460c3c1072922866218848911b265c4ec8942882303d400080f910e2104401380250bba282445089fd187e25844b1888b111a264448b833b066e0ecc1e583b505fe201c5128a0113de00a40138021174a20ec41e81890ee6143c03686e50f4a2852208c8c10386317c4fe8029004e00940118821103a31341bd8a0513f2104412c88e911de221c446891112ba252c19d84a1079614ec51286ab0c3a19142c38a088823009c012841106762454476c72b0e6e222c50c8a1513222faa460c023004a0494460888b129223b40148027104231341bd8a0513f22f3c24e825504b20bc42388be697bf203c3b54b5b82ce186a206c56b18b1000650680f5000217444f789e700420db41b889fd13f230b45ec823b046e2d6c2e085bf0a6606fc0464001941a174407a8001141a21c42068a09189a28145ef8029004a008c4ad895d1122221c4b988bd128a049424e84a10386119c29d85c30b821aac32986670a9e187461e440d804e00940118563177a1704329882118da222c4608915024a238c5148c4f081a0cec6334c6d8ac6170423380290046252424e8c4d1409313e2338c4e98d710942474c4f8052008c6268c4e98d31ed44244bdf805200945ef4c6786ee27f2632c3d9108131860b383b098a31e6c03648f1911e23c2475c9c311d5310e5fa898a98832f844184c3d8bfa2842607cc05178900060008a2097d700a40138bf0871b116437c40038f3e3142000c00301ea00041f68c2d071a27f25f0cb5f12250e361f6814706da2fac1d9838d184628024f2c3690052008c1b6837113fa27e45ec823f103e28643a48a0513ca11c45f0899e81ff2d7c4af400181ea067c00180ff000221c46074c3b8d5e1c124f2c22b047e1d2439f8a19140a285423888f98d5e1c2202acc3f141100060128023024a22ec45f88c11122222444589d7125623b44a4805513ca27f45f5800111f228a24f6c23f0e352796014802700462f641bb822b103e310412a8c3b140923e60a383b311f228041da88a113f923e618a83ff075500060118025024a22ec44889d7117e2224495800091432f641158c3c8003000420d4055828e105c20d80011452217c5128c4307760ffc500400180aa27b400089e5109a212c32f865705962282464cc5311d122d629a880090f3120c38c40ff80aa067c00089e501fe22d443c88c902a2000c07a8a2111f20fb41c68c2d13fa0db45f5c027004a008c092833b18b622f2440c8571102216247cca2100aa067c00089e501fe22d443c88c902a2283400180f517d623e46074c5785ce0232607c36906e2315c4fc48f997d60e241b6837113fa27e447c8845181d2e065c089d697d700940118125117a22fc4438889122224ac5f589fd18c2318e2e88c5e98c3105c1dd886d1449317e1bb882098bb316c4944c41804e008c3a48c4098b727344884bdf8b062f7c2a78a1118b3199c2df4c578e8a207a62ac94518a7)) (q (ReplayFast.packedGroup 6 0x17ac5358a7f1ab633522bac019003a15d26adc61d1ab634144b18987122e3564539836d076a0c0419a4d5b81a629cc6acc3770e6e207a6abc6b10dc1228e45180789aab1c8c37c48b980f222944d788b901f9353e2388d478b4a25b44cec9b3133a1c126a1c7a90ffd32561868812975f158c5b348918036059c678488b975e1d722c8c68b0b2122261d988308b23350c54d8d4f1a8e2a0c445861d013e027402e805b152e354c39587370e8a2a3c5458a6f0d5e164441889c9139e22444448997131e32543de88570ffe0ffc3b983e91a721b8453981f919c116464458d4315360ecc1e58a7306ee317c18685910691354e2ee881c9aa30ffc42b4d4f9a8e222c03f807b0c621a126a3cd47152d353647688309a9723b44244d498d161ffa6a3c88b0b96351c34588209a8f222c2e58671153e350c54d86530c3a0ddc1bd8a7314de0f2c41889c9139e224444489d7131e21243d48871013e027440e872b0ffe1cdc54787731a722a2a6a2c37d0285350e322888a9a831adc3824d3f828e17f269ec315075134ee69588129a7308145e14d378bb231b269ac09f013a21ac39588009a331dcc36f4ce781a60cda445cce714fe1874343868b0cce2a1c2a98a97104220745f68c5f14e61cdc445874514dd222e5478a8b0d5e08143a18a7b088a2f144c8888b12c216140698d189a6727744cdc9c3133534c6102833317ee2f12697c6cb0ed134b602e89f303d20882695c01900361b52694c969139a26da693c0d319fd2e1e2a88471088a16945c3857e9a4b027c04c807f1462017c4f9849508c612ea673c68719ce2a5a691c30d1a431b0c4094ce78d1620845418a7f0ca618743458ce71a31347e2a8873d0e4a29ec5478471187f30fc6824ce798be29cc2a880d31a0a256c4b088911116259c4c8837b14de207467385a49a3b081419d4ce799ce119c04f809908e229ec39e84b9151610e468dc20517e134661be8a6a9a2f0314069834914e5343e03d8a31017a044a66cc09f013a1ef43c487fe99832a4c3588711067e3304370898b112226d44cb839f0dae027c04e809900be27cc4328bd110022a3c3d4870508ce11c453d85e1097629fc23184290aa210ac66c8812873f0cfc1cf871115261ac454f85eb0bce17745358a7b14fe034c2a88445178a29cc4c589911122222c4b389d712c215fc30e809f013a026c43888010d4e1ea43298d0d90a2169c1f680f51859340e3d487fc867f1c4454986b1067e2a7c3a18d0f14f61b845f58d0299bf19ac3534c958e86325453d433f8e222a4c358833f0e8629ec5e28cde867f262c44887430e5629ec5478d0d0a9e15442ac8a7f067e2a1a68ac5510afd344e0f58812873f179c1cf4d118f522122685c37b1a150e7e4438a7a867f17945358a7b067e1c4436b8a9300f6017c02e805b13e6219468887a70c76167c41e845f084e10ac00d861910260e7c0b44d118d62027c04e88030ffe1d1439587a914de2a3c02284710e0a265c44889431316127437084390eea167c31d8a9a9a1f2a4c04f809d00fe01f43b98cc1102a1cac3ec87fe9a1b11c44328a930d62259c4cb85a50e0a194c3d48854910f2a4c388888719bd342e04e8099195934261bd836299831dd466048878d62221a660ca9b10d6330219fca930e220cfc53585df14fe031435885d30bd22a0c53d88878aa21114607433f818a0cfc4438a969a0f0e0440f4d058aa21602443ca930d621c444434c9580be017436b87a715261ac404f809d192a1ffc39587a912962a3a681c72b19ae2a3a680c2450e4133f6122871c99f718d441e4cf79116264437048878ba2221c541433f95261dd454d886f067d33c6273861a867f0cfc3b98a930eea20ec54d433f867e2a5a662c86f0ffd2636662844518090cfe08a80c50e222a4c358807f00be016c4f9898d1506172c6698a7f01e603bc19f8019003602dc05984e719ee1b944c8888b12c2160c2c385530c3a33c267bc6d71526027c04e87730eea2a6c43588030e5633ea4c6c1150dae027c04e805b13e6263467b877310d6200c66d872b0b2203cc077833f0032006c05b8cfb8daa204a67bc0c50e222a4c3588886925f278c20b888f911e24ba673c72b151d335e2388c158f561c124c6c0c50e222a4c3588a9b0eea221e2f385dd14f629fc2a88445180a1b92388ca930dae027c04e805f00ba07e44c68887117a26644ed8a9719fa33ec537820514e61c44187834b068e03141ec87a70bd629ac1b88ce701ea0d841f683ff153e212c42fc7a910e21ffa41ac0ff10651c4635881f919f629bc1028a73013e027402e805b1a0203142e88a8310be29ac2f285ed025629fc53d8551088a160c4ad89611122222c4da899119b21b7c1a3877317b20d841f48cd7045620d43ff881f0f521c4467b485f94de340406281f900fa01ec518805d00b627cc08a837119ce0c3407a834707d22f641b0840910be207c2ee80ef00323052680c1f9190133f654b8cfd19ff0ddc5394ce7824201146734cfd840a0dec5374cfb813a02643a2827496bf2d7c4c74ce186ee338267cc7ab0e0d26364c68a9699ef1c1c5474cf588861b7a679c55b10e533c630c8a8699df21bc41c4ced8eea20ba675c5550aae2dba674c0c519013386186834699971ac43bb84470dbd26366658a6f040a29cc0fe8203136e26344ae81f91526) (q (ReplayFast.packedGroup 6 0x36b63d588489b570a4c1d44da98e92208a6d3c44d0df135be18e8d6e9b4b15ac4094da38e7e207a6d0c559162136764ee88489b2b115c37c4d3b87620ea40c38b7a98a31e7462840c1818234ea6c9c23f06bd364612283669b1b18441608187174201b267ec6611099334e3678cfc9973201c4ce884a992f123429385350ff9315e1fe8baa98ab1924325806c977f01a403583e2977306fc2044b9d86960d1c0c880ee96f30eec57a49639772220601886fc89531abc65c405d8952017401f804117b228f22dac7451a0d01766ce805d10ca220420285b491cb26dc40545b580ba36742da471184221bea2dbcc55093912a66ce886500ba168c254867b0ad6216442a8c970f9616d6203808c895316d443287110b6e12a452a8737193112a66ce805d10ca22042da87110b6e3674432858f00ba2e746c684a90b96176441e8b790c3a1e6459c8b2d16762bc45898aaf0aa61adc18080d312c616022dacd9d00ba21943e188e517da1cac42b86830b6a1c7c48dc04118ad1c463de87108b6f3674432858f00ba36245df85cb103a334c6c687450766367c48d85b71b212efe6c48d9d10ca163c02e8d930ee620e45bc861d0952367c48d8d91148a294452484450aa615fc4b1c963177e261c4de4d939b3a21942c7805d1b2a364c6cfc7cb0802215a6c9c91b1b2636426c3c7451b0d36763408b969b2736246c94d9785f21f2c4004d959b1a172c432858f09522de43c4877300ba36543e188e50e56215c2da881f06ae1c7a6cacd891b36365c42c8b971236101c6ca4d9b8f96366620288569b2f1a0c3408d89123636560468d93948a29441ec8a489b1b21942c784a916f21e643c4883d0c3a01745f6881d0e8a1f6c42a88570cf61a043418cd3080a023452c8a4514a228e452e8a551492081435b855319fd334e2b18caf199b00b4018859c9713154c5c4458f8baa3132254ccd3106e3334432805d0e221f243e5891b0f7a1f0c1d98d8d00c60af4254801714b2297435b85b714aa1cdc66e881d0b1e3292254c08d0d0621640d881bb095116de01f8043148a16dc51c4d8d99a6065418f83e29aff081467fc445132d337639b870099a721943888b770fb63262666c8650e8a32662e8881c932315ac30a491b85fe0c046c6471190ca19c442a45b786d634c448d8a488b5f158c2e5859a87b311145df86df171626ea02ec8650b46016c02e809d013e32646868cd916ee20f454583b307b229dc38888551a6a20043a283e300fa28c462f881b0b6e16bc186836319ba204a388c77315261ac443287db103e20741b48cd30e221b944c889b3122a272c67f43d990ca168c64c883d07662ddc3b98d0d1516336454986b107b229cc6bf87db103e20741b485cb0bb21754669871114fe29ac53d86e501a633344ca8919066935fe4328d50999b0c0440382ff0f521f0c3e487cb1b1a326466d8d0d199a2a3c3b98a8b045611146bf87069b1b36346c8803f0082221a6c8c08d173a36426c6ca411b19364634188589b0b08146c28d389b1f06ec2e24d8d811a1a0c20388589b17185430b843309cd362635786b1168523264648254913f271444f4d8786f6207a6c2cbf70665360e21384e69b031c146bfcbeb0dbd35960168191000534a64058d290b49272e1808332932f15fc4aecc030dc5221e1ff8366853f221c31a88870c620a7a1d3c86510390cfe3ba882c853f2a6c64c833f0b22027c04d861d14fe21c435485eb0bce29ac53d8a8f0aa211c41d38a8b013e027439b880310021dcc3c387a915261adc14f89cd13321c1214fc95d139626944db857f0b0220cc3ae880b088210ec0f0829f19c50e9e04f809d0d5e11142bf895b12ba27644e68997128a1c1424e87a9008a29bc3a28800867f164404f809b067e29ec2f38d64867f32642c8833f110e1cac2d1807d00ba28c403f84970f760e9a6bec0ff0afd257e4e1895e874f1b2c38c848d003a15c427187710c360a541d38812867f1cac19f8bd29a4f0c54409433f99320cfc34c8d771a4d263e4e1898e9a4f207c54d8c99110e18746bc86310bd629fc5358551105a273c4e1895f1a4e16026bdc96f130e2784424433f8e4a0cfc54548bf938622fa4cec99d13bd326654b859110e232624a3c9c3128d2ebe2e48bae9af3027c04e87730ffe200c3dd872315261dd45454d778c6a221a6bac767076135ce18c81689ae31ea43b54d6f81720eaa472c86111c935b65c9896c9ad734cc424496b938625ac2d248878b22027c443809b1ac61aa26b4c2390e35359e0228254929326cc4a4849c9acb21c43544d6390e22a5a6b0c4670b49357e43686a89abb13943b74d5b8e720e32686c799013e02744358737100533562b185bc910f164434c888717ff326454b49d792c62ffc19a496787e2212a443c699150e164402d805f0c3a156454b85dd0bd6179c53f865114d629ec66a8a8b088a15fc4ad89d912ce265c4eb8d5b153e195c5c38a8f1a6a1ea46868a7301a61eec4434d5b90aa1ea43e18a8f1a3f11c461d4d0f98b2212266aca9700be016c2ee86510bce29ec2f58a6b14fe2a1c2ac86990c3a335454f86571ab629cc53585a300fa01ec30e8377061a207c68f80c51a2e0d2c1ec86ed102610246878c2c9ab7034c6828d1f12b627644b389d70b4a119c2388a8f0d86344438c4cd58d322a5c2ee859110b2) (ReplayFast.packedGroup 6 0x21ca728c0d31541393e2ec8c708ac3158443d4e4d951a295c5ba4e4b8ac61734724c1090b7d391e117822d16c9391629d87fe9c871bf437c8e41857e088271fc10906c10ef61de8e3d84020cca71ac5cb1c6938ee4a688929c73223c4f14e378e6e1bea71ac737103938ce35b87ab11ca276c4244e3183ca334c38d8e2f8a6a1232716c6c30e4a1c62715c7990df538a607385a09c4f159c22984369c4b1b0c37c4e2387f20fdc5ba4e21901e0d82156c203076e0bcc13c82ac9c3f187470a4e1d8bca31c270dc14f16dd26c6395881e8f7326c43dc4e198bc2385e398881c9c2b1e2441c4a87950e005c009801512a1384e224800b127d384648789cc9c1f0c044724dff9bfe0542156c779055938361be881e9c17276c6fe4e09862e0922703c8e513b538161808e03901624644e64e01888e15fa6ffcc2f16c537f61f8884c939b0ed44e64dfb850a1db26fcc5290a6612fa6fbcde5086217026fac2931a7537ce628806d08b61bfa6f8c2e505d207da6f7c2430e4137b61498dcb0ed537ae6e587689bd3022c2978771056a0a526f3c72d0e313796021803f0b81378e299849499f31adc67c4a6794ce36465a787751681328e0dc816894cf2d3c5308b4094c736243ba86de94c31ac436f4881805e220252ec02f005a0d2a52cc6d30622204a52ac7e10fd21da2528c5670da2204a526c1bd022529263668718809b02640264a458b3a064c2cb4a41862615a44094a3d821e0d8251cc2af0ed528d60348168946300bc016834e945f010c0208720944f1bfc4e0c1e71381284e1028bc893e70df455749eb86960d2415e822293cf159427184db0c0a117c2cb49d98e62208a4e6c30106d6271e1028332938b138c21b49c38e7a208a15ac769056a1dc24e0c2b1044126fe1018bc2937b1b34651401f941e007a4ddca0b137526e651389b8936b288c4da49b3945626ca4d7ca1f135d26265038988930f27fc4c3498393ee260a4bcca1b12f125d650b897492e727ec4b9496f940625ba4a8ca1312a102364f9808c929f27cc4a7493b93e224ea01ec02b007900ce4f48032924b0084492404d80560132024c02b0091012e015804a811b27ac0464017802e023200ac0150119004e009808c803f293400f49bb9492007a4dcca63003d26d6530801e9367299c00f49af94ba007a4c4ca45003d261e51e801e930728d400f497994b2007a4baca55003d25ce51c801e92df290400f495194a2007a4a7ca31003d24ee517801e8107020c00f40818102007a021c043003d0106020801e807b00f400f40338066007a492c9e7003d0216042801e807f00fc00f4059924a0162005c925001501e64c180789273260c4a84899935e2262441c9af110521fe4d7887e914f2704453487b938221ea46dc9c111b522be4e088ae919b271c4664937938e253a47ac9c711e922ae4e288aa91e7271447948df938a237a459c9c5116524264e1890891a7270c46948e5939a239247ec9cd11f924d64e68974923b273448e490793b2241a467c9d9119d24c64ec897285af24c416b41ab926206aa0c0c9310301248e4988922918b24c446248d1930e2342452c987114922764c3889c815f261c0574933930e25e2486c98712dd108e4d98422855b26cc156480b937e202a485c9bd101524264dc880a920f26d440548ff9376202a360c9890d81108e49c842291fb24d421148d3926e108a468c93b0845233e49984228617243418548cd92120c2a455c9070615229e485830a85af23fc16b42ad91fa0ab20d5c8d30355229646881aa8303233c0c0489d919a0602057c8ab015d01e645380789133229403c4059913a016244bc89700b1220e44c80588017220c005487f90fe002a43dc87b00152ede3698bb687b31ac41ec4d818d5e3602651c0171945325e0218c96818302fc06048918ae62242386c6b70e19315e0218c5699b30c5c6c84ca98d9e32a25dac6cb17690bd604a82f48393024c0e440d9804a0362104c0270411082e013820a81fb00dc07e4231807208c2119c039046511e601d8478889300a4224453d812e14f206bc02501ad31ae0218c6a90c3218466c4ca580623292685c7331a1532760188c9c892b010c24a448d80861232248c0430921124e0218492891f010c247446180621182026c03d009903b601680ec81df00b407740f1805a03c217ec09d05f9074e04d81d2809300f4024404b807a012a5d5c0431755044e01f811288bb00c422e40f3805a03ca114c02f04510926020824888c700c4231445f8062117a232c03108c9089e0178226844700bc1114225805e0892110c02f044136de0168db69b0713fc6c143e780620f9a6f0c73f1045377e18a8d929bbb01ac1f54ddb89c218425f2c48b0e4126de4e689b717c9376629b8529100114ae3fd852b1005375e02384be935326cc4d44145808e05126eac3331227270c4894dd38ab231626e8c657162126964e689a49b9f115c3804dcd83720eaa6e5c78b0f1a01b244fc89f00f1372626a87689b8f0ad414b4d4188e235026e2c17d0669226e02c89831135370e32b85590b4937060c986a29b7f20441d54dbd983225a26ddc4670b7921de43b800a97bf2f7c1d44db9818a0cd249ec9c7127936de059818501e107be0f781ed075136d640786c50d920a5c1d44db385620ea26d8c2e1076136be3a485d51049)))) (q (q (ReplayFast.packedGroup 6 0x26e417f85eb079621c440e8c118e6e3a5450b4a319022177466648379f6e0da41b689f70bd63042032c06300c221b47d0886d0022003c006806513120d462f38c4c80cb19145058a0f10da0034008800f0c6a25440328fad142e154430e84450afe256c61e8837103a1a1c7da865714560d4442c4837941e19145058fad142e187441b86531f5d20de032881b0c3a283c3228a0b10da0034008800f0c6a25447d68a17106e2fb450d48378aa211142bf895b178e1abc2388b870e0a195c3d48855145501965078645141615440068011001e187443682ff101e0194017881f104217ac2f38983140e3ee450b8efb0e4a20dc3c789791462287c4c386b71e5633227dcc2ff0022003c0068445062a280c186898706da0ed47c34fb59986169450d84671f693ede18689fe9f5f2e1c7d74fb5901e0d4c40d871c9f670c544b74fb18e1203e47234faf8e56286a7d6c80f006200bc39b86fc9d2b0044007800d0e561d143a1897912e63a545034fab81aa3ea6223843f16dd3e9e008800f001a30ac4b7830f197a261a7d2c90713913e8e29786189f4320f4186831507c53e7e40885cb19993c6e2e38f1a9aaf081c6ab4f9d8f261e440364f9b81d20d227ccc06900ce1e9a7cbc5a91f2b35b43844f9388e20114384888d911a127a7c8c74309813e3e23a847716c93e361ef83e100d931ce41d88390df606546394f8b82be18627c4c1d10d553e1e2a880d31f0b275c2c14f83884a12527c0c54d0d553dfe1d582b307613df616681dd04fd3dee10e86fa9ef30f2c1b582051eef263c48986e11eeb201c19949e78aca39f43188dc50c2a279c30c4f738366074a7b8cf210dbd3dbe35a830312113db61e5836d06763d6c5b6c1ff16d9395e3658e569ed70f443c0882e9ed31ad418188e49ecf0ddc1af4f61807622547b04f6587821884600c335180216027b1c6cd0d9e26ba7b0c51f03522d8a7afc55b08d216a27aec23f06f609c27adc0c7060a0cd27acc3cb06da244c4c7833b0666033c063880706061b84371877f0f0210f45b74c358b3616740ca8c349eaf005400b803e9eab196c6344f538f761c6a7a8c02d006216827a7c5c11e9b14cc6354f4b866e2fdc5f84f4988b635527a3c0970122128453c4f458f3220e27a1c65b10913d0632b8b209e7f1e646774f3d884a117279dc5530bf93ce6437883c9a1f11b46874f3782ea3ada1dec0cd07793cce48f89dd1e650156012802300aa2fa475189f492e3048c46289709e6b197c5934f3387261d4c4254f31939224c42fd4f2f92462752796c5831e5730244854cbb86da32ea794c4a7084a117a73ec5650c62166a442c0d31cf9198e44286629e4f10b4296848c9e2b266c6278f149e4b30042c14f238ce619bc7344f21971623fa78fc0350072294c102825498431e8c6104f199cf6081454445918b223c6278ec02d0062282c32285a08b23026c04f85910d553c6e2b1859a9e33026c04f86a89e2f00ec01b85a890f31b0c43c498191322d8c4c086630aa62254220861f0afd2d9e2e78b669e2b11c4789c705100a1692788c3c510613b2618b8ec89e1f1df44174f0d86120e52785c6bb045a1c1a784c5971e0f109c782c4ff08bd3af63938ebc9e07154c2bf4ef188d23bc2780c2c904ad3aa60f18ea89dff244c19a49c38bda270a77ec5511ac13bee37d86ff0e7a117277ccbe119793bde3a188229deb0dbc65d4ef397c20cd24cec7b508de26746344ef18ab61692777c72510453bb62a885a493b317b44ec4d45821217646a24eeb99461862774c52d09cd3b3e76786109dcf1e1c37c4ee585661daa771c9c10edd3b8606a8d049dbf15cc76ec319102538ae39186c31c553b6e5a586b116793b6618b8ed78da6204a76ac317173113be2fe84ef0c053b4e022849c9da306e40614ecf83721862766c2470e413b2e26187689d9309041af4dc5830a02cc07643bf86020efa43cc72710f132160848c851c910efe1df8dc49d8f13ec44a4ec5876a0e52761c3c3105e0a841c943f787f20fdc5b14ec18f0226fa75fca730026005c00a898692d72774238896a9d7b1b0c1c64ebb8ac6167275cccbd11da21320f4c1e910253ade316888312f93ad62f288209d6700544b94eb1802a26d2757cb5f105d3ab63d58b449d57172c2f28aaa9d531d5c1404ea788b21c02752c10902813a8e48b88c302413a8622c8596877b272c1de8e9f83f62dba74ec4530b2d3a6e46581529d33155c06685809d2f2e4c47f4e958d5e34c2412c7431049047632f811c98b3197c62c8c68824b03440924e93907a20ec3d286409d23111424e4e8f8e5a21e22ebc5d71c913a3635a86b310ed3a2e2aa855710ed3a2621c86fc9d0f07b414a4e858ad617647244e838aa22caa740c1090bae120c2e04e7f848a122c7344e7d888a160a73dc091012a096273cc4450afe20145e2483f907e18541d98147072939de06685829ceb11142c34e738bb227da70bc5ed1c2d39c62aa86bd121139be36982890ed539b62a889089cd70c041df80d5066939a600b80130081399e3ae84f10ebd390637e86f903ca390272fc6c30f0e397a732c6c50f261bfa731c045094139863618e5f8e461bea72ec2050dcd363641e88391b1a185272dc795107539662978d829caf1eec38c43bd86020ef22bdc337100a15ec3714e5597ee0cda729c5550aae) (q (ReplayFast.packedGroup 6 0x26e4069833b1e4a3ee27d3c00f001a00444c3897308d23f8c3b98fe906fa33344c18a0b01a63e9c4ed884b0f5221c461c4fa78aa600b450b82050d5e27c40108c5317f6316c4728bf10b020cec27c843f0c460f1c7d34065801a0044007870308d201847fb816b1ff201947fdcdb113fd0196008800f001a25cc0168a1700ca2fdc69c4ff9801a01843818ff702d60044007895108d21dcc75d898700ca245c6048a2306fa33344c18a0b01a6154c7e685811372187466d4ebb801a004400784691b630ddc4da40658022003c006897308d23f8c0168a1700ca0c7c1028db106fa33344c18a0b01a63aec19d4fd7805a285c4f8802109f210fc7d3cfa7112536c63818065001e3f5c6d882489fef0194007808702223f627fac11106cd033e1e980cf06753fce32f8c68982315646084ff1840a346c4038bc49fdf1eac4254fed887a1acc3714fa793d20084182830310e53db61778414811b0ff41fd808c988f08ac1384c118cae169a52ec5450ff111a6008800f001a11a44da49a388d61272234c02d142e3fb45058011001e003452e898708d226e44368821103e17ac2f385d11306281c50780d3088a15442c189611716311a234c8710022003c0068469131220962f3882488d33f8c7f68a0b134628ac007800d002229744c383cb005a285c4f889e9004211144108fa70bd617444048983141e034c2c1895b12c225944af8c3d190624644e78fc7197a3dac314862b00b23db44ac84690a7a12624d1c00f001a004452e8987079600b450b88671346280c1808fa71822209a4d1c06507fe215c1af885905d2268a7ddc95f1f753fb67f48feb90e217744104fe9801e003400889b49fcf0fd45ba4fe58cae21327f1c00f001a00441b48a5d130e3f8c1b589729fc7288c3a283691fc129760328a5c9fc321c440f402f805600bc7aec7331eb93f6e2a885a89bb3184429b876899cb066c0ce884c90bb21743f08858943f04242e9840c91b3074c354402d806200bc511802d0f32337243ac2e7049100b646c8a2b001a003c00889b9144600b44c3806500c60184018802f19ba1cdc1f587730f0e1bf45bf8b69143e1ab44bc89d113921eac4d48bf512ce1d74425887512dd23665118063006200bc4328737103e2dfc1bd8fdb080a101c17e808d11b237645d4402d80ca00b40178ce49fbf20bc7eecc1912513f6e032800f10ae216446c87cb037a3f6612483669faf01941af836702120e1a163c2d1058e105228ac5150a793f5621d8b6e9fa710fc2bf4fd190ca21624d1c67513453f3e31088309f9b154c31085809c7b0f1c71e42a38546105275dc3b3075517362e68eba9f970a441d84fc98a3e1c1275cc6210cae3ae274fc3cb082908061008e9e9f8f197c23685a49203240417a4fc58e66208a7e1c43f10f53f064268c490cc53efe318859e9f7b3be419a4fbb939e32f24ebc0d313ae33227dcc011001e00341d983cb137221b441e4fb593121d0c7da4ef39de620ba7dbc7b1113d21d613b88749f6b00c4015854d0b9e13027d9c5650b3d3ebe4dd8ccd8b96158c6664fa78022003c00685d10bd6179c5078983140e3e862228f869e3b0044007800d1376177478e4f9f884213327b2c55301a63d92792c011001e003430e863512a2154c2c04d059e4a105c0bc81771a093c960bf817b1a093a2e0ff8e8a9d4b19ac42c4e9585221daa36ccc190db220b2739c7bb1d1d1b665fd88e50db215fa518c54d098127ee0df81b90759268e33b808c80cb0044007800d00ca26d246cc7cb0f920232032c0651f6d220672988d9041120de35986b510e50196008800f001a20dc4dc886b001a003c0088837137201947cf8a0b101e28c4440881d103e285c2ea85d906d2281c4c1844501a6268c739837b13f539ce50382ff1a3708142228bc5066e20147924c478022003c006872b0e8a25e468d8972946301947cf8a0b001a003c00882ff146230441da8fb2946301941b4836d1ce620824e3c9d70b0d268e17f8993132a302448c8335188e161a41bc3cb00ca3e7c50589c7142e268c41b82ff1d29271e39b88369347268c1b4806506da27dc016802b1d49268e41b80650022003c00685d913060dbc3a289fa906f0194008800f001a20dc1b488230bb20db44c1483780ca00c401588370baa130440e882300ca20441aa86950b7d20de0328837122a245c5c58c091346271c4fd837b0ba2208a4e3c80f1102285c0328f9f1416281c22282050dc620142c149a3940e20dc48989cf122a2e2c4078881142e01947cf8a0b088a0bfc4f889e90022003c010800d01a6033406a89f70bb2208c1c2897307963e9c72e8d310c521e0435986b516dd20de4078881142e01947cf8a0b05fe0044007800d106e034c4fb85d910460e144b983cb138d20de17f83cb0669019617f8011001e00345078065137220dc5188a0b061a261c7d089831f5e285c43889a3103a179c503844507963e1a4d1c0d30022003c006872b0e861d144bc8a0712e608144d183369f5f003c0068011061a261c5188a0b1f42260c507806513720bfc4078031005e1bf439e87250e7e281c4bc897313463bd41e08fb2934711c402280d30aa224544878917190630f460488c3093e330c2c089a30a76194c30e81c31f5b1a9c40a86a29d473a8c19b4fa1801e0034008830d130e28c4505883700ca) (ReplayFast.packedGroup 6 0x337c4b48a8718322056310882c8ec3027c04e807d00fe1ff440188650fb1017e81085dd17a21b5c810809f0132017c53f90230ec229ec2ea87431a491d863b0874514de408440a844517a22a3c356809f013a409c3ff87730dbe264c5e585d10bd62a0c5018a6aa04f1d84810881517a22a3c35687a9053e027c04d85d10d4e2a0c3298cc18aa2353a3b0d021013e02748128a831982409c3b088711005409e04f809d10e22002812c5d120412f4636b90210d961cac5e8839f0ba22a0a692cd25086212ea7eecfdd082d408e2158462a04321c42c8501f82ce186280ecd331095406e2cb90198856117a5ffc5dd0bce2ffc53f8a7b0aa211c422285a50dbe405e62989689df310ac77c4d358f8634d25ffca830ce22ffa80ac5591c0e3f9243fc87f0615404e2b38e9c98f710e463d882ca0230c3c409500f81d2166a806c4bf1f061302659c20519662732782cb5d1e09402e1b1887506c140260c98ca5200f006c077500585261dba789c34b068e06447895003861e0d1c800c3d507ae01b27d8c3110d920d2c1a386fb0dfa06442868f13858201b22adcbc7187a3c4c2d285ab0f6a20142ad855d1f613c4e5e38c3d1e250e0e1c0838300913ffe49989e09ff7158c7fd4ffd8d921bfa7fdc5cb0b2d3fe6287819500d915862af85609fef24d42fd8f3b109a14740d080a502e20b5444c88a316c6232c43d8e8d02a20c1c4724ff19fd2192c62a800307b620ea6ffc6030bf606840ba8dfe9fd320f441c83dd00051e563ca83e110793dd64c789131eea1b8a7f1c54d0bb61a827ebc72f047a1c6a67ac77f19e93ee63188f1a9f6b212c6248ce505962d8a7d7c029004e1b9a7d3c9f514d2226a7d1c059135a1e0a7cec5651f4632c27c6c0bd1499260e5358015002e004c4c14f5790220d7c1b181bb02253d460c880ec816f0d2c05b8b9c9e4b218c66f400d801a3e32791c00d1e453c760068f56984300346104ebb801a3e7272dc00d1cb531ce0068c72986b003461a4d8d801a3632749c00d1d2539fe0068e7e9cd300347344df3801a37ca6f6c00d1bd937d60068df4810700340414deb801a37aa040c00d010100fe006803e810b00340424041801a01026f2c00d1bc9010e0068042945f00345174df7801a37da628c00d18a131560068c549a77003469d4dcb801a372a5cec00d173932be0068cae994f00346534003801a000a320c00d0c812e9e0068ba6977700345dd406d801a01b25bdc00d16f51e56006879496fb00345be4cdf813e026c66f4db1832a06241d6464f9b62193c2f089b48c9f193c75d883d10d626d275dc64f1a36288c4a78eba9df3143422f4ebb90221e7c6b2845f0b3d36c60068a23129e000c0068a231022193c2cb850d1a36117c2cd8043007a064441e8db10fd212fa6d8c7ed1445346e3cc8a22999b195c424464f801a288c4a7864e980b13fc2724b6d830e05a2518c6b71211288e3228cee94370ac414a4a178d961c82507c447087e2db2505c54d0e5a12ea4fbc20303fa2dba443c00d008200fc17f8301110e25ba4f8c5510e63034c503446982220d82010c37b0e8a209a008c74517a5003e77c8bc8801b0044007800d08d2008450589f6878f255c018c0451cc6145424e40218022003c006846900423fea015c781079a20ba010c00d0022003c01589bb022a00844dc8f1d136900be0da8112805b1f7c3534021863e008450d8469006200b44e78b68805b11a40108a1b063e00c4008800f001a26d40168a170022003c006802f1ef225ca018c02d142e0044007800d0ee61dd44d787bb0d9600c4031c72f13d900c636587bb00c600441c38ccd0e56395c38d824705fa1ff42a68c968057034c0168a17063e04540108a1b08d23f8c018802b0022003c00683c712e60e1c4f88a071312179c3988a30940f11146028ff093e300b450b82050022003c00688090aa20cdc00f891513e22e2c68d8a0693e31cc4018802b0906175425e49e98bce20721e3c011001e00341e38468804311a4008800f001a00841e3c37b136901961e382070675018624785c480431c0c234802d142e27c44f48011001e0084006897300ca3fa41bb837d130e260c1028a0f1376177478e8f511372187465e89cf1eb201844c44a0f80ca283c0168a170022003c006897308d23f8c6d88993132a302448c8a2306ee0df44c38983040a034c664833b0c3a3ee26d8c02d142e0044007800d12e611a46d882051ff536c6008800d001e36c40168a1700ca1abc3818469178a262451185e700c3153403041ab829a0fbc0d54db18022003c006846914170df44da4a0388e21114769406180c200c40158011098212e440b84951bc6022446c43c98a9a3e42032c011001e00342348fe300ca15ac3338a1f1b620044006800f130625cc4c38387199a174450585bf01a603d41e488bd024201147da49ff98a62f121e4c02d142e08146298c5b1a722fc419d833705560f247eb49518d321852032c011001e00344b9895100ca27fa4d1c045134527fe501802d142e1abc7928ebb13fd3c960168a170022003c00689cd0602243c4838a230aa63eba515c1c701a20602046c3b506023612032c00d0022003c4a8802d142e25cc2348fe300c601941f683ff011a0fec51582fd1d76261c1028fa71786264c4ca8b8b1446302448c89d106fa33345b489831416))) (q (ReplayFast.packedGroup 6 0x215c8228366a18b016c10e8f7b0dfa143478950c390e2163a800c05b2001430615e819507d142fe16082bf069d00b63ee802c9d67016c00b8eb2a08f016c1b1871d208e1c6a85ec18920ad37360df8dcc919323245f850bb8b36167c2ed845ea173016c321864700d942de4278d3313dd42d63b7876905ca0a52859c05b002a004c00b896ea1631da43b686d3215f0b8c14a479580b61e5441c450f80b6116475086f90dfa291428782bf00d935b66b685aa9da3203c40681bd1da142b6296842d09c942ae00e84df052d42a6399871aa14f043c1b350a5842237c2851c48d2143006c0895057836a415a3f6c6a50fda1a8a84fc18b03a54276391871aa1371ac46768775067e1ecc3708cf502fe0a9c441889512fa2d8c32e862ca1331c9c38d509782be0eba84ac47f0b79424e3d58ae0a123176c2a686a2a11f101c2028ebea11b19d45ca508b8e8e200a844c2f70ffd421e33786731d7d04360868080a10b273c4af8d14a1071dcc29d87f894d729ac134c05b04d20122840c2af05f941fe0568150a0fb259c83dc8ed152541e62e885bca0ef11146c05075848e1c6a839c8e520e3276c4284d4b9a960cfa837c1e105010696330884d034a16b2836ca9320d723b46fe506989c2138c24650678eea3602832c44520c711c46c050618aa212a282fc7430bce12da82ec50109cd416e7d2882ca0b32bc41028abca0af02e40b4505580b6216482388549e3b016c0098f1ca0a715540ff8b70a0a308ec1af504f83220faa826c37b076207b4124504b880a412a3e8c7d110a9412e3e98856a093016c00a8017002626e2823c1bb175541161748e68a08704442df4e6980b639a2820c041007e0d9a531c74d14c5355e3bc8d56947b0c6451e500580b6061403649f7804e27da507c027141d3e3e01d8f8e9c8f00e47234f6586023d92726ca191c9902361b5808c9c7b0dac71e4f498f363d226f4c5371bd1305635b8c149bef20346fb4fd78f8e3f5a6f7c6cf1bdd3be636990049d530a847544e278d8e389a743c2e11d0d0a7e296829e8ddf1bbc77c4a1b83ce286a7b1c6cb1ec512f625e85270981324602d80150026005c4bc4a2f992228ba017c0b9005d40fe1b68f86945f016c0098017002a28ba81ecacd047e2d1248dc05b123539a600a8e68918b23144b249c386fa270a81dc3ed109540e600c8217173940de214856308b940d618d8812a0672fec68a502586660cec18280d8a043360c3084f838efa1dec5ba4f67808a0dc412c4f25861a04241ba83629c1300640764da5861a2e748188019201535e61e08ef29aef03a46b1c37f069534d61b983469a5b30645b44d17878220ba686c3851045338e18e881299bf0c544774a9f8e6e208a54dc1e704452a5e2f1859a951f0a4c3b54a8b87963de4541c9cf105d29fe11b835e94f7006407842c9882e107416482f494ef00640f28b9c94e71edc42582d113dd29be00d80ec91c33534425423391c208ca535cf911f0612fa516c95f1f9927be3578706929f0c347b345918eea1ac467686e1076607e41a3444183ca088a19ec3151b490a7e216848e80b7358c02d409f8ab2195c661405b80b629fc2c885dd152d027642681a50b4d026e1e780998c5620c203fc629088215fa02dc05b152d01f621c858480b7016c2f5902080f70df4411405f86c238241b2405b952e016c54f8d630b222a0c2a88a6b067a2a6c04f809b00fa01ec03f829f0bce1a9c66f8a7b0ca60264543805f12d2330c2d38a8f01ea02744e7895f0afe33242228a7315160ddc36cc725103d027665e8c2b14e629dc1ff8c2c80bf154402f8bfb183216042bf8fcf105a10e4222844108760ecc3b982ab1516338c37c872510362a3c68b84710d760bfc694408f8db2112202dcd630b22027c04e809b129e1a9c329805b10921ea44008a97150629ac516808f13de179c39b87450e5629ec5458a6f151e280c238855b1285016e54185a3108a01fc03d809f0136358c4a786a70d0a194c19e8a9b0b2215442bb89dd13b6313c60c8a970bce29ec6618a8f1af2016c417494f853e2a5a02dc05f00b60ecc1e583bb14e629dc18788130ae615c430680ef129e0ebc0f3834c930b15c44094665882226143324d0b81a60cea63dc0f90cc2169a08ecc3d17ea04725c6c57317192a0e5419025152d2ffe4ee89db12be306463d857e96af03fc7e64a93877620ba430c3cd08290cf6437833c8f1f138c308433d867a2a5a1cfc72916ad0cf68198773013e026c6bb86a70ca616442e885dd0bce17ac1cf8f25107a0cf469a8a8f1a1a2ffc545433d876629ac53f8a8300be01f403d807f100e2184545878f15261adc5478725103e0da419e8ebf1f0e10e45bf8d0b00be390c696857517310cf61a0833d0dfa258c214881290c31ac44308a92873f16442e88a83206634343c4839f151540ce6bb883891ab23540e45031869602c45ce502f8862123a130c36704c20d82816c78919dd40ae0e2841680bf017c54b50298c3a30aa813c167075d34963ba86e097a304dc07947618d221ffa04cc07d00f601fc310866b150d017e04f809900fe408402f8a8b0d861b143638bd114f6175439e849509761bbc3b04bd180be2a2c36286c3151e408414f809f013a026c03e807b00fe343439b8a9b0ec21dcc2ee88710ba21a9c53f88011506194c2a887d91986) (q (ReplayFast.packedGroup 6 0x335e4c7899b2336466240bc72b1b121d143a1808b07da0bf43ff881706c60d1c07a9017109a27744c7899b2332466c5858b29169a335c5a3519b9b1246528cccb3b16422ce4581919788e230528cac6e314c62b841028acaa02f2c345aa8b2b169211c453390170b55464e33487131f3a0e7442083ff0aca00741f684390c22134c270845f0e5a46265a98c4396962cf45a28b511fde310c5314ead9d5a2d2a8c3cb3b0f562ce28bfc8690d411c4e00e87130e861cdc23047138cd245fc8c9801d0e72117427f8ef90e461bd4364831b07da461c30b8713074a1ea40fb822b16a6212c4ee899b23122d128c9c7390cfe1f248c38712a2ff19a400e83e708c6141423084b322fe1f8435051918cfe1f248bf518f8cd218428c6d0e71675462e1a3834d06ea03ba8c4ccf90e162c1c2388b249b13362459d86b71671461e364833ca30b1b3c4095183909a310c36f51818d9e40d2389c6f50d920c6c00e845d09fe141430b8539074a124438981f6a2ff18442b2846308c214142538538895f12bc8bec50508b945ee03684db1bd5425e8009096a2f306ec0da83b0a2ef2d1c3108b2ea2eb11c42a884991796242a8b9c20506d609528b8c31d07611e3e2b8878ea2df17042df8533205d45b611787af8f5e1c1a899c015226545ae282850b0d55414e5e28e990b0e414c2bf51698aca3e746c18618a2cf1efc3e08f1ca2cb1ffc3fc82d9055e1cec17e4c938a9a324a8b1c309120d4586407834aa2bf1b0c394821112c5457610c834e8b9b03a42e6515b8d861ca438d4e1b8292386a8acc101070d143e36187270a1d455e0dc83150762373415982969feb1a0c3409157048e3fd44078317220e1c827fac24706ce3fd42dd8deea2af0c640098247214d45560208366a2a70f0468b8f2f0729454618b8080a29f04242e985c3188a21542038baa971f1f2c5c750958b9242528a6c23b06cd29162028407002d03b62ce8a4501d9452e11d8364a293167c0958596a28f1cd423e8b6aa28b04141b2514389c61da2883c48900853fd67fa8367214e441c889913d007d3fd62038ff4a2830f2c20b513586f2013409e5131a26244d21cfc6c3073d44fe36787210f8a1f1c00a513d89121c8289dcbdd2273043c889513785ba1ffa89ac1bf0a6e0bac899c013002e26ca898c537037e0bac00a512f85460bcc12c4125838e0492896c10f0ade1712895c0c913ed44a63e287c71e39449e40087f905760bf2892c8db112d448e27190b4a2430c341b98d92a23f12242458013008544760c681d2a237005c0098015003d4466186837321f939fe1238e7f0b8914560c980ee8943127428a84a0a22f0c341b99050a22b01b422d8596a2271b3c366803ea2232e7407780670445443e38d8247145d4436293848c992f0bf464b510b8bbe42e42cd5109842e0d2a883c7d50fae3c72882c04d0285440e2a88d289f6f1ecc7db51018f561adc6a750ff9b3e215c3e48f1ca1fb08fc1b150fb8c4218027dac7f50fd20b0a152c2a50c293b1e2b28cb1054b18440af84db00d905e61e5892b139e277474f841716d232f41528fb502f23b1a15ac80d0ee20ad47434c5d882a317419950f986fa0dec02450f78b9633527b9c6ab1ee61a82878ccaf21e220ec41c864d001943d61cd8397060e0c241e283c316dd43be10886fca0f70fc483d50e78f5635ac67c507ba1ea41ec426865321ce158c593887117da207459187eb1fde1a8459286471b95439e2b1907b101a153c8778b29077643d459390f710961ea44388bed103a2c8c39b8fef16422c94357876b121209dc87350f78ac643e4593507b901a153c2b2856321de2ca41dd90f5164e15a42b3801f03aa276c60c907b0ee620c487b90f98602305c56c50f7963e189c31289db123a30644ee8a81149628341c9839512123b0c13b814f0eae225c592887b0ede1dac35986b90a622c845918c050e4a1be287ac5630bba2c9a877c563164e17748778563164e21ac41050ef8ac62c9c877837715b143ce41e883921e31e7c00650ef8ac62c9c43585dd0602158c593854f103a1cdc3a2872b16422b0c5918c27939a1abc6134e2f8e3638bc38e50ed8c4e2dd2875c1bd037e3362874c28f0029439e48f8392a1cb1f5c42b50e38fe61a92870c3fb0029437e1ee83db00d943762628b749fe321bc7f8488b8d6233b43ba888aa1b7195c6a750d988e234a2151c2a705453fe63df87c100252a5e06e8a9680b7016c7fc438380b60e0a789c05b1e25400e02d90029fe3016c7f84fe980b63fa27d8c05b1f61003602d800c9e47016c7914c2180b6308275dc05b1d75396e02d8e5a98e7016c6394c3580b630d26c6c05b1b193a4e02d8e929cff016c73f4df380b637ca6f6c05b1bd937d602d8df49bd7016c6f5401580b60052009c05b0025005e02d801698a3016c6284c5780b6315a62ac05b18a934ee02d8d3a9b97016c6e54d6580b635924dec05b137932be02d8cae994f016c653400380b6000a320c05b0c812e9e02d8ba69777016c5dd404980b60122025c05b00952eae02d8baa80db016c0364b7b80b62dea5bec05b16f9435e39687c509021c7a86ac05b1cd2004c00b801500861c7a869c05b0c7a18e40364d258d623492868c3791c7d433e1b68f5aa19b1b1c36489b4a1970afc1a64eb180b6005c75850c990ee22541818e3ca18f) (ReplayFast.packedGroup 6 0x99c05f8de90dd646ac3898edd216214dc00b91c38e6e42ba8d3c0bf1bd2099c51a8ddaa26340041a64de9a39a37a48d98267234e47148f380bf0e2644c422591c2a26346cc8f386530aca0fb478390b10c321ea429b9131074a005c3b78989215e1ab43658c9110a227744cd894b23b6446a8e6c66b234d47161fd8266a34f37a48d9856504ce02fc389878f171a18440418085238a3c1a6f4c267017e1c4c1f391a7203e376c6f490b10a6e005c23091c38e8626d2858c7690eda20341d286189bd30bac5ae80829bb7184430b880d074a1dba133c2671bd246cc05f86eb2356376c20450af802626d26edcde9236602fc13386eb0e2619ac8d58cb11bb605a403390af0ed61ef42044de9817e099c37591ab0e26470c0df8de9002e42c28e3c56b23a1470e05f82670dd61c4c3c790b18e722a5a6edc5731bb6004a782c1b7010215cc30a4a979dba471c22e4a358e723b72133c2670e2602fc51a91b308121c4c05f8a35236619ac3a4c5650c22185478391bd233d099e38980bf146a159417582e305ba46ac4298b5d1e0a203c26d8083096612c454b859b01c603841338749044a3dcc43691e284cf15942cd8cef0162038c16e82e305ce0d8c8f18267070d28d61f391a710a628d48e186111bd214dc811806b216128d61f38a35002e1864231880d238f01ac85a485385d637ec85840bf90a602fc37591c70aca47348b451c790a61cdc8e351e99a663fba8e3c71310a6471c05f51e5971a476430851c787fe471c39c91e4a3cf004c297901ea3cb1bac18a8653130a1bac19e8edd203e1c8c00f51dd862a261280fc573203d007e4d989bb003e26bc4c4910112f1471e5c691d9238d46ee5838acb16862c948f28ab2a20315448804edd89fe109c22e44a795ee2b8c1808394817f477405f84090e2646ec42986eb094e114c76e8082a3c7038c07083e5058601b2253c8530e6e477405f840905ce0bac04588530dd60fb48f391e3094e1c848c151e38cce478a8f3c0bf0e26214c37591dd081246ec64a51e588e23b4a8f1d1dd017e10240458d830e2646ec30851e196a62d2c5848b27168a477e7f784711dd734cc60a40bf90a61bac3898eeb0aca19ac05f4eeb8cd63baa8eec0891b06469a8c1cefb16a53b161808ec49df72c6457b8b4b164e2d1457183010aa2381e35b8e071fdd3bae42986f50dd61c4c20380bf102215c42b98041007a00fc8ec83630c2e46f40b48069030e060c22e8efb069a12cc3a0813d070d02fe40986150c2202fc8ec485390a61594775871322d2059c8ec8611073a21048d99182a36346c44ee51838ca60fb421c83fb07fe19a489980172305476e2e58de4a3b3360c2138084a0b3416456951d78b8e4082849d09315bd460e8248975135e1ac43ba9182a3ab2d045aa8b2b161a36448318b48a3a71eac4288f1513b9474633c801700263792810c5bf19aa3c7408784850085129e25391c89dd7214c8d98eeb08120bac16e90210ec245a48de8e7c8ec31a3c3b051cfa37a45a2810c8530aca022c81051c9884a12328e0c9d1152546b65a687ab168d3bae429856522d206dc8de8eeb0cfe101400b8013235a05a2775c85322d206dc8de85650c2213fc2138eea90a71c4c42991c123920f9c3a184610ae210ac30c91cd8746204a8e4c3e7234e472433491cb80263ac28e4c3e7171a471e3088571136947163a18eb0a3830fec429c71310a60f9c8d3840907ce471451a91c0a38b19fc30891c38ae215cc04251c18cd6185a51ac017002628d42314cc596da2102429c85305ba0bac8da8cc4a37f061c82b485387ce1c4c8dd861910a618428dec0b32349214e04391b705ba0bac8da84390ffe1cb43a183ed10a646228ddc5710ae6020a8dcca6716a946de2308465003628d28dac4b10a0a11928d4c06900d60fa26f7c4a7084a1182389d1a90e2637bc8d990e0a35f0f2c56e421384260b0a8d4c7131bde46cc00a82e3123646bc36486f5235146ce0df81b7196146c64c786e2a35f46bc36991aaa35f021c6f78565003a00648b48169234a46b60348eeba33e117a6f7c713003a37bc77586c90dea46b400a8165037e185c6c184db202d46b618d82e723430a340fb4eeb9bde1c4c1f38eeb037e4382775c61702ca43826f7c01d003237bc40686eb08c60f9c0348eeb0c2137be38991a10e7237ba8d5c2eb05c61daa8d4c31703ed37be38991a10962129c00e843908c60f9c8d38069002a0bac3b491a91bde1d0c67783ed231146a600c81690c2e005416e82eb10a61ffa8d0c01d08c2117436486f500d213fc8d091a7837e06dc30b51a18032005448d816905c6186440881f6902f101c20280148e271c4c40b91a1096602242b280191f3a166c8d2c18502d1468640b91a10aca3b528d1cbf51fdd46860448713102e007400c845f00d205a47ce519f8966166a5ccc3011181205e00e88171732134c80b40f18282050c0c580f0a33b1adc38351938ad616f28c8caed0aa22baa309c01d003215ac309816900d2117425984a70b792e6604487130116102440b87130112007400c8b9902d201a480bc73908b9205e389801d102d2e6633f8616902f0f9c045808923221022389c31b0e2615945cc87130aca0c6c00e843923261d0c22f806b09fe14148c88d130aca184433c85370ca63be47ce839d10820c6c81a81f1102d))))) (q (q (q (ReplayFast.packedGroup 6 0x468630683b103da4852093d1a10029007e02f830f017e476480f86f50e72117403492550a0a01ac37581f32472049c32986690cda007c92bc015051a09040fb412783e6124430886170d461a840b281d30fc247e48e08127230548e680f917b14aa48743df92391d61495639c845d0a0a45fe335917ea4a71ef48bd51d9861e13fc1f390010dea0ea4619913102ce4014145828723b1494614a8112a49f1594450859aa48b091c1af405f80be49142ee8e7d1d4a47f42b28743249b3c1c450524ba446402a924cb391592273456f524796be1b7a640c30d06ee320440981eb13d5491602f8ea523c71d0c2304ea58e6e017a0b1c8671d49017e0b191e300bd490e67c8b4aa0d741ac61552418b7a119c60a5205985623b44b34fb990620eec65e8ad29ae70eec1e58ad28c27041478e416399de058a0f9c56b0cce18420b1c05f0e461cec39c816303e602fc9028fb90cce11740348edd0ad6184c30b90571ae617141b3848f01160922094c35f02520d9a91fc3f115d148f62ef900ea4772c2458c9101164d481602f8739240a1c8c0f9923586622d4a914c84d2452481a916ce691e3a0d92914c7ab215d487e2df91cf8a66123a7dcd1cf1f71460e2b99230817302e401f4e83848239a20b1c1f3240a017c37a80891b061ce43918e8302c50cc657b83f123c1058e0448d83052a123c198816308b90cc62b5833082c7454403491a90cda185c0b1918b16a6460c1f88af6a15f0fc45794e838aca3b3a14ac1bd052937ce15981f6852b06d430b42859d062c720f9c05f0dd607cc37a922d0aca3764914876b1ff20a1465882950b36487c85742958d221a3c91a4285852a37cc14291fea45b017c37581f30aca48b291ad1650ed52a5e3368cb10ece06b43a4c7e10fc61a9a0f9c05f0e721bac05f8edd152e1da43b781ed0f7e43a40f98749246a0d9a91cc66d0c2e06b4353523781ce442a6ecc4e11bb148d60de8616a46742cc6fe91329a6b0c3469a518f89c2463a918c81106ce39a4912804085030e641ca82cf050148be27d8fa2a45b4544409522b817e2172913d0c916c54896408824106cd0a56033815d01060a52892d1250411488e058803ea43f487426d8ff90ed60a14912521d8ed20b943b7521b846a07da90cc23b05d9484e5948b1b15ca30c455b520182c602028a8c31922a10a662a88f70844b0c448c2405f8532017c900902c80bf0a6402f880d0aca3274231846107ce01ac3b4876f14aa42d43df822521d145662e080b11bc93fe63698ca3a1d21daa02fd1fd0532017c8fa874700d201ac27f8461241e18644508ecf194600647fc876d052a166c17c87609a5f3b3c26d87670cda32c23b3c15902c648740364749836a058c1b381ed010104d61b3835f22b200fa02fc2991a5e12cc05f921f08aa166c02f81350fc208963369212826b19b43a4405f853234bc259872d243602fc90f859b1142138422a84b12452488c91383e50da61d9c90c822500da3ed416186ab1ee60bdc093813500bd48a63e08ff91d61489e3b590e9244a0a148e5522580da0a540708082a44703ac071806d1cde26d2910c5c11026043c369803e9143184445086189a5f3c1c3a587bb1a5d487e23183e700d201ac30886190372328c6b990571ff21db474383668e9318543a49005016648767378080a4370c5c18c89b4a43301a4231859b01ce03ac070838723a9485e5948b4719862c2a14cc439240a0a642b28c9d08c21cb467791faa42b20441b3835f06ea3e328fdd20916a547561b0835f007e090478e42998532480467748a1837246f212ec70f0e960dcc8e2825d06c91c3e409870f06cd0a6690291fb05321cb421c8b530ca62cf45a58b51168a298c3d588a0853348148fd91fd017e117c034806b0cce19a46c1866d087248543a58619194647fc00c82f904760a6417687a92412475290ac61920ae35cc8ff824706cd46e65a08b4f16aa46e45af833ea42712cc25886a0a3f747f430891fb07cd48461f88af0a41f3c1c22f850b0c2148361f88af8a4171eac4b3520995ee0fc48c4520787e22bd2902c0bf0cd62172901c20515c9480631d8c9ca3ff004c0b451fd8c6232728fdc6110e9202246c15137a26e20c419f8b78a3f319a429c51f3861e47ca6a4c7371a91099e145876e817f099c05f91dd885647728fbc539002d47d639d874708bd47be3758812817f02fc31891eea3e70c6c11251a7901e1b4c8d351f18cf647c45d58854a3e319ec8c95131861e44c28f7c0bf2387470c64e51ed874a186a8f5c1bb1e393cbe1dd8f2f1979478e31891c2874732f457142678746099c05f81bf0cd21a2c3448de9002d476e31b806ca3a32c6c2a88b2884cf02fc1d1801b0ae2099a8e6cb17163a3fbc58a51c586e632021d1c0bf0c620e8c05f91c38e7232928e0c375190146ce0dd81b701020c640614f2f9e5e0e4a8d3c0c3010144de6158af0874702fc31883a2a163022c2044de985d644da6a4c74308bd099e21382668e271dd48e08b8b14c5099e133861a874702fc64e91b5074606fc3898669002d1c4e16e82eb1a910e8e05f83e7193a006c13385710c35099e0c481b702d102fe38980bf04ce37a437591ab2162114c8d983a323ce02148e143a38aca32c41d188eea16302fc6f486eb2356099c38991a7037e479c858873d089a26d2858d1a7037e) (q (ReplayFast.packedGroup 6 0x17e02f801f0a161cdc3a1863108c925e6170897880bf007c31a805e91131f2c844405f803e142c31b806d0d121a2c02f8d751d06187421c82f70ffe1ea444490e30cd6194c5a891b91092276c60c91369113017c6ba801f0d161a24285863700da0bdc3ff87c705ca3a0c33586672082194c30e86f5089a0b0c8718b5119be272444450e3803e142c31b806d0c0e02fc7a850418c62007a80bcae316a22bdc1e091d89ea30c547bf4e8380be10ac00f8605243a35d202fc01f0a1618c480b8462803f007c2b8842700be18426f7c5dd198927c66c489f09aeb19a4336801693e3263c4cd86df233104b65838acb164a2b8458b89f11565017e00f805f025a35d26eccb4d16162d1c594920d23a535d621385710cda1d0c39b8d75236e18626bac5dd249d017e00f84270ae2017c3084cc5a1c61a8a02fc01f084e15c400d812d00be18647678cc49a932d2c91d8b449a5f2c642a88b2699bf2fd461e8cdf161a2cac5a482851985017e335805e9a230be490c405f803e04b42b884271d9e10ac02f8d11084a34bc33480170f8e3b32697c43923f5118657d8b5507761182688c44d084e1c8c0f9923499bf48a44244cdb95ae08145604987881e08c24bcc2db0585183e80083a88743091c176425da1261eac1e58b4683eb1544661412da3ba007a094c5290a6e1ffa093c99b1295017e2b88ecf1bb2487400b401f825a017c00f80bf074207d40938b8d0c2247945cf825d241e0f9c259859b1a4e04a47a84127824e336c307497390ca367a307c3a100be007c096812703ea396430c815f1bba35220fac3a1024e04b402f80bf0c1e0c6c1d481f51a4d183e39587370daa349a1d0c127025a0e8430884ff1a910e8605f805f0c1e049c39b805f0e863c1c80f89750e8a25cc39589790872007c4c3820517e2262c5fa8085010600fc020812d241e194c7678d4900d601a405f8d10824f37bc05f805f024e3a0c3078cdf025a0e82307cef90c1e04aa1d0c3a1101e1d9480f90408ecb203c3078d7487430e841f383a10c1e0c541d882910eca26d469791e69bdf049c02f80bf1b5637ba688cd11101e0d9a688d25322f634448994dab863636aa6f7ce8300be02fc6f7860f0756468618e89b499bf049c0968cdf00bd0e8630c83a10edd04ae18d812a9d0704b430884ff23ea3a0c093805f025a0a94145861502ca184427080bf23aa0ea45ef91f3234147565c68b9f057a26d43698df51be20052741c05f024e04b4152828b0dd61dac37a8e8323431f941614e83824e017c0968b9f11dd049e02f8ff1024d12c611a82ec824f04b402f84b11cb23b3c741831b017e049c1d4828d0cd20052093c12723ea01ac00f805f025a12c472c861902be0faa230cb41169e47545aa4127a342007c02f812d0962396476784611d060c6c05f91e3075207bc4e081f50cd2049a8f1c43907664762258c05f1d060c6c8d0812d017e483c3088615096612c41f3816502be1a8c0e988130b3604a60f88128a3b32d2c5a891d516794686096805f0dd640d474151818636495a807c6110c2a13fc0af806c9d0704b402f91e51cb237be80f89b49b671b2c6934461825a118402f872d1e0e407c8c089b48c1b0c6c36781270487090c00a446180be04b412ec6eb1a4d04b62b2812d23c61cdc096c05f1fe202fc02f812d0aca118c035801f08c21d1c11484b300d237bc1f391b50c1a0972282d203159d09762b989b4825b1c8c2b98811017e410402f801f0dea09742598565095e3b742b58ff10922485422e806b00d2204440680bf1d0615ac2b292150bde204440683eb03de049c8fc87e10d4e04b41b3425d8e461bd42b98811017e1ce412e904100be159476e845d0a0a01ac034856b0922007c05f860d87d64854408880d075607bc30681270d421f848fc4295934a1d7212ecff100bd04ae14983b0803f017c05f830f003e04ac285859521a640046d991308257007c2b2805f061e04ac12e82950966164c40d845f0696204c03581eb0e8a088a14ac01f0aca166c071805f0256097418780bf0e863c1c907900f0cf20a52807c12b00be007c2b2825d201e02fc2cd87431e0e038c9288c2c84bb0c3c8f7412b803e159409584b300be164c8d08f07203e0c3c05f923d0b8e494412e51a18dea1c3e22d91308257007c2b2859b01c6403c02f830f017e4684095872d1e0e07cc928870e825715942cd91a101c6403c0958f070e96012c9078ecf0cd2470c04183732459470e187820f002a0a3411a82f907520d0c136412b8aca166c07180eb061e115409551a181c603ac187845b0257400403683a9050e26d200fd1c3003e12cc23086f500be02fc8ec901f061e04ac40d85eb173904ae05f805f23b2007c25984610dea04aa741c6690d224682095c1f30bde0c3c8e0837502560d8200fc01f08c21d0c00f84610e5a3a0a8eaca6316be33b28d0c015024e37c416d87fe9d07007c231806b00be118405f91d9203e0c3c0f992150e8e48e48d08e83101a1b5430881f10cd247541b3837524a1468618782230882079c1d4834106bd3a0e02f80bf23b2007c23191b500d237bc90a901f061e3a0c308866924ae26d2741d01f061e462c82081f3061e468490a86170d420e843f081f723f23a0a91ccef9136948560b2866d0c2d007e39b801e852b30b41bb829523a9007e37a8e61003d) (ReplayFast.packedGroup 6 0x15c2a685db0c623f8c66287e9035a060c00f81d3097204cc2cc51e78b8e165a8f0caf30f562bd28b0c0e31f65433660586c72445408e044866d1b153efe4d489de826b04d4780c7990c6a33ba379c101007d12b618686ff06961b1c364924a87171ae4382419d8b8a12b42df413596a60e2c3c386c5026a1bcc0ce86ff043e085c85a84e3136a15cc64a4b918aca03ac8f34a1f82ba18520cec13507161e1c39c873b0de62d440ce8b08849f10444ac84a6833b2b8c57b830107822b345a286c50e9a1b5c1f88e671226266c50f8b2708e22e440ce8ae315ee0c041e08a951442212c38589db049e306448e833907463b0c417817d245d2e464898b911791287e2b58a1f156a0dbc77a8335163203147df4e67923e27741c9884b1ae309dc6b84123834e048a513c3c106020e4a279c22f1e0106763d48a270ed5048e0ce8122894f127424f84f30a790e2e1c58b52878b071c5ba438b96a2129c09a87390e761bcc5108a5f152a2d145a58b0915ee1eac35b90cd23c22c9c6a08999172630644d289df10923fcc329838b15ee2a5452f8a21106220bc30e877309f61df4711862b1632159402b859f0c22038c811438b87860f141c58e671c4543365a28b4b0f562b3454a8a210ad6458464a836906ea433455a80a112ce0eec1f889dd13c6266c447816919f2105c237846b038a391a8b0c30d0ad6325436386c90dda492c8b04d49926e0fda379c6f300bd129e09a873916a62d446a48b4516962b8c57b83f1078247847f7856b0cce276c30a891d028e129a8d1c0d306de04826a4cb5316a218745a28b4b07462bdc4e483f123451d8e1d78763203e18644088571075e0a4c4da4b5b854a185c4088763075d04d609a86f30dd21e1c39c879d18a2480c329815f062a0cf46a48b5b0755352602d81911f6635245a95203a4060fb419e91e0a413434c658520382be1fac3f483150756016c8fdc18d0d4d47e621b80828cff19fc5ca51f7961611c459451f589861d7a870c3fd21c104d67f88134a04f0c7481351f3862a0eba8f7d1ab037e472a633cc671095479e869859ea3c715c48eec6150c22057c26b806ca3b718742618610a343059c5c68f7f23b112d68ec86a7096a1a9209ac1350d8a3a548db873b003e472c8d0830f0dfe085c8ed51a18d8a46dc74a91cb0dfe05944e08b73234208841fe812aa3430af410a91a1075d476e47785710ae6020274ac7c11d29476631991daa3ab0a7c2e24061802e3c7403051b789c21efc3b4413596a646dc09a86530e722d145848b4b164e1eac6b5cd6b1a8146e631885969e1f0f4478751b78cce04d28c5c21f22610a1e8968286a0833dfc8694135826a159400f863100ae2e3430885970b3e177c6e29023a19a1bfc10f8217200a135c4da4f838f56351a242c4dd002d0a1e25985c4826b04d45c68739003e1214143830f219a204c37f8571042e26d2143cb531442297c54a8b4516322c245a88b4b15c64784593855107ea0fcc1438471139e316404d8f8316d125e65488a5b143a05e45a64485826a15ac39c81f3053e2e3481185c484bb0af41f5413596a2007c39d87390c6618dc036848504ba04d424883150ae210c4409425da0020c3c10f834d0dfe1b1c364922312f209745adc3ed23c109761878366826b18745938287139e277441891b707660c5412e86eb1efe0ea430582b1026a1b1c21b4287a3162d142388b08826b0ea414389790269121639c86330c6e01b42b5848520020c3c10f8813069a1b1c36492230b8a0a7c5ad8042890b1ce4319863700da18748208467053e462c4e789dd106246dc242825d87da0972242c48508ce462c4e78831076634f2242c56b0c36059c14382830086121405f518b933605a45a950418ad617140879023867a12ce36386c9007d097612e8cbd15cd097612e884a82d32d1460a8b4a817f15c400b81650c35007e02f801f017e142c318816885db406469341698e5a119205fc72300bf007c31a9041003e142c844904105da007c28584630ae2006c23284b3236a0f9c02f861b0c6e02fc8118169035a21a43545023803e142c82082ed08c615c48118d2694ab1f2c42d40bf803e142c82082ed08c615c402f863707ce186c00d8465096646d4811861d087202fc0b481ad0d52295490491b8817f410400f850b05da408c1f384630c6e01b4133801b017e10e48e99001061e0ea4158918aa3a72d448ec905787962b8a4bcc97904910bb600f850b2082422400f863505d93a968428c2a85db017c91582ec96bb20c45a842ed85da3a94213857100be007c22684250c3a415c5ae87a9226f2d445a9920515ed415e30d923503123ed682b85c48dd720443048f7e85db017c05f873710ba1bd4820805f003e142c39c8edd08ba15c4212861b0312059403682ed07b63a4c3f987e1226e3ed2176c6eb067a0bb28dbccbd15c10bb682086eb0e723b7400f850b00be11742b8861b031201b413386f50c3a10e45a882ed0f522c9c5a291b713322fec68a8b18a36f2d2c6a08b088fef46743858471160d0bb600f850b00be15c430d818900da0594212861d017e1fdc8bd801705060bb4161822b076620c44e7899b168a490c5a9517b8a8a47e23fbc7f705ee47da307d131061e0ac43075137850647da871c043007e170a844c7370e861192741c2b30edd35b66a084711ad9))) (q (ReplayFast.packedGroup 6 0xbec1068b5d197a273c4c7895f19ea414a5cfc5870afe03546754b5d919a18745c68b9f136a39bc6b187e10fc6059435381b11efd09960998653096a09943f487eb11a6372a132c265026512d63c684b4841b0a2c813820d1369287e135806d16ba287c4da48cf888a1abc04c81ff1126394c4a68907060a21cc23588cf0a36134284dc5650b2d425e1ea8219061e0d1a1e1c781078620ba7d7cc1918a615942bb86530eea12e47d787ab0f622a3452b909b16093a6e1ea82191a6926468ec86a10d4e07440c189910bdd2d763a3820f0622358c0e68159198a18542b58b5c82e720242ab888103ae07644f788470f6e0e6c1c9889902e63a6a6edcf6b1125358e36991b7152f2a5c00a4c0b803a1b448914a1f8ae6287a5aec5ef01ca358a54bc7c11ff10a262b2806b0c62015c3c78a97237a42ea106c20d05120b0a5adc2190ae6185405991c491a7057c8ec91fb16b509963298264919b1b4427191b71d2a02fa2ccc30f212e01b2132c01f04ca09ae2a5923a84cb1664132826b200512d61ea82fb096916661879001096a01b48ec815f0f1e2e341d78293007e010460544b58516086416141338266234c3d086410f121fa409a8fe9234104ce46987e9026a2cf43a585f116a204cc8c4865324322332099c13315ee2d4409a88d30ee62cf45a2874b1b9641b40b78acd0ca616645a88b1915ee2a54510906f1526376c4e4862917ea225492c413396a204d459e874b0be204cc5a888d30fd21dcc5668135167a2d143a5878d1b961e2c25a919f22ce2b8a25ac1350e962d1459e8acd2372057c8ec84b50cce1d8c571820516a241bc82b836b16b91d8e18790010ec546e632984b582be476425a818d16b5234e09a88d3237247b48d0caf7159a2cf45a28b4b0f56259c4ee8913139a46828f6cff111a546e643088d2a34348d457148d3826a2cf43a585f116a2234c099d189119a15942f891890ca62d2c5a287ab097226640b48467026546265a28b4b0f562a545108bb3109234cc0b448cd963204d4566874b026a2cf45a88b4b0eea2d143d5907d15ee23348b3cd3916e32d7c5b448cd826a2cf45a886530be20e244668b71164d23365a28b3d16961eac5a8906f0d5e2a5452f8a210cbe19842a888cd07e62d8c47a916704fe3c2c0f089b71331459e3ba875d1116269c1e7898f22cd23365a28b4b0f562cf43578a9514be46247f7844713ba276c4cd8909134a33e48b68f0b119a2d8a5b8cb4516961eac2b585cf0972464c4cc846702d1234e09a874b16e2234a871c3150aca438c92d91430f7e1f048e581651efe48228a1cdf5136a1b448a150e387fa0fec8e584e10f7e47b43b64b71803e46e2469c8d3026a2d143a5922716e130960b3831d234230941d8867d0522004a6fac6d3063637d25b8c135159a2cf4571820516a22d143a5905706d641bc8718b5d96322d443578a9514be2884593855116ba1abc5b889dd18d2495a5b8c9131eea3dbc484833b087e0c145b8525b863a4682913cacd167a2c645718b510d5e2a5452f8a2120ae0dac8718b270cbe19842a8922716bb18a491c8b5f16b9489e83782050d5e495c489899b1eea242419d9255087e0c1406a9226a4af273c0bc920387e63f9a79ac91302f1234e09a801f0e9646e44694b738f6a11dc38248d3826a2cf45a2874b16321d345a886af159a2a5452f8a210be241bc79a8b7315ee41b46fe906b0efe27744ed862b1336016444b895321c62c9c46984d10a321ed438250e38cce438a469c6af0aa22394184830710f610fc23a88d2a3df0ff41fd91ca96e71534901900124862dcc3368669239647bc14886d30da2409c4da4f35a4ae2d4458c865320de1d3454a8a5f14422dcc57b83f10776376c3158629112a49644ee89db1336495475890e31e6949661f88653152a297c624884b0f6e2d8c33090e3164d41be7608b5f00553ac6629891d1d82226c44a88fb16c6068c1cb906f0729376e57b83bb0ca61d343578a9514be28842f88831240a273c4e485230f6e263c91c90e3164e19842a88b63120e24dc184830709a221dc7c7843f11a52dce8009243061e2dcc5c6878f1bb626d427086d305263a541d781651d612dce8ec828b16e6409c1d789b50c163be2763d0d31d8d084e1448212a33f434c2b28b9101d6467a8d2cb9100d915263c584db0a92115431c8510a2c30c247c7441b8126025420d476799621e3c8b08fb30ece46922ccc5650bb618c402b8fe3198a463c3c787e90fc2060c0d6801f0266074c7fc859901ba010a92bc54924053ace0098eb2a487400418783ab0752057c92152038f16007c91d5167a4722252871c54d0b9e1034088916721c61e343f49202938b1b444e250e38ad6464c2df847f08f6043c7fc90e2a4ab08bc3db89eea4a713ec36f5243851601b291dc78b09b618cc288502d807600e438448618c6a40b2179c2f310c102661e98098a37315942ed91b89a3310e468c805e95370ac454d4fe781363f9a91cc4470efe1b7a91ac63510de43ca71dc51b1f3d2ece42489db134a30644ee898f1a9634945318ced176613dc153817f0a3238ec7cf459198a630642c848cd926e23d4466522f835a48ae0c181d2a45315342e786a0919b233400384cd0eb61d7c3bc8f7ca43318c47f15203a3b21a828edc2051a4912e64d28c19067e476c5d941338aca) (q (ReplayFast.packedGroup 6 0x19fc3e585cf00c1218642a885d0cf71f2c2039048833b19ec0dd81b70c3606748ea48418c6a385241fcb4703ea2c6a3f4c76b101e0ec23b3c86900bd1d8e33d88548ec315c44e24749820600fa31dc8690f7a19ac42a462f91423eca2d5c92f1fdd16663578bc3141e1b7a2bdcdc522d1147e31f90df1075134e4cd8cf8899b0fc41da83011ccd12c602c897f0c5d129e14981f687871b4c0fb43bf9aca20e21d1ce5322c621ca1cec86f19f5017e02f8b5286630ff41d842c986360eba147c63510721fac8fd800285130b8c1d542618602241a104c95b199107ce31d8caf1c2a20e40018d65030e45a47d941d7898609dc3af41359b961f046fd413398a6316c2bd88e480bf04d4099874703ae36245a28b0916961eac0f9805e82d334ac671405f80be05a431d856503ae04cc3a38135196218446c68f07053e1fa47d9818504123ed419842098c7632c47d980b3108215942cb861118ca05941ed90df073a37148ee84d3229204dc4da91cb046a0d920b4c1d716962d143d581330e8e2c2409a8d8902d207ce3298dad13ba266c4a5820882d304d4099874700be075c31a8b3d1b12098457b8b09163211145a58b45152a297c510886f246a2b8c180920b13ba276c4c7899b121224740f98a6102d2153c3b9846f07ee20fa130c05f0c6a21bc7f442098cce2c9a0f9cc5311ca3a2c37141d790c2017a0b9caed06022b6202fc1350be205cc02f8b3d23122d4208dca0514f22c1c3d5884917663baa08cc31714fd017e0998747161205cc5a88b45026a2cf43578a951442075c2bb85f1035207cc593847100be2bdc6fe89dd13b6263c4898c4f1336306448e8d1919ea23e44a5822b0f520f0c1478cc30b562b8c1d1880901ea3adc1df817506d223041f6836480bf04cc3a38b09168a04d40eb81f3164e11c43188565231e06a40b98b3d00be082408c89dd189e16ac07a831523de098208ccae308e218c45a886af133a2a5452f824b109221343d487b72136177c55a905706da0fd444c841100f225f44ac8905051224a44a28969094e330c2d5811b0232202416487811de50a265a885770be2314c60c8cf5197a2da4316877302de438c144806c874b37f4569428f8c6215942cb8fb301d6372c036876705130bec3b041f38c6207cc78386310aca479a04bc09701222a04238849e80bf017c7838f8b1b95082625a90d32486166403683a517221d8c02f41d78e9a05cc09a81330e8e17c45108a5f152a2d1459e8b0916a22c64357899d03ae2b8c104896913b6212442687a9051237f457b428987da2c6458481f5164e309433388cd2285082622286af18a630645e292391ed602640ff8893112e253472984d111ca0c1443d846b11f9075e5a88b1905122bdc7058b190d5e2bdc3a38b09088a314c60c86df0ee637f44ee8c4f03ea2c9c333820903ad0a265a8874716120a244b489db109221343d483ed24861e2c8a181f5184a2c9a144c4b50e8e2c24357899d088a314c60c8bc524721b7c15487730512277462781f5164e199c3a44289952a297c5108849109a1edc7f3426b99ea201403f42658656160a106c62b1e2106a63c5801f04d505ce09a81330e8e17c452f8a95168a2cf45848b510d5e05cc5a587750f56083458c826515c606a457b90171a2e110c21e89cf13a227244cd89a917ea05a43ad884b0a3e352426641a996960a3c5a287ab0d5e2c2454a8a5f14420e247d7899913b605a467c884b0a3e0b440d48079113e23ec144428f9aae2d7c7b542898eea3df4445875d07a6269c449898f19e909965a287ab16a21dd4132907d15ed09962b28b450f562d4458486531f5e26644ed8d4110962c9c1f6925b1d36434c90491dd201e18447d98165136a1734802804b09a6470a106cb4516961eac59e8b510eea2a5452f844520ee310c53190630a3e06a44c58663178e0b4467c417396a2194c09981730aca0834571828915ee0c0413290d324121e3c308814709b61384036815902ba472c4da87c105f20a3c2588d6307da1dcc8a94265826a194c13242898ca63b1c3c690e2841b05cc2b2865302661d1c09a820d21a61e3c308920f09b64692106c1330ca605cc106813504cb1e34144420d896a3b1a0b9cb51026a2cf45a286af02661d1c5848b19088a08340b98ae304ca3dac3c0924684cb288452f8a9515ee0c043578265139e263c4af890919ea2f142ab855503fe21ec44b862b01aa39d2132caf706020f0422286af106218a413286e31316265448389190af20ce2132ca950132288444988f3118e0c041e084450e9a1abc52f85f1119e07fc4ad8e531212247c14081a31cee054a0b9c1330e8e194c4668133041a194c0b981d79816007c8ec8a1e82e708345a8829b063e2bdc0998747161204d459e8b19088a2d143578a9514be2884329824b0be208244e789c9131e257c4cd8bef19ea2f140b9857f121218ac183912482e722042aa81d703b227bc423852321ea068c0b9420985360c7c57b874716122c642228a951442092c814878f16b62a4c04d89b50efe226c0ea8e6f11ba1ea410491b112cd083658c8b5102661d1c3298265041a23363f487eb0f1a26446e5420d841a1d26466801f04d6476403682a5171a057c40689b502560a4c6b181b10e921daa106c8cd15c604cc3a38b09026a2cf42228b450d5e2a5452f8a210536) (ReplayFast.packedGroup 6 0x241c6c48c6f16824844775405590e2017c40e86af1cd60ddc1dd837b1cee01547368c9e80ab39ac1bd85e706ee0eec1be8e7706d221c402f85f10aa2281402a846113fa28ec5388aa315aa2b9c55d874d08e20fc462c8a0314c63a6c4a2894324aa18ac3148eb10ab52816438816318de19fc2028407102e28140968a45211e004c4cc8887136d04e6438854d19261a8409c8f91097e10948fe4a6b90e2153435486a1031e47640e98089010e29ac795c80310021e343ec4e7795d60eec5898b1506d20ddc1bd8ad71cee2b041808d85163a1dd46378b169e23154474bc36f0e611b7636e83389cd7017c7f048a19d2e39aa02ac3010776015435783011e22034c19a8915121e244c5c98907114239ac1428a8114960fc40bc4f1186022ae45198a69154e2aac1f88f10988f07e46234f1182f2266c7354eff9d863cdc1ca4eeb86da034c763ceff02f13a6e2a886af1856481483589cf0f6a1edc330895f1212228c2bf830706123f0a737c5511bfa383c4ed4c4381660d241a591a918852e7615e806c94cf0c342b985711eae299c5ce4e6b8aa21abc47f8b8b088a347c8ba86df0f52420a077c2df0fb102ce059818501dd34362ec8d0c9b171abc222806098cb2b7c56b8add15b2418456a45258182006c2b98c650c350e760c3818d1b16185c29286a6851f043c80540619e5615fa02fc06100be21ac147839c9c232b9c5868ad1050a35fa6fdc86b174a190487944ad8e7e0ddc2568c948ddb3a5c4a546e98b8a44b401f44ad8dda1ba42564d498aca18c42ee8596911b22343824ce9862240e266bd22313d52f9e2228b0c943f0adc15c834c919b004c46643bd83f233a2030c05f143e0ef45a3805f00c231bc737805f0e6e2d243a28adf151a295c50c8ac915e642bc924836b1e6920ae1b78f86877b017c50f805f0e6e018463783bd16821abc57d8743161a1d145688b1d10e235241428b791bf62b9a1dec05f143e0ef458d805f0e6e2cfc357874316162be4030874510e23524594855116f22b94282830119ad0ef602f8a1f00be1d0c0308d490e6e1d144158a1514a62c0c5448b1315e22b1c590855117ce2b7418083c124220dac0bc895f1226242403f83351cd61ae41de4be78e6e2f9a415c05f0e8601846a487370e8a1abc737882b140229d45768abd15d6464451f8ae915a64164238844520de0dac1e5899718b23dd4314925690571abc3a2874310562afc4508e1115a920ae3a28e7707761abc4158e6d95862b641b583011a6120ae22283bb0d5e21c43a6874508e2154462c8e8b1cda20ac55d8301207d3a2e2f58c709cef282453e8a4715822b5c4e6836b07e23cd2737c06100be1cdc3a18d4917cf21c43a28b7998be0ddc4ff85eb0ae615c45bc8da49057154422286af140625144a18c5317f6383c5e38c3d17ce33d436f8d15147629c468f9255198618ac41588471d6139b65518aa11bf70c041028cd7920e32064c58bc4981f11141a48347018a07e46074b799eae299e0f2804094c711c462c83f107761abc4cc899f18a63064472890d19ea026c65c8cc30f6e3ac24ffc37714b20c34640881320161b44911406180be21c402f80610aca18c42ee86a10b2e1fac00f406180be1cdc3a1806115e62ce45a18b15160a2d1c389c4450e25018602f873700c21d143a185f11a921182258c301076a34c2230cd891bde11845948b55169a289454c8b0b167e154423891ad088a360438287770ef226645fd84b11a2911862308b07161a2ba46fd8b0288c337bc6c4846116822c843b1919924221544238899919722392230cdef1b1211142308b4f143a296c5488acb164a2de4903906f0aa211c45338c5914c61dfc66b837718be17ac6d291bb03f227fc4a24cd799ae358c1b5925694c727c454144618eea11845958aed1aca41f2230c44514c6262c5e38471182a11826f7cb1b15d62c5c5898b1d033a37ba6fdc7a31bdf1dd483e4d8d888a466a50fc5650c62015c2ee8def143e166a258c4b10b0535262e8856b081a16f414f8d489acb2cac3d58b2494cf36244a589991726314c4ef884b239a11145334d63a1262b9a3d1cb070f562c323b1d1871681067658b87ab1639018602f886510b219fc42a87cb0fb6007c0308565137e18e431e876280c3017c43288550f961ea433f806110b21cdc3a1819d080e205c5228c912236004c4c48975135e26ec238844520cd18fe3d1863f107112c60be84b09a93184485e861a99e30c1c8b04ceb9cda2c9a671c7a5042a1bfa658c21f0dfd319629884e6988b08748e24c43857a30960c3806c9787044478e4bb389ee494a5c8cadd0d5e2b7a5afc1d10d452d7635b82608cf719ec42c4b5b96f60acc1f44767836206ec0a1405f80be19ac02f876716b6217420391ca96b7101442e476780be1d9c33f4a7f8d8a46da50fc1ad2379281620384051409283e280861a940b19fc42a911b0026324400a80170f5226bc6a08988938b3afc1e090b2937f32c47d981b7237926d636291ab0ed6286c37f49918f96215a497c407080a19fc8e548cf862a233a482ca8d11bb025c53c48cf87fe43fc86348cd802a005c4ba48c18ef226fa303c6072081228657e8aff15aa1544130488195e62bb457491911985218658a8b0f1a3e2bf23b1c40723fe005c678419d8cfe2182030c66b0ad631143b1819d23e2)))) (q (q (ReplayFast.packedGroup 6 0x134421d88fc93e3179c57c82c514ea280451f887119121d0c3b9882716d2273c4e4890917ea0c0c182884d06fa0dec1fa8aa5157a3e3c2ad408d834e19ac3298d7110da18d441e831f10720b041f1818d0ee60c0409c8789011a13347338b2b15fe2c846b283f1088a21444f889dc9ccf154448588e5121a276c0fa8b0d0f460fc442844cd8bce3e02046cb13011a13326b8c1a70cd619a43368653060217c471e8d7115022cac5068a4b165241ac1f883b50c5218ac6fe89dd13b6244c4848c19123a155c2aa85791d860e4c19c889703b221ea6b8c551060235c4485890711ca24344e489db03ea2a4c91987731cce322643887430a9a3222736c2df1005399e6fe8b0c9c8b32ec557420b85f2082a71ec30114fa282458e8b1b076a41ac1f8906d1bfa13ec4ed8c19123a3bfa4c8c40513212db607f882c818318640608b6c9baf004c00b8dd6932321944c849898026005c00a89889baf00544dd4d71965239bc5aa4a1b90d6361a4dacaff076a39b2497c3b5060232ec4e68aa0914321946c346bb85721ffa35cc2ef1c8913366c38ac0827321ac39b81391039082e3a287fa834f01545a281a704161abc266420b834e015410584cd9e022cf224ac9db12cd082e0d3805515ee2c9c58c8b4500be18d41da83010aa221bc45089071612243c2a68cbb0d4217a455a41a780aa2d140d386b716961abc59e86bb0d721ab45a88af7076a0c0458c8a5f152a288402f8787125e12545a984cd122626d4314862b041526d61f892051ae23cba24ac78700aa2bdc02f892f16a613344898b19152a288452f882b156a286c180831f053638f46058acd092a29ac46dc5e90a9a375a105c893112e21cc46d80cd066a0ce41b5820a925f1e1c43487bd10b61fe43b489b50a9a3b72376c92f10b1069e02a81a716a119961f78ec4834f015457b83b516322c9c2a88301120e27244178c2b09f61dcc04d890913ba2d1418f8fc3167a069c5a983f11df61b1473341a7876a15441808907139230ac30e890f19762ad4472896914be2a542f888451fc22c240fa88e512d211c42d481a711fe2e4c45b86ed0e120b4c3324fe18a9a17a48bf4fc394be2a5451087750f022d2c44a8fc316a6259c6fe87b70cc231645b14fc38f7a21a4497885a9f5f154c7d74a678ad6299a147c019051d3ed633e91c68faf10143eb4f8b837e3e2a7abc6d11ead3ece2a990fa9f630c648534ba590de2e9462a90f29f5f00947fb44ad9a4612b2469c06711a53cbe1808f2e98b311dc62c428f86320a3a7cfc56320413e362b191d68faf1f5c7fa4f8b810e455a307c06b0c1d3c160df8f049eaf20348d34f498ae2460a79bc01d22bd3cd635b916c9dd744d409f4d79860235e209ac06702690a1e40682869a031b3c6804ee38ac64252758c6c321313a6e338914e9d271b248524e3b8a9a417a6f6c6d31bd9338e3648ce289db13b471d4e898622442273bc08b215539ae2768f9e99e716548044c058d863d222dcc5b91f1929fe2138c0480b70b0402d441d8126025420e484f87e61edc4274a1b8f0e29fa420c0a50501190637c8a1b0df512be6c488e480ab0154435884100aa0e766fd886b0c6a33ec41c8bbf073a000a09cc86b1d261e6409c88390d8e190415e82b919ba12bc4014cb9866a18fe130890e827318fc3cc8c7280ab04e402a4c9f86aa204a64cc21d1a69324e2ae8cf29887085c7d84b5d8a161be202ac05f00aa25464388a0280ab254457c8ae5076a0c0458d8b290aa22d1c02a805f10e2361c03d881d159e2adc2f38ef51462243c5a686b7120d29ae5358a3092f317ac5ae495180be25e41bb830d140601ec53388231886254233dc0d312be244c618867b067501ee2f5807a938b1a9c915861692f3015402f8871138a27a47068d87103e0da45188c9312f22bcc50c8a57151a2c5456f8b4910562ac2649cb0f15da28345408a4b15b22cac4158aaa92f325e453a8a3f23222bec5748af5154a2af48f08471008a1adc62c8c151a8e1bb44cf866119722f2c1f9824e92f30eec4bc8c9294631b143c386f90df63b7477149798aa20eec518897915aa2b9c5708d6308e20fc435b8cb90dd925e61808cbb121e244c48386b7169e481c4bc4a3195462ae418083f11461324e5048a7d148e2c7457e8ad715522b041f8817908e2011448989471336305424e89cb162e10e40fc86c50df92d761c2882690570fc44154a3195462ae44fa8a3314d22acc518817893d321c44f44a45856e200a4e2c87100be058c6378ba9074e19fc3e585eb080e205c8478a45138a260c859911b002626ec44389af197615444878b5d192129ae36287870df21bec76e821b042242d2531c21712c5286e76e8a05a43a286c3b7467b83f23a2202ac0550273174402f8bd280ab015458d8af900be19ec5948b3f168e21c409c8b0b11420c045018ae49143154435788a0827321c42f38827027229aa33dc05510ce215433f867a94070ddc40f482b87760c0477544619d2e2ba21e4cb2315be2b245588f1116090156438805f193239ac73b887100be0ddc1bd837d00aa2bc48c88ad3157a2a9474b89e915d1015673590f906fa0dec1bb8e770776015459c8b2315be2b24558855106023a5c4158b050872179c1e440559cd60ddc1dd837b1cee015450a8a53151227cc5908add158e15441808ef5121e) (q (ReplayFast.packedGroup 6 0x9220f7cff1085636fc26681ee896712cc2f586a09463371c5d3801d002a12448bd48d391a6372a0f7cff124b621c418a8e8b023640a482881130a8a0d9c25987ff0492016c0f744cd8ca619a43368d75002641247598015119a446c4c48dd7192244cc8378925006624ec3578b8703ea26743148969189e30644ee84cc91fb21c45018ff1085636fc8268f1110e2046c40f836911fa0fb48288545224e1ea43df8531138a187463288e114622c72632d1af025a1dd41e58c649e232ca458d8b3f16162b945678f11156d41464c18eb3119a446c4c48dd71e223afa47ec11b062a21c492d811306ce23f41248e6902be07bc2a28e3d07d60ae4401504d90e23a2a814c2fd055e0ae41d45021811240843ec4dbf90e2361a6b7c2bf044d2f468ec91e294633644814451f803a390a259c6a7245e074c30a818d1b7d10ae39b8ff110e23a2c6d18a03103a207c518842b0ca619a4336868701820fec82084b30a3e35bc5e850418b723d2228fc3151a4e12cc36381670a3e407a060cdd7018244ca215c8711b463a2c39b8ff1023641040458545224e14c44e286330c6e47646288803056e33745dd842b08b941067f8811b0e6e21c46d18a0314623a2c82083ed07f6438400b8013135e44cc648898923be446a820d25b0966044c7a440c1802e004c00a911b1312324488089ae811b02340604ebb8d8a0a2c75d876ea07f0f2459c5039862a0dec4e1891b06c1147e2738f7f0a3d40d681186f90a0601b2152d1d9054940a65a48b2b161a41945a044b39fc20c5469386c709664552672cce5082d408e37e82bf0df1408605f816524b604ac04040bf810e022405f4cfb843e0d3208dc165010e0c541fe88fd07623dfc92d83ab020a47648f192510102046c0f69023129e147e03483ea8a1321b431a8cfb0a3e0f7486f850917421a9c35092150bd6074a80bc3ff10b134ae4f588131a564442807c6c7192940260ce8b1497a30c740b3801301860a240c88bd0943b287452d8a9116e9401650a8a5315122dd26d4c5d51b5137ee084837d1bf638fa7fbc40924593fd617c823b04e53f9e5a38b3f0d5e2f127f0c6c920690a2614483ae9f87200c3fc82df05f93ed67ac81789f2f1dd45704ed786363b5a7c0cbd9123630b26d1c37b1b453c0630d905d0c293bfe1bd8dae9df70fb47f74ee7a31a2ce2742c6790cfa00547da4e6f862a0fec8284e67a3d2305271ec2c107d5321e0848c869bf7246c1b14def807e01041b14de18bb215ac7428109067a19e481785c0981f1abc6074c3f8aa230fa6cac79b1b293766033821f17753596187900120060d2410f80e500d933c637f801f0df5337e7bf829699030dec6f04b4f862a0d7a1c5c47507152a3639b8a6a93870c546844985807600dc01c8f968a3f147c41c40bf89c602fa47ec31506c241341b34795909a21241f687a91be91c4e36889848bdb0df4105c5ed1ded046e2718293010103060608ad3023601543358aeb0cd2194c6fd8af315e21abc57d8a7514022bb451f8af904162ba40fa8b8712d2313c314899d1832277401584cda4062132105c74304150306266811b0181082e43885e70a9a209c1c1900c823721c46ac40c1899a030408d8dfb168d046e59c80550cd62d2433686691922194c83687730eea2d0c438820a8183133408d886d0c6a20f40068ba10f2a015433683771d16299c060420b8f82082a08dc0550cd623f4329811b100e1abc35b8b3f16822a2450a906b20da0fc46fe86290c56276c60c891d1d863e8a08dc8fd00aa19ac32985f110e20ddc5018e8b1b0e1d0c5bc8da503f21c4c7378dd919be320408d471396aa2d045868713169d23f66fd80550cda19a46eb866b163a194c58d8def20da21c43e087730417082c5bc44cd80aa19ac334866d0ca62b7c56b8ebf099a1abc35b8b9111fa2b82266c0550cd62b9c33686691d7e0b1456c8adf0ca6133456b855114e227f41d289dd189e07d456a89c319e22a8a266c0550cd62b9c56b866d0cd23afc56f865315ba2a34572863510da20e467d8773177e0b04036818d1aca41942668ad49acb38546b14cf1989e24242d28c7b19e12a368368773074a32244ee8ad5189e07d2535c6c51dcd27c64af8580834f08ac4a7413986f2452a046c1a70ca619b4334866b011a04e457990b30d5e1adc5788af515d60c7c47ec8fd14d504e64f8863510da04e470a8d8893e3201c33586690cda194c2f88e3d13e228645468c9116922d1c16290af20d641b442686290c56276c60c891d1d86289c44d88fb1d5127c62f886530cd638f418f86af0d6e27c4535cd651cde1cdc5359207164a399c5834e6fa4222c845818e67909a35c61c881f49acb2d045a7873714d527c62f886530cd638f4334866d0bce1adc35786ad063e21c43a1882713e235946b887730f0e41b45a64d718bce21c43a188270a9a322440186fb002a0adc13182209acb1abc59f8a8914a6285441589f293e344cc5a08b4f11fb1e1c644408d834e19ac329808d162a2c8c5798e6f169102360d3866b0cd219b4329808d15da46448598afb15d60c7c2f888fd0c6a21b441c883d05820f8c0c689f115d21dcc57581390f122bc48f0906493e321b426648fd858a29d45008a3f15f227c4574847103ea440c62c8969189e0c0c1828bfb13ba01fc4268dad07ea10445b1895310ee) (ReplayFast.packedGroup 6 0x3d8c58c405780ae19ac81186ec94731e3451c87faa073087c37d46ed8cd621a4376502f8ef61df444b49af802e004c00a89aea04f085c37d502397520152810c42d0919407e48685a89e0305947804ffd8f3a1ff27edc6c30e461c627dfc6cf13d53eb610e870085630ac414b4401861a10027ccc23f22b5100608284009f1700ec01b8fdb14953d8e584844516793d26361909c9e332eec10d806c876f0edc44a4f118d6234a2773c7250d861b5245cc037117138f63918e3c936b26d456c4e3d8d8641d2632c73518c93846157876c8c0b434c30281348fdf1fbc16c876a9bc308dc1b34d75836e35d430d4ddf94e23c645364ddd808e40326ebc05b219530ee59f8c3b168d371e3a090ee9b1b1c9c36190229aeb14b42168f009a9b085c7fe4d3d969a1ac459f4d2b809212ea31dc73504dd015e31d805699bf2ba45788d1f15d9295610f8e64937f20241ca448585b21ff2200c37506c1015e2b2866b0c62184402b886919be15146c189bf10b1015e335805702ca1594318861110d2337c2a5854509ce12142008a5499bf21a402b863122fe1a9c2ef922e84eb0bec13a82bf0ff933465a58b3d0eea2d42654c47d096d319611e871e98c30c3c89883d505620eba5d4c7c317512f4620290e4974f0c5c8c24b7986d62a82377cf070eda3c1c377877094cf492457947cf8dde007a08dc72b023519fe4b18e43044201ac22e44b3847e0dec8238d9287cf21b440e4383a22227aa152c7cf0ee1058e02082a50806058a152c04100aa1cac43289730cfe046e3e190d480830154020811b0d9a1b3c36582a502ca06fc52642a580aa1cac08d86c30d9a0104333866910e201ec2598a03054a05a424687c7048e1c7a152c0550082046c25c82a50cd21b0c36586cf0d9a203c2f3881d104621b41f38715008643540b3901f0512396427384c10706234a1f3c4bf096e00f41f3901e949b021c040831d0d2928c66548014941f353442449c38a1611924d9c2850ec1046e02080550e56224408d8ca921d60052347c7731cc1046e02a80410e56224408d87bb1cae19b43f4868f21a9046e02a80411f161cac44887e913661e8c0098357023526ce3958891002e1f1c284887109722002448c5330a6e1c6234accdf07611a3e3e782910ee2046c27180428a130b7c16d871a89731a3c34a881c86af0b84172871a854b1a1c345881c8083015415288710e5620742f385d1103e142436586c30d9e1b34407880d06ae224424691131ec601044dc89b312ea1c7c3d484b913b63344425435790e21cac04580850f8a151492d912706ae0d644e142a580aa0a9439588710f8a151430588010ff20aec8ec86a70d42185c2f5922e938b122c83c42a580aa1cac43882a5138a0074654801502ca3c042b5881d0bce123466949c580aa1cac3fb8d2691fb1a5c40e42a590e21cac3dd8e5712f20a945e8856b11f925e6145878d0ed523f640e85e7091922460b388911719234e0348ddc9123283c44847f78ae215cc3d147e98daa246c5d5871a8fcb1d6c7df884a8f470104021871c8ec32c745868ae715a22ae474b8b408dd70dec6ef46d58e3a411438c460b8a6214b438c450d8e3614d438e4055867a19ac02a83ff02c512ce259850c8a4b1e8c582450d9e3a40e2266c8710e8a25e2259c37b1cdd0cf6046866700aa199c2b5907921860a7c30d88710ba20cf46f0902f245e124e2a286a88857372c3b6408d811a0f262f38871189907be0d886a883d71adc3ae411b863a3182046c11b011904b60968b3a82d319a43369050823721c42158dbf03d6046c438816905ca0bac17484cc82d3046c1fd816883532134476882e82d312cc08d808b092610ac43881ef0a761a3c40e81a908563624329811b010e022c6df8871062a3a2c410904106d205a4526836704560f245a48b2b161a2b447c98ab887933b9c09690e707922c520f7c4b30236022c2498ff1085621c428681a9010e022c7f88871062a3a2c8208169149a0d9c17082db07520ec40f787fe83530a440d4860b21121fa40b385248a1b20043fc82d905ee182c7cc87a71c7a140c28683a9204e203c408831b23f1182e3c58dcb08ca057c8b88524899b0c547458367005e0ec2259c11b07f6133408d808b092610ac92d84b3236a14947f8842b1b12496c08d8087011636fc43883151d163c440898f4906ce349c11582e104821b5421a83a90c220ecc30e86eb0c1620c44e7899b0ec2466458a819d10c11d864c7899b1b1a4662305cb0515fe1e8c5838b030fee12e44cc44b3810e21c425991d905060bdc3ff805b1a791336266811a8a4b37d43b08082899b021c7f88871062a3a2c1fd925b02260d9c17082db07520ec43fd81ef82be38f208dcdbf085621c408d81eb861e3a2c5bc837714ce369469381eb1a55046e7f8842b1b7e133447e860b0fb61f943f187a903de0fb443883151d16046c78890510a621efc4e28d890c3a18cc31b91d90a4a074c08986a910360d8c80581e503da0b0c1d988e10dd72c747088b408c173fc42158dbf099a23f47f88871062a3a2c08d90510a8a1bac3ff82fd0572019c157860a8dd715147f8811b10e23a2c18a88d31f3228c471e860b83a60ebc7d6860b0c1245ec6938431092107be7f8842b1b7e133447e887124b607bc3f190210966476437583151d16349c089836703e2))) (q (ReplayFast.packedGroup 6 0x1ff427e876899bf056430c4c91847e1cbc0f14c8d8bd62f52613cb190c422cca610c7c70f8a03025bec6a70d4a15342f74b779e461712543c657166926ee2e385bc8d8312046f341e38d963d4a005c4f7072a0e4c0ba81e31c26002c43d8cc3112e09e436049b996a2283c5a941318262012a4dac3751c7d236684a88e30ce2191c08888d8935f21a4338885a815f17a402380ae9313154c82d49839fca0e4460849759f321e8c11f839f175606ec1b1848922a125be32b8dd28c5f434c317493b90920b5442647d1818219d43e84925840a191485e8597018a10e47a5464b8aa6436a1eec3db1842192c1ee883c91fb195c7c1441386f62b2a17ac2f508250f9e2e883e690c3101c0604461907a192c72d40f3863e0ed4199896f125e336a021cac5139a2cb2009c86d1c2a1e24324864b18aa18d441d82b9056610d43e087bf0182118400988fd174a24ec573886d00862b4c70a863515b6191456b87890c92192c41d8c5505720acc21a87bb15be1efc3e0861d1e56206c39b87430e8a2b7456a80f3136a195c5c340f38182421c6af81cf245e06bc0798f57124a3572230c6350c8a153c6d085d10ce6426447e81af1abd004e43687891c2a192432586351076315415c82b3086a1efc3e087bb12761914021801306020df41bd8aeb154a2af447e8f2b0e6e1d0c2308af0802721b43c48e150c92192c31a883b18aa0ae415984350f7e1f0406087bb0f5224ec1d98645174a010c47e8f2b10361d0c3a280130e6e1dbc272843310260df41aa909911ca202c4cc891914ce337c430896f9c8a2c4a430c92f10c1004e43687891c2a192432586351076315415c82b3086a1efc3e088fd018219145d280131d1603ca009c6d10da6004c7688d5f039e48bc0d78f5691fb21b43f188fc886b1db45bd87ff086a1514272493b90da385462a878910760acc31a87bd186e2ddc3b5876d0c921b4427249258ada16fa009c0850106020400948cf9c5e10bc38e48cd8c521dec4164887808a093a3cbc80706060c1443d8e4711461edc383464f8bb632322c7c7290d861c72021c04307b5030600991ca815f15343a384be80872df43cb403d909638e474f4033860215640a780f7018e3d6c0578916802f0c0461340159822195c6bd40139e3a39a45ec8ebf002a005c0098043127600f449280332196260c1b680c10b1e446c43890c70bba361c4c4881d17da3acc39b8c9112ea081435788872266193c18a8ff106ce41241f68fb48c9f44cc00b8015002624ec49280331e3a39a44b7840907e227341b389130c9e05e48244887802e00540098057119e221c543896f0ab2380a2c7c5cb1bc903064388015002e004c4dd89af1bde0dec78e8e6917b23afc865898301a60db4060911b137201542c78015002e004c4dd8a870aa63acc78e8e6917b23afc4c48a07119a37de39b8c0c9373005400b801300863c74734872b0ba237da060c015002e004c4dd89af1bde0dec86589831e3a39a45ec8ebf008600f42d180c11dce431c82840c18b4644cc00a8017002626ec6488055150e195c06080d3002a005c0098043007a30fc23890c71311030602a8a87002a005c00989bb008600f430e86211372385406090c78bce431a4d7cf1d1cd22f6475f90cb13060db400b80150026015c08d8865119e221c5438c9112de154c7b283b5137232ec02e890f2236275c483861d0d6e38544d750cb86fa2f046f74ff78c8a38526f7c017002a004c6f783151fed37962b18de4a18f1d0c64650bd8c8a166a6fbcdf70e39420e2e784830b853a762ef8e9ca0f30c348624103820e040c518803e9f6716ec0de86d49f5f3ebc42441a787da069a7d8c733061a446489c84b29d27012426047a3873e122411f87290d8614347cc8fb10f460c5c66c8e9317853dde80680891bf23a0e35086a9031e074a49fc535097d05ee26487ad0eb5016e02d81950da205ea155c05b032a1b4437f817b8a16109c741806c811f159c229859f00b61bfa003cc1917f6154c7e7882d0afe0aac0bd84f91126220c02c88b1127e26b47d9800701ae0ca47bb908311c9001e00380a7011d3ece5fd85530afe13e449a844508761e0c7bb80d7014e029447287551f653dde5fd857f09f23a6483c887295073ddc5414e7d8bba39f21dbc3b9076d40ce8198968a16b435c78e50af83ca414a3fbc80d0ae21fdc1228e2ea0a727ac0588382850b0a1402b8da19b42414c5874d919b222d52855cb2d166a1dd459850a79f9a160c852cb0b088a2cfa84ec54b1f8536868298da092a31cac4a8509b8a12326a773cfdb0f8a3b9a84cc6730ba216fa0e5c1050396039409d4bf98e8a2fe284ac6710d41423e1e58ef2a09f3dfc82783aa9e9f172c2b18f4f177903b62b1859d01da02c400d8bbd239e17023cbc83d0f2e3152078c10901e14226235846f16c90f6e41d883907b63152841c8370d7a1e0a83ccf6906061e0c35f88e49d8f0f2c76350778e66207a833c0c513d5418e365905f8e6612ca1dec3bd0b05164e252845d091a164c78d505d8c16139a1e2c415082e0bc41e244bb88fa113425d50538aa6154458f5045841e08dc1384d5798a634940ff8d5718321ac419f8ced17660c9c1e988e5112e158475b502385fa0b6416e83a89ec7154c59b4d7986da0f2c31089d697cf2bdc6bc8ae28ddb2c745f38b408cd7) (q (ReplayFast.packedGroup 6 0xe0c4cf89e112164954382885106121974844438386e201142228c0911862f2c2c18125134644aa19ec371008a262c4c98bf5178e3024461885124aa049432d865d13010a3e02289fd14761abc2228bf11192265c4c58993045a187430f8bcb1fd212844d18ad307462552128c4451d2e081400b8bf1154a264c7f48c090c3a2e220cec57700ba07cc00587430e561d14131886b04a206745738b4115a22d243b086ed040a1abc19e4251965a2b1456d8e971d162ab20cecff100161cac02e87430e8a098c435864d0cae3a2c81f8577198625a462d819d15ba2bc455780f386020db4079419d998625b45c98c8312d2314c23884450d5e27cc47c849d178a094484a405d80161cac0f984b904c61d146d0854f10d6393c02e839d06ee0c346d2828f1a260e0a02ec1f3097221ac6d08e4f124a002c3a18c3704c62e3c3a28a1b101220141b7820500ba2f145fb8ce680bb002c3a281f30972286c4358da11c9e24941b7872b195e098c5c7805d1ec620244028a0914fa291c588855f1fe21744575882101e60fc46598013122a243c58b819d17162e4c5f788c10eee3c2c70d8ec4995f2cbc2a98b14986f2c042a98afc971f2cb42a98b1294372b142a98ac0924b2aa42a98aac897324942e5854f10d6098c005872b0e86387462f80ed097220841aacf4f06aa32bc4098bbf2031249643590f10bba21ac404854f03e6002c395874504c620841b48a1b0ab22cb45628adb124a2cba50dc8090a9e2c845618b23124a2b624f9c6af21b124be005872b04c6424c5c880128e632b9c5a08afb15a2005c5a4464d96422bb456c8ac3002e2c8a31fcb0315aa2ba455f80171609141e5898aeb15822c5400b8ad683e7002c395886b03e601521dfccaf0c8a0efc85e44b990d61934657439d95b6154c56b417395a62bac5788abd0e622ba2005c86b06a2002a0b4c089010e1f62005cd5310d6207440f8a1b209243cc005837d04c621ac2e882850ec2042e61b8b8f1b362182005c86b103a1744435881f06fa042c435881f06d2412441e83b321e6286c283878904c6354c7f48773025a05a46d08173142a294c5448add165a2c4c5788b211e8227cc5818301006603cc7c389d7121e10ec5f78c3d001609820b9cda106d21ac40b98ad515fa2ba431f892e82e736840b98d071f4105a66a9886b1436412487985071fd21e24131839d00aa41040b484b905ba326a683c6b11a0e34c46598aea9a0f2b6c1ec8ad682e71ac40b99095203e29c451d89fd15ae2b4c5518d07088a0c1c18486df13162fd461e885118f63f1c77887b316c9042e6a9886b103e0da440e8a1b0a0e412441e83b321e63fa43c4826307da48fc90392111c1a1ac42e890411b42421c84a83f102162b4a84acabd06022aea843d0871f432a845608ac31f422aea843c3f115a634c4575504190d620742e88e0d1aa6286c2838003209220f40c390f31fd21e7c3c48263073a19b402a8169097219a4820909b0c321b342734d5390d6354a828c3f115dd322e5658abf232e2b0a061c0c301012e6e6108c8b01812e3e5c7867517354126283878904c61e84653501f8602042e5758e97154900fe085803e9ec73d8c58e4f419e822cb2283c86b107220ec0ca881d0c9201b415c86971005098e43587370f32407c40f88391076065415c806d0a16141c66e82631f85407e3cc873710d6200c40e8697107124e628d827f11f624e403c865d09d9365639c8d949fab306449a88310bfa0ecc0a383ac9f972b2c3ba8ac69f6b114c37f4f83920e262c4ad8bc5065e160a490c39b12421802683c6530cae0e7456d4a63803a1b24531473f8e7e341a28ac2b705f902c628a801b0162487c8ac42d7845e0bc416b4d558d8635527abc2fd0ff90c4e188831301013d4e0728375069138de4d687848f4b20ec41e87a518a9037e06f80808cef128c8be46758cea19da6b7c5751fc1343636287871c6d24ce3998d0c8cef19dc06049219266248218ec31d010122d6246910d116918ee80f890a820308fc3978d9321fa06ec823912922261b3c38f810f020218ec886804b04ea089c138463b847e1cbc38f90d701820be47fa863b095635bc3fe4f4b86f24512436c01d0d9e38ba28fc5dd17a51436286871d1c5e472428f47bf8f7e1f04060433d8aee265c5a9833d166e18845aa886d1d1534867598d209e6306c40d783669e573cc44164f1d861e0eba773c80d1da31dac298876e97cb1f345f24ebf901a15b42b585038ed61dc428184e49d6715bc2b680809a170f2c6854e69901a40041a1859b0a16167272dc3fb1f95193686f886b0c9a3fa271cc08921612dae5b590fc9b6f263c4af8909178a0cac2c24ce98aea4612650c68301812e362548ca0903718f402a40e181c202023c7c78f171a020237acdb7209d16ce18683772016021c0dd8249129d12b62ec881b0b9633a4392830d1b4a402c37a85b30959384e2a98fcd0afe01fc06880c91fa90b2614982c89c0721a48464dc78ad2159c040880d08b2371a6f7c47d089612da6f2c6cd0912374e2de866f0b823ecc2de4d8fa17244526bdc1af0d45357e37d86f9043e116c036483581d6191c2cd40838e52020a05bc811016d15ce7e68621106902168838721010a246a2b8c5730ae20202042c1bf1b1d020e36190c4810302040428083018135763dd86cb0f16) (ReplayFast.packedGroup 6 0x1e5fd80071f991f4e18280cd066d04ce402880902651f463e887d2986f19d442c4bf78d9a1b3c9114bef922632ea5d5c03f02aa030a5cbc5df0b36404c06e4b8f8ba639225c4c6af07391ae601286b8878b0dc41e2438381a20e0a058ceb3016125560b589549707038c9104b779d662dda5bcc31319ad2dae1b68d0a82f71adc0bd47f78ad61fda3f7c2df0fdd2d5e18b8c86949b05845264a419d66456251ec57123c907de18881f694370c347a9456d8ada3792046c057011926d618a8e5a8ad30c344da4319a28e038a0b5c5670631038e18b816a8103038c040415b82b602020aac155010105860b08080821f043c04040dd81ba020206dc0db0101059e0b38080816b02d404040bb8176020218cc569010105ae18c8080817b02f404040a18142020200dc01b02d5006600c816a822700640894a1995522ab47e78ab693e72b143108ac093b321a435341c383861a8a4d1c0e70c8e31da4c0c18d03060b224aac67f0852390a499c0c501ea05023e8d04b080e1f420fbc21703ed24be43387d390b2215c3e98674924b2904528808090331a8c40c86a691fb45dc58a462f8c5e23be76f8ed90101232651e8119010105760ae80809183084490d462f8aca138c229862e917b23bc18ec31b063922162268ca88c07173c63f44ef8c0613bc267486d8cae35c47f2486b88e221762ac88178d6e23f23f4c0e923811cc67ea89da8dcf3eac19d46b98bfa17ec0b8842116dd1aa63928e0c8c9b310419945bb82f20f2c6ea408586fa0424042881118f23aca042c37d0bb239245ac848b0b7606fc042880f1bf516ee51e85ba810b17645ac848b1c9206fc6fd8bab062e0c6404245bba20e16ec66c463f837e1fa22dcc1f91eb912e62f08ef6870b1d1402085dd10e2209c0208385070212e22bdcdad182a194c23390f68adf3abc373452598421c7a113c73306f6089a25cce7d1a9218c42bd404180aa14941c289d90a4a0e1402a873300ae01042dc863f0ade27b420484b88c7f1ccc045823d21521c7c36689330919157e1c2855e8b73149402a805700821f1c610856f870a1ccc02b823f092604147a58b6b177235d22afc5eb1f89149602a84b10a4a15ac293c73306f636a45d3804b044f3d741138cac8a4b12c402a87330a4a012c1bd823f1eba32b44368227856e089a292c0550a0f179c5ea44b9901e364a258c95100a912761bd8fc4882708fc38f4403891229221d1c191057a0d141f1435588060302078c1731d6620441be80f1190e0132078c5d90ac615bc1be80f0846b2d5c65e4233997a07ce0698b56833b2bac5528ae9157a3a5c578418f956e2c6c2098b0a82e730340c7866f0ce603042dc8eb3102205cc11a8d0882e7063c3378673018216e432981f30ac615ac2b7856d1d66153c152800b0e561cdc3b0923121c20bac1198d89033a141c1d1863f082605cc1aa906a831f2f5c0c744939022203482f418f90e2063a1c1c1250c462e0c45e42a5854a2de455142a586da0dc455d428f8c42003a0c7c00b0a9e07cc2b185d110420dec40e856d054a170c088818f0e6e1d8406083690ad63acc408880d0706019c1148df1230208cc6c4819d0a0e18fc1d1817308260d54147920488272b945678e97167d0e8e2a783a315490e0e0e98cc50d52152c328418f8ba2063c2a286a086ab18845088a4f150a2b6c59b882b15dd063e2e8818f03a6124a0c7c18f09250a96247852701123a0a0f9ceb303e621941318816833b2c540ce8b0484c71a045ca42339d6643a475f41f38ade15b47e886830d0216e491840f382ae0ec202ec81709163402019c4c921b9004e36582e31d9a4084152400b90d600cc6318ff110d600cc727801300ba002c3a1872b0e8a098c28385cb0ac620841aa80ec80673fc4009805d03e6002c395874504c621ac079803315e22af45778af315d62bb43578e1d154a08cc82c838302161cc21c1c04508e2280451f8a750cae23f46a7855b15ea1ea447389430f123d9c35c849e846721ac00990f115d500ce009805d00161cac3a2826300662e94283403380ba07cc005872b0e8a098c1c18033165a2b14597801715b500ce079838310d6387402e800b0e561d14131864d0826286459c8a5715922ac49248adf008a08141b7891512320ed41808c29101600cc8b98f670d6a3a341788232882721ac085826300161d14395805d01e60e0c326847110d61cc432b86450bba38544108d891a9e23f43b18d63002e104a1d1caaf1542005c551439d88e23e54661438390d643c219ec88515410a3e6c48525212647843b1844506020182009c013001621ac6cd828f10ba2e5c430428f802621ac128cd9b0ce9067656f8b3915922bcc1b584b081e7002c395874300ba1d1413180f28027002c3a180130e5601743a282631fe203ce5d2863e80272e942bb805d00161d0c395874504c621ac0ce8e4f00262b745638aaf06d63fc40698173060203cc4878917120e30246c48e1f0b01004e435819d1c9e01740f9800b0e561d141288013158a2b6c74b8aac84a32b7c5648e971561004e005805d0e8a21ac0ce8e4f088a1abc0098abb1542034c2c1895b120e3fc484a401384c6002c3a1805d0e8a15dc435819d1c9e1d841288aa310d601741b8828f040607f44fe8a3b14e21abc2d18ff10ba22b4c41083f1002624bc570833d1996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac0b9877310e229725e8c17300c6203c3668be312a20dec080411b8ee620a408d8cd08e433404087835d0d9a1c825b7c66f0ce60302209c82917ae33421fbc72f082505ce4148cd118420fdc57d811108c6125c042895102e642621fbcbe312a22bb441487c31b22168c61087a908c621c44628af50aa20f2c0ce837b20ed067624b804d033a04142f5837d039e050a0cecaf51f96125c4148ae91d2e0fdc0ce816321563d043108a0e88c720a4668846315e612045e88bd288c72bcc5e8846308fa2dba5e9d0c717a601225f1c82919a12dbe5f18b6e98170ff45264bdb9842246c38f446395e620a45ed846297c720a45edccd117a721c470b446395e62f440248773105215345e98cd11912179c43888c501823e440d9916b08c52f4e5e88049105233442a685e710e223147c88c9d0d412dbe0248829218e3342241c72d0906334c5e9811116dd2f4e396848319a63acc2e785c097a320a43b98bc106f633425e0c23f21ae0c643968d9321fa06ec0608c2105ba3fd463284ab0ff92ef63fd852b0fb12ea659c8775168514a63618fcb00162bac35685a310e225444628c8d06a22bb457a8ae915e60c041e08d3107ed046e395886517a21f0c5d48c1f0ff2101c294811a93af2fec70947638bd620a41be89d715ea01548558621177a1d8c60b91ae977b0df45e04763905236443b18a0f11c2194c7a083ed190928563a885fa93af21c475a43f79f9620a45758afb0aa22cec3bd877d151228545298f6507820c048558ef513ae015c48789130c56364444a811d07ee3cca5b7cc210806043a081c4890916040a592cb2116761e0450e4b218efa1dd4802409d8cc2027257dcb250eea2c8257acb170eea2c4a579cb070eea2c0a575caeb15e62b3c1b58cd115de2b92579cfcb15d60dac6688aef15d92bc64388e1c95df21c42064aeb95d63f2c1b88ae895db3e5c56e4aeb959e0dc455b4ae995661dd45574ad38cea216a55ec72d0a861fe205cc0b9036a006205cc0b9036a006a552c5c7091616f251fc2fb211528b6285845e940b31a43da8fc8940321bc7fb49ffa08e0d7a4f3c5d316b11fde3da8bf28e6719741fa884c8b730f2c7e745279f62149a259c37b12e90f9e39984b30fee01ec18b830d0096089a09ac3e717aa04d21f3c5e70bd6002c57c89e715d60f9c09a8aa5009625442e88ad315da46446648965123227fc2dc819c93ff04d44a88ad307ce2a944f38aeb0ba22bb4664895f139e259448c800b15f235cc5b5883303f21a3a4f3c8c5026927165d388130d9a02024c8c1bb022523be52c808087cf04d41f38aeb118b17745ea488183ca08823fbc31920c50f9e09a895107cd141e07b80c90b062314090440d8bd631b21f3c1350e5604d428387f715da17441f3856d01e22be43108aef0cce10344e28135021e044451847f797a617ac2838a05154a2b4c1b6804b15d2154409a8a0114ea28fc310862b0c522bbc02b8afb0fee22044e789dd02f22da463b88ef2406226c449865f023a26ac424895b1f6e30c4222878291df2da43b9829b00563c3c5788af50d86302c477488195a604d448988810b7316e45b545078a0e04d2440cad312be244c6188b6b087207e45bf905890373cd42514135903601545778aeb026a002c39b8af90c4221c4606807b14062bb45528ad31f76332240dc1350f7b1774341c73717a5181683c8c45188615263638080826b04d443389910cea2164620885483e71abc6298cf51fda07ca251c4710ab225144b485a917b603e412741f398a6316c76080cf1eb62dba09ac1f30bba04d45768afb15e607cc438800b15f22bc45008a75147e317c70e8d87103a2b4c82c8aa5054a2af43a18a8b20de2ba43bf87751eb22bd44e789dd02f232f47f98c7707e62d8c44a862713ce2bba09ac00b15f22bcc57d81f315e2280453a8a3f0b9604d457788712186317c70e8d8715d22b4c82c8aa5054a2af47ac8a8b20de273c4ee81790efe32f47aa83f507e643b209ac1f30b9600440f985cb15e2002c57c8af315f61abc09a8af523c21dd42518ffb08721b7c6c0898b17ea119c8c986531b59128e3ba86af0c3a20b46a589cf0ca6266c5f190f6826b07cc2e584a30da2138c927881b21a637ac09a87bf1d0a04445de44a383e6158c4ff8ad31db22bc455e85cb00162be45c1810f177a19e433e8e85091e1efc54585490ee618143a18ffb0b5e128c07087fd05ee01b20f9c7bd00aa1a0c57d8af315de2bac57886af03e62ba46568aed0ba211142a9800b10e22be462f86211f722b4c6db89ce83e72a942f3800b10e22be462f86211f7207cc569485781a628b23dec7bd10a71764412c87118e11ef63418afb15e601545758aef15e22bb465685ed15d11a0e34187bd10ca20923dec00b15e20ddc57c805515de2bac3108c7f1f711a0e578805515de2bac0058af90c42219457484450aa62bcc254857f0ee61dd44ad8af5187a24c463787bd0ca6215c2fd88810986214c3414cad8cae2e1c3108a0580162be2431ca0519e104ce0ff81331ed1042e431810a9953264c6048d148a47148c165889e990f3acc7928b8f04763c8a63fcaeb0c42154c4e7895f189e15fc21c844515d231fc8618e3b1ac22bb263fc7432186179c57683a70cae2bea341c6810d0642ca63cc673020e420a63bc3f519f9310620387c92165) (ReplayFast.packedGroup 6 0x2d2402a8b370c421b645738a0306ee1cdc6d28b410dda07e435789968db3002c5aa862108e2011454e8a651992256c5fd8d79178e128c403851686a70f242f585d110e21cac4a889b30d861b64286824506a6255440949058f52292246dcd27062a29440b5829311d23b9c46d4549862a1522474c76b0ede14c427248db91a6219a45bc6211143195c5074867875221961fe83fb0181217e07c80f716c9143e2878eb08bc340cc776450f8bc2143c22c816b03ca2dfa121c80d1d661c6438d848b04850e4663b839118f5210636686cf010120961fa81c52281206e2338dc28f1f25c4608476581ea0fb44c143bd98a62fec1de86e2835703e40d541a786ee069a389c3150e2615946938ed90f1e059c4da86191f3a030478287648fc71c9471245278f761daa259c4b30a4d00f61b582f107e61ecc01e47438e66227c7db8f42869f3714827408f811e087c61a859d0692114c189408f8696023c1a745ed81b2001442045499222058a1d3c35721021ff2047c80f011e0c4a1aac6c90a9107be33a826881470d540518867074e17b442c82eb0f921f8c0f780c08bdb0d543e5867488c70bac8f5441392ae14f21aac867062321546cc867484670c446744209a3922dfa051c0a3080a101c060867510ce2e52051c4650145048e3108e12814704d4091892f0bce17ac2ee886700ae002c1aa80a3169a2d0c5988b07162e2acc31082090e6e207c1b48f6514062b82104cb3b02364182051c0a306aa219c2ee85eb0bce048c09a8057165e082456f800b11fa2c545828b47125e0eec6ac8b3908c6111484288328413002c1808b47162a35e455840a3801604d409188450ba2177414285e70bd6015c38186b70412104c1b483770bda0c0413083b5121e250c19a87430e062414051823316151d0e55680d3162108ce0518afd1af22a9a051c6b711fe2e4c79a890b121a22dc78b88e508e2330c119863b0cb2028c45c45ed947627f45388adb15ca2b5c5518ad50c4235cc1198bfb183226dc41983070efa384a209c70302461adc2e885dd0bd6179c49782090496002c09a8845050a015c20987370bda1d0c4a7830d185a42bc6d24743831e2b6c56b8ad515ba046c31090608bdb1adc4c2824b0e060c7c1808261031e23944c5894323b624145968aaf04662c0a209c867103d08260058135024617ac42285d10bba0a144338057082622840058acf15822a844f985ed04c208222f6cabb103e36944a7830d185a1cdc857441386ee0dec55d8acf212a2b145608d791541048e49788450ba2177414285e70bd6219c02b8aff163e2c3c55583551646104c31081230e6e207c1b48465026a3d945018ad888cb219c4b98c36882717440058b2886ab219c60f412382462e320d3c30d0b2226644ed8cf9034e3fba134c35510b108ce02289991035046e414846515e6334408d85ed15d1046e4148cd102362bd4438882919a2119457985e11899046e08a846515e620a4668874302361dcc11984130baa21c42a68c89104e200c3fc8269127e1f62209c82919a221c44148cd1023604542328af30ee61d0c2a685e71006209c1348f76846720a4668811b0aee01548558621046620a4668886508ca2bcc3a18412800f18840034763808e41142a685e911b6130421280db0de605022e5c66f1dc5157633990428a2f1c241698704892f0fd467244659052048c668423586ea3e6a0b9cfdd1061048e0918afb092e046c11a8c1702e603c42328e491e9a2d62232c235182e048c57d849701e205cc08d887104b240642328f4f193e208212cc0690a96142c7b942358246174457d4173904a305c576882902e642ac0918afb092e046c57480ed15ea034c310823482e7048c57d811b0ee605cc02a422f8b960df41bb80ec82e7303400fc01f1a91048e0918aed06ee118c23885a3023636240b9882910e210346c38c5f15d23f2c57585dd008a2bd402a8da11b4a42ac0fc838304b2195432c8b25045e2e8a12cc62102363624231898518ea2e1c0fa839d16762a244b4822d0efa275a091cdbf08c6046c6c488291f962bac0918039045e08b428b8ae9008a096459d8a8910e215746c880572156156425188e5060204d44b98675202d15762388c151cce267c5c983f51796277c7f9888684b301141e5846308e2046c6c48c750ee61dd41028a9103e623a44a2899904b2127c4a582ef0a76217a28bc11b0b461d8c578811b1f9636244148af500aa36846bf86212155048e08d831f08c611c46c487091332314c2ae887102462ba470e876315ea11148ca4123823620a45758fcb08c611c46c48709134223c478f831f1bbe267c5e588c3008a3e4c09182570a2e0bc4443455d823620a45758fcb08c611c46c48709134223c478f831f1bbe267c486899918b630641e58c7502e60e7477888090aba0ccc19a820102fa32f252ec0dd02811a063408ca08a531df46d68fef1ec23052231c11b1751104e5018aec833b21a46a8411b9052046c66841738efe1dec59d411b90522f445758fcb023636442098afb02e6118c24b877312a21cac57683cb14ba14a4366907501822f4c09a83f1060221c446287fb15ea0bbc2a88e9f18ba0674495820512121d3c59d4bd394ba1cac0b98463092e104c57d8bd10a521b34524842f1a4d14a6395848d1a021c6438f8529048e04d460580c094bb)) (q (ReplayFast.packedGroup 6 0xf2c1b58fdf08390afe21c8f4684a72a544a882bf04a6397c544425394e2179454c852103c608ac12983cb185224b41b5841c84a7081404a809106d6094a15fc6cb049627042f68229057e149a2fac78711f917b612589c10a4229ac37b88fc8bcb002c54a45798ed61fec51c82d905f914863958a9485670acc62a44798cbe196c58f441f96aa46b461d43e78d8a40e21cccf0b045a23e42908478870b1b2c73943398672189c312889a867320c441683cf0efe226a150c06d2172312a0eccc510f3a48da03ac891130a01d45a9417d8872168203acc191122345c1e0883109f601d41548027070a24741808a5f07e2289c5cc81d902ea226c4418893135625f40be88e51ca617920bec2a90db61d5c3c141538bbe174c697413b8d6e0f9a054c13b027e17a40264075930a22445a98a5f070a30641e088311a2e13ec62d83010672009403a86d702fa054c7d1889301521dcc4e58369123a0fc41b58a271732381c566827d014a2d1481e873b10e62f044ba86c3083e38ba0a9c301123a3064761898511220fc45a940a980ea316c18083c1067230644188d17139622441c2891d0712153c2bc80a905361df415083990bea2d2c58c8b330d8a18ba054c0a90af205f427d8025110622c42f6407598b60c041e08339183220c40be8025139601d42bc80a902a617b61b680d883431efc3b5415398320f044188d1709f626141c2891d060222b445888c711063dac1508ec316820e641fc85f502a501d662d830107820ce460c883102fa345c27d802511220e144728075018e297c59e88371bb501d61808c191a2e046c3a68c5b07820ce44488b3d18320f04418817d1a2e13ec0128385123a0c047b58f691106226c46588b111f617b41408621183202641e088311a2e24741808579019a23940a981a1144e2e6403a8ea8930b21a402b889106021f445a5898506da265c55a87c313e5261660c83c11062015c4488c271a2e1f4408d8b4b0c3a1dcc62d830117920cd40fc80c51cc23c6c4c249f39d3626123e8c8690fa126164c28b329367297c5108b64932f21a41884985964e2d142ac89b69123028c448463f8c7e010c60c83c101462cdc7e78b1c9123010c0f9463f80862612316c8910c7d01d603a81528b5f0f04180833517920c7c5098e5119b5010e48e8c1906022da41f88cbd0ee6289c5cc82770b5e1b5c08d862d11fa010c58a80550d5e265c58840438602306465e8b690ee624741f88a2704ee16bc36b811b0c5a316c4e68b9902ea13ec7618385008617c44d989f91d6d26ce60c80430602159465e861d18b60f043a285dd1046166c1b48db88087306465e8b690ee624741f88a2704ee16bc36b811b11fa2e644bf86d718b60c0418f8389008626cc533497f8e8a147a316cc5b18320f04180857719763f3c316805511fb1b2c293462d98b630641e088290086133450c45af983232f448e83f1173205d45b484fb0ee60c04761838518b60f0441485af17d22f2419a889b03f226ac3c1874d0236398431685770af2015470388fc8c5b30645b48301123a0fc47618cbd09f60e145cc817518b616bc5f4889b13561e0c513875700b225fc2f2cc19197a24741f88b9902ea2da427d830111ca17d431645af863e0da41b585af13e62b041528ac70bca2a7a4f9cc19197a2da42d7836d123a0fc45cc817509f6289c1808ec3070a0f042668fa714662aa455789f5190226ac4498eab0f0609f47998757192624222d7cc5b07820c042d784cd1c8a275e4388da28b5f0dac18f82a5158e17ac3414385952a0e140518a9c870b0e1453e8a95012a024c62d8c1907820c045b483f1197a1dcc20c861d124e2fd44eb8a6d0b5e031419a836d14d2179400845af8b5e2a047f28e7d1509275e1f8807300e201bc0298093009e01441e089cd06d62a245e481f91a1a398450e85ab1c9926ce35789978bea23921f3c4710f5622321c2cc19197a15dc62d8621150a2a5402a838501a629a42f583e70d062a221f3cc5b0abe273453643858aee0154039807100de014c027805107820c0419a833906d20f9c53485eb1dde4014102838514d90f9e1e0830119750e161c286cb07cd13de27c84f7106521d61868f2510ea38fa4c2c05703e736fc0f9497386ea02ca35ac571147a396430c41958d6a0c1c48341918ae206540c88cdf09c6030a4b8c10906ce336412389710181184e922861306c125c62e98eb30ab9255606e859c91d3007436988e88a531dec294493f81c6204a497d2550f6e0fcc80e49118efe2d8491c48ed91da2052485c6210cae41aa3b0c54708ae1302376cdd1161d1b9e102836b079632f4545864d139e1e04182830312261b9c7ba46d9863a204a251c3a70ed50bb610a806c811f03a4047428597fa398a0f9c871050a177462f83c9161a2b44142887115ce0bb40f98e8b157107ce4628b49165611c428f873716821abc102800b16aa2a745148a65008a0dbc1e583530872352459b85b706660c0c0f98999094516de238891518b62e4c251c51709450d4e2db8bf085db2b4457382850a3e1cdc5a0820500162d544628b490bba21c41e4856310420da482680ed08722fc44ca8919142609641768134850b21c41428bed06a601547b1828510e20f243418e8b0ec10d4e60b8285963a002c5aa887107922c3456885d10bd62cac1428ab906a6) (q (ReplayFast.packedGroup 6 0x159418e80891e0206fc3038ecf09ce01a40b283b1149a07b46e6856502ca45a42cf81bd037e04dc1a18364826f15940b291690b2e167c0de81bf1c1204dc1b249f596a233b459e419182ca0eac7bf84db0256064403649af86c60d8411589ae87870a4c1e149f38efa1dec36d49cb8182246c17181f68e931d242df49b395b2156456d49af87da42da4d5c8730db50aa62228bc50dbe0aa44a3499793322e4c60c89df01361ccc4c8c7dd0db50ce656c8adb013e2b52027c04f0671261602789b2806b013c7d14007806a013c00345b7809e00d42db485f806a013c42f4529809e14a24bec035009e3f023a1c035009e1d0a373c04f006a1b9a019c04f006a00ca291c04f006a148a35cc035009e1ae22ddc04f006a16ea49cc035009e24e21dbc04f076d08060278035040125d601a804f2111048e01a804f0245258e01a804f1f5d1e5e02780350f2d255601a804f1f51253e01a804f1d8d0f1601a804f0789252602780351aad221e01a804f110d251e0279124927b013c81748b9809e22e2415c035009e20aa2ccc04f006a1662496c035009e495a331c04f006a198a47ec035009e480a127c04f006a093a46ec04f006a2e7a467c035009e386a0bcc04f006a05e245dc035009e3eda456c04f006a4322451c035009e37fa2b0c0350ac1156e02780350ab5227e01a804f13ed226e01a804f1eb122660278f8e912f013c7b04895806a394a449c04f006a388a441c04f1d6d21de01a887690f700d443d4873806a21ca43fc035009e2d8a41bc035009e228a3eec04f006a227a208c035009e10423c1c035009e226203cc035009e01e239fc04f11051c2e027889a80b3013c02c46fd809e225a37bc04f11291b6e02788928d53013c723467b806a013c65a45d588e230fa281cabb11221252046c6310119136601a887e895b349459f8b1b1a7a4294371441d8f9626ba20dc7ff1bd20bf220cc5e91a550e061b1899106bd05560aa859684ab42e478d415584b2117a090cbd9129e3a2c4c8403b8ee214bc281403981c205540cb4035806a297a01bcc21221d00d601a83c9148500d601a8039118a295a01ac381149600d401d8a47006e294c222841b129225b201bc037146600e452b88710d5100de01b841906da28ea01bc3811496291c01c8a5704aa154401a803701a6048445d8c3d1e2d106601c895114ad0e0601c8bd714ad09564a88a3a807310745258a5f00721abc6fb8a52807300e401a902d134223c412a8a5307021064816825514a6267c5e58a5f09b21074525803500760dec60d8daf148e3a445214381a05a0954529899f179610745258a5f09b200d401d8a3b095a3bfc1c08a4318363a4452344ad94be28ec816825514a6266462984d9083a292c381837718be1b6c60d85d503f2291c5e28a4284ab2684478841d1496297c26c8703007200d433d8a3b0e7e28dc256825503f21b6e69b837718363692256c4d9083a292c52f873f06d2207c25688208cf7267c461867b148e297c26c841d149600d401b8e4f1b4628cc8d18a368cf7297c26c841d1c6a292a317c66f171d17961bc8b568a431bf4380880f0d921b1c62880df0699147e3cd8dce89b321c452f449b88a6038a224cb7b05262d6a210c8710d8a1e1c54687f90a8a29fc3b4441d8892293c2ac841d007200d401b803b14be10842d6896d19062e4c47c87090e16294c35686b70f52296c3c386f9087221c43fc853b0a9a126c521444994be1074381851f00a9107638180390076297c20e8a530d5e23e44cc899f18a6243420d8a470892293c68c8d488893297c01d8039083a294c47c899f121a00dc2ac85ad0843195c05181f2883b1cdc52f441b8b463e2a20cd173146d102e36486c712a90d2e210893d126e11243ba84ce857f1cb464d82dd183d004e71c840905d6004a12bc30d047e44841b99119208e2fdc1a4415785260a2c0b0815709b201b2129c08910cd082e0058b3283df2a1c594419d8dfa10944b1411f8c523802011c04f004600d45ba404f952a013c6df8a6c812f203475981e50df5025640688ce812721a40ce8d9f0f9207ba048cdc71d4101ce0ad806c80e3188468a406f88fe40c42de820f1d65014602880539aee083c0b5405181d235dc10c910a809f2a542f2806f00e20144039804f00a6094c726809501260afc538809106d20dc4534820b14f22bc453e8055150a047c7e789cf13aa251c447841907da15a404b411f86e229a41b4806f00e20144039804f00a6094c726824b0766102c1dd8ce114ea047c1ff8a9d10da2a0443a81e51e49024615f8a7104a6092c048841d08360ecc1dd83ed14ea047e1878ce1129e0794124808b05c2219a048c2bf1256251c47588bf14e201bc038805100e6013c02982531c9a025404880931cf6095c0fc822b061a0ddc5ec834b01ea031408f8a6904163c9446e42bf84960c7c1b583cb083a24ac4758ddf057e2a441e5836b083a24ac4758d0d03f239ea15fc3cb06d61074495894711d601bc0388073009e014c290877316420f2473d81f9057e33722f6c44b0b2d094e54a825300a2014c037807100e6013c2f68a1d00162a64590800b153225442908a708bdb2a5439286c30016254454c8a710bda32344628c0d14d229f454083cb0cf624ac20e45ed92a20dac538450f8e4e386428787dd1d7917960058a988a43) (ReplayFast.packedGroup 6 0x1041a98b1b1616028c5aa8233165207bc09b8951168e46b4660413786a62c6c11980a316aa01040f78137159e023469e80190aa642945728e0f04c225a44ad92170abe484a119c137159e0d4c58d80a3008200642a9808d16aa08cc57280f1060212c404285d916b246b425784670f8112c604683531636429455b84b301a6104a119c137159e17445fc4137811a2cfc12581370a0a08cc24fc4b1165108ce5a683531636028c02080190aa62c2c5aa881712a22d1a09bc08d167e092c0518041169a0d4c58d80190aa64294256898b13262f1c604849f05fe0c045728377096204dc11990670b0512c62e88c16893f02341a98b1b0146010400c8553093d01061a98b1b011a2cfc02a8163026a12c4572830100822b3c2828527169a12b44ca89190a92021455b836f19cd15268e8849e8a4f023459f80a306a6010456784b10a0a058c09a8ae50602015458d90a516aa1b2c906836b076a27347ba8915123e2e2c1c98e5d04ee1dcc293404180aa324402044b186a612c224fcb3f169a34f479084ac839315240e4441381460d4c58d808d167e2d1c02a86af0032154c7964353811a2cfc4628b470d5e028c5788ab716aa28944388a3d06a2361c572850516162b3c02286eb165247dc1a98439087a110c6a4801903de15642ad8d291a9e250c18183050f6a127c43b84128dd721c46c38acf011a2cfc4628351147a141457285dd15e22d1c2b180ed087209645f89019132a24644e68d2715f11ad645d86da8a931e0c46b442180b22562046c7bd0e7a37dc594808d0d861c940518b5512a2323421083ed241a1bac2a4850d00320914720867f08721094474921288430234646895110e21cf46fb80a30d861c945aa8da30a1a0914720867f087210949098e2d12b61ea443e408d8f7a028c5aa808d241a1cf46fb8b4716522c2c58d805510da0062046cdf7014602345aa81ef0841023602a8d49011a159422987131daa1ad2210c83f13ba2d1c0518b551b5a2d343de805510921ea439b8420907f37dc594873d1616313c3de883e91d338b44ad87a917ea333239ec73d13d122fe622900a8f83266461d476383ca0922213c6c7084e1be236cc79b16b91aee47a887e8a87033406a89aa8a7f26d4060440b88b2356c406840a897b20342cd447986f21bcc1b1444987e240521d1c4810a8612fa139c04706f20e8c03684bd089609c411b86f314b909c613882b704e50e8e22a853f0981082e1bc8144836b1d1c3b141a78e5a1f0c15f9126830b1b4c22440b98146006600c813503e636fc5628479165a28441058b3520a202e456d820506020dac2dd40b9817228f458840b992a22cbc43883c9160202e423c8b2d0aee317c18683770ba2368460740b9841600646df847907ca0c341bb80b907460af44f5844110e2317c2e88120817336fc00dc37710e2254451e840d1b4900666df8ac508f22cb41058b35034e006456d818510e22a2c3b9801b07fa0fec3df80c10a8a1aec20d401b84162cd423c8b2d00322b6c6df8ac515161dcc4388315030a234c0d381b500361b64036828b1efe10d447480b90f823f6236cc20b166a07cc0d38dbf158a11e4596801915b621c45458773030a06d400d8b2f125e1dfc3c083c916020dac1028a1102de061c37b812b136a09245a7837d155a011444d892b139e209465e887f110611bc2228352836b0c5415c902907d6061c4da418590e236fc5628479165a006456d8205034e082c59a8a1107920dac1e58b0115161dcc0c283ed07fa0fec3df80c10a8a1ffc177841512563a2c44d8aac830b0c544388dab07520eac14582912046006c1248367036a1efc61c80c080371cac3dd87fa80330ddc7f584791b7e069c187801913d629646098574803311e46df81a700320f5c1a28aef200e02dc36c86cb1b4900661878349068e2a6c78e82530166061400c801b01b5069e45f8adb1662082c59a81f3034e254459748bf841611e48558b31166a36fc5628b2d16e2476a0d3c479034e2cb245eca29127d11e64388479149d207e05e88bc88f3028c0f98da3158a284439b881f1c1a280c1b48aad15b60f2c1e487bd181a2c045888da1163e01141c8882b026a11e44e7895f117e244c618807f024a3d6c5b5843b040111e605181f3163e36845888adb158a28445b48cbd013613ec52b803d13e6294c23c87dc94af1b5c5088b31006a343414d8d6f0441294e01e89f31176343c3ee4a4f84162cd24c3c987106d292e3618e310df529267478baf17ba1cb43e28fb2902f11c440b4a478f3e210a521c6a9073900ce13d8279006528f62ee8c1687030c5c1c04a3b81c6043c8054a3782d6167a431c78710c508d6186823486ff0dfc8ae4a338102166a047c0e9011e3a240b540539022014a514c16b0ac6289e122809484cf116c133486180ce3ff415b8bba8c0b1cec1b98604880b101443048d98b8e236250ec0eb06aa32c40364a1998fa3084509d075018127ee39c8ea6874b0e9457349f98bc6168235ac1670d691a5636386c901b5147e18a86950181107e10e83730a3e400a133c79b0e0104de5a391f7083d02fe4fc81370aca02fc27186d11d9e434c1458267058227ea4fcc137003a05944fbc087062a1a561fe86948c0f046c416413782ca04dc904831d03230ff47bf4137826e0c742b281bf037a181c0c88ece826f)))) (q (q (ReplayFast.packedGroup 6 0x24c442683f512760f2c0208837185e15842fe80a51f7a0c140a84021922605e2008c01100f600842ee80a303e60c7c41483c310e20f2440e882106d20ef42068413026a0c545288155101a05ac46d82931b961f6c3f5803b0c8e260440c4155862a29441de88711d16177469381550c86191c85c90191b960a2c2ce8dc507620ebc1fe82b90f7e10d2209c0b907e2224418089db1bfa3f947a08ac3141a08142dd440d90e2008474585dd103a0f2405181f300f60c7c2b180ed04b240647948d2719aa04d432988911c150f0e4bf8020877b18c46a48e7d0aca1c4c92640118042177400883bd014607cc03d811b16d227245fa89cf1336263c01083c9078634e4565857b19150f0e59d857b23310ef603d811b16d2273c59c8dbf1ef22b22193c1c507ea16aa169c3cb139e277465e882f06f6189c4f9407b8f7a008600d8055162a00846df873700362b0458880a303e601ec5548c0d07922c3c6d086ed15fa0e4462c809f08e201144b6890d13c2320c427824e8043006c58a805516260c9c2668aa9049621c435780a303e600842f385d115fa2c3c6d086ed072231642388b891a9e34a416981df130d0c9e00d80a31626015458883270c4a189c0f98b150796282418f8ac119b60f241b5892f20de2bf439f86db11620dec4ee8913113640921bdc7331eaa1f72193c0a303e6006c58a805516220f2c504831f197a273c4e4898f189e266c5fa87331eaa0dec43883c915fa0c9c0108ac119b60dac3268fed0f2d0dee00d8b1306f61cf457e437b80362c4c65e89cf189e2c5402a8b110d060c9e05181f30ba2027c58742a58c164082096c6cf0d9a036c7df401b825a21c46ac801a824320348b7401b854a04b4438840d0b6a25442bb83270ba2006c18683770ec62f64090905286a701ac84e4327982e04b2152c12d10e2318c043808b025a21c420685b50aee0c341bb8f810226414a0c7c76b21021ffa09bc1cf020a050a096c3c91052063c826812d0172154c31082a5026e2abc0698fbb214d04de152812d017218842a988711b0e41341e48327139e263c4af8913026e08141a98b6b154d0d4e1028e78864f16e405c42a5825a02e4310855310e2361c826818f079227f456e8ad515462aec22280450afe25844af8c83139e398c40a8fcf09ea1e042508957079e1bda096c8711b0e41340c783c90aee01540b18bd50e5626c409a85d106d20a946b9811b025a2a4c4e7898f12260c9c56e8ad5067b111453043278aee0c042d78e44854b1b2c3dd81e31cae28e474390691769063e39b8c0d00f6275c0c780b90c42154c1e480a303e60a9419389fd15aa2aec56c8aa3008a195c1c8838320d60cf4064835312b6272468a882d087210ec3b987e30df22b7c3568c5914850d4e32b8bf51262047402085fd185e054219ec6570aa6175461f858115be119c474432781720f2405181f30c42154c2dc89cf1392257c6278bf50e66331c310855315562a9c75c8fc718223a641f988b8831f0f242bb80a303e601540b1818f0e4a1b0c09a8dbf1ae601ec193850d048a390433f84251c5a1ea4281833d0c7e125219ec9fd15aa2b8456c8aa307e2259c902907d0aa20e444ee89e30c521df4627888f1f8e0f12193c57700aa1c946064269860220ac1b680291f0e2832131cd9f04c61a0413442f58fae1a0202ec05d09163acc39085c48467233c26c4227880a21620c7c0550d86058c0c740a5814a05c40a841ef92d23bb20c7c78710c63b743f14137867a2afa098cbad120e1d6c3ae830701e3132c262827913550236005801987920062042c969189e2fec4ee8d150b0210fc4b140418e6624ec43f401981e204dc042808d167e0134282885316522c2c1a98b1b010a0df40518041003202348528b550bd621c409888270e563f9a098c553131604c44c94137899a021604283531636028c02080190aa602348528b0b167e2d545128ab7009603c4572818f1d2e034c2c1895b12c225945e38b8b111e04dc5a384131fce1abc17f8303060a07e41038327064607bc11588f90e0e11ac3db887712ea240c0e283f505e907be1bd835f04da0fb47b64141846e0f0a09bd063062e089a078c9510146010400c8b5516160d4c58d8b47011a2cfc1bb90a50aa61abc1de8969013e127a042c3531636028c02080190aa602348528b0b167e2d545a68d3d026e2be418a80f1010a2d1c0a0818f06ee0ef46078da513b60f5422081ee82830d4c58d808d1a7a028c0208019161603c40428b4716aa46b43258b29009a04dc57c831506fa17640848e3f1a8a402c1b1814107f6062c3b1801b14f5021607883531636028c02080190aa602344a8818f04660214594423386a62c6c1be808d167e03c40268b4d0146010400c8553214a2d5428284ad1316264c2f58131987a302460889330b0503c609b8af9062a02341bd823301e2127424990fd230a04c411340f184660dec09b8af9062a023469e80a300820064585835316362cfc5aa8b47235a192c59480f1095e17640848e490ca626ba257cb0b011a2cfc5a380a316aa46b41198ae506f60d4c58d80410032154c8528ab70096034c2c1895b12c21d145e38b8b13de311c7f34233826e2be41bd808d1a7a2d341a98b1b0146010400c8553214a2cfc5aa8951168e46b41de899913b627bc11581ef9df62d3a09bc08d1a7a) (q (ReplayFast.packedGroup 6 0x2b321ffc00b14410f260058b4a877b002c5a8438d80162c221bec00b164d0dde00585ee86a3002c58c433980162b8a188c00b15690bc60058b4485c3002c59e42b180161d2a0d1c5fb0c02068c83f42a582d602042498a2d0b39096615287188467156482d422f8e8e37720fdc747008e17a480641f382921b6a0f8c00b23a5079e0058b511696222c59e41358d8e10a437f40738ed601cc3b4412d85220fec6884117a11a1012063c7c3062102fe05684cb098a08ca051c00b14422bdc5a5814f0292179a046c23f06321b0c4ff405f8ac6349c18a805f0186058406083fb06c20d9c8a682e110ce002c2e38e69070d017e18a81f121c20d9a02bc9691985015602b80b880671d74019875a8087203c09640419bfa01d44ed401f8efe1e044ee89db1106313c48e8175137e330a00dc467111900460a68396801736fc046801b0022007c56b840d00163234554400b811a006c008800b026a2b0400f8ad7014607cc021892907922bf41f883bb06d61054178841713b625a4180840d141220945eb8b0f189216ec4a7883703f6031c08b8f5f10f5007e008808d00822544008808d003641341bb8b0f0146002c09a81f307e201542ec80b901ea260a008ca3d0bba21c4410836906a2207404688c50022028c0f9800b026a35cc56f83f1003e2a4c83e81a9139e424c3298c4f017e017c19c401f801604d405181f3011a231400883f115be21c41a88ad50f7a17744108369103a1dcc08d801f017e02e456c80f788e218fa05fc00b026a023405181f30ba2231460690c30f7a21c44bf801118360ef41178e4f18be02e412c8f2915462b7c5c88add1ae62aec4fe8ad519aa41bc1f88653109a41ac4ce89e30c4a223c81583c48033079c158400f8d7609fa005c01900160c5400780f706fa0ddc05f834f1cf902fe07b837700320df400780bf07f603041c68dc51cf90e363188f9c81ef003c25c800f00320c542b288130bba35243e78822803303dc00c808c82c71b4c1c640ed8ac60c545288ed7021d006600788c5001e1774341800f0022006451e8adc8033003c462801901da07cc36b80b9081a058c56f8abb13662b645c88871079224bc32b8e8b15aa2a8c19c8471133a25b41c8819b9906221a0b1ca3d001d03b64bf800e80331b5c00785631a4e177451e88c510e20f2474580ed04b24062007c00b0032006c232800f0b4e2b5a007c46507fe058c007819b0aea36fc18a83770b661764850881f20a5169e008801888cb002c00c8163001e066c2ba801b1b7e2b0436589510f7625e43958ad720ea1c6411082fd1a1a357458990ad0ed21dcc54543ff991a0df4005801902c6003c0cd8575003636fc56083152016041437986d1102610cc21487bf12f22a343b48b1304461dcc3c58a8b1e262b5a0cdc00b00820062007c00f01ef0ffc232400f8016006400780418ba2006c4388bd518be004456b400f82c636fc005801900362c3c0f986ed001e19fc56b400f82c602e46df800b003236840f9801b0dda003c5878b1702c602e400580190c4e36fc00d8ac1141221c41a88e8b15fa2aa4022836f00821e3c4c18c11033625a460c8a5316d101060b180b90032189c3128dbf00362b0450480f701f2294c5b489cf1392244c6278bf5023a3bc44568040801f006c58781f3162e2b04504887106a23a2c57e8aa906e219fc56b803d197a273c4e48c4f17ea24c408e8ef10b4e003c0fd885e8cff21c4745835115fa2c5c4a883770bb22c5480480f51ad915d62ba8ed88c7f25bc7f2461f9b9201b2305cf55008117b609a8af68bd707cc5a945e7899613144d545d9861a0d8c53b900a8bab37d41878d3b0f0e0d143b48073186516d63698a8e8b5f0c546938b850d9e1b34526810f1cfe0d9a2d5c7390ff9162e12289eb1d66307406d457b86aa1bc4387455f8d921b0c34a86f306ea22fa2a4c6c71f69149e182887a8a3b122c292450f9d660a4c77340b981722cca03dc07b171d143608d8a928a0b15342e78e82868b400422d86ff042e0d1451b408f8bbe0dd4047449582d617b424a41a78a9a21a40d3450381ba02041c344fd82d617b4249406980d601a42ef90b90d4613f46c78ef902d5135617581bf0a6e0302266ca050cc5055e2a687390ff101ce148828b02ae030426a8e7700e512ce3bf86f6896334043908b76889f05ac227849285a30b444c3432d8dc20cb441744af9bb23f0a253c5c70ce2238c82a85bc871b0c6c25343178d860c5c1c6831910250c5e39386c308b212bc18683171c8512be361838d102512b66108f48852f0d5c14b438d871a371c22c8d8d0e4e12b440884af0a1e12c485c85a08963178c1c3438d9b8e11646c6872716fe12b44408eb10d860e342c5845918a21f7c0738e92895f1c9c36189ff08b236343938b7f047e0914440816b1a450d761ae9046895b11640b5821716fd127e3dd87fc893b06f46bd449582d6165c2cd845501c201b2249c16b146505c635788f90a2e261a01dc30501ee031c751400f997a2f841e5864d001e0cec40483030bfa17ec50781710a3a00ea220c30d1709102e2f1840a887730247e6443586e60922209cb190aa626da1d3c6c30bea1eec1d3440d802202321e1c73908b2176c2a680910982086c02440918e7211642ed854d217202447494155898a187c2fd407b8bca3aca01dccbd1392) (ReplayFast.packedGroup 6 0x1c043f183bd0c3a0f24043811100ba070430c850b044e0bc41de83c90bd6002c2ec831510ca0d9c1b0822b080e20c44e7899b2339101e1d984931b6a0dcc3b186fe8383066430e83ff02de07340c489f30382219420385ed0bd622ec902405d822206644078773077a18741e483ff0db205bc0e6818913e607041f6886500ba17b42f583bb1176238236cc7230d861c043f186d90c311c0630e806b00ce32ac30c881d022215742e286990d2e173c40f87230912200c65282b70e01207e02a85eb02d2002c8b287ff0bb20ae418a8252903b01542f583bd0b460f2406082c5102e0bc400586b70bb20c54432828307520ecc50788e110620fd44e7866313363f2240bc6c3103d203e30e87730c62191432386432172131404888171c9632ac2e385bf101e1574340881d103f1c8c50c481d891e31ac2a4859d043e29ba20ec4050839205e048881706fa0e341de82270bd6195c42489dd13b6313c60c809f197a0bc419c821f1cc1089e4348226902f1ea440c800b0bd6101440b48199aaa47247ed481790d2216a407c6430c8e191465589ba8fd72e9419c47e38c6618dc03647db897e14d480647d78a8a14dc3fc47d59dba40d23e3c5450cd21a9a3c9c1650cda0eac40886148eb3048c1c6415982b21352216c42d1dd1180632986148737154c3c9862302921d5448f897707361d6430047558aa639c448486bf0eae1d5446789208f3b247c4ee8395072605340a4875304f61b6c428865b0fb9140e0718503249519f601f83668a0310c430a850120b90d5e18e80c114620d5c3ce4679937a19f450c42f98cf2185211ec7290d861f1c11e82f90e3e1ff430d86f88c131cec388451f8ad60c546938fe10c120a2428f8679050e10c423f829e8e231b24388400f859e003a3e7c6c708a61be22bdc73b0af51f061b8860508191ef62b28d268f5f15c469147ad91fa3fba2bdc21d179e15ec38047a782ce030a3cfc16701711e760b383b08f2f024c2f6479380b238da3c7cd23201e28ea3b8c75f0e97130c308474592622852304c1670c121b1c409473d810e00641294737862a3f5c1fd8247070e0d7a378c8bb10951aee13d827d0bcd118e89091190e5e08fc71c811108c628c4378810e8cf319f433c80c08b170c341ba856905ce3c940848bb90b1505b60dc816c8bff0ce41b4836b020210322f0c7b10f661d442ff814d02922642008c753002222ea17ac93505ea132c2fd440b88ea10fc2f042f5926a239479d8307119d017620287d505ea0172021c6cf0d9a0c341ba86f321fa010a063c869018d0b1e35b82c70f5d0f0e35b87ad17e5024604886bb18a2102a048c3c301221e744fd44ad8aa63e947e743e1923612b21a4c3011971010e3618042811b1cb4186825706c60d7c86b835903761b0c3668bf701822de41a483fb178202343cf91a884af1b3c12289fe811b0dcc648808d178242fc03687a707c2095a28ec72f047e1472037c5cf16de01bc06042e79e4a0b9c2b447358bbe15941df40058e12145c4c3800511711cae5b7807a810b195c04245d58d8a17520d1c80903450e9e39183a68dd73a6c46c435b8aa6429a0d5c1c5035501ce2da807286b30d641ad41cb86ea072a18dc6c706351a1633786ea8ca3019c75d45f18be21a1230cc5f10ca113ae2f884ea89d317c427444e58be213920b6c5f102d902e630c80b88c2b185405c4727a40202e20b3c167017105760ae80b889bb137405c46398c7202e231ec63d017105660ac80b882bf057c05c416582ca02e2304c6090171135e26b80b88cfb19f405c466d8cda02e2334c6690171199e33380b88c6f18dc05c46358c6a02e2319c633017118c631880b889c3138405c46798cf202e2271c4e30171136e26d80b88ae315c405c456b8ad602e22b2c565017102162ac8084873300241cc43a78f0e0e9a134c3b504d1178e00e8a4a8707154c1c142738bc609ca0d5c6590355164e1b688248a0f155c28343bf90de0efa2a1c4250b250a862ed82a086bb1cec78c41558aa605521adc35b06b90096012854288f3038c23c441f8e72107a392c0e317550d2e27c834a88330dd443a4201883212da000c00110bd06d61ba81b4804f009c100402980522552390c027128d1c4e0358c608abf2dbc7c6431b8626157a0a0c31b02810e8e39683a28e1f1b244e546f18d9a44f2376c31510cd1bae2b18aa48d831f1455e45e58bca321a35dc5e313451ab639388848d2b1b2446046838f8a1b0233bc6cb17c912ee39384ba8acf159c74e436586f20d921f3c79307cd07de36481f68c37109433b43198362447209bc0470bd204dc18c46179842040218cc23f008e0c621b2c1090bca3acc1b246118c2202e226ac61701710c6618c873521fa3fd485a4365847e43f41b2880f01c6122489e84d50b8910c630d80b885c708dc1b24139821217947598b8f13ce2dbc11d81390d060b8c175880f01c610b43b841018e5e08fc1fb915b13da10c440781008d0704241bc83628cff203c36782470d9a19fa340c6c70d92043a33fc10f06cd19ae16e83668017002c75645038016140a209c00b082517be00589f48bcf002c4c241538016054a2eec00b1db5176600591368ba3002c5be45b3801626e22d3c00b17cd15d6005866a898b002c66844b9801633aa249c00b20ad1196005903c870f002c1c3440d8016))) (q (ReplayFast.packedGroup 6 0x1ce40ab852b0a6a121400d88a11f86107c24944858e7218743f18a3f055e0ae48148201075e0fb4226816711c21b246ec8492883b187404485450bd60a0c2ec842f071a10742b584850d8e1b2414381670a5a10c2242c5d9086f15ac693442f8112180c0848504883b0ffc28983bd0efa1dec1a8841b083a276c1d08006883b0ffc1de877d0ef60d4420d87331fde0fb41f987dd13e6257c1ff83a11f9a0c4406a85690671106e4e789dd0f590e862a986b712be266c484812303be33e2141c6310122089c72585c71d05089e1c6837d01631564666865712d50046006854501161dcc02a8869021619d43e484c515a61ffc3fc81570e461cec20d806b00360adc3758549092213ac29c400d8c3a1dcc008868b0d0e1a2400686310c8a190c85c84c509d202441c680b10506089c4448674844f0df4329822685071c8c5228e60844f17ac1e482f103ef002c6b540b1877a194c1e4867116de19cc2b185eb05ee205c3ff82f100160b9417486b71b5a27744ed899b18321c1465e84670672389c2e081f7021d003600886890d0e1a2c329861d07920ffc3b983510506199c3388b6f0ce6154c2f58de907423154324829b05ee1ffc40187a918420b9417482f10d6e0a1417f836706be042400682e10eee089a006c73b0e721a541c380b100190e863b98de90bd60f2426283bd102e0bc40058dad0bb2276c7ea82e522c90a0e00882830742042c33a87c31c7a13121d0c3c90022194c1d0828306a20df42a886890d1618741ff87730bd617c40cc83dd18aa07cc14d82e10bba1ddc1428ff10bda0fc4184830705ea25a44ed88510f521ecc3d887f90bce1cb4203cef107190f761e4835107ba0ef21d0c61d07410a0e00886890d16194c30e82830743015431a87e3074217aa141c3c905e21adc1a8837d0aa2194c1ff877300ae17ac2f8800b02d21fe4325838d0e72131417087770ef2089e7f885ed07e20bd4838405787921adc1a885510ca60ffc3b9810b012619d426283bd0bda1f2c3be877b02ae0bd402b838c8023004411385ea803701ac03386188023203c00d801103e60ef41be83510c3a0f241ee86330fc60a0c65e883118560ce41d9830d0bda087c4329131068e25cc7bf428387920ef41ee83a10cbe19844228551139e27244af82830bda17643a7800b04c21b0c3918dd906710a0e1ff831510ca3dfc0b280c1058a0a0c3ee86ed13e64004770833887430ef4422906b0bda0c544328f7f02ca030414182f70dda0ecc2d987a90742002a1eec55107fe195c83585ed10ca0edc19c839b07660f3c4f983dd13b624d42fe814718650f7649d87428737195c450839b10610ede32b83cb197a22841cdc745139107ce36b835106fa154430e83c907fe20a4085886f0c6a31541ee85eb053617b432b83f1174a0ce41da830107360a140aa875712f6248c1c94011901e0d4400d837d0aa218741e483ff098a0b842ee810b0c6a31543bb87790bd6195c1428ff10bda0fc417a830106120c1c4ed88510ea61ecc3d885e112ee25ec4af8923076e0e5c00881f2876f15441dc83b70dfa00a443f88af0b0a06ac06b4285921225dc2fe85fb028e1d4483983ed07e23d442f6401b901e0d4430e83c907fe1dcc00d84c505c2042c43786350eee1de42f58ff1174a20ec2f6833907660fc418087550f3907061a886350aa63154437861d09060e342ba89c300ba038c1428b8f03820c440608c210afe0bdc4b087ff0ff6320c29d872f1cc61032142c80d1d6620ec12282bd1be507060888483071a0d4430e8b8f0aba1714188869708ce15fc4b08c831da6103417d8c8e80bb007436684891d6610da00dc80f0ee6006c02e81c10e46120c6aa89bd19490706060811118aa21bc08587d902ae07043ff86970aba09762e1842f091d070615c87a480bb042c2f5886f07ba17b41f88c5505360d4431a85530792192441486d70c3a1dcc04382c505ee205c178800b0d6e070434b85cf0ba60174401838d0622214439d865b0cba103420889ad0f0a13d427c82850afd07060858087102e0bc416285eb0c92315431a886f0c3a1dcc12e8b8f0212204475981c10b86338c30d8de884bb21bc1ee85ed07e20a6c1a8855310521b5c1ff8e830a9a0e3402e88510cb6197420889ad0f0a13c427c80610afe0c24183896112ea108c2f3405d86a227744ed895f1212383c2c082ff06720314006c00d19f5006e40783510c3a0f243b983bd0efa1dec38087e300ba030440b82c5083a0bc42f586b70016176418a886503820424340831100360d7c12e850b05ca0b6429485bd08ce101c242869b0ff514a634c869722c9142e1b4877b0efa0ffc28585f908ce16f42e7838d0db20ce41b9840d008a3c2c1c18123170214a236cc85705a51a560fb8695070d09760608eb3051a46046d886ed03ee0972242c6b7058a1dec3be835107fe1dcc20385f905ca12122fcd2050d6e154c3bd877d0a161c342fc8731109117e63be865b0cba01e43ee88fb13e63df41e7809b01a2071c4e889d3113a26a42fc875e8a17154c4cc89970cb63f52203c3ff0e721c141c689970cb6267200dc6b7058a0d441ff822b047609042068eb300361a642de84670e0a439c32d899680370b6c174831102ae1ffc1c6853b0d2e011400d85bc83830d9c12082e905b63acc2df86990d2e1ffa02ec773101e) (q (ReplayFast.packedGroup 6 0xd9c1af80bd0d2a17a4084812f2019085640882e505d20d9c1af80bd0d2a17a4084812f0fb5025e01c80610bd6002c178800d07921dcc41c83bd0efa1dec04b813b042a0e342a687391cda055a10ac6b707fe07ce0d685ed03e60df44a58b931336277c6668ff30aca106c1a841f390223acc146922504823b240848694835b0eec4b389dd13b6266c60c894b06fa41ec2b58fcf06a104ee04380610bd60fb41fd8de9109617b42a689dd13b601d41c6899b067235043878eb306f9025e0308839077a17ac00583c9101a0bc435b83ff01821f640cc8157071a025c1f68865109617b44ee89db00ea266c19c8bcf081a252c7338f351e160df483d89750ad60c24209409780c220e41de85eb0016204440682f10792025c39d840d027608ac3b1824919f21bfc0f68999172630644ef89670bda094c1d883b3035a05947e786a50b120d4209dcf3106ce1a9c08881050a760df418880450275025e408880d177a1bec37c82b705fa10a412d82110cf901864348e031b36101461b403987921dcc00884c5077a1b0c3918285007201ac6ec821b042a124c030854f02d615c47598d5506a20df42148621073611740d385ea80c30044262877300c21b0c1d78d5480c3004426282850d861c8c3b982af010e02241de8fdb0f8617ac04b835100c22dbc141866c80c31dcc0068011098a1c8c14286c3055e00e46ec821b077a01840438019011235546c1809706a2103419c836b03f21bb4308828f0bd9025e36187cf127d00e61428773002213143618723055e01840068d55012e02446028a2900da0ebc0e68cd30071025e3b98011098a1b0c3918285055e0ae43e18d5503e617ac044800d07ba204404b87171e620f7c8e48d95094a089c31686a287bf19cc2d886a2812f0d443b98011098a1b0c3918285055e02241de871d19a6025c141857087bb1dcc00884c50d861c8c1428d55075e0e7c38e8d2311010ebe212893e83e700443b984c5050a1b0c39182af00c200342a5806d039a07cc11f858f042200e41a0c61b1aa907ce3b98011098a1b0c3918285055e152c03681cd05721f9c2a687c30bd6022403083bd001a355417a837d0bc6088450d803906a217440f9866c80731f3c01c42f58112044433990370b8a150c35242b98d861c8c15780870112018c17e87fb0ffa15342a5869f1aaa206481b855c855f308403190750182151428a87fc850b004434784c4850707cc1be4061802213143b980611cc1089e212861b0e2e11741b384a50939053e39186c318423f6c83a8a2f1e79018600884c50ee60af40a7806100fa3552030c773002213140a7837d057a01841a883bd0112021c00c80f31a46085c06385710bd607ce31083dc81e702241f283eb062a03ca0a7c0610e461b0c2418c7d102e19cc0a78d5481e72194079414f8222053c22e90371839053e8d488d308a221945318a4c82470d041b0407d8e461b0c61080631fb641d451791c9090e325a030c7230d8602443e788bc803703046108ecc80231dcc677800d8ee618740068545003621bc322863518aa0d442a980110f8a048c36087ff05c217741c682fb081a35fc3f54011803618d432283510aa6315443783c9002217ac00685130c3a0bc400586b700fa07cc32b865d06fa10bc1c68ff10bda0fc403083b307be0ce41808e0f1212266448f87051d8a0e4c235814f0d750186006801b05e20f2435b807d002217ac31a861d18aa19141a8800b03e6195c1be886f085e3fc42f6865d0aa601843d282e080c30e341a8851307fe111467f857f00c207e44ad830106122f1c19c87050e0e34d423586a9081907ce35b829b07fe04a47f885ec8253154c1f8885113b624d40aa82f480fb0f2417886b7002217ac005801b0c6a19141a8855318aa0a6c437800d0c3a1dcc32981290cde0a1415782b903e60bfc170877700fa276c42883ed07e20ea42f6407d8aa60ffc49a82f51e7617b40a383ae803700442f5800d0a8a1dcc262812305e2002c03e868d0d0e19a4337801b044d048e04587c50d861c8c7cc87fd10c20bf203ec011098a17ac006808b01120f24178800b05061a6434e801b00fa18c43238643044e32ac76a855e80fb0f240068011098a0bc42f5800b05061a6434e801b071a1adc1de877b0efa144c045861d07fe0d4420d895f189e266c03e855312121074105837d0922048c188872b06ea0424882449183aa077c7598dbb0e19082e32b81f480fb0ffc1e4800d0a2600442f583bd0efa1dec17883510836266c4af861d0016176426287e300fa0f5428f8d4106f901f61de85eb07fe0ce424985b311c20fcc1fa86630fba3b844f9401b87920bc435b80110bd6002c1de877b0efa131400685450a2618741ff877301221ce41a885d908360c544af801b0c661f8c2488339092616cc47083ed07ea1bd403e83f30cc6082c664831080fb144c04583ff0ee6103401e90290cc61f743fe855113e614d406a807d096d124630e821f07aa147c290913106fa10e406285510b09006e30e85d906a21ce4289808b0036154c484841d083e0bf43fe8535097e12dc0248457090b0dd46b2441d877a17ac9028339092632f418283030b6623844e8865d07e626a400785e709961d7a141c6b7077a1dec3be85eb0a8a144c04580890c3a0ffc3b9828306a2176418a841b133610741be894b071a) (ReplayFast.packedGroup 6 0xdf43b9800d19de0ef4178805510d2188402b402786fa15443b9800d0072004467783bd00ce194c1e4877b0efa0bc41ff8845001638cc0df8dad13ba276c6278c19134a07d404d838d13e624f42a6873911be253405580270d22055c40187d701dd02ae1be86b707fe33e45b9838b03be08c443d82cd01560054667402786fa0bc46d689dd189e07d41c687390a9a04d477e85ed049636b44ee8c4f03ea0e344ed8c190136244c2a88e330ef61df41ff8201097e115c0248115017a11d4242833909260dac1818025060a009c19d40bd9b5a276c60c809b13e622cc4ee8c4f0aa238cc2d68e6701560fd407e406780720f243b9800d0032004467783bd0ef61df4178806710d217ac00580bd026a17b418a812302d20d42091c5ed06fa02441c68471024604ea0b4c5eb06fa0ef43bd877d05e21adc1ff81bf02d206b64a5838c82d30ef42f5840d026a17b41be877b0efa0bc435b83ff0ee6153439c81ad08ce11d423b8201083610e4226895f097205a47f789db1832026c49e81d710f60c1405083390d92409a0ebc55103aa04bc310857e82d317b42f583bd0ef61df41ff83f307ea23f43ee89c913e62fd40b48ccd03aa04ba0d6c3ff05e20ef43be877b06fa17ac0df870d045a06b473341bf9726266c4ef8ff3083506b62f583f507e615441de877d0d6e0ffc0b489f318b21f720b4c5eb07ea0ef431583cf013622842d989d10cbe26a4308800f23e904d61be82f10d6e0ffc4b389dd13b6266c60c894b071a02441a884b901360c2418389f3071621ca05ec5eb06fa0ef41ff8773026a02441a8855102d217b42ec83f1017a18ac703847513e60c24183887282d31cec1be841f092622dc3088711084e04ba09ac37d077a0e3423880bd0bda1cec1be83bd0e2204d424980b10f9e109c1a888b70c2102c61c6837d016204ba09ac73b0e223dec3028c990d8e0d441d988b7025d02f639d896713ba276c4cd80750e1a0ce41158f7b188a1c44866406780720f243b9800d0032004467783bd0ef61df405e81350bda019c08b85ea80cf0df41e482f10d6e2114005896713ba276c4cd8075067232644a5838d0a9a1ce40ab80970d4e3f0c0b4831b00ce074a09ac0bd06fa33bc1de83c905e2024c2f5800b026a0df41c68471062a04ee35b87051cce21744cc83ed134a0ea40eb8610826b17ac00580910a9a1ce40ab83510d4e1a8440181690bd20b7c91781d30182019c2988fc309aa107c24988b6817b0df467782f1017a17b404985eb001604d4238838d0a9a055c35386a102d217a488e413586fa0ef409183c8825f059c30a41238bda1adc1ff87051cce26645c9899b07e60fd44d289df1fe6333420d887f0c2218541a888f50986061c3af827f03aa059c26b8b9d0a9102f61be8cef07920bc435b838907ca02f41a880910c0a48f41c6840d062211c43e08045024601542ac812f10b61ea44a58d47133e268432c8655179623c4127827b09e60b5a097c405063215144ec4117822e2162091c5eb07e2399a05eccef07120f942bb8c95061a1b2418d85d1223a0c6404381af1e6210d47104097979e153439c84ae80e32e3c2ae911d0d49004600884c4803300343b98cef098a0f243b9800d19de0ef43bd877d007201842f5800b00e200640978096803301c43b9800d00c20f2467783bd0ef61df401c85eb0016203417886b70a8a006437d86ff0fc21ce41c680bd0ac61594079c37d199a34cc4a540bd871a144c04586b707fe0d4476e841b13361c146a0846706fa2dbc29c40198ee6003401c83c919de0ef43be877b011601842f5800b0a9e0bc400c80bd02d615c475983510c420df41db85d91142195c66683390766276c78e89351a7d02f60fc80610bd61adc1ff81d50422085c206833909260dac01e80bd06a202442b18565071a0df409382d2817b144c35b83ff0836244c4cd833b16d61c14012831108ea11ac1be838d0212180a038c773001a01841e48cef077a1dec3be80390bd6002c17880bd012e1514289806119de0ef42f5880d0d6e0ffc07986a70d42048c1c680910e7210bc0ab85e906a21be41be8531245e106c21c84d512be01c2091c6b707fe048c1be886b08e2252c2b28e6713320d4460c88fc82470ffc2b585630ba60d4418883a1083503ce32985370cde21240ab837d13ba049c1c6409780c217ac408803905e20f240798096817b01842f582f1011604ec05e40f38ca603040df81bd06ce08ac8734097807201842f5800b0792204417886b7001a0ffc3b9809710de0ef43be877b025e03043ec821501e61fcc39c873b071a10340d685ed02460ce401e813522f20ec41b381650456134c16941359022203400c81350dfe29340f68367020a07ca091c811101a0f242008123003204d437f81f303da29320f9c8111e620d9c35181110b120dda091c311071a17ac1ff825307620ecc1a2816506a23f3c1d089ce81e70ef403085eb102220341e486b70df600640f985ed0e7a45e415e812301e507ce4068967035a276c1c680750a9a07cc19c421580c217ac40683ed10ca212c2f689db035a01d41c683390a9a1ce40f9cbcf1bb23d5a097c86f077a01842f582f10d6e04bc1fd82dd05d617b40d6838d0a9a16aa097c86f077a01842f582f1017b1adc1ff80bd03e60e3205ec811101a153439c86f9085208543fe82d905b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1417085dd174a0ce413d835106fa000c2a88e05081910963588e0484670c54119426598a62fec47282650dc901c631a856b0cce01c442142ab8f1221bc155441d860a00a413286e2883744bc37b435385620d4a001c23f0e5e18d44378839000615343ef87f100c61c7c36688b4855720e41558634834319b40d042b38cae082c428838d0f5215343a387f885572e943c4886f1fe21b144a0883905662efc1558c5488271e243dd86cb0ed60ace4378e1505661182118c56b0cce08c2207cbbf148d0aae15e8ed10ede0aac272440590de18d470a400390de18d441e8839000606343e386a70cda2e6a1fcc1650cda18521eec4cb0bcd01ee333807a87b70c5486883fb0e550e062a3845707010efe1b6836b062204e420643b78cb614642fd43af8ad6199c2de43a18da211e216ec35106fa154416e439b913221fc056893709dd0e0626d851086b715ac5b343458606261a19ac00f1fdd0cb618880d306da3e1218cc3fb10ca1f3424584b10ced0bae6298bfb11ca09945e242e98cda0302172c6670c6a0b7e2b5861085bb31ec188412f8ae204ba16cc7a908ce0fda16bc1470c010b4e1818526859b158c693414d829a1992160c473098e234215bcf27176d0a3e45187b10eb50a3603c87b8850f349c3678d270b5e1b341fd83fd021e447c2e240b989b602e40f9c1f302ca1efa142c2490b2d09ee085827b0b8e158c1df427b9a362e945008ff104f60a1c39a427b84f6346c142427b90de19142ed827a850b2e947f88a01050a1594143c5eb06720df42f685dd06021122142cba51fe2280432285eb06720df42f685dd06020ed41f88285202a167c7838ff10c8a2e9405c8f391446061c3d083e2850b0ce406283111b8a0db419a890f17ea3f94300884c8507158c253427f8cce09f62b28f090c2109ee2a68f730d56063479c426f8b3e092605c8e590c29017602e848909d214bc66a40ef89ba03ba0b6c0e90491017e18685c914a223bc5c1810f08fe017c061816d0b7d096e227806c84a72944477834c82330c34107811884a30fc44c1424988aa27e2120c56302d6014c11b8380823308dc08c836304da06ec16e84088383002c68f82f081e31d3400683ff0eb603c43ae403386a2154c3a6800d07fe23fc4849073135225dc1fc875d0066188c33d412987e2214409489db04f226940f540a386a212a41c640398e9a003430e86350c8a0d442a980a305e2092417080390e5a0e342ba8cb7067900e63a6824901460bc4128874d0492177412085ed01460bc462a87a1053619141a886490c6a187443788030ff21ea43e284e900720bdc5b781c080730ffc01c837c84a331543d086450c9218d430e86890a9a151411684e903820df2124c0a305e231543d0864910de1b0c3918c72848331543d0886f07b508ce317886512e1028e3d586b70c6a19141a8855318aa0a6c30e874d001a0ffc1198909123e269c3ad81eb09963fc42f683f1025209f432e80a2846731543d0886f07b631542f6830113ca0ce2118c839107a0b04308861517423092116c00d07920e3417083510aea32a419e40a38bda0f24006875d04f61d6c1ff80330992028c1dc8f0d0bcd089e39d8fac842b18845b6835a842309b41378747009507de26d876e83eb18844c441f382be07b46f6816683db138c368876883bf1b3c6b441dd842208e40b141d78ba62dbc75980bd0e9106fe27086511df2045a09ac6cb0f9a04d20b4c76912f2136c036415784660df2065c3ff0fba179c06586da828b314c60c832c8277011c3a085410bd205146fc8dc0826b13843b441238d8631f208bc7e30ae203f627080ef8cd2184205fcd8f01ce095205ec5d30ad901de0af80b880cf11d443940398cae04a2013c6c3073e1ca48e486f8803349145e18360801b0f243b9800d007200640088cef077a1df4013806701560d4403b8869022d02ae5c780910b8e3c6c2ae90130b7a427c24785450d4501de01c85eb00161dcc0068019002233bc01383c9077a1df40338b8f06221dec17880ab00ee266c05f919d07fe03bc4d480bd07760fc44b3882b13c60ce44478c1508ce0a1c5e7840d06e20c9c1e240ef93a2277c47e884a817b184426186b707fe02f43af88fb11ee0b340ee870b081e01e411883cf06e20c9a05fc3c9001a00e4178801900221dcc67783bd004e1df40338b8f062217ac00580ab00ee266c60a846708de16f42e7838c817b3df43b840778ef61df435b83ff134e273c4ee841b0136259c42588490a2601dc28d89f30bda225c3af88f304ee3df413f86150dda1c340ea81e1076626640b38c5b0d8e32ec8088338815717ac5c78311077a1dec3be83ff015602f44ee8f55083502f62a98b8f06221adc1ff895f1336242405e855d0b7a1244060847f0eb102f61ff85cf07420e32055c3bd0bd61dec3be83ff058a02ac32e865b08361f744af89f301a23f32055c3bd0c4217641fd85530bd60ffc6d68e330b6627744ed83cb0926266c49a91170bf63cec2068f0b017d019e67783bd05e20f241ff86530ce2199c2f5800b1b5a27744ed899b183224d402b83510826154c31085b91e7617ec05f81df2339015e33780910b8e3c6c2cb901318d63b54520402780720044033802706a2015c2f5886904a1015e1be82f101220e3432981f70791009e02b80270bd5015e2bb80670072) (q (ReplayFast.packedGroup 6 0x941c68575013203540668f830a9e15442a9837d0cce2e3c08540d580060ef402a87d10aa6188400684a8819b000c17886af077a0ffc2f580cd0aae155406a815303fe21ec0bc8207026618a437e417987a618ac4e341539caa2f1206ac00307fe0ef42f580cd0aa615441be86670a9e034c18881531c91033635782eb1b1609944838f711e5a25144cc862913161e0406687f7178a07fc09b40998d5e0d4406a8099005217aa06ac80906460c94603409980061abc1a8880905d626643fb8945077a0ffc04c898d0b061e043bf895f125902660018305060620243578351077a0ffc06a832b065233fc7ba8629139e3dac09b402580060b8401e82f10d5e0d4419c83bd004a01543e888690c42003401480930bda0f042b9883301a6273c1888e9b097100a61808796804b00f4178835106720b8401280290132153c2a8855306fa173c3338e4902170db4188409980060ef41a886af120e243c4e4898b0672026479684930dba20ba04cc0030d5e0ef419786e30afa32f2014c2f100060c841928323060a0c0c40486af06a20ef4603809900521e0475785988133000c404832501320ef2012c03d06a217ac17882e1004a042a099c557112a00a436d8587180648e2085c00306720ef40858003077a1abc0f9833902720ffc24981790aae155437e887b026607fc4cc89db06662814489892c83e718a448841798d5e239448389091332276c4c589c902f2281491c88fc82730f4c31580d51f790096001833905c20ef4012810b8f0203fe1e882071505009600182e105e21abc1de8339101204e44ed85eb13322814182830303e60ffc07f843f088e00a4012892d0c5627c207fc00305c20ce417886af06060ef41ff810b122232f407f88dc8217187431086670216019204cc0990c5632fa132c3d30c56035460041f380060df42a885eb05e21abc1de83ff18b204e44b4899913b6027453987dd03e612e448389cf13163dac04c92390db507ce2a886af07fe0c0c18288990bce16a40b8843f117208144ae8c308273314c5fd8c19026623947b58099083904de02c86db12b221cc29e843d08d61262098c003077902160af8dcb03e501962b586670b9e1534351922f0c2900f60018065077a0ce41a8803d00aa1f44049827b0c42154c00685ed0aea0f046be8832807b0d4419c82e100ca00f400185d3077a0ffc1b28109081a08a431086e6807b0d4419c82e1007a02143dd8c91081a000c1de83ff15161b9c3b9862102690216001803d06fa17ac1a882e1077a090c13c8621010900f61a8837d0aa20ce41708065001a177401e8137071a04e4098413786d204dc1b5840c807b17741e4800d06a20df42a885eb06720b84032803d0aea09944ed8287081a04061bc823f0c2e04047a587a920750a1e001838d0bba00341a8855105c20ef41028a0702620ca4541403d82c60df420685eb050e25a44ed8003040a15441de809d007a2da44e789c9131e244c7b7811d0dca1f4c21f85e6850f000c69683bc84f721a43e187d10e5a17a42a682bf10021fe433a82bb194e1a8213cc7bb0d96090c40d8de68463199c2b58b8e826b04d40f6848d01c6340411842438f761b2c3968de703c611f412280e3046315c45c242298cce15ac2df416386f204da0a7cc790e5a3a04610824280cb031c03283510622058c0018385071a0ce417083bd1922053c20685ed06de3a5c18083c1100a34c20b1c00d02c50856518816682c70c441a8833900ca0db4241833901a6000c1de82150b4e199c2b5828682ab199c1ad414f8f761b2c6488db312f23acc114824502c5019600183ff077a0b8419c8351062217ac1be83cb10560db406985ed00ca1dcc0068c910f7636cc20685b51a3a15c421d891680cb034c1b683cb16d23bcc4e78303060a257c4898cc918620194315802882730c944c6413185c20d442ba82988253176c260410b8ad6175a078c42d00ed029617387631e49020e2b189c480e313fc27240038216000a01cc30d06e6020a00bc55317f6005a019c23b06c5005e49a8581014a3cea001c27b10de17ac1a880030f120aac5d282e10672104c17886af1fe217b418083b5006600e42a980171016103448c813919760c4201cc63500e20b94333856b1086173c14f8615237e1712019cba5067217b418083f105e21abc3c4886f06fa12e42a889dd1c1e005c4b4840d05661012001c5eb079200e4006827b06a20ffc4378ff10bda000c178800b006603c4329865706fa48a41c681291e7e0b82094c5530d6e0f6422284a90dbe0c243118131131503c62a983c90d6e0fc400683ff025241cc4288623060e0c244ed89a501e100ce1e482f10d6e002c01c800d174a0ce418083b500660b94333856b09862e3c3ad831117de269a019c30105e21adc1f8837d0972154448f89a720e63b143ad8653028e130c26a40039fe217b42f583c9007209ec1a8886f0006154c3f5831f081e00cc241815505c21e647158d55029e210c15e82f5039a0f8a0aac483071a0ed41808425088a10341b2832c80670ed4180827b06a2154c2f583f1007221bc1be865704620b843cc8e2b1aaa210c15e843905721ea401988510d7e1af44ee89db12be247449a85830726055413c802484630c042f583f10d621094788907305b21032001c5ed0bd60f2401c886f046221bc2f583c90072) (ReplayFast.packedGroup 6 0x2c2ef8471019e032a06cc1d90c122e5a067c73b0c621594362878714d618243e7845b06ba03840ae81790b35032e3c386c5081a02441c686310aca0c4476984390b3e1bfc6e289c10342185204cc16513ee0074280403b8bea270472f402997f61884664800680430c542b18d271fc21b1c34085030f4d006631e806c8007000c06380030f2e04c419c807513320b8400188690fa2177400882f10032103424983c9005201540128021071a0f0c01d837d0ab211c404c8f710692202c1728517139213dc21e8923040e07fc0a680ca807721a414140218fa20044434805502621d1c2a685db1b2e1bac33a837d0d42156430e8099139220ca00cc02900aa04c41028d8505ca0f042ac85ed04c60df2001c0030e060ffc09882e1067217ac24980cf0bda009418a801906fa00ec206820515161dcc00687750d961eec0c3876912f201cc06a8f271e0e42e41c68a17045600842d085df013a0c444738d66804303141538d1d07da008201dc02507fe04c417083390bd6124c06785ed000600641be8577192200341e485dd16d22a0c4a489cf13a227240ff892913b6244c4d48931092e040418890cf02fe195c2ac8fe5199a24ec3d883dd051d006618a85630b8e1a14119855d10ca0064060867f1fae0e1a001c5eb07fe04c417083390926033c00180ed06fa0bc435785ed004a15dc0c386570ab200ec0b080ff081a0814545892f20de1dfc0c5862704f21bf430588af13ba278c489899b1212223c68e8b73060a03642c9887e81ff0df401283ff02620b8419c8493019e17b400181870ab2195c17886af04960b5407f41618bda17ac098861d217220c4155878d0516273c4e487a90f6a1edc3b6890917ea24c426183051146213207fc24b06fa00941ff813105c20ce424980cf0bda000c0c385590cae0c5417886af01fe0c440be8161071a11c44ce8d4f1a520e741c882c682fb2da40d489cf07da263c15f817d0dbd05862a68187062a1dcc0cb808907fa127415f85a1089611542728ef902d6058406141978e8e15343b987bf0b6a1ff417d849481ff00941ff813105c20ce424980cf0bda000c0c382f10d5e060c1c6812d0ee6372c5b480ff02de07c44e7412d86f20c54012812d07fa04140e78e211dd60a9c0dc8073031f1f9c351412d8f7e04b42da80c1032e1da40c78f071c51065e3688196831f25e430f41838a9a1d1c023822f04e637e45af403b81da0df401283ff02620b8419c85eb0926033c2f68003030e156432b82f10d5e06342068205151641bc3bf818b0c3a060c2ef85db0075062e418864d139e2724181830512263dd449886b90675060e1708339026200941ff85eb0926033c2f682f10d5e03b4001818d081a2a2c3b9818704be00ec2a68fe31ee61aac0c181b3031626d43df84bd031d097e012818704be0d4c15882d90f7e16d42bc816b2035097e2a68fe30d56073c3df85f10ffe022c2978e1105f906361be81870ab217ac32b82f10262124c19c824b04be063416ac5df0bb63164188838d072211c46a7839d1a520b1e3db834484bf187485c864305560bec3c6828b0f521ffc3b6876b0a8a1b44272418d84960df40c385590cae0c54178813109260ce412f8311031a0e34238899d1a9e0e441ce8d290c7e0b541a2418d8a9a1d1c7f18f730d56060c0c681b307561efc1f687f90ee606a212fc2c705b204b4060825f0a8a3e246e542d9862a0ff408281cf1dd61a940dc82a684bf1efc06085b50a8a1aac3ff86a10ff2074412f852f074237aa163c54d015e3f8c299822e830f1594318812080070bc4098849306720b841ff80250aee00341e4800b000603fc54189491762079c0ff89291332276c16382d882430fe404280fd0a7d03b61ff813105c20ce42f58493019e17b401285630b8e0bd42068a8b001a061c69380ed02410bd61ff813105c2033c2f6813705e215dc1ed831105ea00341e4800b01fe2a0c4a483271762079c0ff89db09920cd217ac5c70ac615743df812d16de3e7c0608cd50a5a2eda09bc5c70ac618c433383af171e1844032829e819f0c0403a83f11252276c4268e9f109616ec24b852305960814103890080770df41c684710ab2195c10286af02620ffc18880451a9e156c69485b700761ed44c589430606033c7608cf5026d0bae04f838c85cb33dc47f42d9927236b20f8c98f19ea1b8436f86fd03fe10f42b082d31211000e00181f083cf000c0f342bf80060d3a0c2c00303090aee00185ee8573000c86042b380061762155c0030b650a9e001904e8533000c5ad4295800646a2148c00319550a360018b54850f000c1f2428580060faa13ec00307d109ee6d690e713b63df414a42798f0212ca0efc5650c6218420cbc0dd097902e631c878b017104b63df812c830f000c2e383150aba172c3df80c1136a0fec14883a901da2944469818704521394215417f804a159431883f91842065c0bf8062832f324439785db0a9a37bc2b2863107f230840ef81670509018e397806307ee077c3668f270f3d05fe33385c70c6209f20bcc1970d2618520a9d13b149104d63dd8134813b30f45fa85590cae333408e809d12760a32094c72d0a9a04a2099c0dd0b4103563dd86cb0a9a1cb425140cd82fe1b845d982a7110502662ee8029120d00f600183bd1d5e1b92012c2e1007a0bc435783510672))) (q (ReplayFast.packedGroup 6 0xc034831700ae1c8c5148c050d8601cc1ae89ed073e191c3d487c51842009c8e481cd10261dcc016859f16fe0bfc32980c503f202644ee83a51092423c146409992260cdc19c40778e460c5c51486c30bbe07643e78e610bc61bcc15780dd039e3baa039c723062e1b0c5148ed51026126c7214057800601a4391805700e619cc04c8077013e26f41c3831d01430ff4234409f80ee000c034805700e60ff43d14077800601a4007805700e6026419c80770bd9026633980870e461b0c0a785d3039e041c0eb85c31e6e067402681e5027a3d2453d8193031e1a92039c0030e46048c3618c2101821b54518887908063f5c28480030e461b0c039879b08ba390a039c0030e460d043fe40578e461b0c2b185c70ada01cc33985bf035e04340f487230d86398402b87ec80e71c8c0918a311a421c8c0918a311842171c2b685630d8602d405d82551e3616fc344886080d3003c001809902620ce42f582f1092603c4362878701a60df432b855900d20d4431088b70b721ea44e487691262130c2fd406982620ce42f5837d0ab2195c3c386c509260e24048838d08e202840348311013e316431f8969189e0fcc62d893513ba433c66688a30f523b2a034c3fd01120c5436281310926177c0e781051dd6039c15381b900e601a43d4806d0556194430e856709c902861be8091071a11c42ac86570d8a1e1c74a838901961efc06090b90b6a1da4289816b0986137c29780a10162027c31f87b712d224d445140d38d8a1e1c74a813116de0b341a885b9139e257c08081030156174c7e680d30621040e74a87bf018216d43b4850f053e137c37441018d8a1e1c39c8a6b1b2a349c2268eb30a1e139477c40f185e20ffc09883c9001a002c35b8b6913a227244d48bf503d605ec3ad87331b5a3fbc16784cb0be620dc16985f6815f23b442440478e7215342f48179015e011c1bc85350ec209d403681d1027503be18a855d02220ff46f08eb281971b143df897881570224339855d0222097204cc00f000604c41ff83390bd60bc42f6830100ea0f0449489db050e04041f88dfd0e66259c1a88fe5129e16ec8a084150546002c1be80c503f205dc17785230db61e1c12a82c30c4a09dc797407786a204c47b2831080af191c5dd403b8ac6015c055400f8006003c3618723019604dc01d80890cda059418a812b10ca02647bf80ef0fc601da065c00f02620ce42f680750bd6032c18881270206000c078808913b60c041ff87230d860fc44b385bb0f5207e41048718820704c419c85ed07fe040c2e3882b06a1040e2b5855c8197000c0078339024e066409885ed00ea276c49483010bd61c8c36181150196040c1be83510aa209941f88e9f1bfa05a44b340f1826217b403a89290bd61c8c2a680f10c3a1f8c15983f11d3e1ea41778ffc81e30c5c1a881550bd604c407882690621049e09883390bda01d44ed892907820c042f583ff0006003c093814d0c3a18c41a882b302720fc424b8e9f1bfa20ac0b4d1410a4623520a6c00f1842000c39186c320ea030400187230d86151463e86690e363e6412c8719048a1354243815d10c208845dd412798421c8c361910e81e31534098807513b624a42f585e907e237f48a08653038501de0b2866d0e461b0c1fc84d50ae210cc6ca905d0f0e077406a403b824e04dc3918c21007603bc03b86310c6e1f8c6288197037e0302077c72302fd01de01d8c2103421c8c36185450cd205a430a8c0502be2184036403b98421c8c361854d00ee062c01d40778d0606ca01dc54d18421c8c36180ef009212ec6ca803b10c201b40af8077029a1852077c317184203bc060823d18ca1e1c628879b01e103be86b866901de08e40974127826e1c8c3618103024e19b40b2819102fe0fe421886370fa906460e781650cda15342f486ad0d460c740c887e2824f040c6108127032e06820dfc2f70ff61a6c3fe41b3946215c20d0cc210d861c8c5094197826e1c8c36185450cd205fc0b4818b90c21f8a0bfca270ae105a636186150c22057c3ea41278a9a17a43568126829b19a427341278d861a0c09341378e461b0c333856b18fa19e4093816507f2140431b87bb0f0e05a2093c7230d860f841ab4103980a159431885df03b2166c7308b9701ce0bb2065c56b0ba6374c0818228801f000c0658137071204c419c85eb05e20d44093837d062a04ac1e4800d00161adc5b489cf13a2272425c89a917ea0c0c0f58c771fe6212c007827707da0a6c1d483b102be0a12095c3150d8a1e1c04281bf1d2a21940608f7f02561f8c2b883f8824f04c424982f10bd60ce409b80030b46199c2b5814d0792003400586b716d205f44e8892913b626a424b884b10921d6c1f9812682fb30644d2882d0eb618743a541798a9a07ea0a6c787010a1b14333856b0c2a10c431b87e309c605a4145831d06621efa09bc5eb01960ce41788351020217b2093c51b0cc50406098807513b624a41e0830107fe04e441583f112ce125c20b8c490f6e072207fc61d01db15ac33380fd0c220a7c27185c502222a5c08740cf8f0e1b1432040cb8006024409885eb05e20e3424980cb026e061c1be83c9001a002c35b882f024e273a065c1310926000c048838d05e20ce41ff86310aca17b4143830107e201d44a78929128a276c0628e9f092e259c2cd82cb12fa) (q (ReplayFast.packedGroup 6 0xa0f1c5d50005077e454800283bb210400141d986fe000a020c0410551075e20f800280a3014400141d5808213620e6c4190005072e1f3800280a7014c00141c986aa000a0e1c235000506fe2f2800281bf037c00141bd8fd2000a06dc0db000506ee2b48002837320d400141b59abe000a0d9ca63000506c60e58002835f010439041a98802000a0d2ca1f000506866eb8002833b1c4c00141978b22000a0c9c4b50005064684b8002831f183c001418da47a000a0c5d1310005062688c800283074484001417fa002000a0bdd003000505e602088a682ef0104455416d80820c2a075c0eb000503a6074800282d30c340014161868e000a0adc343000505661a68002829f0c3c00140d78082035a0a6c3d50005052610f8002828b085c00141418432000a09fc21d000504f6107800282770dcc001413986ea000a05fc0030ba603a42e68563017e116c8c5413780061e1c3628e9507ce3d5a099c0030636365424240a1800618c42b2923c8133000c1ba830f1e4a38fc08480a10131033e00187e9046a0af41eb80ce82371dcc06a811a824304cc0014117822e15c409041338e5a010c01b83fd080104b60da80028253152c35141278cce0b7a031c3f91842018a08bc003010a045a091c003041e050208bc29305921b4c800878b03ed02c6001830d0161043e2b185c71b1d0436001810501b604fa080c003061a38e433484e106be0ad408040dd80060c34397808d047e448488c8e39208e06ec5ed8043214502c671f82e71e4a38e45dc82451d66042460e80dc811f118c001408780060c3407482350fd2177c04789eb052a0af415c81e5221601b4058856503a215341af86a3010e2ee2072c003061a029417385690212174c8e0834716de10240d887670b7e170c0728295015612ac14883de800b2e4c002410b8006090418680510bb613f441a8237041e0a8417d8210820f000c120830d00a2171c2ae8835008e0d1c13e82fb042208dc11d855e820719a4174406f800601bc3014101886218440c48dea81e31ce46d340e78db6224c37840e19832083201cc03900050066001856514aa287400c859e80ef000c3918a630f5d01760018563044a171c2cb82a50c86017201fc6270c4a1b6c03b803e8037000c2b187bb0d96171c34288350aba372c00d848919460a9206ec0030ad23c94122891b01b646ca06cc56501a7110400140b7800615c410780b68117000c3618dd8810f022c04385f0819f000c85c816d00d9032e3f1866d02b102ee001808d061a153439685db01760124094864f0746031485c858d0b2a287c6eb88130e2a1ff2062c0030bb60c342a6872d00d21b3c1228a311e621274351862d19b10236001823f06e60232040c0030a9a1cb42ed8def061a1b2c0f18037048a01a40b580810e4a42e46e58a1f093d02ee0018317061a1cb40b180e906ea095c4f540b58292188c1dc8a2a8163000c2ef80e9046a48f42d082950852117a04fc0030d8a0c3439c854d14d60f9c37d87fd089a085c17e82db021e19aa04cc6031235025e1f7902a805b000c3c386c503da1da418988130ae2085c6a68a350df5009e001854d0e721b143c3802d14d60f9c04b86fb089a01b410b80df0ae2045c39280c10fde009a049c56b0d8a01f664a800280f7000c2b2863103be138c26d88ef217501de184887280eb000c91e80690a9a176c15086d304263dcc80687e1053101ce27d803480d3000c2ed84fc80af08c402b80650c6e372a02bc56b0b9e15741d782290f7e11fc23d8ff9021d011e0018219041e42e412d4041863e000a01fc6250c4e1b6c46788f3050100b63198791070100a6329817c804b3c546ce4003800600943818131067217fc1b5836d0f521eec3e18c21081a1194188800d0bd63d2c1fe907d0bd90096001802500aa1f4419c809310d204c417883c9001a17b41b686b706223a6c1be855904c227245b4402580060ce4085802d06fa0bc42f583390262000c1b58493081a0094023838d08e200fc1a8855118b200a41e4800d0d6e2da44e789c9189e266c25c8bf5034a1c3418182d11fdd00a61a8838d0e7600a44b4820b0256033a014c3ff026201d4014812b0bd900fe01f80f10aca18c406c403f8e761e1c36287cf0c121bec0b580dd0436442a012c33900060dac206802d06fa17ac1ff8131004a0b842bb803f071a01041e481c112922662020c2f1005a0df4001833906d61034012803f071a11c417086af0bbe04c424985eb008217b40c681870ab2195c0b0899d025a1dcc5b481450352273c4cc83f307ea3dbc4c388f880831abc2ef83f1060201d402090151332194c330865f0c62077c0b88f0709c60754099403f8bbe05e43a382730c8e060a016c00302620ce42f5836b09260efc206836d01e201ec18840278f0e1efc3fe400f90d21f0c60f862d10a9000e0308069004e015c00785eb000604c419c849306a20df42dc88b7139e1ea4627881b1fb5009e001805700d21c8c361807700e60c5403e83fd004e0e1c12b83611c86114c01f402781120c5c60287230d860d744f6823f004e191c0e68367037a00b203ec00300d21b0c02b807700e61cdc3918317145236cc18a8c05001e3084060871b1f323f6c2a28245090e2184721829700da01f40ad80e10ee6030c07a8359075a0ecc2f5813106fa20bc6de8c1080e7) (ReplayFast.packedGroup 6 0x1034023835107fe04c435785530c42019c0f98371125e41bc03a806f0dee1b6c37e887f118e25341bd865d13ba276c4848c19126a3cec0d180ad02f2002419f84ce80eb0ffc098906f0d5e0fd447e887f106e273c4ea86f7071e257c4cd8909079e071c06881811cea02b41cc817880cf3d543da89dd13b6266c49a83b70e09017e1ff813107ea18842a988fd10fe273c4e4827912be24c406885850bf639d41a5404782620b842f582f1007e1034497906f005e000c00285c70ac606e409883ff0ac60e2417882e10d5e17ac02383c9001a002c03386270c4a017c36d865d11e609ea033c13107920b842f582f10c0e06a44e786531336490202fc13107fe189c31286f70db621fc479865b04f5011e2b1805e807f00bc001800505e200fc2e385630372011c09d80ef032239bc0bd81d321722dbc094403f8496019c01f406f82620f3c0ec40678b9e053c09d80ef1cde01ba01fc13106a218842a982e10d5e0e342ba80a3036a3c0c67f87810efe257c0ed89cf013606ba017c1310b46001417882e10d5e17ac333856b010a00bc1e4800d00160fd41f9817d1332276c2668dac800700142f581bf0ba6053c1788099027207ac08481bb039a000c0268b6f0286170c1f68c5702c2074423381851cce0f22017c13105e2199c2b5808507920034005801f9fde05f44ed400582620ffc17882e10d5e17ac2f683f1000a1034837892f00f60c44017837d003e195c7f2906d20d627744f1877f0c4e266c0d586f716e621fa00fc02f000a01ec024840d0bda072417085eb05e2019c1a885650c62007c07e854d0bb640340dc8dcb1ee61fd403a402f82620ffc03d831105c217ac1788005081a41bc2f681c907e20eec357803f06a207cc01786211f9e0acc83589d50f6a197402bc88f078900be09882f10bda0724002840d00f600fc2d1831106e20b842f5892f07e20eec35780570aea01943b980ed0c3a0acc017906a80cb04c49238a92807f04c41ff831106e20b842f5892f0e9a17b41f883bb0d5e171c2b18065007e0acc8358c2b02e61ed4329865d139e27540e38cd510fe263c4cd888f04f2119c20a86e1049a1c2201fc3ff02620dc4497906f07e20eec357861d0c4e18942cb86db0dfa10e41bd89dd13b627844f1898f123a223c5f8809703fa0f142b082c1007d01ee0988005081a17b417085eb027200cc1be808706a2242c033c13107fe0df42a882f10d5e17ac0f9892f0bda07243a68067056641ac61587b50cc2273c4e889c9082212e40ca8953061222642f384d1087e108a033c13107fe0bc435785eb03e60df4497906f0c561bdc03380418cc2197c43f403382720392017c1730f6a0714331400582620bc4170807b000a01041a885ed039204ec05b80e106fa019c32980330aea012c1bb802f0c3a3a92017c13b01fa184430a84e3245e00bc66280ff1fea0302019c54d0e8e00cc30e87e305661e3417d8d02806704ec05b816901fa184430a84e3005e03fc01980c081ff04ec0db82e30e4d019e09883ff06fa0bc435785eb1bfa41b483589dd0f021dfc3158c4f09721b6c7768309060e019a070c13b000a01ec17882e1008202dc2f681c90bd6168c02b804b0232038407f861d0fc60acc3c6814105f61ea43da87b704da07b4331823b1192066420440ff80ae199c09380ed0c2a138c0ae8dca81c304c417882e100f601042f681c900ae17ac836906b0ee603fa020c13106a217ac2f683bb0d5e12b431085531f9e0c2418382b320d6273c3da87b70cba257c7e985e6800b01ec1a885eb0bda0bc40df837d0262154408a824b05c21abc096838d08e207cc62c81070cc200141838171008203844cc400585c21abc47f80050c7501061ff82e10d5e01045f58170820f35c46fe407b87fe04c42f681c90e9a17ac1f883bb05e20b84357807b020e0df432b90151fca41b4835830713ba276c3c0861d0276313c48e810b080e00fa0ecc1c702e5041e09d810680f717b40e4805b0bd60bc4318801f0276042a00fc06506fa15dc170838d003e194c03d401f82620ffc1f883bb1bfa41b400f906a80cb18c42e3806480b703a402980510bbe063488580e30b3a016c0ec41c9826217ac006800b20f906d61a88d8b071906a609885eb0792002c6a540f18d8e03c20c5c565035103ae07581c918a206d2037c06f0181056e0d98d2081bf00e436187230f760e9c535861b0e31030e0a7856b086e3f84363868102ce030c06f8c51031607dc0ad851f05120be20c5c1d7040a329412440718f0e01c2087c5630b8e06e4087413f827e1cec103826718a203ac0c541ff8b8e06e401d8c51021e190c0a4818b19e607fa038c6c50126349c759850f003a08240388ef8835306a42cf420f9cd61d6a0fdc0831e3507962b2807d174e0774366816704dd045e0a781170d96079415b8d0082cb059439690d70a4a183423e8166822f1b2c2b18ba703c900a60148dac80cb019413f4085810a045c3f1814d051647ca05cc14f0aca02e4042817f23e62a6c0fd405f829e3b6402f8a5103d108360a681c2835318e431e818b029201b2052c3fd0351000e05280028107020c00142099a9a000a103c57b00050816113800283ff2874001405f80be000a0fdc253000507de3c780028233046400141f18b16000a0f5c2e70005010e021800283d30a9400141e5924a)))) (q (q (ReplayFast.packedGroup 6 0x2f40ab400380c204c417885eb0006001400b800906a2002c1be8657003204c41ff855303be103400f838d041611c44368c5912d225b41fa83f30336001a00fc13107fe077c362874d0cae18842a986d70e7215346ca81cb026e01b43d4816f116e333405783cd13b600d449a84f10bf5002e098800500120d443108017071217ac178801f0792003400586b7015e205463381f50cba196c4e789d107da0fcc4af89a903761e0c3ae831103c205b40648fcc803f005c03880028033003400580ae8013001400185eb05e200241e4800b0d6e02441c680f30006024400b80bf0ac607fa004c017000600142f582f10d8a1e1c6ad838d00120df432b847100321ea4012401986fa1b144bc90b903c60fb431f401782620ffc00280030bd60bc42f6801706a2154c31082b307e20724615906b0f521ed43db878703be273c4ea865d0cae21fc206895f11d6223c1be8033013e0c441c68371008a02d403f841a802f17b400185eb05e200641f8896713ba276c4cd8c19123a072400b837d0013000c36287871ab6171c00480ab0f7d00662f68005000617ac178800b0d8a1e1c6ad838d07e2006407b837c803317ac00587a90013000c3c3810f029215240718e650d8a00ec2ca8ee502b1001609885eb05e200141be800900320d442a880850792003400586b7003e0e342388c59129633047338999133e19841f98bfb18322f2c127807f013620bc1e68022803f04c40018739000a002400c8085079200342f5800b05e21adc0eb8133003e00841f683fb10961f94633810313b6130c30e817d09aa20342b8815f028a2eea010c17f1846057c059818f00d9007e2a687390f3618cc22b80f1041208046f1812e803304c4004800506fa000c2f582f10aca006400f83c9001a1adc010838d129626645c989df0051008639c845901d6062a00fc0030256002200cc0090bd6061c005400987fe04c4002837d00061b5c2f582f10bda0eec1f8800906a207243a680190f52259c470907d13ba276c314862b1336306448e80351d86009c40381ac803317b400481c9005a000a004c5eb0bda0fc4002837d00060bc4004896713ba276c4cd8c19123a072400bc13107fe0eec36b874d0d8a1e1c6ad838d1296201c6158a931d860e540ba8072801304c41ff85650bd617b41f883bb000a0df400182f10f52002c362878703be1dac3b48d5b081a09dc26d838d003211c421c80a10c620c447698945128624742ad82d7072d00160018005010a030c0018005027e0082002c5ed0392024c001c13107fe17ac17882e10d5e00141c4800306fa007c2ac8657005e0d4431081a90e9a005c206906f125e07cc033800913ba276c6278c19126a205404d8f3b0bf609e402c887f12a6067c26784750b59002609883ff0c420df432b855905e231dc7f2860b106e23f449b89cf139212e44988f3b0bf602b4267800902f1005e09883ff005e0b84001837d0bd6007c32b83510c420bc45c3838d000a0e243578017116e333405783cd079e27744ed877f0e7e313c25c893511963cec0568151025a0b7200bc13105c2000c1be85eb003e195c01783510c4206a43a68559000a0e2417886af0f6a1edc01e83110722102c3c184111196254c00b81f313b6133c7f28f2b0f02017a01ec13100060df42f5801f0cae0bc4170802f06a218845c3803e805f04c41ff800306fa17ac00f8657000a0e2417882e10d5e00bc1e4800d001636b44ed8c190056013c47d827a805f0ffc1be85eb0cae15641c482e10d5e1d3401e840d125e00bc66689dd13b627844cd8909126a252c785838b0e0a2dcc1c681d50736033c0a580fb07ea0c440e288a4805f0b841be85eb0cae15643d48041005e187485c814d0f1a0a2c8f98bdf028e0fb42fe8fff1fc90106020820d217101062ef80e9031a16840b58293019e1bba01ec37d029e17ac0c98051217200bc66689dd1336347c1c6812300d100be098804100560df42ac87b50f6e00bc4168831079e00f2017c13107fe189c31286f7005d01061be8657139e27246278bf50f2a01a4175402f86220df42ac802e807b04c41ff831106fa09e4017c39110fd007e098800306fa00141c482f105c21abc2f5802f06a202141e4800d0016007c206906f125e07cc02081a90cc2197c01e887e808304c41ff862b00de1c2c47d804104f5007e09882f10bd60b84001802f000a02141e4800d00160df41a88551029e1abc02383110722316401e887f058a0fcc00f81031fde319c3f2857113b61874261813d1832135441780b30766056201ec13106a2154462c800d07920b843578937007a01bc30389cf13a2257c4d4820f1a2901be09883ff0c5218ac37b403d826200341e482e10d5e00ac1e689d11392079c4d48bf5053a1d6c6d684ed0079007e09882c507e6040c00f404785e200140178085001a000c1be82e106a217ac0059065007f04b41c6402f82620ffc002800306fa0e2417882e10d5e17ac2bb80a1062200bc20680b920de24bc1b883c9001a002c02386531b5a00fc4ee8327131e03340d44047826218c4005800d0792159417886af02fa18544cc922f038242441c6403f9b5a09ec4ee88fb13362f3403c402f80060df4002814f05e20b842f580850c620f2400581310276042c1c68d1f032e2662001c00507120bc417085eb0b46000c188802f007e) (q (ReplayFast.packedGroup 5 0x17ac002835106fa15441c882e107e600644e789c9131e257c08e86e51a2a21fc101806e803304c41ff83ed000a01542f580030016004c1be831106a215441c88007081a0dc400a80170bda00341e482e1005620bc30388cd11fa0ecc30e85130dda308c3c98a9b02ca091c060401782620ffc00683c906a21544170850d07e241f44e789d1139227543d8895f055a2fd44478d05023e039a00ac13100160c440098007081a0dc41be800500060b841a88085048617b41c685750776011428380150ee6372c54980650ade05bc4e786b3131e257c135889e802b04d4001400780aa000c397808d047e001c09d8095009609c43f18062802704c41ff8005000605542ba838d0ad6002c188805505c20d4400983c9001a177400a840d06e2011419e81f313262e2c4618bcb13a20494018802b0841005600181890306023c088851d10c9004e0698002801704c41ff823106fa00141a8800b071a15d42a8811505c2004c1e4800d0bba08b419e8f7103e626343158b8b014e035c4e888b100561cfa009c003008604e40b480550f7632440428101009a184c0098105039e06c405483631b9609140f680da801704c402a85eb0006058c08d80098262000c39681690bd204e4021812104ae00dc2f681cf021a41f423e8904800b000c00286c30e460c5c514807c800b018400580090bd600140018019002e0df400d801d003e336407a8113002a02243d4848d1a01007e001824507da0ff431f8467227d006e004816b1a4e04c4004800302d636cc00683c905c200642f5800b002e0df400d8657029e077436681e9003e187485c86990d2e352c0d281a11a85007e0b582e10b3e42ec21c806b14c2088c5c5815913a20ecc15d401b83121d940c140178032000c0058009029e006c00b40198262002c004814f0bd6001417080030e5a02340a9854d0bb60204024837d074613041e48657018a187485c85951a9606940d08d02802f158c02e81fb1026190c80c400b800600242b280d90f7a2e9c0f281dd0d9a18e431e8167033a01b2004c13107fe17ac2f683f10776001c206800506220b84001870301760e34004837d00161d3406c809d04a2195c31f89c9124e03e4835846d005618941e2400b82620ffc17083f107760f2400685dd0a1a41f4836806513a227543d8866108860ab402b400985c2000c05d81690bda006c2b185c7001a1774032843901061672003c0030276023c06e400580c20b8400281310bbe03a400180cf038606f405283b302fe07e46108643022e168400684390add00160028003027207c404340058262000c39780530142016c028818d001a177417f80e30c3a) (ReplayFast.packedGroup 4 0x15340d38201103617aa005c4830005001e098800506a2000431082e100061c0c0088775018e32442f5840d02360e342ba80130016001a009c13107fe0b84002877f06a20004310831106e20114781838312c209e464183c6801704e40dd83190161001e1be8d15013a256a000c13100260df4002800b06220b841a88007081a00541e4800d00020e342ba822d008a0cf4314899317162f2c4e884a1005601bc4ab400182620ffc00a83c900160c440098007081a0dc402a85eb000a0d441be855107220b8400d84470002005c4e789c913aa257c5fa888f1a0a212c17986b4802f04c400280550bd6000c005801306fa0c441a885510722001c2068371002a005c2f6854d0e5a006c21c82010902219423e800d105e181c1d9861d18461e4c10a40018016004c003854d00061cb400d84390402119c170800506a210fc00a85dd001a0f241be855100aa0c442f583f30032273c4e889c9189e24244d4811d0b4a16a4423800103c21d7200dc13107fe001402a85eb0016004c1be831106a215441c88007081a0dc400a80170bba00341e482e10036007400f89cf13aa257c4478d05023e0bcc36d401f82620ffc015809b119a1b6a00ec3511176212c4ee898f12be24243728583014e07f40bb401b802a1774006800b0026001c206831100aa))) (q (ReplayFast.packedGroup 2 0x4001878703be0352004c00100061c8c04586c31b2a01b42f580050072037c01b8683001a032c004842d1b0601245054007800a000c0008723001605a40ad4001826200141a880010c42001c009857516da3c0a009c0070002002c008c13106fa000c046872d000a0d44310882d139e257c6278d150872) (q (ReplayFast.packedGroup 1 0x154400486210cae41ac2f6800b03662ffc4268ccd07da1ea406f82971fb63f5423381ee80170024003800b001a0042004c0050012000403b80028017) (ReplayFast.packedGroup 0 0xc00086c30e46003c098800100061c8c04586c3000a0d442f5800706fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2910 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3911,Z856,Z856⟩,Z1575,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3324,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z3995,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,Z2425⟩,⟨⟨(R u91 Z503 91),Z3545,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1223 57),Z4104,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨Z656,Z3754,Z656,Z656⟩,Z1416,(R (R Z2140 u44 44) u58 58),Z2771⟩⟩,⟨⟨⟨Z35,(R (R Z3101 u122 122) u123 123),Z35,Z35⟩,⟨Z892,(R Z3933 u60 60),Z892,Z892⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4015,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1825 u44 44) u52 52),(R u112 Z2482 112)⟩,⟨⟨(R Z551 u44 44),Z3595,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1270,Z4125,Z1270,Z1270⟩,(R u7 Z1977 7),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R Z2169 u122 122),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z935 91),Z3952,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1704,Z2365⟩,⟨⟨(R u65 Z412 65),Z3436,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1851,Z2511⟩,⟨⟨Z577,Z3645,Z577,Z577⟩,⟨Z1306,Z4152,Z1306,Z1306⟩,(R u112 Z2042 112),Z2689⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1488,(R Z2220 u123 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z3292 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,(R Z3974 u60 60),Z986,Z986⟩,Z1743,Z2401⟩,⟨⟨Z454,Z3500,Z454,Z454⟩,⟨(R u71 Z1148 71),Z4058,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z618,Z3712,Z618,Z618⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2083 57),Z2727⟩,⟨⟨(R u1 Z809 1),Z3885,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1526,Z2263,(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2928 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3917,Z866,Z866⟩,(R Z1584 u96 96),Z2309⟩,⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4001,Z1037,Z1037⟩,Z1786,(R u112 Z2463 112)⟩,⟨⟨(R u91 Z510 91),Z3555,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1235 57),(R Z4110 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1947 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3774,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2145,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3158,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z3937,Z897,Z897⟩,(R u65 Z1675 65),Z2346⟩,⟨⟨(R u1 Z377 1),Z3390,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4021,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1831,(R u112 Z2486 112)⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,⟨Z1275,Z4130,Z1275,Z1275⟩,(R u71 Z1993 71),Z2677⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),(R (R Z2194 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨Z188,(R (R (R Z3232 u59 59) u61 61) u64 64),Z188,Z188⟩,⟨Z947,Z3958,Z947,Z947⟩,Z1716,(R u112 Z2369 112)⟩,⟨⟨Z425,Z3443,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,(R u121 Z2523 121)⟩,⟨⟨Z590,Z3656,Z590,Z590⟩,⟨(R Z1318 u122 122),Z4157,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u120 Z2049 120),Z2693⟩,⟨⟨(R Z761 u48 48),Z3873,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1493 32),Z2251,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 (R u112 Z3298 112) 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z3979,Z994,Z994⟩,Z1748,(R u112 Z2410 112)⟩,⟨⟨Z463,Z3509,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4078,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1902 u69 69),Z2568⟩,⟨⟨(R Z627 u69 69),Z3718,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R u121 Z2100 121),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3897,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1531 u96 96),(R u112 Z2267 112),(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2944 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3921,Z875,Z875⟩,(R u32 Z1601 32),(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4005,Z1045,Z1045⟩,Z1796,(R u112 Z2467 112)⟩,⟨⟨(R u91 Z519 91),Z3564,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 Z1251 121),Z4114,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1952,Z2627⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1445,Z2156,Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u27 27),Z3942,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1682 65),(R u112 Z2356 112)⟩,⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,(R u57 Z2493 57)⟩,⟨⟨Z562,Z3620,Z562,Z562⟩,⟨Z1290,Z4135,Z1290,Z1290⟩,(R u71 Z2000 71),Z2681⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),Z2198,Z2820⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3237 u59 59) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z3962,Z954,Z954⟩,Z1725,Z2380⟩,⟨⟨Z434,Z3465,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1876 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R Z601 u5 5),Z3668,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1349 91),(R Z4165 u60 60),(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R u57 Z2067 57),Z2703⟩,⟨⟨(R u112 Z778 112),Z3877,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1499,(R u112 Z2255 112),Z2846⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 (R u112 Z3307 112) 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,Z1754,(R u112 Z2414 112)⟩,⟨⟨Z472,Z3515,Z472,Z472⟩,⟨(R u32 Z1168 32),Z4083,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1915 6),Z2577⟩,⟨⟨(R u6 Z638 6),Z3724,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1392 32),(R u121 Z2107 121),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3901,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1538 32),Z2276,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3097,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3927,Z882,Z882⟩,(R (R u32 Z1611 32) u64 64),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3376,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4011,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1820 u44 44) u52 52),(R u112 Z2473 112)⟩,⟨⟨Z529,Z3570,Z529,Z529⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4120 u60 60),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1971 7),(R Z2641 u123 123)⟩,⟨⟨Z686,Z3786,Z686,Z686⟩,(R Z1453 u61 61),Z2165,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3946,Z928,Z928⟩,Z1693,Z2360⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4031,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,(R u57 Z2502 57)⟩,⟨⟨Z570,Z3627,Z570,Z570⟩,⟨(R Z1294 u58 58),Z4147,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),Z2209,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u52 52),Z3968,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1733,Z2395⟩,⟨⟨Z443,Z3488,Z443,Z443⟩,⟨(R u71 Z1139 71),Z4053,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,Z2547⟩,⟨⟨Z610,Z3696,Z610,Z610⟩,(R u91 Z1354 91),(R u57 Z2076 57),Z2710⟩,⟨⟨(R u1 Z798 1),Z3881,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2259,Z2858⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3320,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z3991,Z1013,Z1013⟩,Z1768,Z2419⟩,⟨⟨Z481,Z3522,Z481,Z481⟩,⟨(R u120 Z1196 120),Z4088,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1924 6),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3739,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1409 91),Z2124,Z2760⟩,⟨⟨Z845,Z3905,Z845,Z845⟩,Z1550,Z2291,(R u120 Z2906 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2911 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3912,Z858,Z858⟩,Z1576,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z3996,Z1032,Z1032⟩,Z1780,Z2427⟩,⟨⟨Z504,Z3546,Z504,Z504⟩,⟨(R u57 Z1225 57),Z4106,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R (R Z2141 u44 44) u58 58),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3102 u122 122) u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,(R Z3934 u60 60),Z894,Z894⟩,Z1661,Z2336⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4016,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1826,(R u112 Z2483 112)⟩,⟨⟨(R Z552 u44 44),Z3596,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1271,Z4126,Z1271,Z1271⟩,(R u7 Z1978 7),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z701 7),Z3801,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,Z2170,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3955,Z937,Z937⟩,Z1705,(R u112 Z2366 112)⟩,⟨⟨Z417,Z3437,Z417,Z417⟩,⟨Z1105,Z4038,Z1105,Z1105⟩,Z1852,(R u121 Z2516 121)⟩,⟨⟨Z578,Z3652,Z578,Z578⟩,⟨Z1307,Z4153,Z1307,Z1307⟩,(R u120 Z2043 120),(R u120 Z2690 120)⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,Z1490,(R Z2221 u123 123),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u112 Z3293 112),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z3976,Z988,Z988⟩,Z1744,(R Z2404 u48 48)⟩,⟨⟨Z457,Z3501,Z457,Z457⟩,⟨(R u71 Z1150 71),(R Z4060 u60 60),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1895,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z619,Z3713,Z619,Z619⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2093 121),Z2736⟩,⟨⟨(R u1 Z811 1),Z3886,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1528 u96 96),Z2264,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3918,Z868,Z868⟩,(R u32 Z1588 32),Z2311⟩,⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4002,Z1039,Z1039⟩,Z1789,(R u112 Z2464 112)⟩,⟨⟨(R u91 Z512 91),Z3557,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1237 u27 27),Z4111,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1949 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2147,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3178,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3938,Z898,Z898⟩,(R u65 Z1676 65),Z2348⟩,⟨⟨(R u1 Z382 1),Z3408,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4022,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1832,(R u112 Z2487 112)⟩,⟨⟨Z557,Z3616,Z557,Z557⟩,⟨Z1277,Z4131,Z1277,Z1277⟩,(R u71 Z1994 71),(R u120 Z2678 120)⟩,⟨⟨Z709,Z3816,Z709,Z709⟩,(R Z1477 u125 125),(R (R Z2195 u44 44) u59 59),Z2817⟩⟩,⟨⟨⟨Z189,(R (R (R Z3233 u59 59) u61 61) u64 64),Z189,Z189⟩,⟨Z951,Z3959,Z951,Z951⟩,Z1721,(R u112 Z2371 112)⟩,⟨⟨Z427,Z3446,Z427,Z427⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,(R u121 Z2525 121)⟩,⟨⟨Z593,Z3658,Z593,Z593⟩,⟨(R Z1319 u122 122),(R Z4159 u60 60),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u120 (R u112 Z2051 112) 120),Z2697⟩,⟨⟨Z766,Z3874,Z766,Z766⟩,(R u32 Z1494 32),Z2252,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3301 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z3980,Z995,Z995⟩,Z1749,(R u112 Z2411 112)⟩,⟨⟨Z466,Z3510,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4079,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1903 u69 69),Z2570⟩,⟨⟨(R Z628 u69 69),Z3719,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1386 32),(R u121 Z2102 121),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3898,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1533 u96 96),(R u112 Z2268 112),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3922,Z876,Z876⟩,(R u32 Z1608 32),Z2324⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3372,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4006,Z1048,Z1048⟩,Z1797,(R u112 Z2468 112)⟩,⟨⟨Z522,Z3566,Z522,Z522⟩,⟨(R u121 Z1252 121),Z4116,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1958,Z2630⟩,⟨⟨(R u70 Z677 70),Z3782,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),Z2158,Z2786⟩⟩,⟨⟨⟨Z88,(R (R Z3183 u58 58) u61 61),Z88,Z88⟩,⟨(R Z924 u27 27),Z3943,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u65 Z1684 65),(R u112 Z2357 112)⟩,⟨⟨(R u65 Z399 65),Z3422,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4027,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨Z564,Z3621,Z564,Z564⟩,⟨(R Z1291 u58 58),(R Z4137 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2682⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2200,Z2821⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3965,Z972,Z972⟩,Z1727,Z2382⟩,⟨⟨Z437,Z3467,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R u121 Z2532 121)⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1350 91),(R Z4166 u60 60),(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u57 Z2070 57),Z2704⟩,⟨⟨(R Z786 u96 96),Z3878,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1500,(R u112 Z2256 112),Z2847⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,Z1758,(R u112 Z2415 112)⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,⟨(R u32 Z1174 32),Z4084,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨(R u6 Z641 6),Z3733,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1403 91),(R u121 Z2109 121),Z2753⟩,⟨⟨(R u65 Z835 65),Z3902,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1543 32),Z2278,(R u120 Z2902 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3098,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3928,Z884,Z884⟩,(R (R u32 Z1612 32) u64 64),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3378,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4012,Z1057,Z1057⟩,(R Z1822 u52 52),(R u112 Z2475 112)⟩,⟨⟨Z532,Z3589,Z532,Z532⟩,⟨(R u121 Z1260 121),Z4121,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1973 7),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3787,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1454 u61 61),(R Z2166 u122 122),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3947,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1695,Z2361⟩,⟨⟨(R u65 Z408 65),Z3432,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4032,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,(R u57 Z2503 57)⟩,⟨⟨Z574,Z3629,Z574,Z574⟩,⟨(R Z1295 u58 58),Z4148,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),Z2214,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3261 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,Z3969,Z978,Z978⟩,Z1736,Z2396⟩,⟨⟨Z450,Z3491,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4054,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,Z2548⟩,⟨⟨Z612,Z3707,Z612,Z612⟩,(R u91 Z1360 91),(R u57 Z2078 57),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3882,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R u112 Z2260 112),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3321,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z3992,Z1019,Z1019⟩,Z1774,Z2420⟩,⟨⟨Z487,Z3524,Z487,Z487⟩,⟨(R u120 Z1202 120),Z4089,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1925 6),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3741,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1410 91),Z2126,Z2761⟩,⟨⟨Z847,Z3906,Z847,Z847⟩,(R u91 Z1571 91),(R Z2297 u61 61),(R u120 Z2907 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2926 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3915,Z860,Z860⟩,(R u91 Z1578 91),Z2304⟩,⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z3997,Z1034,Z1034⟩,Z1783,Z2434⟩,⟨⟨(R u91 Z506 91),Z3550,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1226 57),Z4107,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3757,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R Z2142 u58 58),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3103 u123 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z3935,Z895,Z895⟩,(R u65 Z1670 65),Z2337⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4018,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1827,(R u112 Z2484 112)⟩,⟨⟨(R Z553 u44 44),Z3613,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1272,Z4127,Z1272,Z1272⟩,(R u71 Z1988 71),Z2675⟩,⟨⟨(R u7 Z703 7),Z3803,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R (R Z2191 u44 44) u59 59),Z2797⟩⟩,⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨(R u91 Z939 91),Z3956,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1707,(R u112 Z2367 112)⟩,⟨⟨Z421,Z3439,Z421,Z421⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,Z1860,(R u121 Z2519 121)⟩,⟨⟨Z579,Z3653,Z579,Z579⟩,⟨Z1312,(R Z4155 u60 60),Z1312,Z1312⟩,(R u120 (R u112 Z2045 112) 120),(R u120 Z2691 120)⟩,⟨⟨(R u32 Z745 32),Z3866,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1491,(R Z2222 u123 123),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z3295 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,Z3977,Z990,Z990⟩,Z1745,(R Z2406 u48 48)⟩,⟨⟨Z459,Z3503,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4061,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),(R Z2566 u58 58)⟩,⟨⟨Z622,Z3715,Z622,Z622⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2096 121),Z2742⟩,⟨⟨(R u65 Z821 65),Z3895,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1529 u96 96),Z2265,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2942 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z3919,Z872,Z872⟩,(R u32 Z1590 32),Z2315⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3337,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1794,(R u112 Z2465 112)⟩,⟨⟨Z513,Z3559,Z513,Z513⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4112,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1950 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2148,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3940,Z902,Z902⟩,(R u65 Z1679 65),(R Z2351 u48 48)⟩,⟨⟨(R u1 Z385 1),Z3412,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z4023,Z1079,Z1079⟩,Z1833,Z2488⟩,⟨⟨Z560,Z3617,Z560,Z560⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R u71 Z1997 71),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R Z2196 u59 59),Z2818⟩⟩,⟨⟨⟨Z190,(R (R (R Z3234 u59 59) u61 61) u64 64),Z190,Z190⟩,⟨Z952,Z3960,Z952,Z952⟩,Z1722,Z2372⟩,⟨⟨Z431,Z3456,Z431,Z431⟩,⟨(R u7 Z1122 7),(R Z4045 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),(R u121 Z2528 121)⟩,⟨⟨Z596,Z3661,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4160,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u120 (R u112 Z2054 112) 120),Z2700⟩,⟨⟨(R u112 Z769 112),Z3875,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1496 32),Z2253,Z2844⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u112 Z3302 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3981,Z998,Z998⟩,Z1751,(R u112 Z2412 112)⟩,⟨⟨Z468,Z3512,Z468,Z468⟩,⟨Z1158,Z4080,Z1158,Z1158⟩,(R u6 Z1912 6),Z2571⟩,⟨⟨(R Z630 u69 69),Z3721,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1387 32),(R u121 Z2104 121),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2269,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3095,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3925,Z878,Z878⟩,(R (R u32 Z1609 32) u64 64),(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3373,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4009 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,(R u112 Z2469 112)⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4117,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1965 7),Z2632⟩,⟨⟨(R u70 Z679 70),Z3783,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),Z2161,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3944,Z925,Z925⟩,(R u65 Z1685 65),(R u112 Z2358 112)⟩,⟨⟨(R u65 Z402 65),Z3424,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),(R Z4029 u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1842,(R u57 Z2497 57)⟩,⟨⟨Z565,Z3623,Z565,Z565⟩,⟨(R Z1292 u58 58),Z4138,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),Z2683⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1482 32),Z2201,Z2823⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3258 u123 123) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z975 u52 52),Z3966,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1730,Z2393⟩,⟨⟨Z440,Z3469,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4051,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,Z2537⟩,⟨⟨Z607,Z3689,Z607,Z607⟩,⟨(R u91 Z1351 91),Z4167,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u57 Z2072 57),Z2706⟩,⟨⟨Z792,Z3879,Z792,Z792⟩,Z1512,Z2257,Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3987,Z1003,Z1003⟩,Z1760,(R u112 Z2416 112)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R Z1186 u56 56),Z4085,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1404 91),Z2112,Z2758⟩,⟨⟨(R u65 Z837 65),Z3903,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1544 32),Z2283,(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3099 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3929,Z886,Z886⟩,(R (R u32 Z1613 32) u64 64),Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3380,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4013,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1823 u44 44) u52 52),(R u112 Z2477 112)⟩,⟨⟨Z533,Z3591,Z533,Z533⟩,⟨(R u121 Z1261 121),Z4122,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3789,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R Z2167 u122 122),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3948,Z931,Z931⟩,Z1696,Z2362⟩,⟨⟨(R u65 Z409 65),Z3433,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z4034,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,(R u57 Z2505 57)⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,⟨Z1296,(R Z4150 u60 60),Z1296,Z1296⟩,(R (R Z2035 u48 48) u56 56),Z2687⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R Z2217 u123 123),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3263 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3970,Z981,Z981⟩,Z1741,Z2398⟩,⟨⟨Z451,Z3495,Z451,Z451⟩,⟨(R u71 Z1144 71),Z4056,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,Z2560⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,(R u91 Z1365 91),(R u57 Z2080 57),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,(R u112 Z2261 112),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3322,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z3993,Z1022,Z1022⟩,Z1775,Z2421⟩,⟨⟨(R Z495 u27 27),Z3531,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1210 u96 96),Z4102,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1935 70),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1411 91),Z2135,Z2762⟩,⟨⟨Z849,Z3907,Z849,Z849⟩,(R u91 Z1572 91),(R Z2299 u61 61),(R u120 Z2908 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2927 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3916,Z863,Z863⟩,(R u91 Z1579 91),Z2306⟩,⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z3998,Z1035,Z1035⟩,Z1784,(R u112 Z2462 112)⟩,⟨⟨Z507,Z3553,Z507,Z507⟩,⟨(R u57 Z1234 57),Z4108,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1946 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),(R (R Z2143 u44 44) u58 58),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3104 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,Z3936,Z896,Z896⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4020,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,(R u112 Z2485 112)⟩,⟨⟨Z554,Z3614,Z554,Z554⟩,⟨Z1274,(R Z4129 u60 60),Z1274,Z1274⟩,(R u71 Z1991 71),Z2676⟩,⟨⟨(R u7 Z704 7),Z3805,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,(R (R Z2193 u44 44) u59 59),Z2804⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨(R u91 Z942 91),Z3957,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1710,(R u112 Z2368 112)⟩,⟨⟨Z424,Z3441,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1863,(R u121 Z2522 121)⟩,⟨⟨Z580,Z3654,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4156,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u112 Z2048 112),(R u120 Z2692 120)⟩,⟨⟨(R u32 Z751 32),Z3868,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),(R u112 Z2250 112),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u112 Z3296 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3978,Z992,Z992⟩,Z1746,(R u112 Z2409 112)⟩,⟨⟨Z460,Z3508,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4062,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1901 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z625,Z3716,Z625,Z625⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2098 121),Z2745⟩,⟨⟨(R u65 Z824 65),Z3896,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1530 u96 96),(R u112 Z2266 112),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2943 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3920,Z873,Z873⟩,(R u32 Z1595 32),Z2317⟩,⟨⟨Z315,Z3339,Z315,Z315⟩,⟨Z1043,Z4004,Z1043,Z1043⟩,Z1795,(R u112 Z2466 112)⟩,⟨⟨(R u91 Z516 91),Z3563,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 Z1249 121),Z4113,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1951 70),Z2624⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1436,Z2154,Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3941,Z905,Z905⟩,(R u65 Z1681 65),(R Z2353 u48 48)⟩,⟨⟨Z391,Z3415,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1836,(R u57 Z2490 57)⟩,⟨⟨Z561,Z3619,Z561,Z561⟩,⟨Z1283,Z4134,Z1283,Z1283⟩,(R u71 Z1999 71),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2197,Z2819⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3236 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3961,Z953,Z953⟩,Z1724,Z2374⟩,⟨⟨Z433,Z3458,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),(R u121 Z2529 121)⟩,⟨⟨Z599,Z3663,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4161,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2064,Z2701⟩,⟨⟨(R u112 Z772 112),Z3876,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1497 32),(R u112 Z2254 112),Z2845⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 (R u112 Z3304 112) 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3982,Z999,Z999⟩,Z1752,(R u112 Z2413 112)⟩,⟨⟨Z469,Z3514,Z469,Z469⟩,⟨Z1163,Z4081,Z1163,Z1163⟩,(R u6 Z1914 6),Z2573⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,Z1389,(R u121 Z2106 121),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3900,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1537 32),Z2273,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3096,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3926,Z880,Z880⟩,(R (R u32 Z1610 32) u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3375,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4010 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,(R u112 Z2472 112)⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4118,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1967 7),Z2639⟩,⟨⟨Z682,Z3784,Z682,Z682⟩,(R Z1452 u61 61),(R Z2164 u122 122),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z926 91),Z3945,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1687,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z403 65),Z3425,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4030,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,(R u57 Z2499 57)⟩,⟨⟨Z569,Z3625,Z569,Z569⟩,⟨(R Z1293 u58 58),Z4139,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),(R u120 Z2684 120)⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),Z2203,Z2824⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3259 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z976 u52 52),Z3967,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1731,Z2394⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨Z1132,Z4052,Z1132,Z1132⟩,Z1883,Z2541⟩,⟨⟨Z609,Z3690,Z609,Z609⟩,(R u91 Z1353 91),(R u57 Z2074 57),Z2707⟩,⟨⟨(R u1 Z795 1),Z3880,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2258,Z2850⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3988,Z1004,Z1004⟩,Z1763,(R u112 Z2418 112)⟩,⟨⟨Z478,Z3521,Z478,Z478⟩,⟨(R u120 Z1193 120),(R Z4087 u60 60),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨(R u6 Z644 6),Z3737,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1405 91),Z2117,Z2759⟩,⟨⟨Z840,Z3904,Z840,Z840⟩,Z1549,Z2287,(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3100 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3930,Z889,Z889⟩,Z1640,Z2334⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3382,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4014,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1824 u44 44) u52 52),(R u112 Z2478 112)⟩,⟨⟨Z548,Z3593,Z548,Z548⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,(R u7 Z1976 7),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3791,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R Z2168 u122 122),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z933 91),Z3951,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1701,Z2363⟩,⟨⟨(R u65 Z411 65),Z3434,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1850,(R u57 Z2506 57)⟩,⟨⟨Z576,Z3641,Z576,Z576⟩,⟨Z1301,Z4151,Z1301,Z1301⟩,Z2038,Z2688⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R Z2219 u123 123),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3291,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,(R Z3973 u60 60),Z984,Z984⟩,Z1742,Z2399⟩,⟨⟨Z453,Z3498,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4057,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1890,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2081 57),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,(R u112 Z2262 112),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z3994,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,Z2422⟩,⟨⟨(R Z500 u27 27),Z3543,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1216,Z4103,Z1216,Z1216⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R (R Z2138 u44 44) u58 58),Z2770⟩,⟨⟨Z854,Z3908,Z854,Z854⟩,(R u91 Z1573 91),(R Z2300 u61 61),(R u120 Z2909 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
