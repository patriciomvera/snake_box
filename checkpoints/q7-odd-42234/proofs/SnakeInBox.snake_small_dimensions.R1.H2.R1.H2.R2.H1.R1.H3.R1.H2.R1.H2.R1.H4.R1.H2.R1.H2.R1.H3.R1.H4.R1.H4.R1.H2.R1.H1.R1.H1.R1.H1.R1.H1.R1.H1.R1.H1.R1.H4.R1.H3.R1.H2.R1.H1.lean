import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16040911055) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 15301640199) (lf 6644097059) (lf 6644097059)) (lf 855787295844221098) (lf 972894631594852500)) (node (node (lf 1433735) (lf 68726725247036) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819341473) (lf 1135028616763703500)) (node (node (lf 47830433718291) (lf 3195157) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 138555109113976) (lf 132503030849709) (lf 132503030849709)) (lf 12027736546106338197510) (lf 130307766132963)) (node (node (lf 837756402579759250) (lf 3342701) (lf 837756402579759250) (lf 837756402579759250)) (lf 252231819058266134) (lf 5436465227) (lf 9150666052579048063144))) (node (node (node (lf 172037) (lf 508967238281003056) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 12080021521) (lf 125905692598437) (lf 125905692598437)) (lf 11658900734477227884572) (lf 1794139)) (node (node (lf 1543675923) (lf 69826371108926) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 125356540198966) (lf 4094009387) (lf 4094009387)) (lf 855787295642878112) (lf 69825364451415)) (node (node (lf 819742003801809030) (lf 3178789) (lf 819742003801809030) (lf 819742003801809030)) (lf 3691405331) (lf 15638143173) (lf 61029808136231)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 31339772813337) (lf 16040714443) (lf 1941613))) (node (node (node (lf 1122313) (lf 132506789224625) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 16107044881) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100905971885) (lf 122610245001371)) (node (node (lf 14161207443) (lf 17249067257) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 119860995244116) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 6308986960)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (lf 33538930286629) (lf 13893214411) (lf 1071983720075411622)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 6107603027) (lf 15906676909))) (node (node (node (lf 1679493) (lf 141303956185305) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750325256) (lf 126454038577176) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 17114325179) (lf 68725718605853)) (node (node (lf 86321931657363) (lf 3178761) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (lf 13758931139) (lf 15504007363)) (node (node (lf 50031738724379) (lf 3342663) (lf 50031738724379) (lf 50031738724379)) (lf 6936804533563976614036) (lf 7315529805) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 10200743943) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 51132995624981) (lf 69826572574767)))) (node (node (node (node (lf 286739) (lf 140203773452495) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 16107044871) (lf 29139809902627) (lf 29139809902627)) (lf 855786745484361882) (lf 52232641470487)) (node (node (lf 1695919) (lf 139104127525053) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 12080300084) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17248542905) (lf 1135028616360984732)) (node (node (lf 47830836371475) (lf 3211543) (lf 47830836371475) (lf 47830836371475)) (lf 11879686313) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 981886983952621714) (lf 3285391) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015777091735) (lf 5302214727) (lf 15906660555))) (node (node (node (lf 1220741) (lf 132507192107241) (lf 1220741) (lf 1220741)) (node (lf 1026915284316102788) (lf 12482723857) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 12685107357) (lf 423388948615282714)) (node (node (lf 1812127763) (lf 141304358887615) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 138550679928886) (lf 7315267629) (lf 7315267629)) (lf 1153025970560958624) (lf 69825364418639)) (node (node (lf 13745439023113) (lf 3162407) (lf 13745439023113) (lf 13745439023113)) (lf 12550840499) (lf 15638143113) (lf 495453140528185382)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 8781650092566125297862) (lf 68727060930637))) (node (node (node (lf 6198790635083801870468) (lf 9445818464107209818288) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 16912449553) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148527) (lf 999920078253801626)) (node (node (lf 1220629) (lf 17249050865) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 13624729795) (lf 6174670880)) (node (node (lf 119307817394325) (lf 3244351) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986900) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 12416622745) (lf 5839151171) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 140754200363192) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 92919941079177) (lf 139648178307096) (lf 92919941079177) (lf 92919941079177)) (lf 17114325167) (lf 8389369933)) (node (node (lf 117108525670547) (lf 3195149) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (lf 125907840311491) (lf 57731139264581)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 14027432139) (lf 136904835915945)) (node (node (lf 2214830105) (lf 12080021511) (lf 2214830105) (lf 2214830105)) (lf 270248416591036442) (lf 50583239802900) (lf 13503584177088541343790)))) (node (node (node (node (lf 1204357) (lf 62129856946281) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 16912449543) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 51682885648406)) (node (node (lf 270353) (lf 1153060608667254972) (lf 270353) (lf 270353)) (node (lf 1342104577880981547) (lf 131953475846196) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12685090993) (lf 8523604059)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855234388183685070992) (lf 15637995717) (lf 1062977070778040516)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 105015642742935) (lf 7449731143) (lf 16040878251))) (node (node (node (lf 73735) (lf 132507192074417) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 704529) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021045) (lf 122610379350227)) (node (node (lf 5570256915) (lf 140754603065534) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 139652943790286)) (node (node (lf 252215324504653832) (lf 3162411) (lf 252215324504653832) (lf 252215324504653832)) (lf 12550824083) (lf 1044953874094915720) (lf 128108608413863)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 7583965261) (lf 13429734148748914294828))) (node (node (node (lf 630813) (lf 811059) (lf 630813) (lf 630813)) (node (lf 1035923583082487942) (lf 92369177608216) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 69823216705567) (lf 6241869909)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468971) (lf 15301640278) (lf 7449468971) (lf 7449468971)) (lf 8338874188302428700867) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447603) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 12819112095) (lf 16912449541) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 14698586323) (lf 139104127590605))) (node (node (node (lf 385055) (lf 1153058409375531192) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 116559507521576) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866551) (lf 105181121517887267174711324)) (node (node (lf 117110136316053) (lf 3326221) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (lf 15369674949) (lf 55531981545509)) (node (node (lf 120407194837147) (lf 3178845) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930791) (lf 14027432133) (lf 132506789388457)) (node (node (lf 10805813401) (lf 12482723847) (lf 10805813401) (lf 10805813401)) (lf 105016045559963) (lf 117112149942421) (lf 16175194319)))) (node (node (node (node (lf 1597587) (lf 62129856716849) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 10200743953) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 14564368537)) (node (node (lf 1319057) (lf 69826438225983) (lf 1319057) (lf 1319057)) (node (lf 12550791339) (lf 102266795671606) (lf 12550791339) (lf 12550791339)) (lf 17248526497) (lf 6376054815)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 15638143175) (lf 1062977070777794724)) (node (node (lf 6241394717) (lf 1106053) (lf 6241394717) (lf 6241394717)) (lf 855785096552431766) (lf 14966989007) (lf 130857723248810))) (node (node (node (lf 1122439) (lf 141303419347121) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 15301640209) (lf 56628540153895) (lf 56628540153895)) (lf 12685058205) (lf 121510733439131)) (node (node (lf 12013707411) (lf 141304359002361) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 136351925076026) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 6376104017)) (node (node (lf 84122774184073) (lf 3178801) (lf 84122774184073) (lf 84122774184073)) (lf 31339638579221) (lf 1486230763086635074) (lf 1071984270166999206)) (node (node (lf 2214846491) (lf 704517) (lf 2214846491) (lf 2214846491)) (lf 136901614297269) (lf 16174948557) (lf 16175177933))) (node (node (node (lf 1417361) (lf 1859763) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 116558433779736) (lf 26940786647049) (lf 26940786647049)) (lf 11732696719070832476190) (lf 51133398294605)) (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (node (lf 4058562945784431853606) (lf 16912449622) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 55531042021443) (lf 15504023779)) (node (node (lf 7969822190145161576584) (lf 3342661) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 6241755211) (lf 132506789404901)) (node (node (lf 14966579355) (lf 139271) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 14698569875) (lf 69826572574823))) (node (node (node (lf 1302673) (lf 8389492796) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 126455112319016) (lf 128104984289445) (lf 128104984289445)) (lf 140200551833759) (lf 139103053766861)) (node (node (lf 7822230218758660702340) (lf 3260687) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126800) (lf 139653412798566) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 47834057990211) (lf 486445941139456036)) (node (node (lf 102815008776339) (lf 3309923) (lf 102815008776339) (lf 102815008776339)) (lf 30239992635415) (lf 15906480325) (lf 16712081641)) (node (node (lf 3422855203) (lf 704519) (lf 3422855203) (lf 3422855203)) (lf 105015911276715) (lf 121510330671253) (lf 132507192058031))))) (node (node (node (node (node (lf 286725) (lf 16040911023) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 15301927012) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 990909030104334484)) (node (node (lf 1695879) (lf 141304224653533) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 100067638165556) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17248542909) (lf 995415378645057692)) (node (node (lf 30238650343447) (lf 3227925) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702697) (lf 139654620758136) (lf 11879702697) (lf 11879702697)) (lf 13893165251) (lf 128108474425541)) (node (node (lf 981871590655615122) (lf 3162479) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913847318) (lf 5436465223) (lf 16040960227))) (node (node (node (lf 303109) (lf 508967238280806448) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 12080783412) (lf 125906229469349) (lf 125906229469349)) (lf 11658900734476825231388) (lf 51133398278171)) (node (node (lf 1812111379) (lf 69826371108926) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 126456051843126) (lf 7315234859) (lf 7315234859)) (lf 1153025970829459632) (lf 52232909938719)) (node (node (lf 819742003734659206) (lf 3195173) (lf 819742003734659206) (lf 819742003734659206)) (lf 3959840803) (lf 14564237449) (lf 495453140528414790)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 66524279136309) (lf 14966972615) (lf 68727060930661))) (node (node (node (lf 9739988966106397196292) (lf 9445818464107210014928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811084653856798556166) (lf 16107315312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100905971869) (lf 120410684874907)) (node (node (lf 12013756563) (lf 17249067249) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 125358553464916) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 6308986912)) (node (node (lf 101715094462601) (lf 3309885) (lf 101715094462601) (lf 101715094462601)) (lf 33538930286613) (lf 120410282221763) (lf 1908841)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 5704933443) (lf 16980484301))) (node (node (node (lf 1417373) (lf 141303956185273) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750308872) (lf 131951596797976) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 12819292335) (lf 6241820749)) (node (node (lf 99516071190675) (lf 3211529) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (lf 14295802051) (lf 1859779)) (node (node (lf 50031738740763) (lf 3162443) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 6241755205) (lf 16175145191)) (node (node (lf 1318945) (lf 10201653272) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 46734814781461) (lf 69826438291535)))) (node (node (node (node (lf 548883) (lf 140203773452463) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 16107233392) (lf 55528088969251) (lf 55528088969251)) (lf 1548349) (lf 47834326425623)) (node (node (lf 927837191354318982) (lf 140754468831452) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 119858847760436) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819243169) (lf 1826911)) (node (node (lf 47832446984211) (lf 3227927) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 1035941177349128326) (lf 130307766132901)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 105015642841255) (lf 6375989323) (lf 15906660523))) (node (node (node (lf 1351813) (lf 141303419363565) (lf 1351813) (lf 1351813)) (node (lf 1026919682362613892) (lf 12483436602) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16980091067) (lf 423388948615217178)) (node (node (lf 3422740499) (lf 141304358756543) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 139650191573046) (lf 4094009381) (lf 4094009381)) (lf 1153024871049330848) (lf 69825364418591)) (node (node (lf 18143619768329) (lf 3211559) (lf 18143619768329) (lf 18143619768329)) (lf 12148170899) (lf 1044953874766020804) (lf 131407277777123)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 1712209) (lf 68727060930605))) (node (node (node (lf 630801) (lf 9445818464106941382832) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 16912621692) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148511) (lf 990912328639266970)) (node (node (lf 29138736029715) (lf 17249018097) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 14161600707) (lf 1859683)) (node (node (lf 101715094446217) (lf 3277119) (lf 101715094446217) (lf 101715094446217)) (lf 252230719546621972) (lf 13893198019) (lf 66528037642343)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 16711622837) (lf 5839151123) (lf 132507057823917))) (node (node (node (lf 253959) (lf 140754200232120) (lf 253959) (lf 253959)) (node (lf 128104447402149) (lf 98967321215016) (lf 128104447402149) (lf 128104447402149)) (lf 17114325151) (lf 8389369885)) (node (node (lf 117110136283283) (lf 3244301) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 125908377182403) (lf 57731139264549)) (node (node (lf 10404369013426501156891) (lf 3178833) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846777897163456660) (lf 13758980293) (lf 15638257833)) (node (node (lf 10625473221738958618640) (lf 12080701492) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279255615845777434) (lf 46734747664404) (lf 13503584176538181550126)))) (node (node (node (node (lf 1597573) (lf 62129856946257) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 16912539772) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 47834259308566)) (node (node (lf 401425) (lf 139104060407996) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 136351522422836) (lf 102816082665643) (lf 102816082665643)) (lf 17248526521) (lf 6376087583)) (node (node (lf 84023517546408279781031942) (lf 3244315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 14564335815) (lf 1062977070778040484)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 855785096552530086) (lf 7449862223) (lf 16040681643))) (node (node (node (lf 188423) (lf 141303419347177) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 1187926) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 122610379350219)) (node (node (lf 3025491222364862709779) (lf 140754602934462) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 122610177917086)) (node (node (lf 252219172996694024) (lf 3195179) (lf 252219172996694024) (lf 252219172996694024)) (lf 837769598330101906) (lf 1044953874766020744) (lf 127008828350631)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 12416639157) (lf 12396716465226540220432) (lf 13429788193594314162220))) (node (node (node (lf 630829) (lf 679987) (lf 630829) (lf 630829)) (node (lf 1035927981531652230) (lf 98966247473176) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216672815) (lf 6241869901)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 15435874390) (lf 4228243495) (lf 4228243495)) (lf 1613893) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 1679437) (lf 62129454227497)) (node (node (lf 14966595743) (lf 16912523388) (lf 14966595743) (lf 14966595743)) (lf 12416524441) (lf 14295916739) (lf 139104127590573))) (node (node (node (lf 647199) (lf 2072701) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 11274993704) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695688745) (lf 131956831289446) (lf 62125695688745) (lf 62125695688745)) (lf 125908377247941) (lf 59930430971973)) (node (node (lf 102814874558611) (lf 3342685) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930775) (lf 14832771277) (lf 16712016101)) (node (node (lf 725166411895472272) (lf 12483354682) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399648939) (lf 121510599237829) (lf 16175194287)))) (node (node (node (node (lf 106662426886276) (lf 62129722695761) (lf 106662426886276) (lf 106662426886276)) (node (lf 88253503491431971867082756) (lf 10201735192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11658617006051033448476) (lf 136903762026649)) (node (node (lf 1450129) (lf 8523726942) (lf 1450129) (lf 1450129)) (node (lf 102266259734699) (lf 116560447045686) (lf 102266259734699) (lf 102266259734699)) (lf 12416589985) (lf 8523604047)) (node (node (lf 100615985488019) (lf 3244321) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 14564253833) (lf 1892455)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 855784546461073558) (lf 16040730831) (lf 130857723052202))) (node (node (node (lf 1237127) (lf 132507057660081) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 15302008932) (lf 56628003266595) (lf 56628003266595)) (lf 16980091061) (lf 121510733373595)) (node (node (lf 14161191059) (lf 141304359002353) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 6376103969)) (node (node (lf 101715094462613) (lf 3211569) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834789) (lf 1486237360290627659) (lf 8781695141208057757862)) (node (node (lf 2214846487) (lf 1089622) (lf 2214846487) (lf 2214846487)) (lf 12416639145) (lf 1080978823360118928) (lf 16175177901))) (node (node (node (lf 1679505) (lf 1728691) (lf 1679505) (lf 1679505)) (node (lf 2066251531580122365960) (lf 10201251864) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12819325111) (lf 68725718605909)) (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 17046683734) (lf 11879702699) (lf 11879702699)) (lf 55531042086981) (lf 1876195)) (node (node (lf 7969822190145161560200) (lf 3162439) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 7315497035) (lf 136904835916005)) (node (node (lf 12819095703) (lf 1187847) (lf 12819095703) (lf 12819095703)) (lf 9150418326558640242840) (lf 981901281160872082) (lf 62129856897103))) (node (node (node (lf 1433745) (lf 8389361724) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 139103053766813)) (node (node (lf 7822230220957683957892) (lf 3293455) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914660876304) (lf 136355548954736) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 56630687883331) (lf 468429893160960036)) (node (node (lf 120407194820755) (lf 3195245) (lf 120407194820755) (lf 120407194820755)) (lf 34638307581975) (lf 15906611405) (lf 136905372803241)) (node (node (lf 6644080675) (lf 1106006) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 990910679573217476) (lf 140203907735759))))) (node (node (node (node (node (lf 155655) (lf 17114718415) (lf 155655) (lf 155655)) (node (lf 3615787041520735256611) (lf 15435874311) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 855787295844155546) (lf 990910679573102740)) (node (node (lf 1433759) (lf 141304224653501) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 102266661453876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819308721) (lf 1135028616763703452)) (node (node (lf 47830836387863) (lf 3277077) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030849705) (lf 139654889193596) (lf 132503030849705) (lf 132503030849705)) (lf 15503777987) (lf 128108474425509)) (node (node (lf 981886983952629915) (lf 3211631) (lf 981886983952629915) (lf 981886983952629915)) (lf 279253416822489110) (lf 6376005711) (lf 16040960203))) (node (node (node (lf 565253) (lf 508967238012370992) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 12214255633) (lf 125906229502117) (lf 125906229502117)) (lf 12685107381) (lf 423388948615282762)) (node (node (lf 3422724115) (lf 69826371108926) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 131953610063926) (lf 3288703013) (lf 3288703013)) (lf 1153025970829459616) (lf 69825364451407)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 15637979273) (lf 495453140528414758)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 31339772715033) (lf 16040714439) (lf 62129722662989))) (node (node (node (lf 9740061023700435124228) (lf 9445818464107210014896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 16643981329) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298010295745849426076) (lf 999920078253867210)) (node (node (lf 14161240211) (lf 141304224751857) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 126458065109076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161584323) (lf 51683221176352)) (node (node (lf 119309428007063) (lf 3162431) (lf 119309428007063) (lf 119309428007063)) (lf 33538661720085) (lf 13758980291) (lf 62129454243941)) (node (node (lf 6375596059) (lf 15435874309) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 5704933395) (lf 16980484269))) (node (node (node (lf 1679517) (lf 136904835801273) (lf 1679517) (lf 1679517)) (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (lf 12819292319) (lf 8389369941)) (node (node (lf 117108257235091) (lf 3227913) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 138553095848026) (lf 12819226795) (lf 12819226795)) (lf 15369543875) (lf 1876069)) (node (node (lf 50031738707987) (lf 3195211) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 7315497029) (lf 132506789404841)) (node (node (lf 2214846493) (lf 11274616839) (lf 2214846493) (lf 2214846493)) (lf 279256166205636650) (lf 51132995510293) (lf 69826438291503)))) (node (node (node (node (lf 548899) (lf 9372026984762097385646) (lf 548899) (lf 548899)) (node (lf 29140078338083) (lf 16643981319) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504365) (lf 52232641372183)) (node (node (lf 1187857) (lf 140754468831420) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (lf 17248542897) (lf 6376087639)) (node (node (lf 47832447049751) (lf 3277079) (lf 47832447049751) (lf 47832447049751)) (lf 16174686381) (lf 14027382981) (lf 128108474179749)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 105015642841239) (lf 7449731147) (lf 15906463915))) (node (node (node (lf 1613957) (lf 132507192107185) (lf 1613957) (lf 1613957)) (node (lf 1026919682631049348) (lf 14227767313) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 103916399665325) (lf 414381199000682522)) (node (node (lf 5570224147) (lf 140203773386943) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 116560715481146) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 3227943) (lf 18143619751945) (lf 18143619751945)) (lf 12550856883) (lf 972891882010476680) (lf 131407277777095)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 5436465229) (lf 68726792429645))) (node (node (node (lf 368645) (lf 9445818463007429755056) (lf 368645) (lf 368645)) (node (lf 127005875364007) (lf 17046683665) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 999919527894007962)) (node (node (lf 46730922074131) (lf 1157564759124410608) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 139652204838996) (lf 7449485359) (lf 7449485359)) (lf 15235342531) (lf 6913040483)) (node (node (lf 119307280490633) (lf 3309887) (lf 119307280490633) (lf 119307280490633)) (lf 270245118056103956) (lf 14698537163) (lf 62129454243881)) (node (node (lf 10805829787) (lf 16643981317) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 6107586627) (lf 139104396091597))) (node (node (node (lf 385031) (lf 136904768684216) (lf 385031) (lf 385031)) (node (lf 101716705222823) (lf 100066832859176) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 68725718556749)) (node (node (lf 99516339658901) (lf 3260685) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 14295867589) (lf 59930162520133)) (node (node (lf 87421711769747) (lf 3211601) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 14832738507) (lf 136905372803301)) (node (node (lf 10805829789) (lf 12214255623) (lf 10805829789) (lf 10805829789)) (lf 105016045559987) (lf 50583239688212) (lf 16175194343)))) (node (node (node (node (lf 1204359) (lf 62129856946225) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 17046683655) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 51682885550102)) (node (node (lf 663569) (lf 1153060608667254972) (lf 663569) (lf 663569)) (node (lf 11745468587) (lf 138550545711156) (lf 11745468587) (lf 11745468587)) (lf 12685025441) (lf 6376054863)) (node (node (lf 87421443301523) (lf 3277083) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 15638077639) (lf 1044961022799544484)) (node (node (lf 2214830101) (lf 1105925) (lf 2214830101) (lf 2214830101)) (lf 855785096552530070) (lf 14027448523) (lf 15235375275))) (node (node (node (lf 319495) (lf 132507057856689) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 14630469649) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021021) (lf 122610379350171)) (node (node (lf 10134659219) (lf 1153061708313116862) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 6644342851) (lf 139652943790238)) (node (node (lf 252219172996677640) (lf 3244331) (lf 252219172996677640) (lf 252219172996677640)) (lf 1482805) (lf 1044953874766004360) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 14227767301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 14027448525) (lf 16175177957))) (node (node (node (lf 9887797121271134814212) (lf 6577340466) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 69823216672799) (lf 8389369947)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 16107044950) (lf 7449468967) (lf 7449468967)) (lf 46734412128323) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740181) (lf 5436448843) (lf 66527500738601)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 16711622825) (lf 14295916691) (lf 9298240007367613317292))) (node (node (node (lf 647215) (lf 68726792364093) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 119858042454056) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 6641530511650192507012) (lf 3211535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695672361) (lf 136354877866086) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172895966150788) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 15906513101) (lf 136904835899561)) (node (node (lf 2617548835) (lf 14227767303) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 121510599237781) (lf 140203907735783)))) (node (node (node (node (lf 1089541) (lf 62129722499121) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 11274616849) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11658900734477227950124) (lf 16711884953)) (node (node (lf 1712273) (lf 8523726910) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 12214517814) (lf 1417261) (lf 1417261)) (lf 17248493729) (lf 8523603999)) (node (node (lf 711652314142883974) (lf 3277089) (lf 711652314142883974) (lf 711652314142883974)) (lf 3959873587) (lf 14564335813) (lf 61029808365639)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 13893198023) (lf 129757540335786))) (node (node (node (lf 1368199) (lf 141303419314385) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 15435874321) (lf 56628540137507) (lf 56628540137507)) (lf 16980091053) (lf 122610245066955)) (node (node (lf 10403111059) (lf 17249067261) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 139650460008506) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 6376005665)) (node (node (lf 119307280507029) (lf 3309873) (lf 119307280507029) (lf 119307280507029)) (lf 33538661834773) (lf 113813212455107) (lf 1044962122311188646)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 12416639129) (lf 1728595) (lf 16980484325))) (node (node (node (lf 1286277) (lf 15168323762) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750325284) (lf 119856968712216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12819325103) (lf 51133398294557)) (node (node (lf 83417800140907063963435012) (lf 3326211) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 125358956118106) (lf 11879702695) (lf 11879702695)) (lf 11953868503918561476612) (lf 15369789635)) (node (node (lf 1269787) (lf 3211591) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 5436448837) (lf 15638257893)) (node (node (lf 14966579351) (lf 1105937) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 1744981) (lf 62129856897071))) (node (node (node (lf 1695889) (lf 68726725247036) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 136350717116456) (lf 128104984289417) (lf 128104984289417)) (lf 12819341497) (lf 139103053717709)) (node (node (lf 1237015) (lf 3326223) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 138554572243056) (lf 97318524526761) (lf 97318524526761)) (lf 56630687948871) (lf 486444291670442020)) (node (node (lf 120409073901723) (lf 3244397) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 16175145129)) (node (node (lf 2886000675) (lf 14630469639) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 8117540287063797563540) (lf 140203907735727))))) (node (node (node (node (node (lf 286727) (lf 17114718383) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 846779546229620890) (lf 52232641470535)) (node (node (lf 1695903) (lf 141304224522429) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 116560312827956) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819308705) (lf 1135028616763637916)) (node (node (lf 47832447000599) (lf 3162391) (lf 47832447000599) (lf 47832447000599)) (lf 16174686383) (lf 15503843527) (lf 130307497681093)) (node (node (lf 981886983818403986) (lf 3244399) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015777091763) (lf 7449747535) (lf 16040960171))) (node (node (node (lf 1122437) (lf 508966138500743216) (lf 1122437) (lf 1122437)) (node (lf 810742502202318980) (lf 12215001142) (lf 810742502202318980) (lf 810742502202318980)) (lf 12685107373) (lf 3468402267056396386330)) (node (node (lf 5570207763) (lf 141304358887647) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 136351656640566) (lf 4094042157) (lf 4094042157)) (lf 1153025970829394080) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3309861) (lf 18143619768341) (lf 18143619768341)) (lf 12282405043) (lf 15638143185) (lf 468430992672604198)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 16040845519) (lf 62129722662957))) (node (node (node (lf 11342651529) (lf 8892402629997261095088) (lf 11342651529) (lf 11342651529)) (node (lf 100617059377319) (lf 16644186232) (lf 100617059377319) (lf 100617059377319)) (lf 1564735) (lf 999920078253867162)) (node (node (lf 7748434236364146507923) (lf 17249050873) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 15235326147) (lf 6308888608)) (node (node (lf 88520954912905) (lf 3211583) (lf 88520954912905) (lf 88520954912905)) (lf 270246767524986916) (lf 14698520779) (lf 66527500755045)) (node (node (lf 4228112407) (lf 15436128358) (lf 4228112407) (lf 4228112407)) (lf 12416622761) (lf 6107619411) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 140754200363224) (lf 1679533) (lf 1679533)) (node (lf 101716168335525) (lf 138548666662936) (lf 101716168335525) (lf 101716168335525)) (lf 17114325175) (lf 6241820701)) (node (node (lf 99516339626131) (lf 3178765) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (lf 117111747289283) (lf 59930430972003)) (node (node (lf 10404224882845128286226) (lf 3244363) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 7315628109) (lf 16712016103)) (node (node (lf 2214846489) (lf 11275395112) (lf 2214846489) (lf 2214846489)) (lf 279256166205636634) (lf 50583239802948) (lf 13503521126143398363182)))) (node (node (node (node (lf 9518817198302440767492) (lf 1974385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 16644104312) (lf 55528357404707) (lf 55528357404707)) (lf 33539064504349) (lf 51682885648454)) (node (node (lf 139273) (lf 140754468700348) (lf 139273) (lf 139273)) (node (lf 1342097980676988962) (lf 126455917625396) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 17248542881) (lf 6376087631)) (node (node (lf 84022336846697872777953286) (lf 3162395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16174686377) (lf 14564253893) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 100617327796375) (lf 6375989319) (lf 16040878283))) (node (node (node (lf 1105927) (lf 141303419363561) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 14228267092) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 423388398255423514)) (node (node (lf 3422773267) (lf 140754603065566) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 12482953274) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 140202699612319)) (node (node (lf 252219172996694036) (lf 3309863) (lf 252219172996694036) (lf 252219172996694036)) (lf 12282388627) (lf 1044949476048404616) (lf 131407277777063)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 66524279119897) (lf 7583965263) (lf 68726792429613))) (node (node (node (lf 368669) (lf 811091) (lf 368669) (lf 368669)) (node (lf 819750800968704134) (lf 17046839422) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216705583) (lf 1810525)) (node (node (lf 29139004465171) (lf 3162371) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 14630469718) (lf 4228243499) (lf 4228243499)) (lf 15235375299) (lf 6778806339)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524872212) (lf 14698504387) (lf 66527500754985)) (node (node (lf 10805829783) (lf 16644087928) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 6107586579) (lf 139104396091565))) (node (node (node (lf 647175) (lf 1153058409375531192) (lf 647175) (lf 647175)) (node (lf 128104984289447) (lf 102265856147496) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 68725718556701)) (node (node (lf 117108525703317) (lf 3293453) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15369609413) (lf 59930162520101)) (node (node (lf 102815008792731) (lf 3342673) (lf 102815008792731) (lf 102815008792731)) (lf 31339772796951) (lf 15906480331) (lf 16175145189)) (node (node (lf 10805829785) (lf 12214919222) (lf 10805829785) (lf 10805829785)) (lf 105016045559979) (lf 121510599237843) (lf 17114734831)))) (node (node (node (node (lf 1597575) (lf 62129856913489) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 17046757502) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 16711885013)) (node (node (lf 1187977) (lf 2089087) (lf 1187977) (lf 1187977)) (node (lf 12550774955) (lf 139650057355316) (lf 12550774955) (lf 12550774955)) (lf 17248526513) (lf 8523604055)) (node (node (lf 100615582834835) (lf 3178785) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 14027382921) (lf 1062975421309026468)) (node (node (lf 4093911069) (lf 1089543) (lf 4093911069) (lf 4093911069)) (lf 828762948696850582) (lf 14027448519) (lf 130857723248842))) (node (node (node (lf 581639) (lf 141303419347153) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 14630920282) (lf 56628003282983) (lf 56628003282983)) (lf 12685058221) (lf 121510733439179)) (node (node (lf 10403094675) (lf 140203706269886) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 131953878499386) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 139652943691934)) (node (node (lf 88520954929301) (lf 3309867) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579237) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 14228168788) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 16174948559) (lf 16980517101))) (node (node (node (lf 1286289) (lf 1859795) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 11732412989545260630046) (lf 6241869853)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 16643981398) (lf 7449600047) (lf 7449600047)) (lf 55530505150531) (lf 13060754226330580041762)) (node (node (lf 7969822186296669536392) (lf 3293509) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995749) (lf 5167996997) (lf 66528037642281)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 16711622809) (lf 14698569923) (lf 1957999))) (node (node (node (lf 9961593105864873607174) (lf 8389492828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121808009) (lf 125355600674856) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833775) (lf 121510733455517)) (node (node (lf 7822122132367603810436) (lf 3244303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11215841098488869093392) (lf 138553901154406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1630279) (lf 486445941139456068)) (node (node (lf 120409073885339) (lf 3228003) (lf 120409073885339) (lf 120409073885339)) (lf 34638307680279) (lf 14832738501) (lf 15638241449)) (node (node (lf 2885984291) (lf 14228185172) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 119311307415701) (lf 132507192058063)))) (node (node (node (node (lf 73733) (lf 508967238281003088) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 11275477032) (lf 99517413531813) (lf 99517413531813)) (lf 11658900734477227950108) (lf 136354006204568)) (node (node (lf 1204243) (lf 8523595838) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 119858981978166) (lf 3020251173) (lf 3020251173)) (lf 17248428193) (lf 52232909938767)) (node (node (lf 819738705199775878) (lf 3326241) (lf 819738705199775878) (lf 819738705199775878)) (lf 3691405347) (lf 15638077637) (lf 56631493189671)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 31339772813353) (lf 14966972619) (lf 130857051963562))) (node (node (node (lf 1630343) (lf 141303419314353) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 15436226662) (lf 56628540203047) (lf 56628540203047)) (lf 16980091037) (lf 122610245066907)) (node (node (lf 12013723795) (lf 141304358969585) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 14227783764) (lf 12684992677) (lf 12684992677)) (lf 3615931174303144902723) (lf 6241787937)) (node (node (lf 88520954929289) (lf 3178813) (lf 88520954929289) (lf 88520954929289)) (lf 29140480991253) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 14630821978) (lf 6375612447) (lf 6375612447)) (lf 16711622839) (lf 5839167571) (lf 15906676941))) (node (node (node (lf 1417349) (lf 2039929) (lf 1417349) (lf 1417349)) (node (lf 3837174991453258285064) (lf 125354526933016) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 12819325087) (lf 68725718605901)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (lf 11953940561512599404548) (lf 1892579)) (node (node (lf 32437539397651) (lf 3227975) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 6241787981) (lf 128108608659625)) (node (node (lf 14966841503) (lf 1187975) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 51132995625029) (lf 69826572574799))) (node (node (node (lf 1302663) (lf 68726725247036) (lf 1302663) (lf 1302663)) (node (lf 128105521160329) (lf 138549740404776) (lf 128105521160329) (lf 128105521160329)) (lf 12819341489) (lf 139103053717661)) (node (node (lf 30238247673875) (lf 3178773) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879702701) (lf 139654083887216) (lf 11879702701) (lf 11879702701)) (lf 12027664488512300269574) (lf 486445941139210276)) (node (node (lf 120409073868947) (lf 3309933) (lf 120409073868947) (lf 120409073868947)) (lf 279253966913945622) (lf 1695823) (lf 16712016041)) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 990910679573217428) (lf 17114718439))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ec1b24cd58a0e1cda669c8570c0133463f6873698ab06b42bd8c54999f0c3c2514ccd89ca1c52602c3a31809332e60289ac999316f42f54cc78f421c42662c22f0e81330e34686c2998311346214cbf857e01a265ec3d110d532ee36f8736991f18746474cb98c3a21b265bc3d7196b18744354c778fde2e225fac223050d2f7e07e8bdf139a26e408389ad17ea0ebc4d48bfb088e31da656c07708ae252e47c898912952fde11187710e252fd64dc8107135a2f7c4e680fd17ea27542338bfb1352008c010801f06960d3c09a83130816078c1ca839b077608bc4d2825b04be0bc43ab8cad094d2fd60118021003a30ac4da8cb313520d2c5e28313136230b422d83bb073626941178bf517ee1d0c3aa89c513821b6427887150e220b041134cb399322fea658c7b7111532be36d885c995b230c4e44cab8cea224a654c2230ee21b6c653c7b50e2532964838991122d31662c28c5898630f1c6184bf3878e2fca651c30309413076012802118393286194842506c5327e1e3830f094131b636c873891bf01dc46f88fc97bf03f44dc8107135a2f7c6364c4788220f9a5efcbdf1856311a5efc39d10da1d0c5ef89a9075626943b48775193b27145eb89c097bf0e74436899518462e9c1748bdf0ece0942636c0fd1372041c4d68c6d13520efc6168c95978a26c2636c9b9020e26b407e8c95077e31b264dc5c70d1a18a264cc447188532564d688c711820efc4e889d5185a1a5c4d88c99192a26a264cc0231741325e42c8798992b23044ea8c93986e2fea648c17f0c99323e1ce886a991b214c2f54c8b8d161b1a644c4311125321e0bf8408990b1f240344c838876223a640c7d9113531fe3f1889a98fb13c43884c7b8f9a213263cc7cd18a931de62189d518eb119c5fd4c738fb231c6366872298df1b343934c6d974e308c23188690efe31b43b389c498db265438d825098d730ac4da4c698d9a1f643a28724985b116c6164c6784961ce2632c32d08e2100a631c7e51139318640488ae98bf0ba40454c5d89ee1c8a62dc69b0d8e31662c3889a98af0f2c4354c558f9e01a2629c3d510d93146010801f0269313e3bc8866989b13b42fd490f9322243a625c89f0b262272624c07702d223d4488c993122130ee1968c3a988f185c4da4c458f461d145cd4c438d2e227a620c6dd0ba613ac29e84d0987f153c3254c3d91360b5c22b4c3b8856100a61cc7ef116130de223889e986b183c2c8889a98671f7c44d4c31861e12a2617c431080530b61968394985700940108c24985320144574c2789e601a2612c5bf0bd5308e19383b9072930862a6864c983f1f4c0344c1d8cca17b260dc8c118331da41ea8868982f0f545f44c158d16226a609c67d11152d0e5a188b6975700940108baa982312a41378868981f1d6c4364c0d8d16227a605c8c118130f2c4344c079196219a602c0230042300e18a834a980311845944bdf8efe2f7a5ffc77f10cd2ff6348889e97f70c9c1d9839497f32f0c4d44bf78e9e2fd6011801f04bd2fce18784aa97e31fbc4574bef8a9e19325f6c505164d2fae4638be98efe21a25f3c3d5061e0a225f2c43d00d12f8e19383b5072d2f86463886a97bf0f3c4364bdd878e088c1414bdb8fb222725ebc6cd17ad2f663be877713921e8c4e04bd7804a008c37d4bd58caa21ea5e9c32f003524b64c7892c97a3231c5e7c3bf10d12f363f6873897970c4c42a4bc98f422f1e45e888a978b0c5c5e1c02300420d2a5e0c3bf10d52efe2788534977b1ef44464bbb8c2e219a5dcc4fd0c1e164c3914bb787962ed646588689767008c00f8262976323dc5d7c98f12bd2eb62e3869f09fa183a5d5c5c10bd52ea621d84aa974f0c9c1dc8396974b22f45d1c43b11192e8618b8411068d2e7e18a839f06952e762bb806897371b3437c4b9983661a1c2b6857b0f392e5e3d487ab00a92e5627985f706d210e45c9c43700d12e062b68b8097231c5438985790f9601a25c5c5a517152e3e40585a501152e363f6879e97170bb40454b89917e22ba5c3c17f003605dc0be85430a9201a4149808a970b153c00d4b838ade192a5c0c56f11152dfe42d83f50c8d2df62f384f709a613425bdc7fb117622ba5bcc10d02162c7a5bbc0c90bd12dd6103871696e702fc42e4b7181920d2a5b7c40303be191a5b6c17f0c8d2dae5aa88b696d3117c2014b6789b21bda5b2c10706fd2d8e11c837c96c3041c3084b5f8af61e5a5aec8bd111d2d6e3c8885c96b322f44464b578f0e229c4464b558d5e1ab40454b538dbe21725a8c0d30bd12d3e38b87110eea089a59ac00f04322cd25a6c5d90bae006a5a5c67900d12d2621a8b2c968f0cc400d4b458f321e7c161856f00d12d0e403880501152d0647a8b3f80aa235646a88e8967b233c0074b3b8dc6153c3ce4b398dc6006a59bc00f166b0154467899111cd2cce3a886f8966323cc4c8896a965f237c4b74b2d8f8a1f0c0344b2b8a9a1ab43224b29865210942014b2790b22c52592c44d11392c8e2818b218a92134258fc23d047e2c76007807711a6264c47a4b1b91ea01da58cc4c709861e5a58bc3c102b12c56125873c962703c43004b11951e1d2c5484b0f958a1d2c5634b0d96162bb457a874515f52c2e5858ae90e962baa585c7470ea22bca584c181002201a2583c029016e068c0c0807900d1) (ReplayFast.packedGroup 6 0x2d6a6ecc63902fe376442e4de3917a378a6f4c0fd06fd379e42d854f16760ffc3264de393be267c5a3885b099e193c02d805714961a1c2a7864d07fe36e459d43f5899e277c02d8057133e221c6f1885b168e0fd45f786869bc7221c267805b00ae1a2434385d11bc537963d186f69bc722dc42e8dd902fe19346f0c793081137664ef899f1671371627b80fd0c29133e6e184cf148e3714525864f1bb211845158dd710f6288c20583cb1bbd376e30b886a9bb3370c2678a471182026c04c84a7081637145258dd58c9e21ea69cc8c10136026423383bf0951133e6e28a4b1b86193c6ed84cf1baa289a267ca331a72290c6e28a4b099e286c6e1868b0c9e026c04c8b610752041c42985c71b8221ec43b837f146e28ec20587a1088e18cc6ec4dd58136026423383b31ba9373e6e78a1e9bbf026c04c84a1115612aa267cddb099e026404b80f10792377630c815a9bb7370c3278dc51496288c6eb8a2b08c234e4521809b013201f403c86b30c6621dc43d8dc10f42102c51d8dd9894e1b6c45387969b6736cc0a94dd7882221ea6eacd710941374e07e86109b9f33d451f4dcb8ba2217269ccdc3118637146e18a330c9e34e26e3c09d0136371a69cca4b013a026c04c8dcb144e373c69c84a9095622b4205884910fb1e8443e4dcd8efa287a69cc09b01320e741e48a1b020e373420584a7088e118469c8a2a9b9f292c04e809b1446373c4568461109228ac3d08dd1882221fa6e7ca4b01360264253840b1b9b027404d8dc91101372e2338c389b931e843f788489b8f1fbc4254dc5899e01f403c86750d65370e03e80790d6d36ee04e809b1b75349e3668d269b831e8c43b4dbf901a1e5a6dec329080536ee4268db98f4221da6b3c09d012e359a67bc09b013233dc43d4db788b628aa6dac3bf10d936ce2fc852c99ff026c04c88bd19fd36c618a83469b5f05743144dad865a10026a6c4f71a9936960648da49b571f5c4584da981d60da26d3c8bb1aad369626986009b47085c5cd4da1842e1bea6cfc791081136763db809d013623244264d9b8fae226a62ecc5d0a59366636f8a3e9b2f1e8437b4d9589fe2ec65d880769b2703641a54d918e861dcc3bf8a3b143e363e3668d8d84721c926c5c3d5143d36263bc8a429b0f320451f4d85862a21526c1c76710cd35f604e809b0f6e21326b2c6df0f2d35863db888c96fb026c04c839d1751234602d80570d11133e03e80790d6e016c02b868900f201f43598633145e28cc6b28d610d16193c4ef899f099e21646be861f11a20cac5be48d190b21a2c32789df133e2344513832f16fb2df400d48d1824a2164345864f13be267c5be8b4711a12df62df8b7d0c1d23461b685bf0d16193c04e809700f6016414d88d10c1e179c27b84d30a5e1d0c3ce87bd14761e7c3eb87ff147e1b3411e872491a3289c51185bf13b6266c04686110c1e179c6a180a1021a12bc06d800f119e234448b81eb0d8535f6517864f1afe22e443488590c9e277c4cf85190a4213446be801a9b0301644cf82269aff28bc6848d6c9afb0cac6848a22899f358442e8b530db622f46b2809b013235f46bf8a4710ca133a6bfcd7d117a359404d809910be187c6ab878107a6133e25484ab115a118444484ce9afb027404b8d791af71334263852e9af3027404b807d13be016c4cf850b09ea14ba6bbc3271aeb1b6442e4d7382b2286a6b2ca2f146635942df868b0c9e01f403c86b71ae6286c5b08d43144e036463a8a229a07026c04c839d0752340a6b9c099012e356c0a94d71881621ea6b7c4f70a5935b61e58a229ad716fc34586109acb28bc3458d649ad31ffc4584d678e8614d26b2c0fd1466358e2df86109ac3016c02b86310d05357e14d879c9abb01e402b80c50305356e0648d42899f222c03d8059053601f402d879b0f3218cc26785509ab311f44354d57813a026c3f78d558f6e21226a9c7d7108d354620583469a9f16fc2f34d4d8fae1c8a6a5c5d9030135261df8a269a8f102c4494d45879e21a26a1c5bf0bd135060f386c69a17026c04b839d0752342a69fc8bb111934f604d80970e861d541458a1e9a771a5c44d4d39863a0dfa69bc447089a129c69ac42b145534ce1d984aa9a631f5c3924d2f8c9e180a696c5c9167934ae26986029a531e844494d2784721c9a692c5c30b8a2cda691c32b00353486205836291a7264c4694c8b8fae206464588b696832d0403b4d1f820e0e0268ec31506fd346e04d80990746340a68cc0d50691309606c8c249a2f276c4cd808d01fe040c58f4d15850a1f5c11787249a271dac39b4d118d16191a473c8e700a9343e04d8099073a0e8c250845b144d343623084a69a170a241258a269a1318745198a1b1a0f16fc6804d0589a614ba59ec8d11679340e67f8a269a0303642f44cff88ce12a267ec0d9069133ee03b87e711f625d44c549639322258a67cc4c30ad613d2609c5d10c8d1f364648cf917ca1f346094cf9911e223433f8c7899ef102c2554cf58776092c1444be5887e2f92679c5750ae21c42678c3bb072533be5c0855099db22bc459846b171533ae2bb84f499c7337c3e887d319c533a64e389c319cf1b6438a4ce599be1f3c3e68ce3969601a4670c43f111d337e445888d087a2d2a66ec1cf03b6129a5a5c67b1695336e3fd85b71095336623388b299af)) (q (ReplayFast.packedGroup 6 0x1e8c40f8821173616bc1528e9385ee01dc47989389d2326444ad4e8f8ffe2b12746c6f90dfe1b3c26e4e8b8d9a1f643924e89919623045638acd1a76310c3ec8447158a3a1e12583929d0b0c7422683e69d07174433a888f18263a0632282c3034a2e040344e7f8a0e1cf271bc66b1c6e21ea73ec4550d56227a73dc67f0cfa01a273cc6950d8e39de2c1860e9ceb124c24183929ce71d1c3934e7186ce0d8c0d780f69cdf119408c83949cdb00b438a4c5f807a317a735c7fd08e622c2734c3050ffa212a733c029005a1802732c76d0e31398e18b8315153139862b9888a9cbf283c04548f3932223ca72cc61715c53926014802d0c05380e3ff8d3788c222da684ca3f1236292c51d864f10ee260e3d18a430ec6384a4afc9911305246e51d8d09099e234447b8a330cea28bc2df809d012e193c2f3891b09a6286c30f852d09ee184c30781070d2e3884513491b947e28cc47b8675145e16fc32785e709b217a448d86971a6e293a48dc12513b6023430786110d821b0c2c181bb032a14044af898f123607aa69bc8f7099e01ec02c899f13be1b7c3ff88af11061e5c31b8e029a1328cc47b8675145e16fc4688a471476133c4ed808d1336193c3a386cd1a12187c0928d370bce13642f4872317721c9c309860f05aa2de405086991c8f01dc08788f91312243269bc4f711ee19d44688a330c9e133c5238d090c3e1c6c51785bf013a026404b8e47149e1a5c2f3861109a603f429785e9019205441de83d3144e34dc3c04e47948e1c6c04e809b0132025c45e8b7d0bd2369c2f380c909a614bc3c083d3095612a40a88cff0876111c07e8a271a3a288a70bc317068d2df645e8b7c9a1328ec5178e5f149e1b343a3871b0b7e276c04e8097011a01e402b89df133601f42f384d309b235bc2968bb90e4e184c285822f01fa2de400c85d70992289c3268e17030233de238839a91a333dc5218d09147e391c72c8a3311ee234433a84cf0c9e28ec3a286cd145e01e402b899f00b6397c52788b9116639247308d6f0e45398627a8cf90032131c2eb864d10ba0fec0c04e5f8b7e1a5c3078e091add391e72c8d09013a025c4ef807d1c8d396651988f711a219d4517864f1cb222e45d48a231a0e187450d4e599a1228fc67b8e519486293c6ddc7d91a7628ca6bec8b9115d33de46888c50ef235f2468ce511486292c32788d11b7621944308cf69b77292c4658dba9caf22fc43348d19ca2290c68488d11ca71de470d4e519a1228fc2678e530fb239447244e539a1228fc52588d11ca6395c7068a3b0d9a1e8c72c8d6f1cbb134c37b4e5b9a72293a72ccd09147e1b344688e530e46395e3a18e1a9adf027404b8d6e9cab1d1437b4e538c2e2342728c8c1149d393e19383649c9b04ac3644e498fae1f644578a4e9c8f1dcc29a853309ca142a684c8f71a1235fe4cf89df1699342647b8e470cea39243b386df099e193c42e8d090a9e19347138de71106219c6bf88689a1328bc4cf805b09ea348c511809d012e342429a4d23933e277c6914e479c921b7c47b8a33099e015c4cf89df00b61a242e8885d1c9a2d1c5e98a2b144e391c6608a4e9c9b1b7c02c805b0a9e193471383ff1bce2e343ea4e498ece1b7c47b8a330c9e392452586750f7a28bc725c7110b7e3822724c05700b621cc70686889c8f133c71fc7ff1c7d383630b8e0c9c8b0ffc42e4e179c2e2f4c264864c973f085c5cf4e43918222ca720c8c110d538fe46088ae9c7b214c2f44e3b8d9a1d246d04e39813a026c04c887710f61e8420588490fae38bc44e4de9888e37a271bc1970d85355607583649a6f293c4648d37149e355444e4e358db61c42701c85d0f2e1e642a78e029c670a6c3cc4e31918622ba717c447094d38b63ca84089c571f646cc4e29917a22ca713c07900ae389606181809c4703642f64e2196b6293a5e9c99f13be2f4a70bc07900ae0cb419781809bd70cb442e4db38fae1e626c3c99f13be348c42e4d5d87a612826abc0bd080523de02b805b0d0637ac51b84cf013a026404b864f1c2e355c52188f7149e28cc2e3868d1aba286c307861109ee03f46d948f78d22361c38d8a330b8e1a444ed808d11361f843ef86c3113e06f403b88f7131e257c3078625096e140270fc2170695387627b85329c37027404b89df00fa14cc29a84e30a15355e6ab88c91c2d355e70b8a371c36355c5274e1b8d22355444d4d49813602642238d371a9212a26aac09d0136355269bc09b013234da70cc5510f2d385e02b805b0d0d38563278dc09c27027404d87a10fda211a708c32710b9383e1948cae9c1b1dcc5df4e0b9192290a704c4d30bcd2efe04e8097177d381e3ec8dfc9c0b0ca442e4e03968e0a6a700c32b10b937fe3b78c7c9bfb1a4444d4dfb8db2088c3af87149bf310ec5114ba9813602641e58ba89bef1d7c3884df586fe2de41be4df391ee01da6f8c7ef11692df61ce8d1b16fa288a6f7c7ff115d37ae51b805700b61a0c34386191bd535563eb8d549bdb1f1c69f4deb9bd6293c50d84cf146635762e3868d16c235726f5c64f143628cc621869111360b5c2e389db011a1b0c36081e718b201dc47a899312ca189430785551bc712dc29c4dd980ee23e44c4891d03d535765ad8a269a170ec46858a1e96b722f466c43f588c20fd426788b71bc610042018dd91aba) (ReplayFast.packedGroup 6 0x187452c810707423bc418a8ec49db30c54767828a92b72ce454d88fd1d8e2a1c18a8777157e28b44da8a2f136e12840f1895b15920e8c761828b0512081c110822f068e0d2c1c0819b020e042c52c80df03e2240c034898f0aa623ac02a8417159622f43e88acd11261a5c764c64f0d85256e18a877710da187452c810707420e041178289008204ca39fc73f158923f659c8a9b157e2b0c77c88fd081610942158499150e2b2c18a895b16d72b2474b83471d92081c117828b0702011c597c10714b1256e56188cb1d6e2b1a47ecac31df22ce454d8abf145a27d425081e31db22b24761828b0512081c5b58acd12b62b1c4648acb1a761a5c62d8e7d18860b5c36386c300ee19a447e8b2f0b65256e11781e304aa28b44da89f51d162b141248c8b14b2041c1d4813307020114428885311c21bec308861313221aa4257895b0a01322e4fb8a2f03de022c28386df10021cda5b5c9f7145e230c45e8ac71596322c3d18ac5049221dc32a87ff16d62b0276cc4a115863be455f89f7145e26dc46088cb19722b345638ebd1dea2b1477d84a11d7a3b64202885910b62d1c43685050a461cdc3c984d09df726dc145840516520a5c1164ef98efa2b1c77c840b08563adc5654ef996722a6c55f877f15921df4563876b158a12840f18ec319163b7e77a8acc991712840f188bd19162b2a761c041008e296408383a90265322e3d18b9b040e1b3437b89f7145a26d451782811d8608bc3eb8c8b0e4e22dc41384fb0d1616c436184dd0cd619544aa8ac1131e2d5447582e300aa100410c8329150d2d0e03484ef0f7e1c4213ecb3904fa1ddc55f89f7136e2d0c1878497158e355c09181d503ba006c36e84e51df222dc20287870e212d0e59c8a9b04fa3b1c54383150eee03f44fb8b4315920e8c1c0822f05123b2402384a1039e04825a1c9f710da187408f8331018232ba13ecb43092e27dc55f8b391aae048c0ea811f008e0c3c5638ac304fa3b7c77ccacd1dea2b1456689f7136e34ec3eb84031dcf21645a385050e6d3b7e4fb8b391aae048c0ee8ef91d1e22da5a1cac304fa2d0c77d8acd13ee2ce455f827d1dce2b1c76f8d3a9dcf27dc59c8ee7085612846ab81cf02453bee5618b3913ee232c4638ac715961e8c65c8121039e3bba771c2b308013b7e3eb8ea5039e12646ab812296872b0c13e80fd16722a6c55f89f71182230c45e8ac9158e2b2c3d18b43158a3b7c37c820705060a2c117804714b2047c1d480bd07022ca418a8a869dbf213c308868b1d2b1ffc45b4b4396722afc56188c3158e22f456587a304fa27dc38d86cd1686011c0908ee31dbd09f655f876b0efa2b145638e95092e09f477a8acd1df32ce44fb88bd1aae2b2c09187a303ba3b0c77bc7d7116d3a563bf8ac90ed62b14366877d158e03f459c8a9b07ba09544fb8a2d13ea3bdc56688bd15961e8c37c820719422a1c18a83a307020dfc117823f0502011c09081b712963a5277bc77d158e1dac5628abf1deb1f6469d4b438d9a1be410380fd13ee3b0c14087d7116e07740918b43066202f417184089de71f5c65d4ef1845e0e02777cedb09413bb611e86d50e493bae51789b7081610ac2148427068e2b2c034820709de21e4774c7a10e313b9e40788cc92971f6c3ee807712961162772cebd08052cc62d98b3100ed3b7e5618a2f136e0a0c10386f90f462b2c2158ede9dc702141294ee19bfa2b0276fc4a11db23af419484051dbb0acc1164edb881621e276cc4031d7a128276bc32908013b5605b84029da723a44918b97043a03541a54ed188163b3e10383469d9b2d1c765c4e50e213b2620584971d893b1e1118ca09d8b0d1c10382829aaf0cc46ab4ec38d9a1be44108725040e0bc4760c22f05013afe32a8dc09d7b07340d081f29d6b078c3634ea39d461c8a759c6f7103e3ac62698e898b5614b2608c821040e0bc41404b3987760cb4517839304962b1459c8ac918223ac43a18e891d7221bc5618745158e18741878eb29d132afc59c8e8915913ac655f832d07762ce45648eb51d723ac45638ebb8ef621a275cc77510d13ac619683bb185a0e4c117824b158a2ce45648a2f13ee091c7588acd1d162b0a75bc7a310f130461dd8c2d039e3042744c3bb065a3a22608cabf065a0eec59c8ac90726304475ac3bb1d113ace25484a3035607ca758c8c11d393abe3bf886c96732ce455f4ead8a96134274ec8b11166169c0ee808a96733a7456683bb065a0e4c1238c2d01fa27dc51789b7168607540ee811b18ca30ec459801b081610a42138acb118621e40348ac70f421e8c2708b3915863aae3bb8710968727dc517808b16861a2c35686111d53171c5604ea3909e184a74ec9b7145e27dc19683bb185a0e4c1238d3b0fae092c56287d9158e0c3c74e8a8710be03f43be8ea314b2187c1d786970c2a13dc75281e302661b1c0208ea78b5614ca752ca2f136e12a425088c9081610a42138acb10f201a43d085b9108d3a8e3be832d077630b41c98247061e3a7408b80471cde006c59c828b0116140c5a285b70a5e0a5c272822c9d3b109459484a1080202f40ea81a1052e2ce40458e9d00d21ee43cb4ea18f96213274fc4e50a613a762a0854b00d2006c2148e9b82e6100a74cc4ef0e212d162048401034a2d1274bc39d07462a1c642c42509411f2e3e58c849d2b))) (q (q (ReplayFast.packedGroup 6 0x3c6622a8f178d3a227a78ac6df0e813c4e06a841906913c4620c887b1e1f06741a44eff96c2214c1c04ee581162d1c772840291df01544ba88ee9dfb1a8477dc5c70c1d3bae42786f69dcb05e400d4ed98f421c5a769c65515813b36422857510953b167638a869d87074c2544ea7862a041c77d4c6d81fa0e0239fc77510d909fe3eb88b1159a1f6460c8ac484fb09f41e98a59078e2a1c59c8a9b062a09fc12a839d0e7e2b3455f810706fe0e041178697113631b4562876b0dbe3b52751c40b0856387643c8aca9b571b345614c6d8fae28b44da87d9158e0c3c3be88450f421ed43db8ac315961b3470e88548e7f0c546d58abf020e0e0439f837e91a7234c0074b559dca129a4abc97512ad1cfe08389f7145a26d44fa8a2f116222cc3458b610c2a17242e585c715822d544058ac51dda13f40078b1f119e06f44c8813311c2011213fcb39153609f41e38a87062a0f4c52c839d04fe2b0c3bb8abf020e0e041bf8c6d159a34ec11787d70e7d31b613e839d16722a6c1ea8ac9078e2a1c18a83d314b22afc083837f070209fc56183dd118622f45638acb0c3e31b418a8107070208bc56187771d462b1436c8efe9d470c54083837f07020b4c561877704aa28b44da89f51dda3a8c27b84fb09fa3b145b085cb163e06f47618ea70d8d3b1644b8a2d136a1a6422c8ec5128e264c7664c6d91862b1c44b822f0eee28b44fa87d71dfa31b45624ecd8f563b4a762ca2d136a3b1274ec7d713ee28bc4db86db0f6a1e6414b8847053216e42db8069011605bc766840284ff09f41ce8b3915360f1c543831507a6296412a827f157e041c1c0837f05a63a7476c8d3b15993b6651689b5118622f45638acb0f463b16410881f10f216c420c84171d670bdc46ac05511aa24ea74ec22f020e1f5c74e8acd0e7f226430a84f70e421cfa74eca2d136a230c45e88b7158e2b2c34587a316c2213c70e4c97992e100270ec87910ee1bdc20c84170cd212cc645c05509ba23ac4aac98f12a930fe16582c906f909fe13e839d07aa2ce454d83c7150e0c541e98a5907ba1dac3be827f158a2b1c3668abf020e0e041bf8c3f159a31cc3ec889b0c0e215261fc6cd145a27d444b88bd1dfa2b2c30f8ea30f4613dc759427d96722a6c6458ec7150e30fc52c83a1062a1ddc13e8abf1d722b2470e8ec303c63bac2524e1d987e296455f8c8b04fa2ce454d8ec7150e0e8408383150eee0e041bf8e9d061e2b1c1788ec51d72187c70e4e9d96722a6c6458ec7150e30fc52c83a1157e1ddc13e84a30952102c0f18ed91d863ae45644c3f936e09f40238b391536322c7638a87062a1ddc55f89f7145e3ae456483a31d3a0c3c1818309158e30fc78781f103de01a404584ef0b6a14bc28385a5158a22c476f4f0f894a2d34786c40b1da303241a44e9d89463b4414549539326254a745c42b1119322e561827d16722a6c55f8c8b14b2041c74582f1061e0c0c5638e9d158a1dac6b48ec49e170e0442986129d3b2ce474e8a9a9d172ce454d8abf19162964083827d094612a4205842503c62a1c18a83a117d22b241a383811d86081c7604c8b958609f459c8a9b157e26dc74582f1061e0c0c5638c3f1d3a2b143b58c8b094a2d3421284290dbe03ec1988f098176217274ec6cd1dbe27dc51689b513ea28bc45888b30fae1a2c5aa88250e4a1c8c56085af09f6171c5bc8610987f09f455f89f7145e03f474e8acd1a7630fc3ec876b15893c1e3bf8f058c3a21ba745c047158609f459c8a9b157e0f7451689f50946102c2128a87062a3c0c56483a3068e081c14582810ed61df41178ac5158e0e04745837d0d9a04344a587249e071dfc65c4ed58fae226476a4ef1816e068c07d4ed58c2a13dc39d4b4d808e054247ec42b119909f613e8b3915362afc47e830f0606127c24b8ac7169a2b0c3bb86db1de23c0c5668ed514b2041c61f4ed59d8e2a1c59c8a9b15920e8c76a4f0396722a6c55f827d11fa2d345618303092e1b6c7788ac91d8e2a1c1d18315061e2b1c24f82f107ba28b44da89f5112e22f45658ed514b2187c083838106fe0b4c70e8ec303d2079c22c8947129a264c4ba88e911f62e5c03b88210b0e209a70ec22f112e1b6c3bb83dd145a27d470e8ac51dff1ffc39c4e1d9dfa209475185ab1c393bf64a587210396185276aca9b150e0c543bb89f7145e26dc023815101920d2c103828704a63b5400c84e50a0a03ec297873700ca166c2dd4ef1861e2b1c24f88c11df22b3452c8efd0eee3bd456286d90e722dae3eb8d3a969b23f41878ac706060bc459c8a9b157e3bc45a68a59020e2dac762cacd187f34ec3ec8ac50dbe3c0a5a6cb3915362afc13e88fd1de23bfc1878ac7092e127c184830305e227dc51789b7008e05445b58acd119a3b141178e8b158a1b7c76a85050e6e1f5c4008dfd01162b045a58b4d02fa30fa76acb471daa006a781c6971a7618543eb84f70e6d3b165b58acd0d2e3b1456286df1e03366c39c4eff861e2b1c24f88c1159a3bd45628ef914b23bf469d87d70dbe1ce277ec107045e09946508a87062a3bee1d083809df3011c30e81589de323f41878ac706060bc455f876b158a3b1676f8b6b93ee28bc45e8acb0f4620843eb88b716aa2b044adc65510ed23f659c8a9b157e23f43bb8ec7150e0c544ad840b09322dac18a877710da) (ReplayFast.packedGroup 6 0x23c64bc86d680ef23ec03b48ed91f201da02ac8f100a923ae475805491bb23b402a400f91ba003a46dc8db001d236646c800e91af235c0074b95805a2e524a5c7d912952de60198b78963f00d458f4ced807e33b2672c8c919c9233e01188ce9ce71b347394ef18db63cea729c6171ca53b9e1ec8f069dcb0f6477c4e6f877a39ba617c329185d368e3a48da29a370e7468d4b8f807e2e3a088c03302210be604982f8971b1b7c5c642fb81260bea0f5c09103d5037e01080de85ef024c17b421b8046086a10ec0230439044e0198112821f00cc0874243806a090a120c0350481091601a824489ff00dc27f4501806e140226fc02509bd137601284dc8087007c02145b3812a16ca022c01f0089037601080dc9d9f231c7454ec787963282762c3c71d8d2ea64638ba899d700b4675450b807e142a2ddc09d0b7503d601480f481ef00a407b40fb805203ea188c09b0621012601c804883e702640f94b8b807e2e2a08ec03b0239048601d8120823f00ec08f424f807a093a091c03b0245094e01e825284a300f412844f5805a13d2116c02b045908a60158228845700ac11542278056089a75ec0991d793aee0148ef099f300b467c48cf8d9a1b4c36a800f043a233c4c889209d4b1a342e38b610c3a2962750c32d1d0d2e5e4648b969d3b011c0ac4e978a9a191262ac5b50a59305e1ea8eba972f10ac62a84aa970b169c2cc884a96ab21142cd884c968f153436f88010f2d03e607c8461159a111c5a1cc43157d2ce62a685a891d3111c44e481187422d9207cc0f9102109b6229889c81f309b43ff80f884fb011c0ad426d84fa1d0c51789b7158a23a41368429084e01a459c8ac9161e1d1c18785b91d422b0a59cc74307aa2ce4563830f0b721ee44264b398e8a3ae4561426d91d22b1407c827d0e8627dc51789b716722b245878747061e2b0c25183d316aa216425183d3094e3af4202878704d92ce61ea84a3061e3a92474cb3915362b1407c827d0e8628bc4db8b4315922c3c3a3882b15862e14474840b084a10a42138a8700d20c542778ece91d309f45a18ac9161e2b143a38ac301f220ac3a189f7145e26dc36d826d8e221c4c5a384ef044201a207cc8e901f22ce454d8a2d136a27d4136840b084a10ac5438acb182e0c3c5638e9711622b3460c8ac9157e226c3548b9710f1305e136842b1596109c51789b7085201a420588e904fa1d0c7668ac71d2e305c564875115861b6427787110f4221e274bcac711d23a72136c8e904fa1d0c4fb8a2f136e3a5c1878ac71d4a3064564875104da2b0a752cac71d3b09f45628b0f0e8a2b245618e9b87aa3ae274bc8e904fa1d0c4fb8a2f136e128c1ea83d315923a747738b5491d323a424b830f158e3cd44084b878f1a192a5a3c71109ca2d1c74d801a970b0e741d18ec491d32d0c13e8743145e26dc47484290926126421380691d4a2b245c28743158e1d4456186d91e752e163a18a2f136e2b1458787470b722b0c3e5884691d323a413e874313ee28bc4db86df0e72092479f48f584421c4a474ce97159a2ce454d8b43159203e413e89f7145a26d44fa8a2f136e2b14587874711922b0c5658ee5078e2a1c44e889b1e32114c34d869100ee2b0447a899311d23c743d086db192e1e5c5c28b870662100a772c27d158a1d1c56184a1161e1d0c4fb8a2f136e1ed436d8c970f2e211c14c82970b2a16e404581ed00d13a5e5a18ac904fa1d0c59c8a9b145e26dc46188bd158e2b2c79a8751081610942148499084e2b0c54380691d2e21e418a84ef0f423b3e767871896872304408cacd01f209fe69d8abe81f309f43a189f7145e26dc3eb80f910220c3c1848ac704fe2b24587875115861b641368429168509b636c8ee706120c0c77284031e861cec3df826d00d23a8e0d084a4902309f407c87d70e863cdc2148a2f136e109c0348ecd158e20447514f37936e27dc13e87430fae03e425183d515920f4c79b8ee7145e2d5276ac22f1da93cde3eb8e9d8e862b145878747108a1ed456140f984fa1d0c51789b71e6e2b1c18780f90852109c03487d7145e26dc2dc8f2d108d03e679b8ac711922b2c18787d704fa1d0c4fb8a2f136e3a745628f470f423cb47a083d3078e127443b864f0caa2b040bb8403036a0cc407c4f418dbe12840d08f4108093d1e36f8c971e830a6479f4e9d9e6e2b1c4658ac9061e09f43a187471d3a2b0a79bc7d704fa3cdc18184971e6a2b343ec8ac50dbe3d027a2c4e509a13d0e36f8ee50e7609943894f418e8627dc51789b71e7f1cdc772c5070a0a3b9279bc27d10223a8c79b4f3d8f7e13bc38c4f3b8f7e1e5c2b587109e6f1f5c79a8acd0fb22b1436f8f35101e09f43a189f7145e26dc79b8ac9119a1d4456187bd1126325c3cb87110ada0a5c2728069168e3ce60d384029e6f09f43a189f7145e26dc1ea84a10e721cdc12485070a0a022c5a381cd08053cd6407827d0e8627dc51789b711822b245878751158622dc36c87390e6e0924283850501162d1c799c1d908053cc62e38abe9e5f032c0974c55911a31544474f2d8f721eec0344f2b965a2232794c29708012e5e1d18315113a114c22a807711ea264c4748f11172d3c9e0ce887a91e723cc03b4f258a821e5a791c5ab0d8d3c863358f1f883221ea78ec87910ee106420b866900a93c6e16b82d506f9)) (q (ReplayFast.packedGroup 6 0x21545d58d430c4a1b3436786d101a63f7e3078fdd806e16247edc501001e25827ecc2170b8227e451889b9062e21547e886cd073a2b4c7ebc76710d13f4e53a8acf1fa60e741d58cb514b93f4e2df8217146a27f44de8fd1862e21541a58e170d9e1b4406d80d3081a2cf44738fcb8cc63f1e26d85e69f8714e446b89669f831b3442a4555916615527dcca8b0d1a2a222c0cac10d1a2afa2aacfb71fa215545648a7d15da2b8c5498ab9062e085c5228a0d1f363f2c1ce83bd1b2629922aacfd11f6e155455689f114522a145588aaf0ca217046fe8d430c521894308889f0d82036c06985808aab3f447db8fb90aaa0e741de889f113611442278fc1062e2f147e18a7714e228744f28a7314ea171c7e34fc391363f4c5618a2d13ea2b0455f8a59042e171c307834b10aa164406586cf1f853f4e7e980d90696085c5688add1fab19446a14fd393c228647e68a5c9fa33edc5818af113aa28545268a81157a2b6c5668ae7152e085c2e38651075a0c5c2f3885509b613642f483470c521b44051818f081a2cda2aac555159229f45068a4515da2b8c55c8fcb15253f3e48b81ea9f97194410b889f08a2113c7e583ab1f9b170432886c10d863164476891d03d606343144fcb8d86078c2528fc98816385a2aac555155a27c45148ab1155e19442e08dfd0bd218a43128611113e1b043618195014616060e081670b020b5c7e2c911163515562aa8fc514ee29c45358a7314ea0c5c2e389e5134a287444f8451089e3f1e32888550bd218a431286cf0da21b04051858116393f161d68a87151619442e08dfd0c52227c0b1844f1f81155644f889b08a2113c7e08317178a155453b8a71143a27945398a750b8e183c32886250c2221542c885e70bd212c40508fc38da22c727e0ca8713d228845458a890ca2170430785e90d8618a43088591032a028c0938b1b120203722aac89f089e114444d83171f822b0c5008a3915a22b742e3860f0ca2215431285910d8212f42aa8b1b126614e27e0cbc5062e227c22784510eaa085c1a3840b081e103425284a303c60bc412e8263045e00d4047839901fa3ef45608abf1f7f171c3084fbd8d86316c3318b409f773eec1d383ad15053eee53583a314d93ee67c2889f15362a745368a8315422a7c2df83ad062e085c328834707c218a27dbcfb70d221a5c5674fb795b61a345734fb5863a0df27d9c2950f353ec632a8ae29f5f16642d185329f5b27345068a4515f6299436186c103d2079c7d5c5b10b5e2d027d4c0f308720d927d3c1070c293e967d28a6d076229527d2c3a9074e29427d1c1d903053e8632a8ae69f3f2bc43aa8a809f3b074c0f94f9b954e2ae47c28b029f333cb43cb4f9789c6180a7cac0890b3e3e4e3cf8a0b05353e463b187369f1f168c2cf84d09f1b01fc04186b29f1707740904f898b46142a7c3c1d9030139b60158e6c9f0b113444f4d2795e22a0457c8d2715553e0e2d3880d1f03021435b46b5805600a41b346b18d6a021c3584f7f810601fc35b4f7d905e20cc3cb4f7b8ba61b8c42e4f7983ba04727bbc1dd02453dd637087369ee71d4c3ab8aec9ee308a41b54f6f8ba21b6c275854f0c061e5c505864b0f7e2c1a7b6c01106653dae32a8adc9ed329740838a9e9ec31b8c00d49ff93fe3d8443b4f679eca1a1c2fd4f658c0206c42fd4f638656175442e4f07899e19cc7834f6190f2104432a8a8a9ebf0c4415e8f5d85621e627adc0f102a93d6632a89769eaf130c2738f3e9df30cac77c4f559bae21dc3d18a8c9ea71ce428c87409ea30ccc01d803d07313d3e3258f3f1e9b01940c04f4b805600a41b54f49807e00f43a04f478d9a08e47a1c8550e4e3d0630583809e7f1e5c50587d49e771e6450387169e6f1e6450387129e6b085c5d04f1d8ba218042ff85771e0f18cc33b8a0b00d13be60758edd86ce0d9415f822893ff27fc43b4e198c2e31ce3b3886c98771b6c2e884eb142f153c2684a138c2e283e3b9886c94171e5c15b879e940f0acc1134a0396321b6c2798e1893ff195455849fb842a2e6a4fbc74518e527ce3a38bd68037272c00d49eb937627aa4f3c9b713cd278e4d789e293bf274c4ef49dd939e27724cac9d71329264e4d589929323268c4c8498f938e263a4c4c9c3131125ee4d3897a92f326cc4bc4977937e25da4f7c45b1875022e4cf808a92eb267c4ba4965933a259201cc027007100be4cb802e929f00744a7499980563b72024c0270091010e0478042808b023c02240438062010a022c0310089022e4cc808a802f005c0454015802a022a00dca0b003527ae4fd801a93cf27dc00d49e393de006a4efca1300352776507801a932b285c00d499393d6006a4c8c9e30035263e503801a9313280c00d497b93ce006a4bcc9f3003525de4ff801a92eb277c00d496593ba006a040c081003501fe03f801a807f00fc00d403d807a006a01cc039003500be017801a929f265400d40838106006a01dc03b003501564a78054801f253c007491f929e247a03bc97500ed236e4ba88da91db262447648dd9312237246cc98911b11b5e4c786d691af263c46b4925931e2492485c98f1215240e4c7890291cb263c4724945932625ea499c99312c924c64c989329247264c491490193262402494c9911289241e4c8893091f7264449448f99322241a36bc9770dad) (q (ReplayFast.packedGroup 6 0x2c7232cc6591f8d41c63de8716a0df085c7e8506d8cce198c59f506b875a40c618b9030a0d30d2c833c84f0bc61bea832c653167d418e42786f8a0c31f64592505f8412084c692505d8ee6219a82dc3170756364a82cc65120af170468050558b86171459e50538b9e235a828c2170d9a368c63f904f8df62c6c2b28b3ea09b0d2c06485ff1b4a193c4278628a09719fc5965049842e1b346d187d90df615947fa90478f6601544c05045947a28145a05043842e369637d8da5069541062e68854a07f07ac364503d846e08cc58e503b8b561b0281cc8f312a140de36d87b51bfd40d60f184a6a0671c5438882c1044d40c62068213068d3f7e131826103ea09126a8ce9112a115563de85551cf6222a2aac7d30db6223415f82b50e2e1e643ce84eb0b4233ba0b1cfb70aaa35447ef8acb15ca2a545088a4915b22c142df8162a04b17a406c8fcc9fd71dcc5e74fdf8dca3edc81289d5142a2b6c5668ae71fbe2a5a0b1c6510bd218a444f80d902c63faa812cfb711361f5c36d87bd0f2e222c4468b81204940be36d87bd111622343888577204b06cc341501981b2404632885e89aa315547db8d5120222c143b98bcf1f0a2aa2808d0192021407e1eb8870a0334064812901ea05711341bf5025a04a1b2c815502d96c22a92815c4f10ee61ef438850298db21d6c39b4d518bba15543728fb71aa22b9454a8b0115b229fc58285c7062e1b5c42a4d51a0223544801500d92c214026a8d019201a3edc6a89028a03b174c27584d09aa31b9480d901f0bba1b5e1d68bc5113e113c228889b109e183c3088ff5006e12ec38e8591200e37cc10486d68aab1ac41ee85551aa22bbc4e1900194763f4a6a8c6b107ba15542ee8fb7200235445728a9513a22b6453f8b050b8e085c80e4d519aa240664dd90189aa340446a89029a04a407a813c451089e2d02812c3172047171c42a502190b20e526a8cfb72006354480fc9bf146e3f4a6a8cd51201940763078611200e227a80dc9cf148e3f4a6a8c89f088e085c42783170bba406c7e980990136291c25383ad1aa1406e44f801d0c1e401c30850019f6e40044dd8ad9203328cc7e95001a00226fc51b8fd315c9405e06f88d91209235646a82f8a02b1d0c37c50138c360f144355001a0022a54808ca2313563f4a807c165166d40068008a7f201b269c805ca1f1fa54006800900b113e400a805cc4316093fe630d8ff8a0030c5c2e3900110a9402648188eaa00f071c7fa8037089e226c2c888ed11e6241448e90090c521b0c0b09006a0130c5c32b865311ce10341a68e1701420eac06f50018d9a40045828af7089a401655483bf1c31400636886cf042e0c5c2e385dd20064004314816102ca0f841a68e1700420e741d5886b01be186c47f89e1167940063278217200235241df886b0c363f4c44789a308164012800c44d2001401e1f081eb200b0eac70b500393ae293c7e95001935e289c7e94d838c2e360a7ffc037089e226c2c88ff7976214027fac09501221b1a7e9cff10cfe19f4747cb2d17ca22322aac555088e3f4c7478aad136227c45598a8515622abc32885c10d1a3fda7f7c6291fea18927ecc3c519693f0e36687ff15693a3e74785811fc23f647dc8fc3159e16fc8004fc38b821a3456b8a73137228c44fc8fc29fc32b443468adc9fb33ee47f08a731fb22b3a7f0c3170b7e1a347ff8ae49d4b28dc00b801512ed3a3e7528e8f158627045008a8d15a22b747efc3171fdd3a3e7ef8ac1157e2a1c2e3831710aa3a3c4574fdf9fbe2b5c53989b9146227e45678a89075a085c2e08fd09fbf16fc7f08a8b0c1e3f7c3084fe18b7e3f84800c9bd13fa28d453a8ae31f87085c1d68fd09d4b3a945618aef151a2b4456e8d7d0ca20c5c2df88550c4a3f0c3074ffb89be003c4ac4fc38ca2179c2ab85e901a612f450089c10b123fec36a8fc29ff71ffc5744fed8976160c2f485e701a615747f64ea59ff62b0455f85c708ce2a6c5b08a5907ae3a944354e8f8d9a3a3a7fdcffb14e62b3c7ec8a889ff716fc7fd8a8b15ca0c5c7ffcd7d10aa1b343ff8ade9ff716fc7f08a951afa3fec42a831d16b62a0a7fdc6cd0ffe2a3a7e9cfd31ff53f7e5d586510bd218942f380a1096e155c01b8fde9ffb0c5c42a4ffb9f6e227c55e4fd39f6e3f4c44f8acc9fa73edc7e9889f15b53fe61eb886a9fa73f4c44f8ae69fa73f4c44f8af09fa73f8444f8a968aab15544598fb71fa62ab44d889f115662a145588aaf0ca217047fbc5e71a8618a431284d901b6034c7fa4fc59f8a059a7fac60f0c223f740e0885502ce0c6446b89129fe706ec054818d02cd3f4e7db8fd3150e2a344d489e915162a2432885c10bce18a431284db09b205943078fdf8b123f7442a83231f853f7636686d11fb93f4e18b8fb71fa62b0c55f8acb1582171c4da89b7145e215436686cf0da23fc432786290c4a05947ef4ff19116223c21f8b2c9fa70c5c7db8fd3138228045688add1fdf19442e388550bce350c31284b501a6155c30785891fdb137c4a88e91167a1b542804feb889e3f327f4c44f1c8d3f5e4858df29fa70c5c7e985c11fd228744d289e50ca221542f386cd0de229e47eb8fd09fd33edc7f08fd89fcf2e0426885790aee222a7ebc39d1fad32960dd816102ca07ac652810e9fcb07ac7f1c8dd12393f8632885c1062e) (ReplayFast.packedGroup 6 0x96c80050d79f561b0286aca910fb22a3a869c88f111a1f4c5a55001a0022a52868c8f3163641b486890ad0bd1434606b80cd219f239c26a88d2a17f1b4436788d2a003288c4d58e8e9f7b1a5c6b14e338db642fa6a4c76f1089096e0b190011a9229fc582825b14ce38cc7de8b00a19b41b468090ad8b861714469505b8152044a7ded05b042e2bbc7de8c4315b13fae57e8bdb15ed3ef62268feb155138ce06c83ab13a2292450883170c420f747e8904920620d241a58aef0816082485990ad088e114422787d7113242ac7de8c7f0fbe078c57b8afd094e1b6418683070f6a38ca7f4c4511fd1096e53f825b075a323c58050cb8ee621a212dc62114fe04944e88a491422432470b89d1149240c450881252192431c22784512092425c34d88f311c242ac2268aa9077a111c18b840b218a2154251820105e2010c12d50c9a062412410490b3215a11442278899212d43162df8ad89a9340046a48162a177036c06988e711d62cf447282330086097a704c64f1c1135266a490baa17f1ef4389505d8c3a417285ec5bf15b542ee52789d71d1d41de19789949a93352483b506f8d2e29ca6a4d06f1a920eb452389cf1d1d41be6a483170c4241dc85f906f178641248188e170696102c06c90c5217642f48638451089e425c34b8bbd15a1425e84b81eb1f79431e18b834b01b2034c81890491786227444f869d0d36431c85588f31636238448b893911ce244483681eb02d21b241f585b103fa010c17c825aa18f0b3416882d504b60fac0b4891311ca010a862c31717861d548618fd1006200d412f50c3811e024c131506fa17e41ba85bc28d0f3141be18b906f069542d616682d504b941be85b8a45141a291c4e789cd216a41ba860c2d1168142fe18b86210046085c1048213209242ec85e90ad21662264228844f1f7a425c0f580d92156316463f86c10cc6417c47788f190aa17ac25a88f0a17b265c4ed8ce3140142ce44f869b0d3a2274824820900460c5c85982130412085c01183170cc641b482f88ef163621543f282d111e212d41f283450bd542ee4ce808d19c628e2859cb512166170c2f390b9896a2152859c8d911ae24546f98169216542de4e78a4719c62bb285ac84f0bc61bf43d08cdea1670b441f54c498422412418b8b5121620d1462450b18bd217b482a84db11cd42be4798b1b11ce41b426d85eca15b412444d889d0d3a1a6c22790ab91e637cc58d88e720da13545a888d69fa30c5c10b875520d23f425a8c5c516a113562e184d50bcd3f5e1bf8f1b1fae0442624c3e718920f92852c40b111d425e48b891911e641b4840cc590d8135266a4907707560e7c8408a271fb2286a840d07707560e7c84b9080a14312ec7ff5081911a222c21e9080a13f187452f509d80aa256426f5097a14239945965081969639964d78fd91345352683b90971cca352434b909f146626ec8554d49a13a42048528d49113d429683b909d0f423e148528da3215a3fc2852d09d113e111c7c2864f111242942df8d0121521294853c1e30d85429644f84471f0a42ac4d783bf214d42767e4888c9ccb081c10b9081111a222c21e88d1169600b44e187191cca1d6c4e587d9138d420684d90812155425e44d8697212e227459284471a92429484e50ad935e271c3b38bcea157428459650a5862e385c1a5840b01b2223c85290a987ae0efc52a509d911a222c21e909ca12f226c34b9077042e22745928d49212e2f3c8548773138542a66718ad0a14f2224852c4a3057a4272851c6db0e2d428633d8ce0a13f2234445843d11a242764dd8b4aa1371ef44e1509987ae3c1284bcaa1135e338a84ac821103e0bcc7d55077934e287c7475049862e103c06d8348a003058c83b900120922c12849c1d3094d41e600b80150079412683e8acb14fe2c048248aef20f21d0c3a78af7211f1b64844c4f1206541e65658a7f075a227c2278451113641ac3108a4914220c5c8469089068e0d24104908f0db6424458d8c7f0fbe2bdc83c8afca1232444498828f07d2028c0b4508f913e113c2288a49142206740c7819507d21b141478c5912622c6a844c89f089e1144205840f211142363eb85d11496274c103834b01921b6c503879f0f32151c3e0870f00d219dc3015089913e111c44d908918fe1f7c57b8afd21171b6483cc7b520f142264e88a491422188458d8b3f0db6421c38b87a10f6a25cc57e81e30b62129c1788826a10f13c456550858db61f0438b50838db241e63ac8712a0932c042e883ad1f0a2aa444d87d720d6274418b83dd042e1d5483f834b081e03248248af70dbe217419789df0a9e1e5c505879f0f420a6c37f824d09a61ce43a085190c0140068009078a09f1e942d8881ea017085c3668da30fca413a800d00b20020eb480d50818f7a28ea800d00b0cea223c205888b20fe1ef42e886751c92400283fc2171c2d41ee10b86fea01719d42e88e49201541de0b1907720f62c1283ec69715b141ee5658ad919822aa46edc3bf1bb525ce4e88a490d861b1c2af805512e619c283bc3dd20ee293c7418acca0ef41dc83c4c4985a23122740c88f11163a043235079936e28bc747cff10cf219ec747507787ba3a0c5198d4918853a0e33a888f11160b0c2e88e491d0641dc0d780691702192c05b8f86a0ef174433a90758c2e17fa839c6d30daa))))) (q (q (q (ReplayFast.packedGroup 6 0xc5c2078d18831b45440c6862122a2442c036c0d907561a6c34e8317006201b4859834a831b0eac824869d0d36113c01889cd141a03641d5831716a240c41a5820904b500c606c83ab062e41ac5e2834b041243440198031026101360b1804d14fe287450f89a713ca41bc44f889b08a2113c3eb88c914f61f7c3ec88f3031a29e2026c163009a227c44d8451089e1f5c85b8acb145e26dc51689f511922b1c3ef87d911e6063456250b79fea226c3eb889f089e11448a78b01139e291c50688c915f61f7c3ec88f315ea063648b86df062e1b0c0f5818b081e063459690b707d1453e44f844f08a20eb4835914d178a425c36186c1142207ac4648919141216c459f404d8d2e2afc0b1804d22a2453a026c04d22a3025404886c8a29f1a5c3108ad7219326e44fc90c7875a4324863404d809a1a5c56b914d875a41226edc8c91395013634b8ddb009a014c56b89f922970eb48754ddb889e1a5c34d869d15b226e44fc88c911e6376c56a503f9f5640fa6edcfab122e40fa26aca671192298a0b1c1631bb62a5c26a8a8b0d22195451089e9135221ec20a9144a293104c43c82a307c9451e228844f163544563d789faa0570c7481544d59bb6058c1ee8a9709aa2a1c51089e9135244fc44f889b1c6e114422787d7228a193c334914716362cfc20988790f421ebc3d59114a28f2a5c44d87d7113e111c439857f18b631fc3ef81e3151e2a4436f9147081621e43d08799056a11140d28c130d6e021414d51478dbe288c4d584a7060e0c348a0829b0f322e34796854f02e201fc07481b4a28b227c227845110f621dc3609001082615845a05115951a445454851438c3243ca89ec44d2275135653584d5152644f489d51419446005400b8992a27f1a5c544513d889a2a0c1df844f08a2111c3328a2113d226a443d88770816104c20a84a503c644f459f8b1b0d361b0a89ec7ad0f522a348888a9089ab199443d88772002102c209841509aa44ee6218a88a02740044799105122e158481f44d58f42199451089e913520f742238451089e2c6c59f84d50f5a1ea42b08565151a2a4436086c90bce1b6c44c81e3109e1714253830d060e0a6c3cc87ed151e1d3c81e87249bb7058c6ed90131f42375a809cddb02c644dc89983ab073e376c0b191292276436c54f901314b944ee89983ad02c6376c89c4ed38cca3b4a89ccfb11bad44ce6ed8163226644de86d8a74a26b1b6463e51339bb6058c89890db220326f451a91009f9f3fd480086c311e606547e75131a1b6437651a89bd21b944be56287d9158d276629c896900aa27640075129a1022b0486dc6551bad376e86d8ddb15022b34894839f075a0eac5558b03202629a2896c1c1015205a2894d0db1bb644a40b1512b89e21802894cacd1502447e2e8911ea24f071c0de8132a24b072c34a8b1aa2471b343a486faa243032483a511f9bae193c2088acd20fe2bc418b90faa2370b3c1474ddba1b6058c6ed911b223b41bc44f50c18822375c43c8669062e385c1f2889d055a430288dcb4321fa0e741d683ab113e1a5c885910710d5437e34b89b91462375c34e8411206219a4790831721be2374002891502d20f9a602cc05135943f63108dd70c9e43f444f86971372440286fc69b0d3a375c3349031167e437c58d5009a012037a88bca2d136a188456483ad22030c5c2088dd71e420f9c44f86690d3a43a26edd0db02c611348808a7114da445c6ed8a7ca23307dc14f828ea22f188448683af21c7113c228906f0822375c43c866911361e84790906f13ca269450e87d721c62cfc3d587af14f629dc88ac6db0f32281c3b78712a21f1644056c6150c1e02b4087490d93ca269450e844f08a20c5c208910f1bae3c8443c8e17069219a415680cb121a2cfc46e88e711de226c58d8915120e25fc3ef81690f620fa4108828ea21f27944d28a1d0822375c79088791c2e19a41569104a203436c0b18bc3221e440422683ab1bb63fe452a510197860eac8808abea22702842e58610a20b2cfc8828b1aa2031a5c2268a9b145a26d4880844f08a210446eb8f2110f219a48898b3f21c5444e3d787ab15862b1c888c76d179d443e0b190db17860eb456483ab21c94436109834ca1cb442c5228a0d139a113c2288621062e10441ee8e3721c6375c43c889b21ca193c33487d7167e0a8c3d783e915da05a47b7809f13b9442e34b8ad6a213082414751078c36296a882c69b20023164881c6691fca1b1a82dc91d03d53cbe010801f17be04c2486c44f089a114418b869b0d2e1aec4768b1b18a224544868b3f05460fa40b4905b1e5d44064fa8ff913c143fe27887189787375c3278bc321fb0c5c2088a2d20fe174451c90fb869243e606490f789e2180a5e1c3171786188486ecdd70cd23c842278451062e104470b903121d2082447790dd07d143ae227845121d543d601b80330c2943ce27885faa1e3385c81890ef84122cda876c5cb01521842875d031167e2c6c34d90e28403080412250e9862e40c41a488dd014624540b450e7a0622cfa871c91921c62c6a872c915121e23b448b869b21c731640f586c6a1c306f436150df913a0c5c20882d107c9437649b828ea1b742040b1486f8ef221ba61ac6a9186943662c8860ea19f1aa463f50818cca375a12dc25b20031a6c840425b91e6433c58d416382c6) (ReplayFast.packedGroup 6 0x3f3c7fa90eb104623b448e81eb146f1b1c2af86c29047226c2c88c5b03d6245c47c80ad1045096612c808f146e1ac2832c5630d81401e1268740946f19d41d6889f11360c5c4118a370b22316c30a812706920d2c205821711261edc65dc8f115d528de7fa86750ba20eb412d8bc520d6113c228831720ca13c436bc60301920d2426ac40b11e109661d68bc520d6226c3eb889f0eae1f7c3ec86b1216e3fd412d844f08a2451c7d58b3f0d82159c4138ff504b6451c59f844f08a23eac36085630ace41ec2a985d10cea392418b8dc317ca28dc12c80c909aa17fa12cc34b0412096436b8130946f23c456846d78202234c2e488550976183a26ac5d10cea32ec30142d1875a012c44f80310bba0c5c0b182d109aa06344118a370b8e215436b8bc50c1e184410b9006831b0eb485b8bc520d63fd40c644d582c6135451b85dd137e208a51bc8c915c126fe7fa889f08a2226c18b85c710aa183c36b86cf0e3a3ffa26ac3ad04b62f14835889b113e1d5c3ef90b71fea113c2288fab228e1b0459f864f0ca6158c2a98567137e28dc83d8be511e22b72168c3ad11361f5c44f831707ba174433a8c1309aa04948358bc504b60b4482f8603212e1d5c3ef87d9216e32ee2698ff5089e11447d591470d822cfc2b3850f0a4213c483d8cbb15d1425e047889f024a417c3018ff5075a096c5e2906b089e114444d8317104613c4832859118b6185409383490696102c10b88930f6e2baa832c077131641944648aeb20161f9a832c75511922baa82fc1a3016e03d226acff5075a42dc26a8bc520d6063644d87df113e113c228818c89ab0eb418b83dd09aa18641684fcf913e113c2288317081e01bc7e78348831b0634476806f207f247484b404b8d2e012c56b50258346180a036cbe51125012e83e869714e601b4018804b1f6e1a2c18b8675182605741f3840b11261a2c33a85d10c8a304c72486971466153c596817513d5023e4648a08809741ac1d7825b0d2e1a7434885dd02c611340258fb7075e096c5e2902480970ebc048804b011e454409a81330ce2032c4b888f90225409633a85d11c92226434b869b13f228cc8a388c9167e2b542a985b10eae2f94694881e9f9b23245524f0f889a346611c8fb485a3174433a8e490bfe304c06481a3016e06041a480791a3101b634b803115b201b40b18fb70d2e41bc51882d09a33102c596889285a31a5c4fc83ad00de2f14835868b0c9e304c0ae86b90d2e1a6c34e85dd062e346444e83eb05a22c6c4808931051e002410480df069534664118757218d208e4648ad480df0c5c787406d82c63edc34b8ad922a21a2c33a8c1302ba1a5c539869713f20eb45e2906b0d2e1a6c34e831700da22741f383eb0816103c168889311da247481f87b715a901b634b869b0d3a113c8a388ed123a24c418b88c915aa40fc2078e1722120fa2026c64f11e100c60b1804d00da227c228844f006228744f28a7514e2170432890248063227c2278451113601bc1d58031159626d451689f515922b04464906b158e1f7c12d9147167e3eac32986c0806341644118ae30cce198c018406f913e226c0378acb136a28b44fa8ac915820eb44648ac70fbe451c8358d190cae419268cc9f5145a26d40c6c89f089e114444d87df11da247418b90971f9e103c1a4406f913e01bc32886670cc626f44fe8a3522962b8a037c89f089e11440378ae3141a29147e6406f9fea453a036c6910d3a1a6c4de89fd146a29d45728ac115c601b4835914d031a113c8a388ed20da247446481eb15c23eac364404d862e058c0268d1900de29fc53888c914f6287453985bf1fd3226c3ec889f08a2428442a406f913e113c228889b0c9e3fa41d5806f159628bc4db89b5145a27d4564906b11922b1c3ab87df04b62c6c59f85530ace158c5f288f120f62b0a478c7bd112501be1d5889f089e114444d86670cc600c458089cd141a29144648afb0fbe42ca018c0d90756227c2278451062e41ac5e2834b1fea085c104803111de01bc63f905f11e13fa644f844f08a2226c18b8fe9159626d451689f515920eb44648ac70fbe23b448e906b212e3c3e2078f0ea12f07ac7d586c69fd3226c44f844f08a23e1418b8667212e2c044e68a0d148a232457d87df163641b4206821315ae16fc1a680d31fd21842850d0a10c1d425e44f844f08a20eb48358bc51fea425c85bd0f513f1346634b8a730d2e346485b8abea18f22648a3881f0ace2cfa85bc3ab0d76036485b808f026942de1d5869b0d3a18840368b01139a283485b889d11922bec3f090b3a1662c6a85bc06d141a27341d5869b228e42ce818906c9a331a5c55f869715ae28c434b869b0c420eb48358bc520da43244fc914680db1a6c34e8031089e01b20c6c3ad178a431a026c31702c601340c6889f08a2113c68c8a7f143a26944f28a7d14e20ebc06c88c914f641241a486c1081a3eaa68cc89f089e11441d58823159626d451689f5159241ac4648ac704b6435a411c3ab113e113c22888231602232481881251f593126104834a904745448008030831b188418b869d0d36063453f8a1d134a279453e8a71075e03642f6904906920d2c269840d040e232453d8823113a2f6c6248a7914ee1b7c83848238d361a742278899228e23cc7d58b3f1272159417b8822831b1a5c0c68abe84b7)) (q (ReplayFast.packedGroup 6 0xc5c7a786750ba2102c5f2834909e60324301425980622a0458183ad160a28544ea8317110a2bc410b834b019234ac573825915b515661d68317042e0d2c064855884b3032c18b85c70c1e215430886cf0da21b3412c4d2b8ba234aa442c03116062a041d68b05062e058c27891070816221c44283470692081c064871710ae180a883c03115022bfc58183ad20d62c1488389d5149a096c18b88f10c9e1b042d785b100aa25a456d85c70c1e215431284bb0a71441e5828f4f15cd4136843803116062a041d68317209a44065788217069603246958fb6a1fb1b3457c4d2b8cea15666958558a09b3d3c7db4b71840e2dc27a7c67511e130ce16582609787085c1a580c917862b9c31485bd20992f0e2e886750bfd2d0e4788af08407080c14749e18c3a283a4e9c7a9103d00c64e989e11786278488e89e10062058c46589d320de113453683bf1bae1134536844710e60f74327865514ea174453d89a711361f5c3ec8a790dbe21741978f4f1ea127864e9803102c627846199081168543d63b987129867232c619869721d7375c872c665157d437e516866522a130ce79084111bae21e43348665136a28b44fa8ac70f5630cc81350878ba23eda628c5c90c1d278601889d302c627847db86911196314484390e321ca0e7c86f50e5a152375c34b910713f228c434d869d0cd219ac44e84110fc21f6458d886d10f21eac3d190e5167d438e34b8ad4a10f1a5c88385d113f2421c6eb50b385ea1eac41050878d2e19ac518869b210e451a628c6910756437c6eb83ab0d2e1a6c33486bb18a228c44fc90b3228d27fe3278dd693c3274c4f089ff21b627f24ffd0e311361f7c44f89d313c20f746eb8f2113fe19a432a87ab137a28d481350e382c600c44e989e11196424686d8ae093c300c40b189d32122278286bc0951f5525fe4bf87b093c3232c7c2889b2152435c4f08a090fb231cc50250878c9e19a42ff89b90192421c59f50d79f0a42a446590d7113e226c3ef87d921c5439e7fa8dd90d8d43964e0875b1389438e22784510c2e38644e28a3d11e6283c8648ae8a1af435c53150dd909e1bea86bc61b1482272444f844f08a231cc5078af315d631fc47990c98822375c79088790cd21ebc47350918062274c0b188cb0c42226c7c2889f21922a9451289ed0fbe4242864c89b113e0eac79083bf219142461d58ba1041240c420883170692113c2288f212122451a864c6171c32283c86b8a092191435e79a87d915d143264e48a4115e62bac63f8da3228e1eb43d78b3e93a700c40b188c713a5431e1eb8c72a18313dc828c5bf0c1d274e83e88cb15fa227c7c2889b088e2aa482887d70fb22bdc36f8a4b13a61d9c39b87390a0a141c12689df216f41e4197811b072931ce30e8c72a1670eac12d90e6a14314d438885310aea425e2cb85baa10f0c5c206910c9edf185c8794f4f9ede153c7a782d185a21912828c3bf121b231c554403180622434843890d0062414489c508d8f6a1c42828c90d006229f482883ab2216439444f5051a0a2421e8408ac8a0a329f48289138a07f234c8a34bc3a10229c2486c90d00620eb483783af21c6227a486c031178644dc4f289a5143a1884486889f18961a7479090c0978700c4840903f1786436c88b8ac0978744a48408bc2a07f00c481f869120a2437488050518bba2f0c87e503f8bba227c5e191309fd31c5c503879c9fc7199c06d8d429f9f1b2c3924fad89ca1c5a78ec5d9065e21724b9c64f1cf60a74411c6c30d8206ec0f585b11fc509660938e791fb501b633a85d10c8a09642a3878500d915661d6907f0eaa41ec2058d28811f18a42ac862e809712ec2804031806217740b183dd0096226c3eb808f14fa2c044e689cf141a29147cd88c915f61f6457a8823123a2b8c56b85c7137e25ca5e2c5390c5d25ce44f889b0fbe451c480831712e61034109834d2226037a4dfc65702c218a24b9c451089e23b481f491d8dbe174433a825910ba0cbc48e8f4890470f747cd889b02c6232457d87d915ea291c4e78a7d0fae04940c6825915c60eac12d9031024a227c5068a4511362bec3ef9147139a113c59f86531f59096636f85d10cea2174322832f0a9e3d220c6c6b10dbe174433a885d065e3d242a7879f1416192c14d905f049a3d4c78e408f809600c42ee808f142229244e88a7f031a2b6441183ad1492284444f844f08a2226c7c2906b1f9e25cc0f5891711f2443c479418d811e29fc0b188cd009600c42ee818d04b22b944df8ad884b329fc1d6825b0bba41ac7c28aa913a22924508889f089e114444d831704b2292c4e987d70ba21b7c42e832f1e92153c32286771f310636358808f14fe0eb412d906b024a012c7c28aa902c623344e88a491422227c2278451113600c42ee8317031a096657b874f20a22bbc3da86db210e423438b418d8fae17444e986df1e0e217419789df0a9e3e5c82f864a811f012c44d87d71f0a00c418b816307ba023c50e8a6d119229ec3ec8a790dbe2f140c68a7304b229d25e2c6b10dbe174433a885d065e25ec48ecf950a9e1adc168c1d90c9509662e38fe8831b174433a8645182621742a780c312f5023e018804b02c60b4412c818d02c600c402582d104b2023a411c3ad113e113c2288fcf21d6194c36190011bb1023e44f808f075a113c2288f85178a) (q (ReplayFast.packedGroup 6 0x463c0e587450d9a1e8c8ab88df12c21bdc2c784af0d2e13fa8c8cb3f2311463e1698c68a31b21541bf837d0da603fc0818b1ea3170f2465051898b1e461e0e58b1aa30b0dfc1698380a307032c18d8348a223232c8884c278bfe18040d98c2697273ea45c94f9390b23e4a8c0c3ab1e6945fe00b803aa2fb1a9463f507f875a41fa8bdc029005a18128bcc4d30bf545de81391470ac642b42f551758b8218a28b9c30d109145c62e48854a2df1404309516d8ea229da8b5c1fb043945a615d8310a2cf1e8c40f51658ace25fe477897ea2c7197c3309026a2c33e14552515f8b7e29c28aecb1b217e21528adc40d0691456606485eaa2af02540498824a2ab113c8834c1f8fa2307a861d0c3042e28e28a9c6db229f00ac0169070a29b170418b80d302ca02ca8a5c0370066184a89fc8f322772384021513984c6097c16482f8a26f01544b7513589b61e9483d51318816129288fc18d1589447606c8e1ea22f03642f5510f85e21282100c163015a232c100510d8e464426427860e8403096454b913f0401441e3f0889ca2033ffc85b88e721cf19a43d48876a16f19ac844c41510f5080612c8a91015a080454b504d92aa23aa7ffc4131d6f1eac43c4201913e111c2268a83077e226c51189ab0fae1f6454786df0ece1ce439b824d0a0a141c85b803c815b01b44398259152e058c466913f0159043e3eb889c815b227c89f8a6b021e226c2278451152628844f489a9015a0ec45298e37228a193c33486650caa44145438a8b082618642e8887921e61ebc54640ad889a113c228880f144227a41008eb70fc623cc6f988e11272242c02180ad04c2097c15282f8815b1c840568a889d6f294c2268a83101e28844f48a8f1d6e1d8c3eb8a23135615fc36f87391f2209342828f4920f20cbc7374201944227a44d48e37228a19a43328a8704021f8c813841310f21e843d78a8d11ab1dbc36d8c7c840326a451089e91c6e451433487d7089e203c54787631d6e316c2c882010dbe1ce4544822f0c2a04ac12f82a511a93ade227845119f524764c687e684031f5c62d85910dbe1ce4544822f0c2a04ac130410f94d62a4c3a78a8f0eaa2a3436c8743144227a44d48e37228a19948448a8680db09640b18a95118e09645498a9500da2a1c5358a9702c608041d383b111922a4489f8a2113d2227c44d8451089e1f643ef8df312162a246b180ad021e002c7ff420184b22a4c54a806d150e29ac54b8163123a44ec4648a910eae44fc226844f08a228844f489a914d6226c3ec87df1d6e451c6f98a8d121624b454482010b7e02b483685e7095e3ffa48ec25915262a540368a87152e058c54a88c9152244fc48e50178daa08cc3924eb78fae1f640c68a8e923b29ac3ab8a2113d226a47c2889f1136114422787d70fb21f7c58d8df3151e24b40c68a8d04024344836820b0da21b0440986f884030bd43d3821504ba080437c418d8dbe1ef43ae8f3680db09640b188c915222a5c036818d227e2a5c51089e913560f747c2889f11362a0c228844f0fae1f643ef8a8f123a1b0c5458dd91512171c4df418d84b201b40b18a9314d63adc546875511922a442ee8a97144227a44d489ab07ba41347c2889f11362a0c228844f0fae1f643ef8b1b151e247480b89531516157c4098657031901b612c8163152629ac75b8a8d0eaa232454885dd144227a44d48a97024a01b489f9001113e226c36086c3228e16c440981e912a606368738b3e80db096454b913f04b2058c5498a6b1d6e2a343aa88c91522177454b8a2113d2288c4d489ab07ba3e1444f889b1506114422787d70fb21f7c58d8a8f12a606340368a8b0cae194c59f87a721cf0854746501784b227a454b904d202d3ade12c8a971d6e058a843c64720ef417c301504d84b244fc54b5017913e226c3638451089e1f7c0cc90e69d6f2a2434b889b11922a443ec8a8f1b4b1ef4669c75d226909660b18031150209642088da51606232c57f8cd31d6e2bc2669ca811b4a2c0c66983ab14d20e744f04fd1a0ee2172669ca8119a63cd45784f4f8ba23dba669ccd321022b32669ca811b4a2c0c5d0820708220c5c1a480c90c2e1dcc2788cd30e2936966eb83ad21022b3488f8fa084b300c40b18b05118e09622acc8e511d509660188a81149a28544ea8b03075a096456685591fa22bc2695c6c1037e1b222acc031160a058c4648031160a09645408b03159a4534835831702c61564327888315022bfc3ab86e5149a275436d90bd10aa179c25a84d30e2e281c3cc87d7213a2f0e2d88565103d15665828a810f7a0eb452789d7062e15624b9c5c10bcd22162a386d78f3a1e5c173829a8ab31b6c478840b17ca0d1c10384ef0e2d09660188b0502c623240188b0515022c0c1d6831704b2421c88080311606058c2ac8887209915660188a81075a13c484383170dad09660188b0315020eb457f8757160a177450a89d5062e0964534888515e2085c83f834b081e03246958ae712e615643278619178636940b286cf0da2405a4b9c5dd142a27542de885515b61b3c3689113202d22160188a8115fe22145738f4f13ae293c52689d515b6171c4df89730c213d3e0188a81110a0eb4835803115ce2a0456d8aff149a28544ea83170b8e26fc42a86110c1e12ec411865311e2102c1a4911321e122161d68a4f13ae) (ReplayFast.packedGroup 6 0xc4c916897b0eaa2612916c39d133a265c009801d00220f1c1e989931322465c06c88e70696084482a922b90aa48a637885ea930b067c3368313133a007491389ab06520c9c4d989af08263e142268b25167e164c7da8f1b130a08e43f35227a0f6085c912c5e50695488e1a88cb0a443215437685e6a43f0d2c90ec6f50bd948362d981e90d9144ce42c802d0026004401587170f421f1c43b89de9cdb39b44e14351802600440b1920d13be1edc0098011112e0e744468e8b06a246fc4d98993077644ca906c64f10b200b4015887710f61e84157871713861eb4908921d241a226a90ec64f133a265c00e889905ae1b0c8008e37243706f45a05211913e4836009801123fb1a5c4f541638026004441489dd10b621644ce802d0052007401591fd132648344f386030c9e486c4eb921102c6277c43b887b1bae1e84157840b083225e438b832d138626bc3d683a3167e487422383f91b66227290ec64f133a265c009801109460bc4187897b042e400478c825d046a2c6a0b1c013002247f490689e72436275c016802910b6180c3279207113e1b0c22381e309521294187842b02c626ca90dd1fd24273db461c520da3fa48344eb92131eda22c445987fd0ff620b4761808a9edb11842338f6ca42748344eb85dd243601740308d3f111646fc909846716b622c43fe86830d5e022a90dd21d10b200b40158717138648344eb8011002647f44c9882913ba017c02e921b075a0e8c4d389e3061e0cb423384450945486e1898347042e486a90ed20d13ae004400991fd1326102c44689df082225e42308e6b116222cc25287fb03a6022a906c013002220a44ee91fd132648341d6921b934e48663be920ea41b48643be8011002647f44c9831310b200b4015897b2436102c1a382172419486e008801323fa264c908921912f6486c2518447112e0c4c8998979065a26bc1be82390ec6271a90dc31310b2265c016801d00560bc441a87171386085c1a5826301b2034c8338855217e238c02152198022004c8fe899324220c4c42c8e6d1386483c4bd8217068e0d2c20580d913464864178825d045e004c008897b112e264c42c913312f20cb44d78239179a271a90cc0130022483c4bd889723fa264c1898859094612ac22381ef226625e4196845d135e022c127837d0472271c3fb8738a41f009c015920ea423004c008882913ba2164013802b0e8639b44e187552421485e3aa82170df148560ef81d90809484e02e806116f61ab4341520983b60542903c85b005a00a400980110c0619d43488976a3fb47f44eb92070026004419389af1e96102c19489b3087648244ef5211934e483e187828aa41b270c905c7b50e2d4826009801110b621ec742864f02ba392432389b70cb625da903c32913660c9c4d7868b1f0948166b189baa40311a445851fd97e226ec8fe8327135e3d2c014802700223ddc90092031346054424088b10ffa1fec04552038026004441489dd0626041c1d4837ea4031a2c4dd8013002200a401386af03a625dc0a885c723ff2d844c851fd864e26bc19489b3088e113461c89d6a3f71b3c3688b3ca3f32d6c4eb51f7847209728fac7a3173547ce3ec8820a3bb477400d51f18ece271a8f7c73723db1cf4401824ea3d722cc4eb51dda31e263a5e5c77f179d20a6009801123ba277c4148be1105226ec008801323ba277c30b8bcb138e479e3b391e5918e21a25e5c9b710b247944e186cd1795476e3bc8868905326ec414885b23b6479a8f4c02d004e018484bc531212e14d28f3c9b70b7e193c009801107ae26441e58d0113252f2e2df8bcaa3cb00ac372909b21e9478e30e8152a3c3111c6b451df900a022a8eec82910b6017403088730d12476e30b8e66996f1184721482990b6004c0088e49136e20a44ef8cb70022004c1938993065a42044d951d98cca21ea8ebc7a3003547565a882190422474e06d91d189b6473e26c8b36996f216c72489b70022004c41489df0cca2164016802b196e232c00d8877239b1e843d191cb8e2e270a65bc85b1c9226dc00880131052277c3328d71135e26ec01480270022472c1998cb713ae118445988b10d163ddc2d391c113460f5c0a884a303de0b8404551cb87963d2a65bc9bb0d2e26bc8e08cb7134547062df8b60905320a446391c090530044009832713260cb44d9882913ae231c5e7877f006147264008f92a38b167c32551c38052009c0f7811902a120a645c888b23862d6c1df8467179e2f0445888290b4e47148e381190282022c17084a8a38f00a4013839902a20bac0f7808aa38b0efc02f805d00223de47ce839909521dfc1758310a38722e48e0c88f237f004421d842b066546f640388b0a3771ffc4e351b987a232d27edc8550c26184418d8319095e163c7ed51b78f821efc03451b584721b4c1c0810b11ad46ce0788364a363132c2cb850aa35f13ec27e8b1ca35b11042218068973b2234445844108862e7265fc88d11161c4c0d98cbea35705dc32551a98982142a8d3c6951f4d469620182b50811468e1118712a3431b2c42b91790ded467e37c919d90a20d1a8cdc55709b9466611187c10f7e0d8c1b381af00d12cd61088b3499a31b7c6685197882e1ebc43c51958da20c6442a518f8d9a1d143ec918f0e45464e1dc8392a32300dc8c8518f8fb2226c2c78037113a)))) (q (q (ReplayFast.packedGroup 6 0xe1e0098011130a216c229844d08aa25e419489931e96279c73392070c3226ec4c8838716c13d2e00980111d9226140b1801b10b226744cb802d005648d43ef8b1b11e6484c1c6c01300220e340b1801b062626744cb801d1e9642fc3d387a510aa239c85680db04220d2a91ad2350c9e004c0088ec91cda058c00d831310b226744cb802d003a00ac91e8717138640048278b1b11e63d2c3d3921f01b6239a91ec0130022226c91a898506da46fc7368163003626744cb87a11106207c2c28b1b1e962ef44e15235930a0db48df80130022058c00d885b133a265c7248893136e1e8491a8f4b163648ee3ef869b113548d691d89849e970e347368313132e007491e4351930a2164345835113ae3d2c91a8883226648fe6cd8796a46b26141b68013002246fc345816300360d444eb838d1cda0c4c42d899d132e007472489b7112623c43d089c3246a114c226845512f20ca44c9889b0fbe2c6c91ed0bf10aa1be410890aca46b1a2c1a8889f13ad3d2e345835113ae227c0098011130a058c00d835113ae3d2c3de89c30f420e347368313133a265c00e8453089a11544bc8329132648d43ef8b1b1be642fc42a86f90dee12cc10888d6a46b0d4460a89d69e970db44c291bf11190d461a887a11e9545de1f9829aa267004c03091329e970db47a5515b82a2268a899c59f0c6615427a5c985237e2d62764c36d130a004c008882913ba0e741d189ab237e3d2a1a8c36d22663b2445689851eda46fc1a88f4a9d9344cc00980110d160db44c28e6d02c6006c45887d710420bc48df915b111e078c764515b930a46fc2535133917a2616009801113be48d44c28876871b004c008913313c60c9c196899313660e344ef89851bad0e3600980112266278c193838d117a2d6c7b6868b116226ec2d385cb0c2203f408089a3077a471a1c6c011002644cc4f1838d02c6006c1938993065a26cc0048313133a265c00e89d7006248f44c78bdb0fb2226c34d9207136e034c5a8904922b645da91ec011002644cc4f183bb2473009c015824b0ed60a1a8a6c80b011534462088878871f34444bb438d933e017402f80610022004c89989e3065a0e7441489dd064e264c1d789a323862c241d689a710b600a4013802b229a054407e838f071a26ec14085cb0c220c0c345868d0d2e022c4bb89d70c9a168445b514da29a0e7400980112266278c41489dd064e264c1d789a323860eb44d3814123d6022c91c861913cd48e64cf805d00be018400880132266278c196839d105227741938993075e268c8e18b0910b62d44327865112ee471432351eb848e118c1cc514d933e017402f80610022004c89989e3065a0e7441489dd064e264c1d789a323862c244d9831310b600b401480270c02055c4db80fd1376171406980b3229a350c87689770c9e3442899c013002220a44ee836d22660e741d189ab1e96102c8df89df246a21e2899c013002244cc8f55213a0e2270a8f5c31324260dfc22389bb0b961844345869723d539b6009801102c6006c41489dd10b21d0c3a88e6ca42748fc4db921313ae48e400980110cca48f291cc0130022484c91c89d6a47f004c008921313ae216c01680290c06193c91cd239247b22f44ef523990ee48d6009801102c6006c42c91cd805a00ac8e65213912e0db40b18013002220a44ee88cd237e484c1ce83a31e9626aa909c829112e058c46680130022216c0168029246a279c30192070cea25dc2e792130c2226ea91ac013002220a41b6889702c623348df85c5247217ac2f48651246a25da91dc8f1138548e606980cd1356268c91bc3c91e9548d60b1836d112e20a446691bf0c9e224c2e2801300220c4c42d85e5242602cc1bf815d088e1134325897924371e34202521380260044899c10b13d5058e009801102c644cc46489dea267261490989d7062626744cb801d10f621dc899840b055e270c3d6900124361a7491a89b3082242dc4d58b3f204e2c6c1938f4b113a26bc1ce8f1aa46b484c4eb898510ee21ec157913313861eb490d869d2002004c008882913ba0c4c4ce8997003a0ca41968993135e0e8c790922f967e48b658d922388a63c6c44e521ba002226c44f899d132e007444c82d71c6e486c36152139186058a901c54d011542c614c8798930b216c2f1c0130022193c3328e4913cd0e1e42d802d0052004c00885c70b7e25dc4f386750c050d4600980111162111c1c38f6d135e0f244c892031375058e009801106a2275c0b185e3064e0f244d789910fde22c4223920313d5178e1a8921313ad0d460b1839d101e004c008831310b621644ce8997005a007401583511c9226dc91189df245e1c5c4e185e3134e0f1c1e989931322465c06c8f13069648b4108866d2161178e4e18013002220a44ee839d06261d542f18855246648d44c28878a46b19bc33686d10d9e0e74189899d132e007443a87af0dde1bb447383470bd62cf44d580cd0792268a919d22110ed178e0098011105227743aa8313133a265c00e923510ee21ec3d787ad24661bd42f1834b13560ca419389b3135e105422690b104623ed2919c84f133a265c00e85ed0df6066c9195235909e26744cb801d0cda19bc2ef86f70df61ebc919c20b1a4948c62ef8854a45f203c91787b5138548be0098011105227744ef839d0f4221e443b819f0cda) (ReplayFast.packedGroup 6 0x3e8c16c86670cc63dda16ccf190556400416c88e1127e41fc0f48420a0ff011409a42d9933a265c00e905511e607d40fb8453187e3c6c16c4fa381b2267400e8d010bd6067c2b18f77884223744a0426f802600441e98fa3003607044eb887d085626bc1d1831500da267402e8029004e00740158f7702a2055c0f7907f09160c0c24f840301162ef40c1857f0a9a270c3a8826f050e1dac4c786cd0fb231a43918619136e26ec34b84fb16f2358a137c2f1005a009c13782530dbe20043cb87a1104e16ac283852ea0ff21f421589af00da009c0158281051608bc1be844708020b8c3b582529f4721f4215802700560c3c9078ccf05021d9422e8252999f23246674f7790fa10ac4d783a3062a01b400880fd06fe111c20181d50245378630e85da90fb26bc0e089d71366113490845e3889a0c745b245db8052009c00883d702b6055c0f78122890f18744d1438f8cda21da1a8c013002219942f185d113cd0706036805f0052004c008802b06a207041c789df090e1184234846b0536022c2ed89ab06ce11f41b445db8022004c3568f590b3e26cc208887d0f35121e0088013071e277c0e0806d00ba121c6f0899320fe25e42ed8fa31eb217be6b884028bb707040088013071e277c4d784871186006c6f0899320fe25e42ed85bd0d1601b401480270c7e26ec7bb840316c21264249915a8bb701b42f18caf1b82270a243c35111610e3e4d78351038226ec0088f77117a1a2c009838f0b7a22c4234846b01161ab42ed91ff0052009c674888f0bde055c243815299d300a4013848108fa05421c7c9af03820d4400880131052264c18a88bd00da217445886cb08d211ac04586ad1376408c4bb41c186a226bc4578011002633a44c988c113ba0e3c0e088b6a1c31a6487050e9821a184283fc013002242046eb89e70c9e3d646afc5d11c9107060098011117a277c18a899d004e0074015844708c21224246837d06fe26cc11784111bae42dc14083e70cd219544bd81c121d133a6036802900560d9c1b48de108fa22d21a8c9af1abe0d4467489ab08d626ec83f88b30d1601b40148013002200ac1b383c923fd41fe6f089aa9cdb23744a0841a9bc301b4014802b06ce124c1b44ce9802600444f58013002226bc6af83511cda27740428027005637843a18ce913961fd44c782530e9e269c187828499d31d0c016802b0ea21d2c6744e6799ce271a6f0c3151cce378483f51338d5e22ca83fc06d10ba1b2c42a4de1936e11ac036805d0026018400885db0d5e22cc45e89df0d1242044bc817d1bc21922733c013002239b40db8029004e399c2e889770d1a2d8430889a301fa07bc7b6c61902a5399e3eb8e6723763bb49038013002227741d18315133a265c00e810716c246141c086130d2a08e48d788f301962384098c045026139b6235801300222304459868b03ba074c4dd91ff0052009c8f1438d80da00a4015838c86a326bc3eb8d5f036e0d442de846b010a01b400980111166230c00d87ff131e094c7368caf13850d4600980110d5e0d42736c74510a6213c4cb8013003a004445e88c113be27743d18d8d134e39b44c983a31b82207c3359197104230fc86b4e6d80da00a4013802b078e0d8424b82809abf201c8ef498588561002414c06d005200ac21d8368871f01b41ce83a30d6a26aa1c6c3cb06cd0d464bb85c71375058e212840080db0e343278013002220a44ee835113c60c9c4c9832d136626140b1885900be00b4015806d117a2d6c7b691bf0d161b0c0f1838f12f6267c253840b111241fc8e5499f85c20c421c7c38d0c9e0044009835113c626140368b5b0d161b0c0f19133064e3db445e832d10b2017c1dd84a5095222241818d5e80db0044009806d13ae47f444d406d8fae004c008835113c60c9c19689b3130a21cc0b1801b10b246fc4eb8e6d00d90e36008801306a2278c193899302c6006c41489dd10b20e341d689a7133e46fc4eb838f1cdb1f644e38b098ed6319a1c7c01100260d444f18327071a267c8df89d7182a0e3a4cfce6d13460e341ce801100260d444f191c3064e264c41489dd075a269c42d8e49136e1f5c1c7868b0b4e453c8f5808a871f267c02e805f00c20044009835113c60cb473689a3073a470c584898510b62d6c32389d71bfa25da1c6ce6d1346216c72489b70022004c1a889e3064e26141c689d7071e453c90283bd16b63db42d391c6a40b0044009835113c60c9c8dfc985117a3db4458514f81fa48121c7c38d13ae0044009835113c626143458b5a871b39b44d1885b1c9226dc009801106a2278c193832d1366267c02f805d00c2225c10083c123862c241c68dfd071e226a1c6c01100260d444f1832d13663c5c0b1801b22aa0c9c4c987df071a453c4e14e6d90b639244db8013002220a44ee835113c60c9c4c9832d1366261418983af01b2096c1a5834908160aac449888f117a275c7368f1788a23c5a736c01100260d444f1832d1366058c00d91550f420c9c4c989851cda265c00e90d7103e1f7c1c6909a9d930ebc67e43878b8217a21a8c013002227ac1a8898506da46fc1898ec9070e0dfc08389a3246e484c62189d6a427261445e8f6d1165481e30c89a2a29f261442c914e9e9715742af8d4e9c53067c0cd8d42870f0d444c28447070e38a44eb438d933a265c58d88f30719)) (q (ReplayFast.packedGroup 6 0x44009839d19d2273c35a8993038201b473289d708ce23041ca920b13220eac4d3926303ba22ca905c1c1073a01b423383931182470c93188b1229b4534905526383820e7403684670726230412388b3116249862d3808aa13719946a74e659cca0044009839d19d2273c35a89930382116c4d9909b2102277a84dc8970022004c1ce86b51326231c434877f04b139960088013073a33a44e786b5132607041b6926112f60eac4d1909b13be231c732509b86a2426c4e15261838233a44e7839d00da0d444e1801300223a1c3bf898f24c2006c8c791e513bd49861ce920ea4bf230443446b580da1ad2674cce9073a0044009802b00da00a41b08993075a269c1a889c3038226744cb801d24b63a1c92f898f10a2214c18d8319066e0ce43a38b9b0df617a42b384d90cca199c46b89df11d6333c3d3801aa4b707040098011088e119c4eb9259988627aa674d25913460e74009801124b6264c1d689a724ae277c21589b3062e497c0e08027005611fc67483910501497e1a889c3038201b400980111d0e263c36689bb24bb16fc42a4c39918630e292dc40b0026004441491d913bd49661ce806d0052004c008802b075e26ac414836113be495e20591d8a4ab16fc30952538da61b5446b52518c8a493e2d38796a423201435688b6a40f06f40df889ea39b1ffc3a04fcf84a20bac9084e8b916e20bc4594e49877a04721c6c2e904a10d46008801306a2273c1c681c100da01848e689d71d16006c72487430eea1d6c4c787d9040225e41df845b072608bc128808905d60b8c7e78caf0f3e10243218550a39b481c1a889cf005a00ac8e690a2a4170bac12851cd9c921d6c90581c100da0044380885d239a0e4c1cd83c510c649367bc88b2a39b004c030825101120bac17188b7239a1e7a905c1c107863ae64608eb8a40f119c0e051cd8c7a15421a8c351138e00ac0169206a3970c6c42a515384a20e6a1a8c35113963a2e36d920a9ccf230c92743518db60d44009801124a6264c016802b0e2e1e84688924c86a3399c009801112f23a2c8a9835113bd3a2e00980110f4247344ef88bd1d15399e0098011239625ec9298e6703820db44ce8997005a00ac4eb87d904022f6c44d81cb24aa494422b881f129a1e8403b87170b1e1b2c3915255802600448e5897b1cce00b401582d305e61c944108ed98d963b62929c1c100da00a401583b306cd49460e0836d133a265c44e8c591136072c656435186a221da927c46711613926016802b1c9149368a989dea0e31b6c838524b864249262e28854a48f1b242c285b2a41700b4015920aa48b10c41b451cd8f46473436d89c2a487196c43d52418b82196c2f4523d8dbe1cea91bcc4b1fad48d6475922f924a0872909c58f0e454536404914ca4230b8c3cc50ef853211cc2044fbf842643ba6f0c6cf11ad26be366898e8bb71da4436448785321022137c68d16c1070600880131bc2277c13789cf0382275c4d784870bb626447df89ba890f004400989eb090e3efe34b80130022041c8f489e7238e3efc4bb4de18022004c13789cf1bc2279c439861723e30174016802900c218048bd85d10d0d378600880131bc226444d781c113ae27ac8f4c697238137861378de1139d426e1eb801300221874437801b23d2463c8f8486f919621ba809c7a3173f199443b487d81b22e7a137c87d00da00a4015826f135610941b442d9849e1ce2137c9af0382275c43e8013002209bc4bd82d91386404c84d89de9bab102c6ea509b805a00ac84d89c7240f1d74673509b8746399c18a899d005a004c00e8011005608e41be84530db61c5c3d087b510ee21e400d8419082e1f6440f889b0e52157c8c84e67805a00ac3a1874f1ccd404e009801112f60b644e1909b005a00ac85142d987ba004c00882d913be10ac809893f042e1d541d1831506960d1c0cd842100a60a9c1578263242e41ec367895111c2010c06c84dca027004400989df042e0e8c18a899d132e00741a583470392404c90b884f0da21b3c59e80a301a602844f39185238e23cc4bb86911136163431750138336004400989df133a00743d082af0842250c47787a51396232444642d9842e1d541d1831507ba267400e919706960d1c20c920511ce23ac48789550392404c06c80cb02ce0b6442786fb096613720e4c45506fe072444f52058f5a41ec8fec56310ed404e10b875523fa404a8ffc0a302cd404e1d19197003a0c541a38419133a21dc3d688eb12060d2c4cb91ff01be02848c29012a3ff419c91051fd8746085c18a8755068e10641a59197133a265c00e8875242e41ec36886cf0ac62cf4050918522090b6618a8997003a21548ca86cf167a03fc06580b284df09bc1a882d89d6f105c75b51e388aa477e081837e86a3004c00883511eb13b5676a838085b309bc0e089d7135e477c1d18315133a265c00e887b10ee3c8478c9001082e1e8416c89c30f5a48ba8efc0130022006c6e089c3239700b401587771c931b6c38a42d9805a00ac3b8871884df09544d7887d0382275c009801113be09bc16c89909ac323246b042d98022004c4ef83dd05b2279c72491c712ee1a445b089eaa38f00b401491bf8cea46ee2e88602a2b71a4444f8629088e05742014e49802600442de8e490cea25dc2e389ea85b30e8c18a899d003a036467e834b0556) (q (ReplayFast.packedGroup 6 0x4c008802703820efc4ee835113860eec4bd8755042e017c4e3899d132e007479a897908b626cc37c86d10d9e481459b49b38022004c1a889c31e6a25e4205806d0f4221d43d189cb080610043f686df02ba0a643cb85370c5a25dc0be92028117102c4d380130022009c0e083bf13ba0d444e183bb12f61d5410b805f138e01b44ce801d10a2214c18b86f90df625e43d0856508b6018443a87a30832272c201840111ce1fb436f815d05324994258862d1f2225dc283817d01150186009801100da277c030888d12ee224c45e864f22b6275a414c3511386009c4d381c10026004406c83bf077627744bd8755042e0d2c1a7885110a60c5c37c85e9055e21d47d146b58b8e1a3430745ef9e4614b202fc0130022017c4f54061802600444ef91c7136e03641a5834f10a60c5c7d1405f86a2270c0098011004e07041df89dd0d9a0ecc4c989a7077625ec90b82170e8e0ef44c8805f13ae17bc03089768bdf070423383511386004c00885ef0d5e2d6c45989df1186475a2f7c1c108ce004c008897b06a2270c366806d023a0e6c117914d0e4a097445888151186272a030c1c108ce0d444e186cd0b8e465442a831b0d1a1844082871b038201b44ce8997003a184430780fd235e0e6c163825080bf0d444e180130022009c0e083b313260ef44c8899d132e00742f7889f11360b5c02f89770b8e47c48ca860f020a04048d7405f86a2270c0098011004e07041df89dd0766264c1de8991077625ec10b86cd134e485c86785ef224615944ce801d00be018408292070c2a358c09784fb0d53137406a904c8bdf004c008802703820efc1d989a707760ef44c886a90d421aac4bb805f86a2270c009801113ba1b344c9897b242e085c3a381c106da26744cb802900c2017c392889d046e32b202fc7d900bd01861a889c3002600441579197069e277c06c8d5e80bf26744cb87e5163625141a889c3042e448c2b2801d20161ecc016c41901aa0d3a014c8970401009e0e0806d0026004401489d708ce0e541c9805f0d6a27742f78027116222cc0ee914c804f08bc0e0846706a2270c01680270026018400888c31052263c1288e73011213dc4d94829838200b40138061049a20a445b8735101226ce2dd852e905303f40098011105117be0e0802913ae119c009801100be1ad4036839501fa0e4c1a885ef11861e04126872f116e20a60ee808b0d5a26ec73289768bdf070401489d708ce017c35a806d072620a44e587630bdd20a60e0806d08ce0e4c1a8880f0f021cbc45846b5838201b423383931182497c3b385ef84a20d8617588b080bf01b40e0802913ae119c1ca801100be273c4608ee72499017e1a889c30026004403681c10052275c2338e87131e486400d87450d9a0e4c11783950bde21cc73984f70e4a1f5c1a889c30e8e0704123805f005a009c00980610022203c8a787d513ce22dc0ee808b247214b430c8f7880530d444e185ef00260044014920f0efa1dac8ee402ba31e006a014c5ef06a2270c00980110d6a006c3d1918f138e00a44e78e19173e26da014c013002225ec1a889c30d6a006c3a985ef0f46269c036899d005200740158dc110f2102c0cf83611326465c902921720f6015442886cf12b2489c26e46b5802600444bd880f0bde269c0e0806d0026004435a897908b630b41c980fd045e20a44ee91c31366264a8e1c06d005200ac212836093670d444e18755133a007410b9205232e3c8412e88ef127a0be416682cb113920a64378617136e3ef44dd46b58bde0d444e189a71e6a1ad44d545ef802600444ef882924b6275c2f791c313660804907c351138607040138013002200ac143920f049608bc930801aa387004c00883511386496c4eb91c3038201b402f845b13de10ac200839305c608bc75e84a509422324188801b04964986634898e8bdf496c4eb8011002620a40e091c30bde4984223845b136608043be876b00362f6c4c7526180220704036811d072917be92d89d70022004c4148993038201b4232839501fa07544dd85ef1f7a26da92dc1c100da119c5ad926103ba0e528e1c1c12386496c930c1c100da119c5ad88bd072622c41759260a4b7004400981c100da275c92d839501fa26ec8f88fbd12ee357e8e389e693ff1294250883f119917be008801323e225dc8e389df038201b44ff8d5f12f2193c22d85ee93ff004c00891f112ee471c6af89ff13bd47c62e391f0a4cf0e4c1cb8465023942968528348a4cb265c00e831b06322cf2931c0110026277c2058421111a22f410052398382017c04485990b2a22dc3cd84710535482e2d5852ea3e31a84308514f86a2270c366822f0e4a31a43eb89d7116e1a2c8a7517b90a63402744c6a1113d39962e38ce98d1a18424d3c013002233a44f38e6513ba0e7435a8993075e268c30c83511386004c0088ce913ce39944ee920b131e1d1c1ce86b513260eb44d386cd004e00ac1d789a323e248e4140822f0e4e13dc016802902b645ec0f1864f1d121b2291cc029004e127c6ee520b873a004c0088ce913ce39944ee86b513260eb44d39239038147c6009801119d2279c73289dd073a1ad44c983af13461864008801319d2279c73289dd073a1ad44c983af13460704014802702b645ec0f189bb0c9e1b0c345869719b2275a732c61703822f0446391f099d3) (ReplayFast.packedGroup 6 0x39c28dbc40b088e026c04b842b08fa119c5158a271cc6385c1be8207042e08bc1408a1e98a312bc6284b9d80f601e403e85bd0ba2183c3468ea4802300445ce4b9380222e4a8d6c011235945fe008917e983f004460f5199802246da795c0111e553f4e0088fd2a1a700448cc4cbf802232fa613c011184d3a060088e80a0f300448694e8f80223a3a66fc01119bd413600890789fe300447f8455580221552040c01101013dfe0088f7e9f3300447cc4f0780223c1a03fc01100fd00ee008803a9ea300447a840838022020a01ec011007900fe008803e9e9300447a44b9780222e5a73dc0111cf51f2e00887ca968b00445a24f2d80223cb2738c0111ce131e60088c788f9b00443e64ce38022338a5f2c01117c933960088ce4969700445a54b9180222e425a7c011169d01a60088068965b00445964b4980222d22825c1b3034e10127c6d1d51a853c8e42a88771e4212cc3348665191526be00891dd131200f401f88591f1a1cf44c792190c2e27743a38f230f4200e482589af0a5e15d49074f8da432185c00892191f1a3c8c42d8975209a223c2908603035e2cb2826c01113ba47744c48f231066006c82688bd1efd48660088f2312ea2cb40088f2310b63e342fd857923ba134c2ff89890f4200fc01c80f3035e264c447920f0a661d0c37b907b0d9a25ec3b5898ea41f00447918083106e16ea8eec7bd1e454136008904d10b627ac7c68f230f4225d48ee85c712ee191c59681a30c0626bc2ff52038d42226a8fcc61901e94776008885b007e41347c68f230f42216401e89cf132647742fd84d30dee41ec366897b131e1dac39e51dd802225d47918b2d0316273c4c987c310b600fc4f5904d101e3e343d083130072020c0178965129e18644c885bb075e26bc301852f0192068c4cb808b0696191c10b821912ee25ec3468e650ed6183c080898f09f646bc59e87dd2387413c47349af8022216401e803f09a6148437b873d135d412e00889751fa53e360088f2312ea412a791c9eb00223c8c00d91c3010619f42dd867512ee25d473d829d0c9e00ec01f8039005e25944a785c70d1a3e3473286c30d82078c0dd91871eda26440f48b611f56278c1968b5b12f245544ca51c39116470c44951c78ad615428bbc2b522ed41360088859007a00fc3a1874b2099470e008843b0906124c2158f509e4700444ba87cc93af004401e803b13ae3c8c1938396a30f06c434185f90bea14b28a7c7d716493e8e159829a9abf00446af4f239e4622f44f189951f4625e466089eaa09b1cf44c74fa393ae3c8c45e899508760ca46508365002201fc4ba89cf112606c47d1844724b13e8e0088329185e10040c182b31695275e79188bd132a3e8c00d843b07920ecc24489e313ae25e4826914d939e224a826c011065230bc03f8975209a069c0c1840116960acc1b449d7802200f401f89d6a09b004403f81b101ee19d44bb81830d2230bc7c289789fb706a42534fa391923c8e21d89cf11193c360d681f29bb710ec4648bbc9b630e8c6d84cef8b0a461a4e7c01119de1ef44ba8b2d08861f0c3e287b7007e00e404189cf0cfe06c427a85bb06ca0da4114827b0a5d273e0088975165a110c3d087bd0f8a1edc4e7801a99df00444ba8b2d08861edc00d87bd0f8a1e841948cef139f223c45e89ce9abf1f5c3ec8f49131d33be00883130f7a26244ba8b2d0f8a020404188830cfe2d2c4f3897719de17047c987d71bfa21544ca86cd0ffe263a59ac36506d20f3c11449cf8022110c4ca807f007a00ec04089cf13ba2e9c1e588c7111e06b40d884a506ca27ee194847a939f004401e803b139e278c19383b3072d273e00889890ea200f401f89cf12f2275e59287d70fb23c544c749cf88860ca44e783c704520da40d881a3111e122461749cf80220ca42218989007a00e41b28ca10362068c1038229111e30bc5cd848d131e1dac14449cb87d607f60fe8242938f1a5c36049c389b6136459a49bb8cea17444dbc8931e1a180a39dc6df0fda1cea4d9cbb9135713ec4d3c53b097d268e309858f0c210d465cd89fb06a1267611b90b50e49265e0828611037e04ba414c21506a3082c59b41c18776116c7504129802200f401d8313062a0c5c4f18cf712f1022e1088319069501b6233806187760e6202ec107025d009e3bd8870803b1b7c40190b0802307040138011077a268a008c1c1004e00441d989aa802722ec45840118026004441489e7003a0d444e182190382009c4d3801300220efc1dd89dd12f61d54835897900ba465c4ef405d8382116c036805d0022471c21589ef030607540e6839b045e097417882f51bb6129a02fc1d502390076008801306a2270c0e0805f138e009c4d38997003a0efc1dd89dd12f61d5410b808b069e0d1c70b885110a625e437c86fb0f4201843d189cb0dbe1fb43b18739137608bc7ed812904bd0186009801113be10ac030408b934e004c008802703820d444e183bb12f6085c41489e700be271c036808b06960354065899d0b7a2d4a4cec0130022009c0e083bf13ba0d444e183bb12f61d5419a89b3133a1e8442a83511386265c00e86d10d9e236c4a19262933b004400989df238e25dc1a889c3042e07044ce8997003a41ec37c86d10d9e236c46b894311d610842b185570c5a18941f0868b13763a248fc49b3934e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a3496648658cb621da395c72b0c2e1b7c4328a430dca027404b805b1b921de4435486590ca1d146cc48658dbe38ac52587a30dca1cac04e809700b6185c6e4886510d735e4266852e90cb1cac30b8a2f0cca28fc432877f10d6287a886c78f0c8938ae7158ba9144538ae36f86e3147e1b9439588d10c2e35e43bf8861143e368c3d087a31116292a395c6df0db628ec7158a430e5628fc4608a4f231e35b2715c8cb0e5521ae42c86cb0df2368c440820710d5372626384f49b1738ac44d4d899d4a191c05e89749adb231c5254d2182fe192a435cd2114451cae36d8a3b00fa01ec03c886710d623443958a4b11161e8436f83cb228228fc3bf92a68e571cac5278c4f148628ec8c78d988e57219c3958d889ab3027404d8dc88e571b6c4358d6d14761cac8868a4b10d60e746c58f351456343604d80991a191cae8868a4b10d6219c03d807900fa3564458872b0db628fc51d87a3079645041ea92a79b46287a8bcc6db14754436468888f10d6222c3c1847d11613b062548461088936de18a83171b6e289a5b9c0c116e535ce3238ea49adf193c2f44c4986323122663c4530fc2228a5dfc15b02b202d40914b9d89a6331c43b47318f7a292a2f8c5f1147e276c04e809713362e7451d8697177e1d0c3b58763143e290c39886150c22226c27b884f0b9617243ef852d0a02134c4ae86fb0416234a398c5f1147e2e745df876b143e026404b80fd0e620e741d88d728e6303f451f876314861dac50f87430d2e28ec4ed809d0132025c046807b00f2266c03e8ec11436054c0648731144e04340858d6f09a6314429684f70c1e16fc44d8a2f0fc21f7c0788b1b2282022c4694d6f819201ec03c807d1ade17ac51780f1221a4502398c0970132054c06481590ed6287c3a1809d00f601e403e8731076e14b48a084d3221b085c95f4ec181fa28fc3b18a430ed6287c3a186971476027404b805b020e04140808a270e6214b42698ec11ade13d430784ad147e1b7c4ed808d1336226c44f87d70fbe1d0411792a68e631cc42828bd3186e0e6a760c76314861dac50f874309a6138c44d86df13b602344cd87e10fbe2c6c85f89750df6085c7b18a229adf276c046899b109e172444d86fb0fc21f7c1058b1c977f17c45ce8697147628fc4ed809d0136025c046899b00b614cc29a84f70982134c27a8bbf0c1e185442788530b96172407e889b113e1f5c22382d7038e35bc50d8fa7144e2f4c1cd824b143e1d5437b86fb0f42082c42388d314861f7c58d4d6f8132025c03d807900fa054c0ac80c901e245041a5821707a6287a5dfc099012e0e746858a1b02b2056c05a8974973b17c451f809d012e1d745df8533145e13dc583c5bf0d2e183a2f8c09d012e2c1c34b85f1173a28bc2df860f09ee14cc3b78c81148517c651d85f10c9e246c9628a4a973b1c6c70d876f09e2290c6b787d922192c1e38d809d012e01f43a192bc8be31a5c51d889700fa01e435b8747160e286c9678ec10132025c2de8b9d0c2235bc07e85f11ed93b0636691790df64b0c103871b0136025c10b8a1f1c361df45218c6907a63b02583ca3b112e01e403e86b7259e4b249659179024a1d1c36689db011a01ec03c899b00fa1bdc37d87a1055a07e47528b07149634ec8c78e370f5a433c3f292d380aa2cfc4b78b1b240e4b462d986c6960f016402d889318262c1c218905e83f31b344ed808d1336171c74491f11bfa215430782d7020a04040fc91aea59f01ec03c807d00b628bc2df860f1ade134c27a8cf90bce131432892cd8c8a3a92965c5ff259317542e98974a58f0b5c8d752c58d2e276c046899b1c6e21dc69d90cf18861ebc3d687e521c22d02961ca23258303c42ff52bf8df621441a552bd8a6646a429a52bb89a635ba95cc077125e090295bcc690efa290a642c09b0132321295ac7bf09d21e5c2d284d0a567116c95881a316514ac61d98364a55f099425052ad861e2112933c75f24cd4aae21f8b2ca5531dec1e188689daf10c476b4f4190a63d02953c50112ba258446988df04160b2c12e52a5872e0e341ca52a3803203da94ec36706c606bc94e52a186520d8c94fc42d085e01a294ec2c300d14a6e16b86971f7a16fc0e3860f0b2233ea94cc8df13194a5e34b889b0c1e164428052958caa1a4431552938662278a948c473100e22da883c2cb220d4a3e43b887b0f521054473528d885205dc0da528b855a0cfc02a885513021bbc3d850a9879642a46838a82a51317642eb89e2a50f15ec0d98068a0a7173482952858342060a941c32310a94a063488dfd0bce136c8ba889f20021b040e182d7166149fe219888c9f8b18bc31281c303263f1293ec88f111610d463c527b965a110c447527984921ce293bc8cb24ee12940f68068a4ef232c18684a29253104420b84571252239a93ac5050e7949ce23588b2a4e322f4937c80b240149b65138015002e278a935c8c9061e2132934c32b0dbe3d2419383291f2615bc26184c90e6e1d041278dfb24cf1d943ea5265804a008c37f52638e6e141401f5261a4960c7c46b4cc5889a2c941be87d71989496e07580f3030547162e891c5182549660608f78a49b286c00b8015132148e618a8fc0a44f16c433189c6a433216c93351b18a6a46c4298520fa3ba0df41bf8239020e29828eecad31a322aba8eac3670176) (ReplayFast.packedGroup 6 0x102c4d98e171a6926ce36d8a3b0e56291c3a381f9145e16fc36589db011a266c37a82ad0422353c2f5856701b6034c47588e711ae258c32889b29b171b6c51d872b148e1d1c0fc8a2f14661c6c42c86cb13b6023403d8079133601f437b8b9b0dc625d404f8d8b0736289c85d91411f1a270c18a85e5033e0d2285dc71b0e0e292c36d891b0e56026c04c843b1906128446483c70f01362e36d86e312ea027c103872b14661c1c525891b1b16288c85d87810f6e45e6445910d8906224a85dc09b012e0f1c1404d8b83f228bc36d8a3b13b602344cd8f8d138617940cf8db7069126ee36d8a3b0e36216403d822f04a2094c13892b7072a119c52741f98e56291c36d8a3b0e0e292c48d885910ae1b2c04e809700f601e403e89bb09a6131c0fc85ff01921b7c51f89750e8e02d407280eb143645041d786f70df61e8410b8893143e102c1a48317062a28ac5138d8b0a6628cc2f88a4f08e238ae1cd82710729362e36d8a3b00fa01ec03c88570e0e292c48d81f90bfe26ec263897501d64504365872b148e1b7c51f874709a61bec10b8a1f00b208b404d809709ee1444739822f050907e63958a470db626ec5198619143614842698a3b0e0e292c48d88570d96027404d807b00f201f436f8a3f0e8e1bdc37d87a11c56293c35b86971b1607e45218ea5221a211a715c70714961b6c48d8a3b0e56291c36f8a3f0e8e26ec26986cb17921bda4ddc09d012e01f436f86e31376142c2974e21a36e22c24ddc07900f601f44dd8ea50e0e292c36d891b10ae180c51d86e312ea03ac8a080e514361cac52383af01921b7c51f808b013e1d1c4ed808d133638ac51985c7132e399434681070c1e289c8d78e211b4e4b643f28a4e9c431c1c5258a431b163882715c9bb00f201f435949bb8e0e292c36d891b10ae180c371897501ca286c3958a4700fa01ec03c80eb22820ebc05b864b0f1226ec44983171a6923de33a88f69ae7353c51747078e0e35cc38d86d91a1135ce51f91790e0e28cc32792c5149e35cc43b4dcd82fe101a6b9c7a3148634564618d588e0f1cac52386db147638ac42b8d150e0e28bc2fd86db1476131c2698d730d9601ec03c807d0df61bdc3d18a430dbe25d407591411c36359e10b8dcc8e0f1b6c3328d73019217a46b987071a2a016c2ee8dc91ace215c03d807900fa1704752864725ae3aea6b9cd731436345442b85ff145e199451985bf0db621dc2f38d0114761bcc96b8a229ae7026468a88570bfe28bc332809702a603f451985bf0c264aec6a74d158db601ec03c805900fa28ec95386df0dc628fc4ba809f1ae60e749679141045a345496d8a2f259a28cc8cb91cf01b242ea966c66d25171eb443b50bba32e473c06d85bf13b602344cd928b09b2270c96690bb143d4a2e06d86cb011a266c37b86fb0f464a2a8e7c5bf13b602344cd808b1a8617ac337866d239d4b6e03e807b00f24b3c8a08059045a345451d86df147e4a9c6b9839d232e1b8c4ba809f0e0e215c3658603019202dc05a808b18263a9451985c710aa0c5c51592db25bf1eb496ec65f10ed4b6e42c86cb0b8e215418a8a2725b61c9c307822f0d420e6c2388a4ea5b7276c046899b09f62cf479088e6a5b31b2c4ed808d13361c8c3928a330b8e2eb427d89970efa40f450f4d1594761b7c51f92a70d96027404d809709a61bdc37d85210f421e8c10b8a43143e345442352cf94761b8c4ba92a710ae1b2c04e809b259e4b5c30184d30dee14843d087a31466290c42387d70fde34ec52752d78dc625d451d92cf1ae61c1c42c8857013a026c03d807900b201f451783c704520da420592431d4a19143c4878f092621e442487a314854b36365809d0136025c8fa86f914861e8496b4d7394761b7c51f86e312ea2164365809d0136025c9668d73259e0d9c10391f50df21bec52187a109a64b5e3be852f1a9a211a967c70710ae01ec03c807d019202dc0758647145e49047524d738e0e216442b807b00f201f477c8edd145e032405b92411ae54b3651d872b148e1b7c51f86e312ea027c42c88570d9601ec03c805900fa450411692cd0f461eb43d78a43259e287c12883ad1e6a085c37d899d09a63c9c96a84af09b21c9c51782390c06289c05a8396a5ab266c04688eb13b64b5411988d69e4f1064793834ea5ab276c046899b11d6239c46b890706320a4410252cf8136025c3be828aa59b1b7c51f86e312ea027c38388570d96276c04d8097011a01ec03c899b00fa21dc37c86f71b46086410884d30ac6287c140822f0e4e12bc59e88e70cde19845178ea52597180c05b8646a54f28ec3958a471c571d1c6cc4dc390b20eec1ca47078e0e370a6bcca470be228ca383cd7910e61b7c9538a3f0e0e1b8c4ba872b148e28ec3a387a10d161b2c37b887709a628cc6288e2a8e0f027404b86dd0ede1c1c7c4852ea54f016402d86db0fa935e66bc92a71486027404d87ef1186212289bc195226e16ca961c96d0b654a9e8bc872b148e28cc34586cb0ea21e8c37b86e318a225d443b8e2b8ac6215c046807b00f2266c03e86650cd628bc26e860301d625648a0919700a935e626384d310ae1b2c02d86db147637247158a431af21d0c3be8521143e17fc37d8217144603ac4ba4e2b8e56291c26986cb0ea237926bcc09d0136211c453884c8e571cac8bc486b8d16)) (q (ReplayFast.packedGroup 6 0x10ac6bc8a27062a478c6c58d99094e23245218fab019203640658a2f1ca63c2472e88212176086415383469cbb01f403d80790bee450418a8d91148e34f450d83af23c6276c046899b1e364b2458d8603217e39727d5c07d00f601e42fb9141062a36445238d3d14360ebc8f189db011a266c1a583490432394c78490bb1042209c78d8fab1be6065c472907ea177276c0468c3f1d253c262d787df103d3666372891b0912223a6c5c07d00f601e48a0842b1af2289c18a809b0132025c02c84a1088e0df4117822d050135e604d80990776116c2504d3d9a7a28cc517807d00f601e42fb91410d2e16fc6b18c43113630d46bc8377038e0b5c18b92fa9af316fc34b89db011a310c44d88550d9a366494d4d3d8c3235e2691c5f71b22291c37280590eaa287c1e9822d1a7917de6918a2f0bee292c0fc807b00f201f46c586551d4a17447848e11144d373e6c88a470136025c3a187550e8e373a784cd8b1b22291c2fb8a4b2176290c3a887a31e121f5c40f86b9113542ee6918a2f00f201ec03e85f71496362c32a8ea50ba2364452381f9013a026c02c90bb0e861d1c51f87ed108e49a442e50bb9e121f5c979889d164a287c2238a2b078e3212784cd23145e01e403d807d0bee292c6c586551d4a174432781f900ae3c243cf864b2602006470281809e1317dc5258d23145e01e403d807d1b1619547528e398ba207e485d4d8b9b22291c2fb8a4b03f221dc43d87a10f461eb43d7840b148638e48008d8b073a12241e383b3143e289c3aa8f0914562ca4979832908024a543cb4f099e32276c046899b216e2c9418e88e71e3623ca6c5c09b01324472691cd91148e17dc52586651b82290c0fc80991a4610941948f09144e362c64f8a1f0eaa21dc3d0840116524a543cb92f38fae1fb46c78a3ea52b057403d807900fa14dc94a930f1d493c261d992f29a4717dc52586651456276c046899b216e45144fdc697146517de372891b0876224c2fb8a2f013210ec04d89fb09420e741d98a27078e287c25388c914864c6450d89db011a015c4cd931d1a460854105931f06d203dc05b840314562c9478b8f08a63f276c046899b06260ca48f18a2b164a3c268aa87df21a1348e3d08d91148e026421d809b13f612841ce84a71192290c3a883b3144e07e437c8b9b10a228fc78483291a4628ac2828cc49e1310ec2fb931d263207e402b8f0906d14c7604c843b013627ec25083c70dca016411449fba63217dc21d86e51236225c0fc805713f6320c24483651e133c2407b531b840e1be298cc43b013602641e4911d8942362e2238c43146527ee03d8079064e27ea2fbc43b0dca246c44b85f709a644724abc2f709ba255c49e45f79b22291c372891b112e362c52187511af210ec72986f70dfe21443668207147e17dc88ec1f91ec625d404d809900f601e42e98f7b0c060c9c194835508f612822fbc43b03f217dc1b58369073a0ecc1948d23144e28ac2608cc49af336446bc4e538dca246c6944e1b81722172408c3151021384e00c80f49b23384c5178617223a28fc7298a43231e1f6452588c71782289c51f86171b22386a88ece13145e185c04e80971c321d9c51983bf07ae14cc34b8a27143613dc7d34e13a23a28fc98c8a4b1c262e7a98cd11d147e231c60c8a1f00fa01ec03c8ba92282225c04d8099263212ac215820114554c6610b839d077e0f5c5138a1b262f0c546c9511d80f601e403e931714962ea48a09319073a0efc1ea83d722394c6644b931714962ea4463809b013212ac2158a2b10d21dfc1005317a62e01ec03c807d231e290c4659319073a0f2c1df83d507ae450488eca27143e286c18a911ca633026c04c88e909514c5e04e809b0fae1f6452188cb0ef2212a98ac5670ac21b22989c3b706c54c461148362a61f153c980530d8d9a1c92985c5d11d494c2619391929c271e8c52187611c254c1e3d388e6a60b17445175303845a0a2a980c07b00b225d40bf829aa5ff1e845ba52fd82fe304a32fc6610cbe2cfa7abc4eb1ead4bee4ed808d19594be614d92f7901a1e6297ac89f038e1842979c45b19094bc63eb88e8a5df19bc43d52ed8132025c02b92eb82b6056405a80fa9ba7374c0ac52e984a20e62973c62510ee14dc972c7a10f2d4b8e0648150a5c31d6c43452dba466137a96ccc75144d4b5e3b08cd0a59f175c42e52cd8fc209b2962c1050d56184295dc2a710414ade1dd8e86a54f026c04b87430e961d5c6e750d98b2643625b6c5d916d9473e3d18864a29b07e432290bb8a9e361a7fbc5850b26207a7c6c54f0c8936662df860f0c22276c04686cd0976226c44f87e10fbe071c7fb4b158ebe2c526c4c4c510b907e60fc8d9899fb0d9c05a8e70991b0ebc67e80d9191933a62e090108e57079c361470792362f220fcc07d0e3626cc36d81f9145e28cc2df805b1b921c1c525891b10ae027404b807b00f214bc39580fd0c221a2c67486e31b1137e605e864699d307e451785bf19d1362e4648c8293671334285472b8db628ec38d8707149621644d9839d0e560e5c1ca822f071a1df45218c69137733fc527472b873a1cac523870714961b6c48d8099012e289c1d483a31436288c0a8843b0dc6038c8a649b38db628cc3838a4b123626ec6c587a1112626cc6fc4d3581c605424d9c70714961b6c48d87a11126) (q (ReplayFast.packedGroup 6 0x1d1437b84d301aa293c03d807900fa21ac5238b5d1a06370432786650caa28bc75285d10c06032407586bf824a01e4519811d18ea289c083812f0d761afc5b08615103e1c847a04b5d80fa01ec03c91410e0e292c2fb8a3f0e8a1e8c36686f701aa293c37288fb0ac63d5444089839456102c68648fb8e0e292c2fb8a3f0e8a0ebc79091970d9a1e8c37b808d133601544ac88fb16ba1c8c25784dc91f71c1c52587a30bee28fc6d18745075e3c844cd808d232e2cfc471804500aa256447388fb23ea084436686f713b61f743ed88f31306079c26e8133095e040c120872690d717dc51f870714961e8c3a291f5040e01ec03c807d179245046d1886b143d2f263838a4b0f46026c04c83cb12af3b6c25547078bee28fc3a280d5149e1b9448d8707148e22e444588910f4217dc51f807b00f201f48a08da31736287c103886b97d2255c1e1886a92af026c04b877f050921ae2fb807b04a51c1e06a8a4f16fa035452786e51236224403e807b00f2450438387d701aa293c372891b117a3884447470790d617742fb8a3f0e8a1b349868723209e1c1c6d18b9b0dee208410c84af0592255a5aec5f7147e1d14986881f104216bc164898290d721ac3eb80d5149e1b9448d8bc90bee28fc3a286cd0e4613dc42f8125013a025c68b486b81aa293c372891b10d6288c448c43b16b91c1e06a8a4f0dca1c1a435c5f7147e21ac42f87450d9a049404e80971122345e37b84d31397187c296489181aa293c372891b0f4222f4710889090d728bc2fb86e5123621aa4c1c5f7147e036404589db011a266c6d18b9b0432433486888e303ce41fa435ca330b7e13dc03d807900fa28cc285860f0996132443545f79396291c4c1876b143e0ec42fb8d17149517de4c18763148617dc8098a2e9b173bac2f34983939617dc06a8a4f024a1b943ff89829397035452787ff0bee272c06a8e5a93971d9c0fc8737145e28cc2df8a27020e272a5e9c1070d51260e0fc809d012e016c39b85050c3e13d429a46a9862a0e022fbc0d5149e1ffc372871b1a1204940fc807b00ae17dc00c85d309c614147bd86030e6e3c5407a876b064e093a2fbc0d5149e17dc3548b530baa25d2354c31317a6289c4c186a9070134f64608d689a470c9c5a941f58da207d437c47eba5321faa68bc0d5149e1b9438d8d0900f601e403e88bd1ad2320c44791b72281342e2338cf08bef08bc2fb8a2701aa293c68b85051a162f4c07e84670735345e0fc80d5239a293a685c1f90a0a2f4c4e585bd10b917de35480d5149e260c0fc822f0bee214c8e689cb89ee184c5194983874a0ea450f8c1b148d17de117837f088e07e406a8a4f0ffe22dc3a0868b09ee36da06ac6e50136025c03d807900b201f46c88a470bee450406a87430eaa1d1c6e78d23143e28fc5138a1b1a160c543548381045e08b414246a9820e28ca06ac07d00f601e42fb91411b22291c046899b1a7a286c1d789cb143e085c06a884f10a6485c37d83470696364c157856509661aa212cc95909b9035606a8a3f00fa01ec03c85f72282272c50f8d91148e09645258d1710a2260c90b4d17933602346c88a4700fa01ec03c85f7228234f450d83af04b2292c8cb8f211396287c90288eb232a085c4ed834b10aa032c6f0425981aa3644523807d00f601e42fb9141112e272c12c8a2b143e085c69e8a1b075e276c4cd842b1a2e0d2c0658e53242e1b3c85f895d252e28ca68bcd91148e01f403d80790bee450444b89cb04b228ac2158a1f10a2394c90b40d580fa01ec03c85f72282225c4e582591456287c3728da30f420354525891b13f710ac44940d581aa01f403d80790bee45044e58a1f1b46085c89185650d9a34f450d89db011a266c7909197231e465442a88e700aa0c6c59e896f095e1c8c3f190bb2015035603e807b00f217dc8a089cb143e368c10b8d91148e448c2b28d3d14360ebc366899d112e096442984b3068e0d2c15780d501964b524e5c07d00f601e42fb914113b602344cd8d8b1e2e36644e58d17144e27ec52590c91f5623ca4fdc3bb013602644fd889f1136111c3ec8e0b0951345e6c88a471b1601f403d80790bee450418b89cb0d9a21546cc8d3d14360ebc12d8f1713b602342268f85164a0dfc7da86911e36345c58d84b3122224c437d912d22320faa4e5cd91148e362c6cc8d3d143601f403d80790bee45041d7825b1e2e0c5c12a89db011a28fc72e8a27089a3e14592837f1f6a1a4478d8b1b1be62444496912d1395397604d80970ed633d26ccc09b012e1a6c63f8f85113628fc51387df19ea1d945214d8b80fa01ec03c85f7228234f450d808d133628ac6c58a4b1e42465c6cc807300ea1a6c6259001113619a42c888ef129a115c6dbcfa7146536666c88a4700fa01ec03c85f7228234f450d8d8b1496465c79089db011a266c6cc8e5d0f5a015459f896f1b6e289c1dd845b065a3a1c51f8fab163642ee0f3869d25a13eae3f2889d05a64c326dbc3af13b602346db4e5d9e420ebc4ed808d133621e443b840b0cd235e459f8a271b6f0c548f1922c9b333644523807d00f601e42fb9141075e292c8cb8f21112e276c04d8099011a266c40787a31b82233443c866908162cfc6bc84a7144e36dc8f192cd1635362e12a807d00f601e42fb91411b22291c69e8a1b075e1b9404d80991236) (ReplayFast.packedGroup 6 0x35451d876f14861d7451f8a331752320269ac983148e02746428a1f0762286c1d38a27073a026404b81171a69321604e839d01aa28ec04d8097044636625d4c983148e027406a8a3b03f201ec03c807d0d2e1a345278ea516fa292c4dd87a117521ddc50f83a7144e41fc9828e109753260c523809d01aa28ec0fc91a3143e0e9c6bf8a26930703544c18a3a813b035451d809d13072ea43b98a4b1c9628ca1fac31d0701027671c80d5147639440fc807b00b228cc04e87d70e621e644c184f10e2e0a6c2308425190a3434964835d07e9260e519809d0fae38e406a8a3b0ede290c728875d147e07e439887990fba1f6c3bb8a1f13b602344cd8a2f0b7e41fc513823913060f2450d8b61020e1a6430983811be613ec38e9260930701ec02c89830535027671c874301aa28ec728875d147e1ddc50f89db011a266c80b809d145e41fc51382391b1a1ca442891b509fa0e041be81c7020e37cc50d84490792260c515507f813602641d9846719fe128492b8a4a813b38e43a180d5147639443ae8a3f0eee287c03d8251013a289c80fc327076640562338392813b08e404e87289ca3035451d875d0ede394451f4e3981aa28ec71c8a4f1ca613c4272901512e938e606a8a3b03f238e451988f71122392c52548f781aa28ec278805b89a6015c02d88f70d1140565238a2f1466026404b85f10c3e0f240718dc702a13d4e2268fb49ddf03241b24e4b93761e8406a8a3b03f21c4472584f1145d392e06a8a3b03f226ec33287a11c953bae2058db09d831cc43894d738c9e271c51948f78c9e28cc47b8d729cb7032c1a54e5381aa28ec0fc8e398e621c42713c35b10b91cc606a8731147536462338d911c430cb423883929aff07e46bf8e109c17035451d81f900b237e611387168e631e844dd87309bc3213c2f44ddf940e1e626eec8bd085634326e7c76d176d371e07e8fbc9b6f34448a049bb93762e7c5174da781b20e841a44d91888a12825c4c4eb0c0526ee03d807900ae01f45c491411376359c4ad8ea51b2203d482f80b910f234442058a2b25fa100c345844708c2227c5274d9180f201ec03e895b1d4a174406a8a3b1ace43da6c3c69b18fd26ee4dd83d31b2225d40728d869b331ddc1454d878132025c6ee4b899b222e240fc8d869b23035451d84eb137607e46c882230eee1c526c8c0d5147613ac2e98d670c0617ec00c805723f1359e32788769ab30f1c1b14d1b87b221b268bc33110b9342615582a704b9027627b80d51476276c04e8097011a266c7a084f10a5a186450d8b61020e1a641c0838310a20c7c19092c70e4926ee5c4807b00f201f443c88770c9e195475281f910ba26ec06a8a3b03f20164198832912ea089c2758c3b0e2a14642fd4b898d7e21da511c75d0e7126ee5158e270822192c71c8a2291f73d045b045fd9196407a2fbc8c11ff1035647d80d5149e17f42fb8a1b1376230465e49bb8bee286c30e85fc923713247c948fb81aa293c2fe85f7143623ec45c8ff907ae187497648fb8bfa035452788c10bfa17dc50d80d5149e0f5c4dd486b81fa39922fec0d5149e21ac45e891b0bee286c06a8a4f0dca07e403d807900fa292c47d87a31712450468b839d07a60ef450f8a27042e0c546d1824f147e34246e087ff20f60d2c33286bf1ea6134c06485fd145d345e47d8a4b0f460354527809b0132345c2308eee9a2f01f403d80791712450447d8a4b0f4634445154b8991f6292c3d185f714360354527807b00f201f41e48dc110f2193c32a86bf08163a946ef914c9307118464248fb90d6035447d8a4e92af18642ff43f587ea180a48dc86b148e0354527875111f7230c521486b948e23ec3a1875110d523ee52385f71436026c04c891b149623ec4c183c912ad260e06a8a4f00fa01ec03c91411a36292c2fb8a1b13760f4c4c18a1e9377026c04c805900ae3b04255498391f603545278f35130621e248dca4700fa01ec03c8d17228226ec50f86e51236222c44787a108162e224ddc5f714360f4c06a8a4f00fa01ec03c8d172282346c372891b1ab226ec064807d00f601e48a08a27062a42926acc07d00f601e4372891b0bee286c04c8097169a056c07e8619145e28cc6b18e650d163a944dd81230bb237e24ddc0d51375345e06a8a4f0dca246c4484d03879a1864078827c971303545278d1b042e467a435c86b148523ee06a8a4f0f46356452147078f46368a35fc07b00f201f43328655261628ba2fbc5f7147e1b3406a8a4f0d7e290c38388c301aa293c6ac901510d51c1e35f8a4301aa293c03d807900fa230c43587071ace4502383c6bf1486035452788c30e0e345c5c48a471a0623ea5c4c7ef03f201e402b807d11a22e247b186b31f0e174471c864a91f723ec52580d5149e1afc52188c31a2e28ac2fb8a3f1ab2026c04c8879081612ac2538bf30766111c50f8d19144d345e2128d0c9a2b23cc27e91a697931fbc4618b5d88c222c247dc6bf11f6290a383c6bf148603545278da70e0d23ee06a8da7149d1c1e3838a4a90d703546e38a4e8e0f28bc35f8a4301aa293c68a8b9e8d7f1c1c5258dc110d6035452788c1148e17dc51f86cd0e0e292c3d187450dee134c092807b00f201f432786650cd219545178ea50ba2180c06488fb144603ac35f811d07524b62435c5f7147e1b343838a4b0f46)))) (q (q (ReplayFast.packedGroup 6 0x35fe55b87a3156535e605e81809ae7015c00a917e9a731b3469c4d6d8d9a395269cc7230e921d1453d4d359a1a193432281a71a1f15cc3444d0d8b2a15a42dd4cff99f219343228cef834e15dc3444cd5848e0e4a662c1dd1485321623b91bc98db015c00b801513bd317e29885330ae213d25d4c1db17152df61038c44949f134c2984a4b808e0a2a523c0470511290e1758a3f80ae413251dced310ed28ce3a48f46945f0c746624a2b909e3fb2513c255005100c619a803092eb1b8c4ba468580ae068c03446818d0201943424a1f8b8e3fba411cff51045286e42892609253106449449db84aa0802414c0231051270e01189c293771d3c6c6499b806e46ba018c8970061260e01a903c92eb14f495a4091812237624a3c4c71ead23f64e2904491ef1d4c89a44bd897a3f72468c5a71f291cc63a49114812b025467746bf806e46222f8c7ff1e2913561dd91ea899f12c48cd42038546080a23ec6dd203907e6171829a81ab14c42cb8534815b015c00a8017131d027666a809680bf02f402f409b88ce22f46b4409780ae005400b8f4880fb29f41258af480f70394063407980ae317a03acacb160a3ef456c4059878a278202bc07d00f601e404e914101aa28ec02b8a470ee6016404b8a1b0742289c5e78d6d00ae01d4523409780b20e7406a8a3b00ae2784523405980fa01ec03c809d2282035451d8057148e3834517877303f2025c1df83d7144e286c18a8059149626ec3d08713040e364a02cc057148e025c1df8a2707ae286c02c80d51476383451788d1118e0264515809b08fa02b4459868b238228ca056c09d0401026e02b8a47118e234444740998856223a04bc0d51476015c523877300ea4794525407581aa28ec51987731c95016606a8a3b00ae291c5198059149e01d48888e5d14863bd451f407581aa28ec02b8a471c1a28bc1ea8a330b7e01f403d8079013a45042678c19118e27845258a1b00b71994680405980ae291c1ea8d391836133a02bc0d51476015c50f877700b228bc398805a80b3035451d8057143e1ddc03e807b00f202748a0809b012e01645258d9d148601d41ce83a316fa0a245138a4f049636ec51f407581aa28ec02b8a1f0eee016452581f900ea193c04c80ad040e3b02056c07d00f601e404e9141144e0c5406a8a3b09aa0d1a04cc059149601e403d807d00ea193c06a8a3b0eee3674521809d2282026c04b8e5d07764a9c51f8cff05160a245278207045e1f6439284d5233901d606a8a3b0eee01645258d9d148601f403d8079013a45044ed809b012e266c03a8a271cba0eec9538a3f19fe0a2c1448a4f040e08bc3ec87250e52213c8ce8fed0e62102c6b9889280eb035451d877700fa01ec03c809d228207e404d809700ea081c145871507a6134c7118a1a80eb01f403d8079013a450418a809b013202b41a583471436032420583d3169a37a4250405981aa28ec3bb807d00f601e404e91410136026404b89bb0cca1e8402c8075144e0c542f88a1b07a60a2c1448207045e0d2c0648c6d169917c603e807b00f202748a080d5147603646c985ed040e134c38c44cf81aa28ec3bb809b012e01ec22cc253051101d603e807b00f202748a08dd7145635c46bc40598cca01f403d8079013a45046eb8a2b1ae2343a02bc05700b201d452540ad80fa01ec03c809d228202368bd8d9280eb26ec3d0809d04aa035451d81f91b021c4a02dc0d5147607e463e405980ae367452180591456095402d873101aa28ec0fc871111ee2f1a02dc09d10be02b202ccddd0856015c02c80d5147607e439888f10e22334c02d4059901e015c12a809d01aa28ec0fc807b00fa20343988f3680af01f403d825501aa28ec3b7875d00ae293c4068a3301aa28ec04e81f90be214843988f3a80af015c06a8a3b00fa01ec03c809d22820eb43ae8a3f04aa217c4ed809b0132025c046899b099e289c1ed8239062a0e041be80fd088e071c02c8a4b117a37742538a2b081640c42248db10692082406480a11eda28bc51980db215616fc8d786950c1d016606a8a3b0ede290c03e807b00f202748a083ad0eba28fc02b84cf144e0c5411c838106fa071c44b874313b602344cd89bb0f5601643d4894b202e363439486d31e4201544758b3f12c246d44a384ff00ea1162267c0d514761dbc521807d00f601e404e9141075a1d7412a808d1336119c1de8a1b099e292c4dd87ab1e4201643d087a9145623ac19686bf092609441cd8d5702391afe06a8a3b00fa01ec03c809d22820eb43ae8a3f0e8609544ed899b1a1a22c420587d72306405c46b86d30e4612bc6468a2f09e2382a267cb5b117a133c398888a80b301f403d8079013a450418b80d5147610446eb90810692193c35f90f9145d015e06a8a3b0eba095404e809b013201ec02c805704a223f44ba8a2719fe36424bac8fd01aa28ec3b78a4300fa01ec03c809d22820eb43ae8a3f0e86276c04d8099012e023402c8057133608e418a838106fa03f422381c7094212a420588bd06920d1c525844501920284109820913760f740a887a91296286c6c68f130da62cda47ec0d514761dbc521809d0eba28fc12a885f149e02b43ec8a2b11d2026c04c84a111fa12a204ecd351306291c04e8c85143e0e9c5138327073a035451d807b12ea1394729875d04a22ea480a8a4e9753) (ReplayFast.packedGroup 6 0x2b6c84d8acca7e719942f353f186120b129f7c36306d20f3407b53ed862a2d8a8c6c43500d1357e6af87d90dbe263a839d18d10aa114c83953eb963e0df29f4c7ad055e2d02015c02b13114f9e03485471f313fbe94f8feea7cb075405e8122a7c701940338444a7c3234c9ee53df8e8e4c327c6c5d71f194f76224844b16354f6e11183c706d54f663d186f8a7af0c3c3b28288a7ab2d2c21e867b13de116c0be93d38946129c1de81f2a48b0ca492253d1a6da0da2768ced10c054f3e6a785e70b822b3a9e6c4e10a5e15a4268536180d24d6c9b053cb8aee4d6a9e4c32510a94f1e42e832b007d4f1642c8366a7871b6439b87410ebe093a9e0c21f06d54efe49c82f6a01f1b643af873882c3058480753bd99f214ba9a0c6d926814eee19789aea7731b643ae90c8a76f3c8475b9094a76b216c01e839aa767243c0b353b1978e223c21f8c1ea75f0ef41cc40138ffa004a9d6c247073503d63008f6501e94eae301813d0bf52fb63b58beca63b202498e53a988f24e9e08c8398a74b290c39e4b158db22c529d1c3bb26bd4e8622d8402a73f2ea495b539d802a005c4ca539b88ca01e419383b308c635cc1cb5399819a20a29cbc803100235ca9cac7f70ff235ca492c92511d54e4e2a786d6a7230c9c1da8e86a71f005401f538d802e00544f5538b864e0ed49af5389887207ca9c3c6dd25a94e163ab8a78a70706c407b5381900a22da9bfc327076a33529bec6e100754dee73880f726f3018c11453778e72093404e537585720c429b9c809101635ca9b8c471116d4dbe5568a9b158a0704538536d8656265216ec2dd06214dae2bd88c726d6129c25181ad07ae01a415b8ebd08094dae2bd82bd00d2412c16d87b706214da61ea84a3094a0c240d68068a6cf0a6c3cd5365877a30b29b1c46b11614d860768364a6bf092c1cb535d8cb618b241fc83f10660b129adc439086e01a29abd3570c8d4d662e88c1326af19140bb854700d14d5650581f8a6a7175c2ec898ea6a310cc794534f8efe185c1e1886ca43300f490c4cf18c2e1de472b4b8f911a222c33e91ac964f092c233806d19e2046442c8b27171e319a8b1c8c71fa5197e8aa865f22c64d363ef86a51135458e2288fff22c623cc947465fa2aa3ffc44f8c4b0d4e23cc58d865f251d4d2e024852ca69322f47e9534789063f4a9a2c40703ae060a9a1c429084e01a29a0c75d01394cfe449933d886a4cee2198068a67317542e989eaa66f1e844ad5335a4b60da2999c45b072533ee44e8c4b19f54cc65968892a65f0ff48bd532d8fe21fcc00a532ba6561b8c4bd532b8f2e1e7417387f125014ca60728956a64f4c9c53b874f15d14c9e3a3875514f14aae577875514fd015e02b92aaa4ef015c93b528780ae4a1a94ec05725394a8602b92a0a4f7015c93d527d80ae49f2008c05700212e4e02b8b92a35b015c8d6517f80ae45fa60fc057183d466602b91989e57015c7954fd380ae3f4a869c05721a532fe02b8cbe984f015c6134e8180ae3a0283cc05720f13a0e02b8e829d1f015c7474cdf80ae337a7f8c0571fe1155602b85549f33015c7cc401580ae005200bc057002d2e5e02b8b969cf7015c73d47cb80ae1f2a5a2c05716893cb602b8f2c98f3015c63c47cd80ae1f32671c05719c533b602b8cec97cb015c5f24ce580ae33925a5c05716952e5602b8b94971f015c5c74b9180ae2e42024c05700912e2e02b8b8a80d3015c0344b2d80ae2cb25a4c05716914c961578e6ca647170c2e28b1ea6431d1c10c8b9b055e0d1a98fc7630fee4c76283923ca6332b947448b04a61f015c51f8015002e00fc91e530b8d9a1d1c37b530580ae19dc3398068a603174c2ea803aa5f70afc11652f385820da2976c057002e277272fc0570d5a1abc72f52d98af215ec30152d580ae088c8d187150af24a7294fc057253d4b2616182c106d54b1e07683c91ee124062df85e90d86444c0ca812703d603744808918a56b1a5c2df86651a763c843618d012002227c90382d701214a9e370897aa537015c3b3852f0a561874024529580ae2cb43cc528180ae005c4bd4ba980ae0e5c39e8ba90e7149860d38d78a45b11cc20082e7116d3cce0ef8f32a3ff216439e8f7505d6093a8fcc01909ea019c11651f58df6213c36690bf0d9e257494b51eb8ce6192a8e6c3c7045146de4039200a35f015c00a801712f1466e8bd879aa3131fbc3cd88b122f70b9414d514d87962fa47b85135878e29d288ec0570cf219ec8d68f2aa22b06c41b250f980ae231c74750cd80ae1f1c74c8cbea193015c27890f30e221c547b2857b058201a2013c3d51196009a85dc59d09921542068cb3f11a603440af80b2a14b0cc44c9507f80320472826c80b116d41166fe86510b821f649404d7983aa35e281ec64d203b0ff43ce501585da0b943cc4fef82ee101a523c77d148d3fb62b485750f2d3f761d48a829f2b170442a4f57847208f410d4f478c5a18940e291fe9e771fec4574f3788d611a48a04f13863a2152760c1db018d397681d884a9cab1e4c3264e53889a0c741c24e51822a01fa725c201150938e68c78a909c1b091c6784e0b815e059a6f4c89f1136189416b858d19f537763b387389bb32a1418e8a829b771a343604d9d956e2acc537870715693666559821714dd36463268645034e06026c0c0630d11)) (q (ReplayFast.packedGroup 6 0x2ab45668031150d52be1b48363076e03da711cac914ca388c54954a9836206cc1b45485810e5212a4dc3b5288d5246557810714ad523e9ad93daa8c70804a2dcaad2817501c2f351f5864e502a1c6c8bd19c50e261f8838d03be18cca3183891632393e2d3801687130fc41c6863328c6077c72793050cea17e431a86310aee134c3a185250a3e47d4a2d86b708f63dfc5a385a728fa1e6c0638fa305620e241c8945d05025072a2dc67503be22b43568f07002a31b436589891bca006a8fac1df0e861df48fa86b708f62344a3e86cb2882080455994450df547d645588ad22e5393e2bb8ceb1b92234400b438d87e2144426985210a4a147ca4885d10cee17e433a930509c6523c727838d23ea1dfc3b3945b03b6075c03f80c706565072a2dc5d129360f5c7fc848f177d47d633a85d10c9e111c3a1945b03b6075c03f809f018e0caca54876b040226c44f88ab3155e51148fa8abca95352a4a56cabb15b22aa4a55ccc1160952a643b94231afe3d5457f54a59afe21daa2dc5d1088e1d0c23d82e905be405436586df29361e041e9945aa9331bec577438da94a52643bf876729520bb4a41854d28fa0efc1c6864d1af20e5aa54cb3908c631b49cd9418a933233432784470e8652643eb82ed294200545a3854d0f02193418483bb1af2055c75e84ab057e0ad4140879d045e1b2c392889d15f152864c4949d13bd526632784470e862ce4a50807905be4054a3180811e2a1b2c42c863b0f02031c1c4945b8502081ca1194009c9f4c142e884470e861de43b1877d1c9e52a43f9847b03ae19343c794990402516c6218aaea9534c142e8844722e62124247815b293601fc04f8ef90402516c4d889f115662abca2291f4a937526c23d4e4f9c9e1fcc3f88465235e0804a53c3272881393e59c94a508c645cc42491af0906393c10054a583b6075c03f832f018d523e1f8949109c619d428f85110c9e523c235846929475284402949ea9432ce4a4fcc6d002a2624a4ecdc10035526e80a94630102048442c863b018d52667b1807ea92f031c03f54959312524e3668de4a92333e467580190bae45e2a47c3f10a3e15dc3f78b1909ea4c144619172a91b2aec5548af71a3229faa45d35b06c952269ad92b0a90f092c3a05485811211eaa3ec32f010545e68bc864ca8f3231c5e053f79a9e2b0a8bcc1a703ae0602606c80d27ee1e621f8c3f10e0640548bc844728fa51e40ef945f09ca3032a3cd47d07e21c0c80a9179088e3e345b6947b010626543ae876f015a2f6c00d53f787f232ba80ed29f06d10fc6a3e901d284a45e41f893f728be111c2718c0ca7ef11748bc483fa7ee2bfa1f8d01d284a17448bc84d31f1a2db49ac8c13010226240418067052e0fc444985210a3e31b4a3e94850f321b2c2ff883f28f152169788994a8fb11848bc483f8e86468437d87a3040e20fc00d501da2f2111c67c941f1a424074a3e9481115a169c00b8c0ca9071de43b3880ca9031e5c3cd885707fa192aa3ec2ed1632020280ec6450c92215c80e5179a2f213c4a3e547f802a3032a3ed1790e064054269947d03be2344277947f281a31b2a3fc1df28df005400b946f13cd51f68bc8703202a134c7c684ef28f63a5ca0694729d2f176474b8014a8f7075c03f85d90c8d51ce4f389df28df426c4f554679f1a279c041938d0b7e134c9f95179a2f251bca3394250ba251d4a3d801528e64712a3dc68b28ce51ec22384e328c151eea379467284a17445958c6d28ce5094a3785d11656005c00a898900f200fc2f880ad0d9a134ca3a88ad1156147c29084ed0bfe51e600b80150e861bec37b87a300361df44bd8217228203cca3bd17300d151d62e8864728e750aca38c5210bfd51bea3394250ba2022429085ff2856304c23486b6a8db2af454b83170691509e5768b031602509c57a546b95420ea452f54698df62acc5508f8515e1519e67c941f28c63d34a17864511a2169c6e4806723353d3667c8f4d002e192c27a885728cb019c36b546385da3ecc8cd4c0d981a2652a30c89f1329517e00a859f1a431764690545da6b636a61958da897270c9c1d98b9306c5516e55e8aab063a5082a2ccab91606289c53e5455a8aa2aea7f5cfeb1609515ea0583b30ad6511ca158648a8ab289c53f51dd953a47745395453a6b60da2a28caaf00622a22a27cf2f13415136a038aaf16c2295aa25c9df28934fcc4f35447864e0d9aa22cd991509510e55583a3152d51061d98edca87f232c5e0543d956e3444548543b817a0472a1cc3cd06c950de11582c4a86b005400d5433864e335aa18c6ad0c8a50be2eb85d901053d3600b80151e9a13d2a16c207050150ae05b9416a853175c2ec8080a84f463c57d542583be075c6095423913e227487187d927f150865408b03152e0eb45408af916c62aaaa0fc1df03ae1922a0ed4192837080455d541984022af45598ab5231e2adaa0bc1a30301493e2cf924e988f0c5c623541582ae05640d480faa82742045445411958e16fc56a540f958e2a446128a62a81b2f94449540ba6b650261d98362a80f2abc2df8aaca80b19945614849891212144245403879246ca9ffd3ff152d500637d8af0a7ff2a046d08af0a7fb2bbc57b8a7f1c762a5283ed07d16094fee34b8ad0a7f31a5c56953f795022bc457c8707152d438e8718afea7eb) (q (ReplayFast.packedGroup 6 0x18cca89950718d9544e4038fb2aa231d0c60a94f90ed61484288851f1672398c35783890a4a0fb4276950909a617fc8d0c0c92a2201a41c484d30e86528440382fd052a53ec177826b048e0b146ec840b2a2a545c8d08aa92a262a52a8bcaa12a262a328d0c7a3234154565528a912a270e8c1a454a1802a5282a88c0e929455426269950f0bf25424982550f8bfe03aca51c081294331b4056898922ff006c7c3c7a326150fb635784d319d613d467c806500ce192ca77815d1f0e38941f688070dae1e6c365828d03f20b6c8bf94a123f2376414083d32946543656c8acb152a309453354a3aa0e501437b8d7f10ea0fa2a50c3c706ca0d9c20582070df65264a02887a9cc73054a7c876b294633fc27685211cc6193c2fc93052a1a542419594a0aa1b541ca85cafd15b22bdc77a8b04a9ff0f4c0ab54a3982a53e43b58cff0a3e1444292838909a61d0ca7f864f0cee528c9825509843e514aa83d5031eaa37045595503956e375c54854fb900e0a543cc54a3967222dc40394a30f1e1934a7983eca94722cc18488b7100e2ce442e94a32a0601fca8280bf0186094c0f0849d0502081ca7d549395da2c0457a949315f553eea7d949915de1b3457b54fba9f62acc7aa8aeaa9f71bec37f86cd29f55416197807eaa0735cc52180612989528ea5b94a2aa031e8c68854ff8a42398c67f54fb8f462bcaa7ccc150712134c3c08511288253ec32794f929fb53f474a54f98f021b7c3a194f91ec65282a7dcc150f0214441c484d30e8653eca7e94f9168e1adc36f94b6a9fb1b7c5a38d690d5e229c2f8879905c6025aa7dcc150f021484a208e639cc617faa7cd41b040235fc55994450dfd510636f9440a2ff45fc123839307360f04a1d480b901609243a054ed843e0d8aa69caa1231e2a92a34c2b506d1519642b85d1196233e47be4c15982a517642b85d1288313d467c946499bb0c7492e4c158712134c3a194ed182a15dc67585f9260a1df4186876329f24d6ca699441105e129c66e81cd292e52daa20d4f900fe0cac77c945d28820e7410382b30f321b2ca34940127f21bec55986fb15423c3c53b54d38aee4d6c3b18ceb260a0c343be838929a620bc25384a307923c32a69c57726b633ac98285f909a61d0ca7e854d0c7653ec3cc82c50d96216410394412806048406394d2a9f74d6c14a82b3002a4e7405691af28a60dac8fa897b06260e74a7d89e2a9fb3ecc3cd8f931f46514a60acc1505a21d8c290877d19f253b426985ff29f203ac03f54f984022acc537944522462ad27a6c41107d13056a7694f90fae1fcc3f8939d1e9a3054a3a54f98a4253b4a7c94750bfe53bc2a686b6a9f711345b154f989ea33e4033864529ef1e6c14d80890d6d53d619580c6a9e705ec03f54f180d20a6c0748080a9df1914a73864aa9db1fbc1c488c31161398e3239475016e01fa711cac90cca388a6ecce631bb1496642d839b07260edc92c54eb80760e52a74c44d1535539e0ec942aa9cb13ec30754e39e821c9aa70c24d073545fe00a917f147e0e6aa6fcabb089a2aa2a6ec2171529536e33a8cea87db00540c043898712393c1f643f187960d921f6c3ed07e21c0c38690f487e30fc42bb83ed0ef20e2422384d309ea174433a93050efe1d9c14b8461181a2164a6d863b080e4a7c9fe9423107d536e3cd82ed2906169c6488082a9b30ca411543ed8712393c1f654d78c9a069c3444e4f898e130c2eb879d202a2c641fe864d03be393aa4fcaa107462a32456c2970f3918de5668d4f15b50fb61f88637115a19d41f6877d119a4c142fc8521071214943b5845f08b6109c1848297181a0b1442c827b080e12ac9f281571e1937965788aff1bca2c121f6c63709e20e241f8863708be11741f686750c9e1e045a3949ea9ab1c0c42e542195562a5c18a942087db0fc431b838929aa1c3438193050ba20fb2a6ac3f10c6e4c142fc85d1071215dc2698743084e0c34a1b8329203a081c159840710ba05fc36594d38df62622a1bc297286d525e42c949687db0a5c42e879910620fb2a66cad9152a2aa44088a6696731ab44028b38a07b1fbc3cc501d8652407231bc3f1071233ac381875d0ede22b431b4c0da02a0a5c3cc879d0a9a203231bcceb181a176431b90150f2e020c4064c0da02a533c606854d2079303680a8c0ca90b2d2c2199078915b11841c443ed87f20fb4162438987e20e243819015115a45e446881df002d22b645683890e06405438683f10aee134ca6685d10c6e1e5c3ae87770ede2034a5d9484a9a3514456d54cf8c661e5c2d3880ca99b22b41c48703202a0fc4278870d0e0615dc32784d30eee52ec23d94b728c552ee32791f528c522b61c487030e1a0fc445690f52975532e4608c56915b18cc4568796a9932ae46eb8a92a98f0d8c1b5832b01ed52ee1f89179071213c4a5d54c586663894a5fcc21002945e62eb9178a9770e2438190150e1a0fc42bb864f09a61d743bb94bb297e176431b8797100a11aca61d38d2983353c4f354bfa02a15dc235838d0d12069c326854d002a45048d794bd98da42044f354bb888e52ec42d863729521e5c3ce868900d222a415a8bbca977384442e83130656263c4ee897b13c652e61d38b62a96f2174195807ea2f300642a7917899c7231c67154b584022af2862d0c5159552ce040946ea963) (ReplayFast.packedGroup 6 0x51ce4c9898913be006caa9897aa897547c563533f87ee1922771c5d102a613bc99f85d90b7a134ca2543ed82a60e2419483ed28e615dc2fc9305253e3b8c80e54738a4251caa6dc329084a500aa39c38902a60fb42e885ff01e60ca4276929f1e5201a21f6c153071251cc1f68cea829f0da40a78362a8e7054c1c494db1a4232242699472a9fb14441c494fcaacf1df4ab3556995de2b44a0293f6aacf279c4bd898f01022624017896513be020c03f86cd0cca3f6c37d85c30b8a20a42f6819b10f55596269956393ba0204041956180fe5282aafc0832abb1e5ca4b880caab71924aacc3f70f390fb6386832909de4a7c1f654db865215ac67c929f0e1a0fb62008dbd203a0a5c342415382a6552c1f694db118e222a1f6c1530ece054c3bc83ec9f0302247c051a1a34219121f6d54b0666054c3bf941d07da054c3bf954b06660f2c77c94938102020c03f802aa8af463c5594e83849a0e4a738d50725490fb6aa5833302a61de43bf8767283a054caa587670efe1de4292852109ea33e4675833307120fb442b94930c890fb6033806519f2515c1e583ed26220f2c6df94970f3a17647d18e831ce1515e67c8c23064e549411494572aaf3e0c3cb555195ee2bf48308aa8a7c729ac6c68a829b7f525c9288dbe9d070f2c65e8499177e54940ac433382a63a0c3b383329d07054c45c8e83111622346758b4b057e1c0c87a43338712054c9f1954b0ef214843bf8e41118217dc1ce83cb077e0ccc327955115ee29fc56c8a95155255545335551aaa236766ce8a84aaab08e475355538f4641eaaa8cf5515d629ec79a8a90866722c42e885ff066653bcaa7c78f10b9553619383b91db90cce2e885ff01720cca9f1c38902a6552c27a806500ce14843bc877f1182315c45988b127c61abc4cf84a3094e0f5c0f9554b8ee6054aaa4d4531589551e8728ad8aa3f199457e54538cca2bda1f6c85b0c960b44712415387da1c340a9951f0eba1ddc3b795470cea193c26994630cea15dc32784d328a5551e1f6838d2a3d55163ee88f2a8a7516c8fa9453019217b45668ac5158e418454d5453aa8a514aa8fc15307da13c42bb870d09a61a24327945b2a7e375ca8f94a92a8b0caca6089eaaa8704646b9553f9596353c56c53bba77621720a9c3ed02a654fc449554193061c9aa9fc4ef17c904ee1c9813b073554f651f8d73073135669ad8d58aa772adc0188a90aa7302f401d553595761994556552583ba5492a96d10b160554960ea8648a17b42f4566415387da1dbc1f6875d02a54be60d08e2482a754b40a983ed0e0654d497c92518a9a494297cc38907da1c0c0a995252a5a1ddc46695392a6a1adc97c42ff852a0bfc16252f987da054c381864710ba030c712806325f154e6043808529e620347af84a703a654d43235537aa1e226aa9ac5d9131e26544bc801b20c24a22a99c03b007a0182a98c697155d54be19383b506c554b60a983ed0e1a134c278877709de47d4a58941b0cca518aa95c2bb088954a638e889aaa4f0bdc412552582a60fb420584f10eee13bc9ad94b123b2506aa91c647018e1a2c07e889b0c222b6a724c85b29d639249da552194860e62a8ec3e52a37070c0b454fb95a62d84530415387da0e340a95449904a0aa440f415382a65124a37c5d900fd446e1f4911b07cd519e0b88068a1d743ac557544982a61abca07d4f30c8d054e1f684f102a53a8e00a817529f601a20d2c1a51d45054e1c484d302a616f42ec921128523f6ea248c6c9c4706bc7ed415387da1c0c59584ef0eee1494290876f09a6188442e831328de546ca33868b114e1e5c3cc94b30c820a3404f80b9002a0cac05f94fb00d2054ca868153281e388a0a9c1f102a5503e0c58fbb1fea54740da81f1289e5104a0784112a3f2a2484d8a86aa3b062c20581ab02a6513ca20940f87d20f9443c887b038605a42b390e5122a503c7ff88dca8cf1c0c42e8b2b0712191c45b80c3100e519aa8dce11065e264c4ef89e7210225e2a37cb2b0712134c458880728de31b2a33d46718d952ce35694b313bd5466492821aa8bb17ac0ce85e687db51741f64c15863a2a9a1f6c3ed29b6305416895158a8e5032a88c10b133553e656d8acd289b2aac8e08a68a883513454c4c1587da536c60a944129f213b4a065507816a00eaa7cd4db19f219145e39492a8830fb4a6d8389168e5104a3a851129fa1ada1f6d45d07d9525e3cb82e70f3943f61d183af14a9398e5928aa087db30541c484d30e8653e43b58e630d160fb4a4984ed2a0e021c04281dd03a607644068f7f292e544442c8e2b21f954464668799056a0ac42535497810a01a414d80e9292e1e62a83cc1529f21dac2908e6307da524c7c186b7011215343cb879b10b23e8c14d82b52a0e17e4a775507aa1617fc1b4864f2a0d43f687e8de52a1f53dc3ec8aa52a133e1455b54f7956a3e14551402b802a00aa87ec89b1bcb2bc487e8de4805731b4056802b27394be604092f8a92733ac27a8cf900ce46861688f8329ed0fb6a7c876b182a144473186af0a3e2ce4292838909a61d0c1f694932a1221648d0930529f652828d0c74309a63054a7c876b0a42398c288851f16720e2429283ed292613b435785ff2a1e4682a84cc1529f21dac3a183890a42149473185110a3e2ce41f684ed0d5e5424a88864f260a))))) (q (q (q (ReplayFast.packedGroup 6 0x39566e4833305c24c1436f88ac9b9328bc72a4da1852e52ca517c75d0665147ea2d8a2f153a353c54d43338666147c170857709ea4a445a58da116760ad45ac4da18666147c67c82e10aee13d42eb86312522193433d80191b9236840c080872aba0ccc28f8cf905c215dc27a92911696372459d82b51ef93686199851f19f20b842bb92911b422d2a948c3330a3e3956170857709ea175c3188cfe9c7733e46d0cdc911592ce69fb8ad08a3f147c272954a8a3f147c1c68b3898732b1ca0885e69673147c199863105c215dc1c4868902ee06cc8258403116e216c72a451f866618c417085770c9e0e24269851f00d205dc0d9904b0806216c198864d0a9e153414c807f2985147e3b7870305c20e24272947287db29c411c8a9a86670fb428f84e30665147ea51863105c215dca57851107da0e247458675260a17e42e884d31c76147c271877f187218ec0be817f25222ce46d0928118da02b48a08f610e0e262261cd1a5214a0cc49fe8989003630e44c754af8ee6528a71dd01d06520acc71d54a385c215dc1c484d32982528c27181530cea4c14a578859234a05fcab154c185c215dc1c4870309d6054ca57d305052e22b431d9494a9470e241f686311d150fb6170838907da528c27181530cea4c14a398859234a05fca4954a387da0b8498283890e0613ac0a99473915a0a5c31d854d234a51cc20243ed89c6528c17093050aee054c1f6877d04570a5c11594aea9470b841c4870309d6054ca5194b3a60a1e7431d91a5080a0cc4a6c89eb0d2e2652a57c30d26860b12a51c2972609460653d8afd15d62adc548918114c552569a18404a8cb129c43184a0a8bf0c9ca5746318c62131c17086331632493ca4b87d7002e1abca2f868b0c9e134c44d86369efb3df4446545f89c618c6170838902a618cc32784d30c622164198879d052e27ac98294c08c6318d4318840929aa0a5c9828cea9ab3087c6ac53f18cca2a6a99dc329084a0f2c20082db09454cae18783bb09410b8617084c70986229a68fca9b1a3e2962138c303094209c41774e6b950e085c5384e459126139c99d4e3ba53e1002453c5d705a24944a4b801690632b545638aa52382298a386c8bf1cd50b861708e3b02a60e24453870d16da1914323956116fe0fdc418954f116d20c63bc854d0102520c3cc870327e11c3645382e102a61c3421a8433111601a445c856b1a423dfa386c1531062229c17084d30e863914a7e870d131e006c4ef8773292939160a98e3b1c8a4cac69094b327e31b7ca49532b8712054c1708e3b0b3e38b43b3947310b939160a982e11c761c0c3ad925128e632ba453c2e11c76054c1c48893114e2db49ab808101060a5c64b8cb72905229e418815305c20fb445394fd0e1a263c00d899313be1dcc4c4877f18731c1c4bd48a790620e240a982e11c76229c61c8d210c96524c36f8da19c8a1e7261cc64108061d9c1989492914f1dcc17048318ef20b86a328e3b02a60e2426982e1106230e46d0932b1c5a348432582d113ba020404183f70f362034453888b29414cae26994b30ad64cf47ed870d2ac53686a32883118720e240a982e109a6368471688931a42558a6d0d465106230e40a982e11c76134c9288da11a4255743cb88a7112a558a6d0d465106230e41c4815305c2134c320889308060cc4ab14c398efa30e41c4815305c220c471d83ed0816368442c8e2d1a4227744c9803d007625ec4c4839b042e36c44f14e2d90b219047164da1a96615ac99587ef1b421e62995d4b30c821a2ca6c84091b430a5c214806898731df441882e102a60fb41c484d30e8630e436588590802100c799879502fe4cac4c98da1131130e61708153071230e434593f10c82100c1988f7e9fb752cc32092510d1651cc2048297053201a40d794a31fb6517aa51c98f003632044ca547386620fcc04092f6a67f1a2caae864108060cc499f48318ede20c29f8cd210f2e366c4ca4831a7e223c471d870305c21a2c0a984d309e220c4a3953f18e060b8471d815327e2528c3458caf29b30cc41f989951b361e62a59d5590c95528e71d870302a61fbc3868799010245dc65753f18e060b8471d815309a613c4277933d1062547a7edc1dd018d20c635794b30e1b1abc198817f21de517a170d4651c76054c2698b6d0c8a191cab0854d02fa0b84386877d29462772386c2e102a638ec9ab829728ca0e243c084270802325ca6c883105890b860a98e3b26ae0a5c38682e12ad64fc2170c1531c764d5c14b87030f321f5c38695610c8e05f4322854d16da51941c484d32ada1004162832d05c227744c7897b13c626ec278884f1fb555b60a98e3b2ad7109c9ab5567807600f41ce83a30732278aa32c76329fa1b7c71d815328ca547cab0ce3b02a64d5c2198892a8cb1daca7e875d02a61b7c71d83ed09a61d0ca32951f8d1651ce68b933f80364cfc4ca546596da51ca99fcd5f11353b8e2d185a70e8138ee1f684d30bb24cfc3b38ee30efe264c4c493531c7625ea99fcee32ac251940a995611126222ca8f85d11dc633e42ec88570f2e1e74aaf88a7267d5586a8f85d11dc613d42a985d909a61d0cab39560a9bb537453f5561aa3e1744771851119f2147c2ec88572abe174467c85d910ae134ca4b8b392aa755844ee551f82a627ec77183ed0ed61d8c2ec84d30e86) (ReplayFast.packedGroup 6 0x1b6c3de827b0e2e2214a6a94b49bbf03ac8dd4885910a50ea6b5cfdb0abe1ef436d87171bbe35aca6ac2210dae2d2ca8a4d6b9fb6157c3de86db0e2e35ac6ef94c1140e1e742a3940d0c9e2d2c33a829d2a7652c410089b1150a501c55785e91a021a5c7de80db1045530621d943b844a2d2c4784885857e1ef436d888523593bae1128b4b112536ce1ce8db31f49377e2af87bd04f535ae2af8fdb0f8e09ec6b586db0e2e08945a586d711e2151c8d64d6b8abe3f6c3e386db0e2e377c4459079057e2d2a2afc77729b2157c775876f296a548c3eb83b30db62b6c1938fdb298238aca448fcf0f321e5c1128fa322f6151c042942929aa0e64034943b01fa541ca318365159a06cc6b58646aa470ecc36d83271fb653047159489044a1b5c4ca85470bb201a4a3180e702ea42f41b281b32a4553662af8b051dd62af47ed94d90db6552c11183c70e2e53f43df919910b64db4a47854f036253baaa5cb03152e510c97f54d99dd6157c55e8aab063a1dbc5818b0515fe2be450a89d5149a2a041d38b6308961124a6c87db2a7f23cc880551f8cde19b447354d995f208e41d38abd063a1d0c1c08b630892112c4ea8a4d1dda1ca4a888ada8abf1ddc2af4d958c9a069c8cc455fa9b23bac2af8ab90062365454954d98abe2a9c57a876f15f61f647758b251571514630c8b128abf51442af83271fb653641da94fd84461b6c8698716a9b351442af8d959dd61dbc6ca54d58db638ac7e783992987045c01d5489864e1c5c1b38e718dba39c26cac6db064e3f6ca6187d71b2a38ac38b87990f2e08947d1854700d202040739488a987227422383270766530436d83271f9e0e4a6cac70b0f7e47d22afd4511dd61dbc7ed87430eee157c6ca54c18e161efc94e4db381da0daa2afd5510abe543c2c988991b662a943ec8aa29b671f5c18e91491b661e848cc87c110ee062ca3194c10fb21f8453c8ac5074e19b40e488fca98329eca5c8af29b670c7436d8e2b0e2e1e643cb8db3044a0a347d1854708160faca14808100d2057419580e7018e0d9407e839d2055157e592889d113629b44f689ad144a2a94551844f2166405ca60887910ee207c7fb84150abe409aa60caa3154a28944d689ed0db61e843d48e2b0e2e089436b89e30a8e027c034818b11d6464446b94bb8da61c8a6cacab5156e29bc54c93530fb226ec4288d949627174458954519dd61dbc3bb82010eee54ec55a87d91a7651426cac9f114522ad45378a990fb226ec11c92cd0392226c36983810e5218342c78d94a5ff344497f8ba0a967193c6dc54af950e0e8c54d54858db63842a3fc07f01020ecca9e54638ba203cca3154738bb238028b2c19d22c936ce1f2889d051a36caa30c411062e0f92a10cdf327db1b548da53a1875a0ec45294c33846e30ca5bacb7506954d4e53783a715313f6e38483329dd709ec38587bf23321f040bb8fdb1dd64a269a18f3a9fb705dc194929f2952101c851878d0d164a22775c27b233205dc3e087bf1fb61e8437287771dd62c046b3933e9dd705dc3d087431dd64cfe9a190a30d164a243c6854f292a190c2238a2e9dd7193c0d98677119a4cfca1084471dd6412c16d8310a67f21dc4e88a1115ee29fc54a8aa915fa2b2c3ec82391376207c5158728a5133484325885b0bae100c2239460a1474d5c324885b0f1a101a15bc427056e10027edc7b504f53cee19693a09dd7128c25381f107b537369828c12981b1ab479d463d87f61524326427b82a609ec36d87170c7a37346ef8e2b181a2d2c478843500d2151c690955e981b1b6c15f8c0d28e623c26efc6db0ee220bc6ef4dcda90a222a321c3311b9918f66448225169509ee0a9876f0db6190c13d8e2b132a17649f6924f0c7a40540ef939c9c57175ca5746438c86493c31e901503be4bb2321c64311d3175c2ec89dc8c8752bc9f689dc84f71b6c3b7827b065232bc2eb85d926a6557c00d85470c861f6494f88e91b7909ee36d876f04f6493caae854f0c7a111c80a81df28fd18f6927955d0a9e18f431985471fb64cfa13dc6db0ede054c851827b0bae1764aaf86430a9a216c1038993010200ec4c7801b101a1f643cc889d140e111c71584031dd64a2213dc1530ede428c36d827b27db0cc40bf945b16da193460690150a8e153403493ed002909ee0a994af01060204aaf898f003620342a387d90f32227414b8a07088e4d5c034827b036606b44ff54af8a9e13443cb85a52ab9528e2eb85d91329518e9828602a8b705fc5b691a50806193498281b30ada1a22591cb23010518c65038631044d4ff61e49360a7db076c9f652ed802a4bb29fbc5d728dd4fb60d880c6a75f0cb494950b18fe642c2948c54d0fe21e5a7bec45b275d395620b887a9c7746949824dc991e624e417c4da18412360618c8233040930e60338d80967330d447e4a2f9326278c4c789dd12f60e9c9f64631857e101228fc6dd00750e269fd8af082a70ccc31883891d2a054a170c5d7002e05f4326415386660b8459c86750aee1dac5178153098219ec2eb86310986193400c8181039a131c5a5864f0712134ca318b3b235a0ac415994bb09420e7428f8636945f0b8459c8675169615dc5178e3a96730ccc170864f145e36840a9876309c6134ca9f8c391b822ce26d0c2e1071237249828e55098618ec8d288591b41)) (q (ReplayFast.packedGroup 6 0x151c34291baaaf3465c47353938dc64e4a6a6c6e30a9e13446a68f98aadf3e34031899300fe25e44c7831703021b3442a85bd0c8d55ae4bc8dd71325548e371854f1415516e33289e69d830cc4a2d8ec100294f567f785470f394456371854f252242c417050c3a22a01a27f7c3291fde01a24a2c42d06160a5c10f82c4845725143db822b21862ae458089450f421eec7968201173e402c56450c3845625143dd8f2d0f724f54982900b21854f5658087a126b32e7c56452fd96960c349ea494599ca08ac4a2945904f608ac4a293592a5a4bf29acc22b128a2a4c580827b15da2bd43668a7d148a28344e6880f0e862b24a96866529b21cc47908c7f1136015459f87e512de2c6c2d986c5a40e1b125c9c33128b525161158153128a41bca288b93157254b49ac4d4180aa2cfc4b78d40a9031f8c27e87229a832c6c2d98d40a6b34d6c44f8f85088e2a9c19383b31f5227fc0f981cf010a4ba25c9d06f06524a7cabe8b930a9a1fc4a919480a1bf314426e494584562c0413d8aed15ea29f43a18ac9128a2ae486f8c7f26b151c619383b307254d6639886cd29b2291450689cd2afe227a86fc22b15ea09ec5768a7d16022b243668731128a2ae43a194d9148a28344e6869b0d3a55d458d90b7167d251619484252a5a30dc5948401128a05f414c86e32522005a5c9c45d08be4bb24a2c17f13b908ae13d90df20de251411587a10f6e1eec7968aef260a402c5468d1121862aca115c94504f6437c837822b0cea5604ac5958e845709ec4a290df1726080455992fd04f625145c990df04022acc837868b04564cfe98293589727251413d90df15de2ba45008a39138241bc9fd8e3718fe227c223957d156645147c28669154255fc5c9829d0451251686f87cd21be41bc4a287bb1e5a4c148058201267e430c55a533fa016080498287a10d9a430c542921714dd430e0bb84291e764cfa805d3050ba2518c0799470928b402c13d90df20de2514861820125fa2ad2861caf7138a281451e815328a238dc44f84472afa2ad4a7b9145064e0ecc9ad864f13fe3ea47ce9416928b1d0c13d880f21be41bc8058153128a29fc861820114de4bf644d889f0fae111cab550c3943a27944d28e3723fa3eac63f92d3053a518c03449458e8609ec40790df20de402c4a2880f2186226c44f87d7088e55aca0d95750d9a55b45eb92fcaad741bc9a1957b2ade08ac42c833126b21e5c2a78f7e928b4d6c366874317ae55b4aba8c7f113e111cabe957914922aeca6f9147064e0ecc5c9894513fe3ea410381e300d22e6c51b956aaaf33fd497ec73123fa31fc71b92d2a017437c837900b27f141be3dc85470b7213b4339857ca017437c345900b0f764c146e686850d9a365c8dd500ba01641ba949c37510a9402e0a986cd04f6437c407874317ae55b4aba9293201622643918d8d20fa1cc48fe92fd286f1a5c51852fd8b1e072c03b894d2afe115a805c6cd2ada2f5c44e92fd0402506c8618a850e623c8434e900aa5fb55d4366956d17ae1a2ca0b864f260a0a7483e9151189647f443d869d163623ccabc8b3ea5271a2c9a192fd0fae22746c684472af60cb46f39292a5fb4d0c34592fd2ade4d641869436aadf08ac982541798263e346ef91bb29e6505a97ec68b253e0ca4a9192fd26b21a5cab75523a60a0a5cac3879aa1bf09ec86f952315d2339457b8ac5138a281451e880f28a638dc5cf889b113e40043d687af05ae4b4aa91cce52a45562e99e87b7112544de32785e70d821574ac59136ab1f0804559558d802a4a02ac5c7e32b13160c39151378c9e2d2c2f486c30d820a7489b55878c76101aac2c5472b0716e42be518daaf64d448c65581a35a224aa91d0df04f6203ca9189c1147228045618aef280a38dc5cf887b113631fc36082af0fca15849695523a1be203c3a19523134a279450e8a7114fe38dc8fe8b9f1f5631fc3d792d2aa47437c7fa90df101e1d0ca9189f5159626d48fe8e370e6255d463f92d2aaff42dc813554f91e61b1caa5c96b0b65548e3a190df0d9a2f5cab6889b0fca1f8c44f954f15b21b34ab68bd723fa548caa550898cde4222a3bcf2d28ed55f694f83292af7100c20081772ae1437e67290deaad70a743d950dfa1be4fe285ad0b5113a0b2c169825ca41b082c37a85ed0bce066c69250dfaad6203c3a190df134a279450e8a7114fe1a6c34e866523fa2e7c7d587af163623ccabd8b3f12d6483286fd0df2ad555ee34d869d0cca23cc882887b2af325ac0cb85b30d91437e407907d21be1cc48fe87432aea1b34ab68bd70d361a7458d88f3167e25ac33585b310f655de0cb86c8942f1b8c50b5575846e1f9498655738ace1bdaab8c29700d155be14b8b3b13d547f63d691fd261555b601b80350e4d548e36694d90e622f5c10b92ef0df62cfc47388eb09b22574a9190552396235a861ca21075a430aab5c27b27f5558e5a59356aac3151c2be55598aca21da977c41925dd365e3a184d31b2e0ccaaa8c2b30451553e6b1925d0b7e071c055860f06ee01dc4cd894d0646115aaa5cb9f0cca38dc8a2932510f5548e006823309fe1c9aa6cc4db0f5a1bda6c0c58f0c0e12e427f42918cca3c845a888ef11d624dc46b82911b01402e3f1900aa9ab29dc6c68aa0a87703f45fd4d6b875a4bfa2afd39b072909ee6b5855f1fb6) (q (ReplayFast.packedGroup 6 0x27ac3218aaf164a508c54e8447022e0e62adac6971f7a350c36181951045317611589ff18ba10ac5f2843d00ae19e42a381530afa16d4aae8857234131760ad827b04561e040238c5d0f4256d262ecc5d112627fa62ec15b04f608ac3c089ff07a6011cae0867916961f141848c6918ba08bc68685bb0502166c4cc879aa5a705fc041415b84f608ac3c089ff2b820f4c0ad842b17ca015c33c854702a615f429385b52aba215c44594ef093209f20adc15b226f438c44d4b31ab922b1a0adca911412272452086cd0e861f8c3f2815b0c322b1c8718ad5282244dc7e58fbd11261e8459686f92616062c10c89c3167e042458d415b8fca1f8c5488a091392290436683d3008e1d0c59888930f422cb40c581f102b603240778ac70df20864857930b0d3a136c9694b31941229043278675158e2cc407e95c99f7a2b52598c15702b203240f185ed0d861b2426d869d1661571e30c85faab8b19e444555c38ba2255aadac7d90e86207c2d58c5d8e861b343ec8d9718b94c6eada94c7078e10ecae1843b263556d611589ff04f656d43c055c193fe10ec13d822b0f020f1c3a195b5298e224c3d095c1040e570e1b1885b2b75570637c8b9b109e1b3c51e8a0515e64fe45698a612476226c94b92c52b7f1f845d855bd89a61bfaaddc43b2b760daa98dc8930f424c6aaddc43b11261f0c59687c52b76039ca77854f13ad56ee0bb8b871fdd531e1e3843b0cea2d2c33d821f298d56d61e3843b008e56d44499439165a0c9c07681f12b7306d49f28b4cab6b379421d86791696220c10f83092b460bfc8fa8252a873224ca1c80ed165944762dd852c9bcb447464149ff84f608ac3c08743284e27fc52689d515f22bc457f8b050d9a1e8cada8a97166608647918de4ab6f282c99f4f2390f20cec79155b595fe2bc458287a315f21b344ea8a4d078e404c9ec82071942379455e90b71ffe370443c8669081623ac1b1895526da12b426e55b3a5924c12ad8cb61155527fe115827b13fe566e575956f95d21f64a0bd3fb11354ae603b90d7127a549a4ffc22b04f6509c3a1941713fe566c8c787a3147a271454793f915a6226c44f923b10ee3c848cb87e10cd2239c47e8e91038e184430a85c90a0127fe13d822b0f020f1c3a19427282e566c8c787a32ade28f450289c52572227c91d887710f2111c334840b2afe27fc55a8ebd1b79566e57b9587a0fa320290cd219114555be8c787a3192221dc2e8864f2801505e52089c914122bf457990e315aa1b348fe8e372b3a52047d592d2a793320457b52b995ee1e8c34d869d1b821ae4334866b104e207c43c82cd054e23f290cc447045e03f41bd8061155148362eb85d924313c9e44e885505a607fc95c4ef993320a0268ec3a31a393536334887699232bcc5748af714672b14a298dc0920306a40d583648c7f2b1c8c78aca85232b548c78ad8845733943be822b160a324413d8af115f21b34581874315020a4455e82010c7e174477c940114d20ec46cb8a33237603cc6a68f7e8c7f2af45668665241a21ea148c27b04562a045828c910d162bc457c86cd1606275452687430522177431f8a97042e0eb490b87ad0f5e1bec56d8c511e4e322a31fcaf115f21b343a18329084a56cc6cb8ddf2b362652148c3dd19221a2c13d822b15e22be43668b030e862b343328d970d8618fc54b83ad052118fe480863f02ee05fc6a689949203109419a868b1e7636f45558447074e08e41c181bb12022b6a965c8c9112a12ac0f88c789923339413d822b15e22be43668b0519222af49e485d11b2e505c54b8dd70c9e561c965956ea82f09ec1158af115f21b343a195b11b2e4f246489417078e17443668677260a10dca768d4d26d956c611593c919222af413d8af115f21b341008ef91b2e505e8dd80f31e5a505aa00c61925813be613d822b04022a042e88af115f21b3458187430cee365ca288a691a9a0ec44ca8a3395022bc477c83b315560c745198adaa79308ac6488abd160a09ec566866527914ffe6eb8a96a79321ec3be920d959a1d0c85b8af115f21b34a6c89d5149a104c4738e9110ee2854540920d2802136488a82330646405c63792330b2216fc27f5115a0aa4f2459e4c91845656c41158c91159a4c1421387bb052e44543218994992308ac6488a9707ba2c1413d8b0315f20a441d695b485232bc43a186cd29b22a5c50a89d5149a465c3be8a8127fe085c26c899d05213246115827b15e20ca42128c912b6256ce57c86cd0e864c146cb959b052e56cc2034c91845656c41158acd160a30e464855b58efa2a02648c77d04f608ac3a18af915e22a04398864f0d9a536419a887b07ba27545268e6d03163cb488a864f0316066c03485e90ada16f464855b382fe2652648cc911329505e0a99416ab632db47c68994ab5f4e744ca82990c85424e0ef9092ab5b0b942014d4b8c8a352c32455ab85261002ad4c6751961569e2df8a9aab4b3cb43f98fb2a0d341a442a55a3878e087c14055a191be25846c0559f8aca1ecaacec7af0df20aac43c559b8ba2153c6a681770cee192aaccc32d08b6565e9a1957aab2b0cfc2f5557fab1e55fa945c669251534962f685e701b634924a2c7bb1289564e2e885faab2310b410f832906c5563e3d7841310f108ae3be822aab1721dc6889534ab0f17449828dcd0c8a) (ReplayFast.packedGroup 6 0x31b2851c3d3095136de6db91aea01751d4745c5d10c8e50ac3014d198efa3462453c6e30a9e229a68cc83d011a3a2c3f788c31082402c9c98e67181a22c422384691a31402e3f788c3108245cc2db8e671162111c23480171a313a2e5e4808c9a330054517483d907a346479687bb201534663be8d189a4b018ca314d1982a620f42e8808d0fde41bca2889ff00c6230c420935b13960c348b981f30b6e149c25584a71a6618041ce844708d249b40759281235e0c7490749ffa01601a241ec08d107a20cc79687bb0f721df44e587ef045210e44208e67116230346d9844708d2005494091af015a346493649cb88c255f241ec77d1079210623586af116920f60468de502a627fcac2935b1082272c0248bc900c64e4c3f782291a4a20f43cc4d25918621641b188b1181a21242d58d249397018c1e480ed03e24342420c15313fe56149ad808d1792230c6f287ef28ee16ac42085b70a2a272c6928a178bae285a692c8c326c6399c45888af1f4a111c234868b291a0054a2d86c093970f2425584a303c607bc2348c6d002e0054a2d86c8907b45ec0468e8b11623e2441e89ca93ff02346f287ef1872230c8518d25036606b45f989ff0f321e5c319917b116943464618bf31ee1349661c8d250d11428e23088b50c6a2ca26f2c8bb1bc93a4e23a8d47802e00544f34d258a8e46224ffc85904f708a4a54422b91564cbc326408d82b609ec5788af90d9a08ac57f8a1513aa29344ff878104aa1d0c6928a97011a1e84596818b0cf6351c56685d11e4e1be410c8a3d1b2e180c82f8c13238a1adc0db90d7103e209c3ed8e929e4f03bcae14d478d9a281418d9248947b1f7498682c9104102364ff8153147a056c6928a97045609ec5788b0313fe1e045668f2714d203641d7808d13f6351a81fc7a5207e239a046ca9714d20ebc56680d9011628544ea8a4d0c9e19e45a58d010bda2f9414e808d20aa136c55e906584b6239a793cd2504f6056c4ff822b0f023a3c79383d3008e054ca06889300ca558424c852725d5351e6a3946ca07f022c1a590550dea17aa793caff15f22d2c14e8743159a2a5c3278b51024a2bc43668a1513aa293485e85e70bd2136406d8adb17723c247e58a05167e239c34c8d2b167a2c6c11d930c9e13208c6b14d2b8fba204c6958b1a9ba70a5cada8b3b132934960ad827b15e22be436689ff04561e043a1931a9823034c4e14bb18f4a34922f7d4ef2375056e13d822b2b36056c2f74a058d9a281251ec5d10cea46ec4fd940d0a8e53ba502cb9b13861bda207cab915ae09fe2df8ffc82b7103c0ad93f91135056e4ff840f045609fc3a195c102b6374c5478a6115e61e847848c11158a2cb40c58a05147a1f84793884f0d9e2b4c94b92c517613c9e54787431e1227145028b331b2e1bdc10c91bb27f2417c60991c50d6e06dc86b906511f930463e28b2d075e2bcc4e28a05147a036404591a1156a2d240bb90a30d163cec5518315198e478c7648d9305564342207c74304f608ac3c089ff2b8209fc3d08255165a062c793840f0fb21b345eb8b9b2616455c410881f178655b44fb8c690422086416485af00aa23bc257895912c224bc26e84ff18220902207c22b04f61e0412a89ff2b82056c13f87a1165a062c79386cd0e86374c52089c914121be41088d972616103c2e891bb20be06bc8718ad5182647143258c5129021adc3c69215156e3ff4a1185cb207d103e3d08a630df208641d78a0913922904596818b10e62b1c20784db13860f74477918312861082793c6cd0e862a4486a8a2113521be4410904f18d20a940fa95189ba71f145a5427f82a6056cae089ff04f608ac3c0825504fe2a3c6e98f27281946861d783171e2e455412d923b1d92364c15590aa9ba729841d789c5140a28f4327867516962b1414e80d91a02022c2f690ad20aa136c47188e7008a07a409a427f82a627fc115827f1ba63c9e03385472ac216d4aae885713f646826e9c9ff04fe5032207ca41139228245488a63158e2adc1d780d9062e215483483490b8617141088219081e235c4e188eb0cc617b213fc6cd02b657044ff827b04561e0412a87430c9e19d433c8b4b053a2f5cab68be50612374c3ec8c6913ee455c13f808d1e4e226aae6ca852b97340452b4f278b1e3c9c34b8a5b155e1a7406c83af22aa4124857408d852e2cec04655a19a1a16ec2cd87969e4f163c542869d22aa2c94ad08f26811b0c2414b80f92b6a0b144c88993040e0ebc04655c990a6364a6e9ca91158e2d446e955bf950a0ebc52b55b5852e190a6e9ca4114122a445318ac7075e0364680885320d217b410389c3058a096c14b8ab698bb0b8c1294c119736270c0858fbc82b7056c2f7caf50456442c199cc8115f5056e13d822b0f0227fc0ad8af3140a28f41e981250666149c30c8521158a4fe456985bf0c22304407e85ef165a07c45a680c90bd6136491d942311364a5c0e395be8bdf5584a06433395e60f4c023812527f22b4c60885ef0666365c596884f03e2374a2f7d593158a358c2df80fd0c1e056427b81e30bdd30464e2864f0cea2d2c562829d2b69056e0ad827b04561e044ff83d3008e57043a18c5d0a4e1484634822f18221e84ae48be50cf25582ae4c7d918d208bcae4889298231f646088b9aab930f4c5a587c506120a044cc8b3b1a76)))) (q (q (ReplayFast.packedGroup 6 0x20144038c6d036e2aec52489d115b246d4554831d074e08e45b183810e521124a884d959ad6033c3bb8c3b011a201c40286db0fae3f6c41987432166365438b8fa3167651bca5b807f044e05ec61c8646a36b4fdc36d885d2a0a43ce7c68c391a3942ce8d780ad1ae6005c9c6801521e6253ca2d928112ca00bc00d90b718ea21dc859901724da1ea418e83a7137646d44754d6b819e1ddc61d808d100e201436d87d71fb61d0c2e894991ad62b6463681b714fe2aec57b8a4913a22174a5b83132a0a3eec554948d047226ec224872907021b54a884d6b811a033c7ed8c3b0eee20cc3a18805100e35ac0db94990ba21b6c3eb885d296e0c4ca828fbb1b2a2fe438b846b040e089c03f829d02f602fc60981e10c9e078ca8188770d92455c2d7881d263647dc97f928f14d62a0c4f488f3047e09728fbca6f23ee2a62a4cc5d11a3a1f04842947785662cea6b5c6db1d1646bc00a9305250242146b58225228140568758a889b2b1e848cc878510ee05c432786489a3b153c7c68d95272530ee0678fdb187634740468bd91552405453f83a715ee08e455d831d149228444e88acb16c62b6422584490b7e0e040858855224b1b4c36a88d3133644943074c3b8db650ac61d8e8aa02b1ddc0674d1d811a033c5ec8d1d28ee3f6c45b846b08d2405400b80150f425262a3bc6db0a9a1e7c3cb828d0f4251dca45c447116d51de43b864f2a6a4fc4324831d02ba0faa907c6db241d3a8e7518080a1e70054a2d956a9a3b033c0468fdb1a3a22da61dc5d1285643cc6098519187550ae33b93052332421415987989a3b492433b8d1c987730eca794df58a9a282a68ed19920292f6623388b6907b11ac292d1af015a005c9c6801524da279c4c4831d02bf16fc7e040cf82be20cc04687430a4a2bf44e88a1114922bdc5778abb0d9a033c56588af0fae413c9868723100a20f4554831d1dda08fc56c85bf09fa13ec5bc8d630d3250ac58d40cf8a4a2aec4198afd02be1e0412a808d17b21f5c402883d15520c742ee8af715de1b345248a1113a21d0c6cb904f261a1c8c56c84fd09f62de411f80cf089637d468e83a9152a514453340cf95de292450880cf11e61e9c4a884dd261520f645982ed10792f660af88af011928ce2a68f3e8a4b057c419808d116622bc1768525100a11ac00b95608a4b0234419815f116622bc176880508d651da10dc1d103b605620afc83302be14943c0808d0e86086c3eb8807115228cc57b8aef18da1b3498687231b2e2f62a15c0d10f4e1be47e1c2a510412f6611784f7142e56dc366942a946720cc292815f011a086c40388a90fae1e043a18a331f863e34ab081b72ad22f64a2594051ffe1b345eb87a32ada21e451e881f033e435a5ecc74310f621dc209841517b2522aab4d5352949558600a91d72933516c43b4fc39872193c40387d70e8621ec7e18415082621dc3d08bd92726475ca45d48b14722bacab487a911d6255426f84b5095e1c8aa45c6cd0f464c3495c822f2b6d475e00a91d71311086e292808d043656d2a16c3c72915086e4198525043528ce5798a3315d14ae6a088f1315493f0e5598ab720262ab25afc54716bd086e3c0808d0e8650b445b415f8ba2177429288330f02095404687431f862bf457b8aef1576566c0af8f8d182619142a388b70fae201c9868c6d045e06dc0b895b700d22aa414e80ce82bf566c57b8aef0e862aec57e85d10bba0954982829d061256d43eb8807261a31b411781b7019e2aa4ab095b705860ad459d40cf95b22bbc366872309f613f4827930d149228444e8831d1dda08fc5bc8b1f257223cc2e5815f1242254405984dd019e086ca4c55b7877654141c955b5916e566e234846b18d93f0e04688330f0214942e88743285a3f0c5798ae9156a1e8c6e0864f10f23444609864508162a3c2a383c7280227fc75e9585861212827e1c8b7100e51dc7e18f8d29e6304a7e1c8b7100e51dc3278db90c9e21ec2059305061217443a181531f86153c3c9878f00fe0b147b182072a0631147aa8ab29f8721ec20587d70c9a07340bd84a100fe0f1c371950309a23d5427b8ab31f861c8aab0c3bb0942073c0e683950c9a153ca825477802e00544c4801b1b82193c805542d88d211ac2468489002e00540568a3f131200e400d86cd285a4f62a15cabb15962b6466e8aa88a4b021c419808d100a153429294771a963cfc3ea88572855352e032857b1a9551de41985250a9a023440280890f2e1e6c42b829b285730e45954e2595962b646838a948a4b153404688050112021c3c085d11656193433b93051c4a50ac18488b708ce1224241825306ca51dc16082810a52149430054778ba2054c3cd8601133214a414054758ffa11a445a546d88ea518e03f8b938bb22e4a948c6db252120ce3b78832a63729e45478d6b15694bae8ee8a73074e2a72962cac507da347a93fd141082246ba924cc132376075ca1550158db64054907c7991f461c5a900cb4b0f9e49fa8c4c54d2b6d37c62358469181a4bb2419c833011a230c8c48df11cbe023446191a18ffa22c28c4c833011a11ac23492ed118630327a1c3a704720c747a150d1875a3cd271dc10d133536de00b89889a3318d471d43798e4e0de442a483d88f231b2419c08d0fde20f468c88330f6e2f2404688410f4222bc35692011b6e) (ReplayFast.packedGroup 6 0xa22ac3d5491bad52aeaeb8abb15b22aa4ac394aaabaf5764aeb95e3155e543c55e55e3abc6551c6eb8a88abc75764aeb95e32a1f1a5ca878d3aabc72b348408a96abc3576c56655d7819e230445988af10d211a423583d7100a575aaecc15f019e57642fec6db0f6a1c442fe884d0402295c55695dfaa6a501caeecd01150921364658027061e147442655db99822a6a2fec61d0bf9576646588b328ea21a4606846b07ae575e00b8f37271a0054926945b1a0e279aaeac20706d5574e0718364aba31f0468e5417a92e531283cc3d113c131de4f08bb5a41a52121ecc3d913c1057e0af9587176a31dc1ce83cb07aa367465c86651876367265ccac3150e3cd45384c7782be230483c4bb598ee057e0af8cb9176941e6067886899730f2c1ea941c976b2ed40af8c90976b2ed465c8aef152a1b345658abb04fe2b6265cc15f176a515c65c8aff15e2540454b4cb982be515c31f866518773d54a814bb582be55ac0af945725022ed465c9161187648341939423088e3e341ca8647017a524a65cd489282d30ee1938bb5241a057c61c911d28ae4a04a11844729d24e4c1ca950711d215b4a164bb5819e32e231fc63f1585057e61d8bb507aa0efc1eb83552962057c3329078976b033c5da55cd816e068c07b5569950240ac5364b778626214c5bb8364a98b3e8c3ce52498af615cc4265079a9620804a0395cc82bf2b646ec815f15dd402e75d81509877033c5db4359a0f230ec8d6435584022ad2067c0cf21f2033c924835506b23f6cab485d10db62174ab9900a86b30d54067835915ee2ad4a629569a4920d540678e438c2e532a1aac0cf06b22ad457c83550eea390ca4cc031151d390e1aa8fdb1c8649221aac35915f22ad4067835529322a3a1aac355249153163bf8ae9151e29e479a9573073e2a8aa4cc77f00614926067877306b25264648500b8ba22304459924908d211ac33b94c49fa30e7c1d58a5486b3033c3b9835890c31b6c8798fd086b3033c1ac94990efe5074ac3949906b2033c3bf941d2ad252641ac80cf0efe2184a0e86172ba61e8cae88d9d0d9a033c3a188c1116622bc80587d70c9e37449f155d3956e2b545488317118255cc2fb8e4111662a94531839d088e2d92805d425201521861ac95d110c252640679587019e55a4067877f1bb2574c3d195d50f461b343bf925d1512368c53955d5950e368c53855d38d9a4ae455b55d190c255cc06755cf873e3cd2ae2d53b15fd2186067877f10c1570e1748252ab6b2bf43ec8b04a9132bac3ec8af09c4b3894533511d8af61f52676c2eb25d121861ac949928390d660678ced0ba20d647ed911d10c20d647ed8ced260a483e1129084a23b33b41ac8fdb1c873494a4c8fdb2332483a430c5fb249221844594359ab6a33b4067949906b21d0c72184d302a613b427187a10faa0b0c1608da913121b3437b4e438ba2185ca2885fb0c02012433980eb0e0a45e47214705807e020c88e435999da0d56a4c835502a613b427187d505860b046d4949286ab5264067861728a2174430080eb0bf64c14a4986e31ef645e42a78e2b06aa0d6432682bd1d7a1282380c7050e0252228c9c327010a1194128919299db033c3b98ceca41f1b6c38b8e2b044a1b5c2a6920f28523804040520f901a483aae0d5071db956d63bf80cea8af515c55e4ced99da5264067956b2b0f230445988af100a566aab5cafd2b0e2c12676c0cf0efe33b2ab4c8c1116622bc234846b100a36de00a8db6a50355ac5784cedaad2033c9408af111820f2c6768e41116622bc290846908d6201450b801513114a06a4c9569019e1b34ab595b50e86230445988af08d211ac3eb8805002a49b46c69280ab6b033ca4c95692ad655ce4608cd8aad72bfc8098accaad35264067877f29d2515ea2b8ab6a9d353a48b094eba7f63e145505161912e463c8719160a9d3225c75185d90bae524aa4cc779019d457e8af8a72a91b33045395261864e4e6ca754ea387720c9caa6885d254a1b8ca834e81a9d22ab269ac5d10cea3a0261dc7d12b8927fe1cf8a9291d31914930864c8287041c1d28380819f27fc046838d019e23a40a141458cca53220a1c0cf011a050c7c68b2b0c8e051440392ed02f627720a2c08d028619142a3864716563e3406789ff0db63a8c8cc81712ac24bb20a1c0cf13fe3f6c0468143291a2ae45808805100e4bb42358a7d028a193c36d90f3296e53220a2d305210a081c15f82b9044a2a4c5d0839d075612840f78a64828727fc36d8fdb019e20cc0468b5f28565234a4c956125da3d7c2358d350d1243cc0d981ad034e142c25081e11876050c0a2852caac311a445b54d7a9922c02a4cc54d29ad52363bb89fea6b311ac45b4c1181b630424ffc08d23ee27fa751d4f31d464bb24ffc0cf15da20cc57d8b010f4627fc2e893589c2b11a423592ec93ff033c576883315f62c043d18781011a385432386450a8e5234549935926b60f1c80589ff08d60734ac2548d819e2bb44198afb16021e8c6888ab89c2b033c576883315f63854580546f9696220c1128716a697088ca4d4181810e00642a481810c99033e06791f701194c6e54d8a831a0229528fbc8bd1d1d46d62b19572a1672a343668a8e9b2b087ca974d6b876e047261dc61f2695033e61d87d71b2a2bdc067877714fe1d0c6b59017011a)) (q (ReplayFast.packedGroup 6 0x2ed41c68af518ee17f457d86cb16022b246f8868b1fb7033c772c665173a426a6f8ca0d148a273436a86d30b7e184467ec10b167a44022fec8c30fde4a4442085fd25d931de5648bb5071a2c0433285bf18ee337655383b3081d31de5648cdd15712ed68fb8aed159231dc4618bb5181a397c70a91a098ef2c048098afa976b230c6f888b2910b1ef444295cb1fb61c5a1b0c6db2119057e0a2815f0d160d8454790f92c022be4a7b95ff176a32421b0d0eb21f20d8484f8c77155e2aec55e9457176a543a63bd0f906c2427c0af868b20f258241e58c7721f2057c9408cfd1dca53a267ed0f925020c9c0af8f831f020f2c906870329d2111c42e8c230dc607746b9950700be33f42cf942d0c963e8c2bd879aa0f343e41b0909f02be1a2cb04836102be1a2c83c8adb22c33e1454e507986c2057c84f868b22c246f4a8785bf20f256c28dec7732bad4586940916119822a8284fc779176d0d8687c83cb02be1a2c35686af24be1de41b083cb24be2304a6595e12c061dcc84f436191820f2c233930906c254f284fc8c12bf616fc8de901315422d8484f51bd8b7e2a945b0861d14c543ae0af868b150a43ac54891bd19022a5a8dec15f0d5a1abc4608f37237a4502875d4bd0d5a1abcafc914097d30f3c5f44d49a90a3a8a207c8551ae22dda13fc22319f9051613f8ab915ea2b24af3840f0d961b3457681451f0257bc3de8ce5249e5574a679514828b2bb419a838d028a2c022fec80711860c1c3da8d48881f103c13fd5e704fe43e42fe8ab52b0e2bda2fec68b066a1b3487590f92c0a2af4559889b0fb217f455b5605a1d65814b03868b2102582658295b51135581619a94bd8ef22e1410045fd8eda17f25c2c8cb07aa0c3c5c286b703be3b0a875c6ad0d5e2304b0290f9118246dc00a8017297909fe8758ac515a609fc55a56018d5a1abc05688c1236d43aeaf3868b21d65804b048adb19022b52b04d60121d65824b05960d07ae43e455d89e128ad583652b90f90b7e54d4680560b84fe5826b0090eb2c0f1a2c5638c811599580646086af0d5a5804b02d1b7235d580635686af2c025782b01d1b72719580687c827f15b2551c6eb55fb98da566c8de55e1918246dc6a350eb99ca43aca038aad2a6a34044378a56a1d743ac437c3d70c3a21baa0ac61d282943ae19a8ce52bf643acaf055ff91961de45e755fd9a0e29a2875c27f21d62b62ad8d5b114d157864658abf2bc24aa410055fb8d161ab435795f9271a49346a391c124da0efc233953cabf311a445f91a09dcb1874023877f1f5e1adc0ee81d31dc9395e3bc861d1cad28165a88a04abef15d42dd55f58f423442af9c3090442292aaf8c4ef00d1579e0af8ac915722bd406783352bce1b2c3668aed2bde0e343de8e3304021c44277822116965032af7d081160157ae59e891712a257ac2ae84deabcf057c207c40f159131ee2dc8c7aa9ff036c33385e8a8473f2c9ae8b3f20da4fae06d85e8a6bb1e9c10c8b9a9e47008c7915125909e44921a8c74906a14a3e7ff928ea4c3011c9304703912e508a380c7030e0122264448ecea19b1dbc86652c788724b1a959c5c126b910be21792b2a6d70dfc086810b27d545167fa9144a07f1e9c81f4d419fea3502068d0ad01a10d469328350a12b455c84a4f438e9e3d0a760c17f1d81498630c94fe945700dc5154e8da4ca3a32382c0390e091c0636c87009b930ecc9304a3d8e8a28f2049c0931b9100ae00b802a911322249b552c780c64b1aadbc7471f5542a61df90a8944f0cd4513546f8daa579a8ebc01723ad50ae36d942a86b351bc1ac557588ca56da99dc45d26752c8ea178b22a8ff1d24aba4db39b663eeaa3dc08328fd4f660ef947aa05f1d449ec4dbb8ca236ea2aac555205d3c9e33b8f26ab4b018cad255a38612568a6d0c6d51b413d3618b8f4ca2f345e47c653298baa4ca2511c6d9144501ee2ea807aa3d717448f54c49875a3122959c327256551d64619474ab2719d4ac95433876650ca97cc1cd25f1429619490a4a50b073494251c78986471a943c2c3250d57b659f88e71636579c59e4a4b87a6292aaf5c5bf1a021b04364869903d5539647390ab167a1a64a7255e99786137aaf3c7dd04761c9229dc7db163512fe25f860f0d2a14eaaf2c89b0e3a4972948c7b52521578e3a38fcb2642411c50255db8146446aae5c6db0f7a2214389520b89ee482aa7dca5323d22a0a816d41115aa298c871902ca94753ec551415fa1f2057a597cb2f157d43ce111838b85160a1c181825282bf033c1c583cb24be43cc0af950a90c32784533415f819e057c1c583cb24be43cc4308ad315aa2b6ca518a9d0db6521478e85d713d5528e3ec8b25155d21860af838b10c22ed602c83cb17692186879950f019e057c1c583cb24be572ca518860abaf0f2c92f95d715995766111952eabaf2afc63b95d69a5b172c69655d7abb62ab2ae5c0cf02be0e2c1e5925f21e62be455e90bd159a2bfc55595cb13c229a2ae5c31d149a28544ea866510aa350c88086d30daa033459e54ab84464b5438a84e526d943ce0678bb70717057c06794ab22222f3c460950b202a057ca558059019e057ca558bcf118244441c58a9721aa34ea1c5c38b155a54d4a0395ca8717033c0af94ab179e23041df8201241a1b6c879885d1e3a3d441c58039091a) (q (ReplayFast.packedGroup 6 0x297a9dac5d700764ed2a88d287080d53ee38a82c10e21533e55583331545518ea31908d810a021c8465415844a0da29abc46111654cee04390ea9c732a3c54b8a951c722a3297bc06500c61f52962c2e322670bac3cf50c39382280451c8b40a15331145784f03952a2aa418a8a951552299c76fc3a11b25222646388890131393e1828e49848e0a226f8c4e5206536e6ad6840699c70c141444cd5845a0e2a606c5c3213a17b2426c5330a6215c42dd44c78a62131c62f483f865a11b466a470d8cf62d2c60f88f48c875444456429190be0514321829108c23924aeb42918c86217c0a2870d052220fc5448ec7182e4d5c4f5955104521eec59d483f8c860a44569870d15a21b3455f95ff153a0c5460b8a73042e1d241cf90688523190c3868ad115b62b4c87c82908e1b190c42f814519c61c3476383cb107e4444465933b044a4a4492787b5271a393c861807e907f190c42f81450e1a2b6ca67960b2af91c363218ce32a8e217c0a2870d0eda1b6c948924f0f6a21348588713271a281c3e4845f02fa5252386cadb19c62b64a67870d0db60cc44f58db92aad1c36b0595968c87190c84f883e8c8720fc465880f10be051432184611be257e460688b322661a2c67b91c110de1c32321c643107e3394aff8f03158a2a3c5748af72a922a8c2df8ede9e0720fcaff885f028a3c0c07c8a8714e22a6c1cf831510de4b12781c83f2bfe190c6728f0325ee1b342df88cb10de1de4a0a88691b0a19948545415a9f62a5a97bcaa115e21a5c8e0886f14bd305e4658c169e0741f443792f6907f217c0a2883f1d8e10941e58f031182118492f933b094609e49ba4f03907e0f2c42f8145065210941b280c90c8643e4b0194151e05580e0ad95491a853c0e321883f21f2056c1e5885f028a0ca4212836501923c0cad7c6651a8555ae57894891a753c0e41f90f90c86056c1e5885f028a0ca42128ec7160a41f455495b521963c0caa896050801534e5b08a66a82b0f2c194842506ca116c61188852a0d4bde55490cba382299a724c461118210ac04c8679148b4da444448719a0229a241fc64310be051487c883f118211844598e4920f244cc34580171a8e35cc67b8015238200e492683d7282920fe32190f902b6542c332885f028a21c45228a97107e0f5478195fc948b19942df8a45151e2ba45518edf862a48ca522d4d31dea2bac5228a9090e3199419683bf185a221407e8fbd152e2be45788aff0f4621c46d18a8090e330b422d9533022e57f2321c85f028a338c3218ec7084a0f2c76f876d2222232c92f933b0eda21c41129291249e1ed4727851d10861f5c69d8995218656ba76fc64307963b7c46090ca9dbf190c1e5885f028a0ca421283651d8e08942128329299e55ec0348685088e117c22e81b11322310c9ce49918a9a50bc32546439322217c0a2876d19c61b6c92787b509a61c4c4268a070f9213949a1864313be426c4f3484d8eda21324c8c85f028a580c76f88c108c241e489992111166351c00b926d002a1a2c8e089e113213b7e97b8ac51dbe2b1a97bc85f028a580c97b8af915464fe48e089e114c14bde42f8145299e4d0c36d956b2c0e55ec19892f7132a555cb07c7a1173d58366b3864aac0f581c42f81452c06111cb058a9715562a0418a839f16c5582e2238702a5ef1b6cab58703088e581c42f8145299e4d0cabd8331173e1e84aab960b0106020450392f6ac171b6c87a5607aad61b6cb0354cf8db61efc2a394cf285e5572b03c7751dc955ae671956a93c30f5c4f055578a9e555c6f35605888e228ab01c6db2c030cb41df88851e3a00ec6164e4f89d2393cabe55fb8642235a861c17f0bb20ca404395ef2bf60d7c3218f33218557ee0bf85d9018e3e2c76055ef81c604540635357aaa208a415f864282b7056c5624b838faa44745c150c382fe17641949357172619341f78547218551b6357946c8f931f2474c555f80c608945c84d219a422652a67c6db0f7e151ca4b955d1b7e533c4ba864d02fe557aaf3c329253e4a841b2822501da01a2782c7731e093fbe3df8feeabc31c5c0a98712abaf41e49089587a1d64e32a88c63b0809543e83c921121d602b2a74cc510a0133de51f80171ae649b49d78cf6a5333fd4360858725321fa2115c79f285e08aaa5ec32d072549f66838c25020249f2984ccf30b754b3e27d94baa503238447380430426098a386ca630e1a22fc6069133249949f63318ffaa49f1db41b051338d5e11d44594df18e1a22fc6068df12266351a900c667237b07a436151a1895e1bea877d0eb1b6e41e683c833102fe43ba875c0850d5e4234a364d1b8c3a1dfc68d508d8a9e0b8283cc807053202043718e938a9e1e7a724c6ad24221534402942f2862193461c911d07fa1e6a6f8c4731d2533764d1850098ef30e488e4bb5918a480493e4a458b7e48e2442c6e3259d18fe60883468bfb0a445684333a9a62aa20afc10d2a21056e31f8acc828b05140af8ac915ae2bd454985fd1606056c19986cb0d9a2bb44428ee516010cce0af85fd16062b5c55c8145152654b40ad83332b962b242df8b011f0a199466e433395922bd45768a45160233941994a4595ae16fc8678a0d148a273444f8fcb2afd17f60af814515262b5c63b86cb0bfa2a9c23383270766384478e85d71c9239bc90645fd9572) (ReplayFast.packedGroup 6 0x3b4687e8fdd14a523ee7688a53151223ec54155738dbe1ffcab984b92b55571e5498ab91a222c02ad5c5d123762d4ca7780b90a9e020225cd3490d5e1ab434580c320f2397c7bf8a3f18da00549c6803f003625944a785f10972193c33b93050c6656b46e090ee897341e40568cf70ba212e44bd940103ce0ea492644b9a0f202b467b83a303cf17442fd91bb0c3203249268b611f4e01742e584b91e8213f40f38b1ea10f094c1414e9d87a63a72591c5d12b8e421a216c4f106524c143398225085a59a4ad58b23203a005c2fa8704ab5711ccad5566b802e1c12591c4f12c222c8ab34c47502fa4692b33cf7f0e0959961d78ed0acc7079c86b566188ee4dfca534f8989923e22b2fc5630aba1b02a34d46915ed597628284d0acb71e04024852eacb31dac1415657a1d64bb2b2ad627267d51a65798a8f156a540457441818ba202242a6818101061e6c7c980eb1f4651a2a07cf8d281d345608383a9230a3452b29c17b0c99594636d94faa10f1744843564f90ee2bdaab0c8072ac145c63699170aa37546c1f4564d876e0e52b25c23d1a590c2e185821f0515354e2d58d52ac93230c4594d35917a34d2b23c0f106d55916185828b0582211ab21c3cd25a959065778a95242e29fab1ec7ff1d2a1b7c9828df52c7a58fe2358096858b2bf43a88aee84cf0c24250826705891c263848152ac7b11a4826526f918649baad4c8bb2b51573e5768b0114fa2ae455395cf152556ce2b78892aae71ab43578096aa431b845908016a9c31b64275885d0662556a6aec1ef1ab951b6124900ea677092491e52d388ee53828d4d1a910994b062e885fb0c0219cc78380e50dc61c12939c05f0735462623b88b69eff1ab435780169ef3174435688050a9a462432686e325a525ee99d90790ba225ec8a086e30d5a20148c44993802a005c01c497ba0f251b44c9914102fe25ea630c6db219130a614a82fd05dd2c4e072860087a3186c2e892c101e20f44ad9861b07a22c4c0a9886c98430c7408395208a93174431a8f070bea216437180c70101030e4609273018649bc2a48bbb802e1e0e00a8f7e8a931ab463040c3918215240619273118246dc00a40f58ee62eea061c0c324e623047e986db0dc646dc4ef8989010603d4458846112f2185c72094cb073a2ffcac68f351e6d03d637180830f0600fc01c8cf10ba2185c42681530bee03d22a4c6ad1851030e2e8885d24e623042a480c3236e00544bdc6ad1841152693985d112f61ab40418549196e36424bdc5d110ba49cc2fb88c11ef246dc00b80ad2ae625ec1ea86171c8155ce93685f7249a005c4f58107062654861d2823907013de693988c12ae6119c1df88b11ef2548207ad4cb01e958e623383bf25d149ce46086af24e549e64019278ac53092c1e1939eac2b5854264961aa6f74dec76e54bf8bae153c6c8544d90061e7a0c0c64d0c8a069c0c04b8385220b645c186af08ea3a529fbc8c108c235a25c1c2910ece2e0a7bfca3f007e17c25c1c2d917061ab47bf9079002931ce1e88c729eff0b645c186ad052241e400b8cff8dbe556a5c1d3f717060a443ad86df27ee0a4416c8f7f19fe1ffc04b4cff85b20a44404942f01062c846be8cfea7ef0a4416c8f7f0bb205fca5f4f7f88e641325c1c2d905221b7caad8b832906413400b4b839012142439b42d985221b7c16c463d91962f3a16cc29117061d84b11863d2c720a445c18761170a02146f587ed05b12e0eb1c93f705221d9c31e8291170632bc19896171efd2e0e31e963903be05f4148962903ba1a2ca26807f0662031cacb91a50192151c5c182d10f2e193c3eb889b159a58ee6a18adaa89b153c31e96390522077cb1482d1187244743cb87d702fa021434585050e7a13442bb9289049e431c07c889b289a2b6ab1cc2910c7a1d9cb1a86b6ac6f2a74ad3860eac6b168c2d38736ac671d9ca415631951a58be5688aa11022297ab15cadb152e2aac4088a689a3f347c55f55fd959a57f456d5627852e1eec3cc4bb58e6a211a31ec2910dbe2ed431e96269a2f1424268463da85e345c42e863d0105589e14886df176a0a4422f94830ece0a42b11c5d70bb2556aa41d61b00f22e2c39c53a59b723b0268bc5d91a2d2ed6a418bb517260a443b086df274a1fdc39b850901054e965da82910ec24e92aadc03d007e1cf29d2cb9328c64e943f68f2d012e3d240bb942917dd520e14896291726589ca41955b2c56588ab16c50725352c862848b20ac57200481485091e91556ea4182912c52556cb14875b274a1efc8cc959702ee412c42d878d0c9958a6444961f918e3062a41d6272c3e520ab13c6df0521520e5b682911f1a00f401f8f490102520c39e5625918e0262b11cb470c8631dab10ca8d062a2a82b0fcb6d1f1a020aaadcc770ece4e965c99463003a005c01f93a51e9147fe28291fea31b34342974b7f96fe190e33c933d169619ec59682970c852dfe5bf885b231a1f0c2a3955b11252dfe42e956316fe1f14449561d95862b4457893fb20a1586e39e8a430e6d5866400809cac2f14142728a16ac2b16842ce8736ac27555c53356118dba020ab03cb2309ca020a643c331190d5816160822cabf31ed436d90b0abaf2acc55a8abd156e463c55d55ad8db60a5c8cc879cab4f569c54e45fd8bfa2b4a6d3c3151b4d555e5308a63231e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3cb29801485df2c4c061813900de01ec26984f105de0bf431a842d019e2c3427685d110221f5c4028015036e05ec69b8647053a193c2f991a90972011c5e980351d1512e625c946890232c4c177813909e201bc17e88e910223a5c32788fa9023030c09c84d309e201bc03d82fd0c6a10b42e8817b0c8e193c40848e98c6a174430c80e5116e22bc2358489091e00540aa854d11d12c4e03795608c6b41e4589407b8ba258f474a86df0ffe2caca12807a85df01bc69a40b98eaa29ea03dc079290614443a0406f8d5a0bf4357801520f21a2c04f813909e2134c061934901722c3421694691fea18d4037832f1e3a342c365956d00f62bac4e08a8d15de2b4453b90b7062e0eb468884110f5245c4878407ba6161bec6ef94dd042e1e8c548406f8272134c27886ad05fa1abc00a90792692030c03d80b9161a10b4a3486350d163fd44038dd908d20bbc985806f0f424c14319951285df2bac4e08a01151a297c5778ad1154258bc7ee910080df134c27894690ba24c2c3668d9700de43f454887a3152901be26984f126161b3437d82ad040e55b45eb86351fea0b1c9d682171bbe0c0c177822f17a6272c39287270ace01bc3d185911a82298a177c4ed09c630a4177828529e236426efca7f0f4629ea31acab715763e1c55940b98d5a1abc00a88070ba21b7c5a98f070172377c2ff407b818604e427893490d5a0bf43578015100e41e427684d31e4e4ca403486350c663c1c14a95130d96216436f87a1057a01ec586842d01fa045c6ec846905de08bc76086f7293d3b0637b83811541377e28785210e6d052e2e88f79029510b657d8aed16021e8c2164d918a4617fa69bd4671b9912e66c886cd27c61bec10b944529ba3d5453d42fd85fa030c09c84f10972138cab242fd85fa34d225cc4e304e10bf6061813909a613c4271827126920bf404092c0885b2bec5768d6d15e90bf635786ad20f243bc72f80ad22fe31b2138c6df0ffe3d2209cc0c304e212e498286730cea58f409c945105fa006419580eb085a033cb288549132634dc40281809a6f16ec285965a932703ac4bdc32b2859152694392f2885b174483c8f791d810bf609c945104e212e4b1e8675260a193c06185d1085a033c0a596510a92264c0db897b0fae419458684f71366384417e8afb15da370458042fd98e234dc3948723006a21dc42886cd1afe2bac4e08a3905f934de5748af30f46593a638caef18e22bda4bdd3052a4601fa2a4c085297e0202216c6750ce6030c83c8f7921d6152421680ad002e36dc9768c6d0bea1b3400d902f040e407209cc27109725584b1e8675260a04e458980cf2ca234dc0618271097258f458685d1027225ec33a956116264c1414e864f0fae20146ef8015006e06dc0bd864d0f1e3c747c44d3784e212e42e8813912f619d4ab0864f17b223ea408cbd92916204247dcb13018622dc22388fb1023376469b95031eaa2a145578a5710222a6269bcad914ce2a5455483af16c92c4e7bc90eb002925ee30c8b12827309c425c963d260a04e44bd80cf2ca212e42e88271027225ec0a580c32c7a558433a864f132634dc3eb8ddf09ee419650b807e9f13535c745d4691bb23a2ca81887b1eaa455c4d88a85155e295c54c8ab31a2a10648e14e8b9bb22bf44e88a4915de2aec56c8a67152a2aa468a904f075e41926efcb0d28d21c8c3668d9195d62acc7aa8aee9a6f12e4327867504e255844bd85d102964d644c94bd39396540c7aa8a85155e295c54c95bf17a5272e56c8a67152a2aa41d78bd2932731b400b949d1b6d25ee0618271097258f4ab09305053a19d43278f7921d649344bd92ed18da02b400b8cf7271a0ebc18a894f005e006c4b281070e963c845b286a9230a438411c8d371a2a435c3eb89392a4d04e613884b92ac258f433a8673260a030c2e886190c0215240678c610272052e043854d1b2104e658680cf019216ec95e852b0272011c0a584f70a1626cc2a7917904a2282c1cc87d72b9e3764a3487231a7242cc5598aef0822545a2a4cf7921d659aa25cc2710ba23e3432285470972377c4e5807f1d1512e61388b2285fb297c5508ad11a2a4402138c6ad0d5e12e417e93050ce618cc2dd854904e251447c48f7f147e005401f85f113253e26a2886330a924c1435688072a263c1c94382c10dbe1b8c4d98da91325152698286770db650ac8cc9085100e5312138c2fd1f12030c9a486ad05fa19cc2dd8633260a12e43578f0d2582201c14a95131e0e4a1c42c86df1366596c6858f8b0a9214ac2348270a5831abc3568c6d235e45048eb8d108a93201c2a44f898ce6174430c860101ca599c40392c085fb12e42e8957305fa50046928ddf237653bc2a785471a1a3e24034920f13271abc35680c32cb6020451f89932b45342e1238d0aa75b376454889e914a62a1454a8a89150644045b28fdd8896345217ec4b926921abc35680c30ba217ec30c82fd1cbe31b48d79141249a49fc18b966485fb12e42e891bb29de153c17e86db10ba02e4040447795ee2a3c6888ab485fb201cab984b90ba246eca778f891a1a151c2a785fb0c32030c9a4868b161a596c04080e9017202d47ce806910ba0a54365878908ee0bf447dcafb15262ae4576950116010bf617e946888ef11dc9d642fd85fa376423482ef045e099c393840b11f6) (ReplayFast.packedGroup 6 0x42c3938b1f09b212fa25cc327072635ac1cd44458d32237c58d89592bd2353c35c944920d90e3668693bc8603201c8c4413980de1ab435781391efe28fc00a803f060217c414843018d5e1ab409c8f7f002a4e340378d470d16397c180838d18da516c222926d19ee46bc6e4908122811116056806f1a8e005401f8965129e00bc01c8181003620cc2df85e709a640ec29741818b7e1d2c2f38c512cbe350c6b1905116c2444c361810d09fa0654048818128de3fea1c6c1390d5a1abc7bf8015071a339400d438d82721ab43578e5f060202b42228f7f002a00fc01c8d73147e01bc407838d08ce01b4a9e8781077a187c426444590e601bc35686af1a8e4e347bf801512ca253c01785bf0d1649b4222801b1bca45041d1831529fe358c085838d2bc636da222c06f0d5a1abc6a3938d1efe00544b2894f005e16fc3458d6320a20e344eb8db7228253fc0c0c10b09fa13ec0868b1f0e9616fc3668fcb03021f74986430182721ab43578f7f0f0506e651f85f0827304e40378291037234f2126c0331c8d082636f876924f106e603782910dbe1abc35696328273201c83c806f23ee06e473381392a8e2b6456a8dc115a21b6c80a94291c2104e612682c70d16079c345806f23ee04e483c8145049a06e42df88071cce0b1c57e8a4915ee27445088abb20a2358c27b80fd18ea13541808a9514fe0c5c83588550b7e53fc82884fb09fa358c36686d524fa53943318822837341e4037813923ee11a440382c70d161114557954715b22a740dc820915a906e618e89f9137237045688e370db621dc7ff86c10d861e8486b8799089606e414683ea888b093483c813923ee1a2c163827103cf19942df8e371a8641446b1914b0d821b0c2c181e684e3292457b89d115762aa418e815f8b7e215436a905102be358a126d07900de04e40a291f708d20b1c3458621136a28b44fa8abf158a2b2c556824d158e2c3c0bd8a9b1c6e4404487827109fa23cc22286110b7a213c69684b9150e4dfca428a711586082c81744b980de2b1c83c8aad1596201c6888dd70f421e8c3278ac3114e1b6c4f38799065e0a346858da114e1111607e912d038e31d46238a8684e327d44da860f0c2a213c69680fd0e4e13541198a70849b01bc8fb8acb027211a4403868b0413230c1838833108a212c3d085ab04e105ee18e8e371ffe440422284fd11e6043422586112c960e1209cc06f23ee11a483c817b15922c043328139049a5324193925916a504e60378ac90cca41e455c8aa7063a01bc5648ad70b7e1abc3569233299204e4576417ba4de01bc8fb90790d5e1ab40bd8209155e2b54aa38ad91b822b4409c9412841305ec36f88070d1608248609006841305ec2df86df24de01bc8fb880720f20b1c35786ad0d1630ac8288d63229613dc2f8961b101650a411782e30e861e643cf87a10a9e19047a48209173e358c07e85bf15fa2aa453f8b61021a299c28e84b9152914762df914b29fe41ac86b90950d8e4364048420998562adc55d953515324d4c53788790d8204347148d0921ad05ee36f926f00de47dc234880720f21a2c4da8a2d13ea2afc5638acb155a38dc7ff91010a3a093480384f70c1e185469680fd02f613541cc8a8714e20e741048ba08a3b01bc83c8aad157e27d451689b50dbe201c163868b15360c7422284f70be2202ca14822f05c629c43cc879f074e1e842a786411a3e0e046888f4901fa2a1c25cc0e329e9111630a8fa7021a208c86b9102885b235c4c343018b7e027c88980810bd6134c50b42fd8f7a38cc384871685df187c0248c5e8357128c254934326b60b0c0d5844484e321e4363840b2069079e0dd81270121060627d810d021657b44cd87a7041e1be20bdc32725a504e636c875d2c3650a428293c681871dac99d406f80de1fbc061813902f619dc9828f2d1186079a04ec6df013905ee0c0817b018601bc09c906f0fde17445958647281e4c3c97680ad04e2500475e88c31cce4d6c5f988b524da5634223846129720c748d742718ba22cac061818102f601bc3f7940f2b5231b409c930f1d2e3e348a088c31cce22d42238461145e46bcafa92ac830305eca3a806e82f7030c03781390fde1a2c35686af118605ec72f8f7f002a4e344a78965030219dc9828f2d03cf0c34422418180de030c09c817b0fde399c936930f015a41bc2e881812282500492683a916c23e9c42985c90b9613f47a08b65163e111c225957d235d06060378e6724da030c09c930f015a230c0c084d309e236dc366874726161bec3d08217255a56320c0c3a3261e079c056417b80de230c83787ef0ba20c1c234817b109619dc71191bb0a3a17fa0bdcf2d00d20c04422414b808e3db209cc763106501ee1e080471c9d01be2e8813909e213b4037827100f6052c19593490c6a033c17782fd0302021c0bd86472bde17cc8d489930091060600a8e97100a060498242fd84e25582177c42d0fa9052e09c827105fa138c69a814b00f613c426980c32aa509c6037813909da13c42e886ad0d5e09c419580eb002a201cb3082ef26523e2c063864102ea01a47d9842d85860b046d442efa60a18cc2a48fb284e31abc356806f027213b427184f109a6030c13882ef085a528472f442d82720bf6271808085df19d44e7958080df01bc17e85d116260bbc5ec8f1d100a)) (q (ReplayFast.packedGroup 6 0x586a420c7bb1eba211241ec2250e25202e00b94348f0705a488d46ad8ebe468a320ca571b4e2a1231fc221172112fe23888b288f33fdc73b881e871f1ea41c741398b7e0e8c9908fe31f9613f428e8b40812f07bc851406f80de025c09c8e3f0521111665c8aac87bf1da46a2423b95962b1c6e08ac28457134c2f6417b987244749c94145956e2acc55d95351b81025e037822b012e05143ff86df02f615346fa879f03f2141c3a0417b845604e40378097028a1b7c356823a81a318fc2f34097812e4844233809702721ab411588052422111c457806f23ee05ec067848d1186034455f954715b22abc5698a9d15aa0c74a5c90811b8229cc5448bd715a103461158097100a48442a680d10db637d4138d17b0f3d0346037822b23ee025c09c817b100a48444578489091a230c068854d192209c42df85870cca21dc4198dd725ca2a34365840e84e301bc5568a9b15862b1c18e86cd1b82215432785bd1655034609c80cf0d5a201490884470a9a15fc037862115962bdc55d8aa9063a52e453f80d115de1b6c6fa879f1f4607e414140d18b7e2aa457b8afd0a3a1d2c55d831d142227445248fcb0c1609c446f8b1b12d212fc92a838509f61c84068417b827208ac8fb80970a9a201404386df168e23ec6fa879f1a9607e45118a32812f01bc8fb822b0d5a04e40bd83df012e119cb2488b70fae111456c938d0c824052222c445019e1b6c23c8ee50f051e461de811903de2d3497447838b7e2aec6368afd0e961e0c32087908f071b5480b87250e4629fc11784f70f0655d23c8c5bf152a53fc18b874b036e28444e88a490dca1e4432786631f1a54147378a672a1a0ebc06c8ec91b26134c4c9840d040e3ba484a4791952a1d2c9678a1113a21b946a78b5117863fea222c9b5145a2afc5658aad1a8e2b145878ac7216e44049678445150e1906a4283b310164832222c90f036e27d44da8621062e10446eb864f1f1a54147378a59075e460c5d08b3d02d207dc1f443df82f61b6c03791f704561ab409c823b019e0bbc22289b9146227e4aa38ad9155e4e345698a9d08d60c74840964915122b5443d887722021e8438891a30e26134c53992eb040e179c11c83df109e081482a444580de08ac8fb817b088a04e435686db04760bbc36d823b1fb514967ff951f251d111609c86ad0db608ec03782ef18da566cb248139019e11e457e84fd0e962aec554831d13a2292436d86e5116e1f5c967844529724dac53f83a30c822a5442d91a32ba252da222cafd0e964b3c27e8aa9157628444e88a490892111413844798db63b9457b42ef936a28b44fa8abf15962ab454d8d47158a06dc2359649161e2b1c88082ef0fb65512177c31d1dda4b3c696878f167a08fc224810b070908ee74a87ff2c7d05ee8fb822b00de1ab409c817b012e119cb2488b70fae08ecaa38ad915aa3704568423b961a324423c8709019e4b3c61585bf0b0e13f41778665213642dc8a8887b10ee104c8eb8565167e015447381b71636256426f86cd261a08ec88a42ef961a31b45778c71261a13dc11787832aea541473782ee88f326d451689f515962ab46a38ac3158e42dc0db930d209e3ffc3d18c4503ea344484a951882f701bc11586ad08f220f4037822b23ee11e409c9649192205ecaa38ad9155e20cc568417b88f201bc8fb81390d5a08acb248b0d192205ec3848c2b09fa161c3c885250cca426c43d90b7036e454443b84130aca2cfc58d883315d62a84695946f063a4f7411f92cf19fa0e12419c6cd1b824ae23c8c06f045647dc5868c910b7e161c27e8c2b0e1204e43108a4915fa2aa4577851d1f96182c13888df163625a425f925509f63bdc068c31d1dda03443d38fc31735182e3ee88328b0f2aec5599013156d05ee356806f136a28b44fa8abf15962ab454d8d47158a2b0c18e81b70e8e1b3442a90b70b0e1c9c392860b0c0e1f5c1c288410892230c0bd8ac68b0f172c2e4823f047a2c7c696899b0d2a469c48b872303d6161c36344798d5a04e474a87ff0dbe58fa04bce950ffe1b7c23c80968f073e347048a1684571ab409c806f04561e0cb2b88050a9a50bca18864d187205dc0bf806916be27723c1cb7f25da423423a8791109508ae356813900de1e0c4c3822b2b0e20142a6942f2862193461c817702fe01a44f58b5f8dc62d7a4c3c36d08e24844a318cf6845711843c181391726518c03786ad0456543c90888b71a8e31b493680170fae1fbc4a7802f0036516c3a58d4f1a862f0c9678eed01922f743728987214a45042128365079249340668ffa97bb01bc6a38c6d202643ba5bfc80517ba22ba3c8cb7f00fe1e44643478382721e0a5eec54d285e50c4ab18883052e1e6a115ce950ffe1b7c23a88af012e15346fa822a97af094c5ee4bd3953a0e8c5444b13954a0e8c5484a2f91d6239c46b878f021646124d1c16907d1264e1a4834b081a48d24c3cfe316a257ac6a748fb8fea38c23c1c8bd26ad0f3611183cd06c513f627e878291d30c5492e484b88ea22da419c23f2619202e193880a9023092c807480b823259323c7c8f3167a042c4d147838d2a4142384c037006649544fc40b98d5e2bec05c8aea8d5f3dcc8b68a7c8d5b04e4ab04641874e0e8c1d48a7f152a590c5334635863a48ca2a4c6cd1e25147634c90e8897f1a6436685bf0c1a) (q (ReplayFast.packedGroup 6 0x4f627085310a5a1df42da95f70ae6224a09bc88d0af61a0a091c3d301da04560f8827c813b04f404e83d3008e048c08b832705de14540768137022a10eca2f9507043e09e403484a109c24e6c2818c54822b14540648123064e0bbc08a813d0efe0e4407e8d048a2b048c19382ef022a04f43bf83910efa1ddc04e80fd07a6011c13e943303c61442177c09d01e24c04300942d0aee5002091c09d05de340c078930103de1804a0081230aee25ea177c115027a1dfc1c8877d0eee027407e83d3008e0bbc5df812303c604dc1958cd70a2333d43c888a90a222b643d18a3a8a23495473284f715ca3b4c84d8eb10d910e46037808c85df04f43bf93e50efa045404e83d3008e021c04281db03de077413e80c901da02f40338d570a2214544d9850b09920bbc2bd86d705c230bc34042ef83b602f40ee8085010e4f9407e95250afa2cb41c88b290b360bba6abc1db017a032407e950709c214b42b985750ad25494682843b112534162cd8cf5957e3994560459b897238c42f442ef85de2b2225cc5c10b7e2b3a1c8c8cd094a102c6df413d813a0f4c1c881ef04fa03b408a8119008e021c95e81d503b6541c09e838b0a620d6c10f835f1366132403485750806505a1c8c115013a03f41e98047072209f46f28e1103e212e46b98faf0a0616942cb803b0a6a0cac08b8cd70716094c103821f051201a4187849f091613b445a8e3e897302746f2811507a6011c1818289048e36421c8c115013a0f4c02380e301da04dca83813d0a62140c6b981230606392209ed50709c24d6c03483090721045604e83d3008e1dac6d481151ae6141c6f285330a6203c407195070b3613942638c67024504563b583d3008e027408a81db03de01fc13e850501da14cc2988571017b4d6cac28068813b011c30c84b90ed602740438d05081610ec6ab935a813b011c1e984b90ed636a404e813d0282186430e8d730a0e02f49ad8cf506d6099439e8859285933d69ad876b1b5235cc283870919ea048c00c832b19ae13d4255852f0b6e233205ec4b90ed6011c05e8cf89b53092418182889aaf03f408a807f26fa14149e685d71b7d341609e84b90ed60f4c023814106d638246b9811503b601fc9be84a10a0a099439e4cf98a0e28e62da852e817b04f425c870907a61864270857700760cac06080bd19ae0d9467c840b01fa192c6df47098e12523a04ec4b90ed604f41e9809d06d6292c23f84971ad11c262778dfa813b12e43b583d3008e027418182650e1102763b582890492027423581dd1d2922a65708e6515a91e4656e8e6515a102769b9809c8e134c746b9811500fe4df493a44b9828204f41e98da91cb60dac38484611b7a12846ab93e503aa099425c47099b520f4c30e813d0c3205040238e111cb63a2c45e8e5f06d6081c03788a9094209e41818e971da63b040a2823b1a0a1c246b98791279e3244419802514722a8456e8ad115d63ba634681809d832bec57a8c4515d93416037823b270216642d18d05279d3a5e5658ad915ca22ae328868d1a6922a60378e8b117a1a041b5821f115622a4234846b08ce12346b993e5072206d4293851900d215042d44e8b894a11ac23381231cef0cac1b24e5f91862fca72dcda900de186407e840b087636fe6df8ad91cca2b926dfced310f536a602383d3027a384430c80fd1cb636a41b5840b087636fa708d34b0eee43ca6dfc15b23b201d26d4c3d301fa04f430c8e5b1cbe081c1118dbf1c7e4d6c66b94330656048c0ed8d5d04f236a47084e5f90b24f1466b8207044638fa72dc141027a0f4c023830f0efa292c1c8935b087236fc2dc8d7b0076351c796932d108d36fe11182070c3204f407e8dbf0076397c2708e5b1c7d397e6df803b027a0f4c023843b19ae50cc42d812303b6357413c8da92799396e023877d0b7236a42974dbf8446081c30c813d01fa0f4c023832b022e335c71f877d0b7236a46df4e3f9b42056c2df861100ea3ef487190a915f136fe111852f09a633e427085790aee00ec19580c119ae36fc187884705120bac1294dbf9b42056c6a78dbf1c633b4c3288ae49c234f9410f82230c3a04f40a0861907a6011c9ad80691c120e440da830f071a384429784f50032048c04381db101a12944668c2f11064d9a708c5bb010e38444bd81229c230c9ca1643919c120a24250839104a53826044808506060a2403c84a09bcb0f4c023827d0a6614c40f885711bbf4d6c9e080689b530f4c0238da90512377c6c88e6f022e091c6b98503007536461298089010a36426efc32b064e094c04281229b5313dc07e830f060636a41958329007e1324281880d1f2536a618783d319ae590c6d0925502b6500c24a8d029b4317f456d4d9780de1acc45a4d918a1600640914d6b960a311457f4d47822a35160f78b4c9a7b0ebc18d8e5a9a6f1b643ae87109a6b353c35a86c109a6482a68fc207282e1b2c37d4b37814a066c59b49958ba617544ca4d0b87963ea267ec5c115cd32e621d88c71119321e1ea85db05212f763bf83cf29552f5e4298321063e184c28e899a96ff270c2f54b5f848624ac49788d300ee172434a84f90c1d2cae42c9486961f27f451a953f156109be2e3826e94671b6c8cc8717044a1b5c2b6806893bb51dc9c94993845e48f24c3d0bd0a3a2b6a0dec1bd03760dfa425c6d90ebe) (ReplayFast.packedGroup 6 0x61621d8581024618641e9830f0efa339463c92cb24d615cc341402b824618742c08619013a0f4c023802b004203247088b4d03c607bc174832b0b6a06141878a4709020d920c2c02b01920f4c04e81230c3a18642c08021008e38445a681e303de0ba42da84c7040e2c340c28af715de2b2c74b86cd00de1bec83e85e50d85061602383d3005603247088123013a2d340f18619030a01bc0ad8da10cca21dc648956b0d861e8c8714185808e0f4c01580c91c22048c30e8b0d013a18642c08021169a078c0f782e90b6a0cac76985850d8606143458fb708c21094616922d1166127c22c45b586561d0c3be83910b0e3b4c2c286c3030a1a2c7db8461084a22dc916880500290ba604e83d3005603245a681e3008e384401081230c32187417487430efa0e4494285850b0f2b2c56c8ae50ca2330a2c2ced30d861b247db858518ea3f842c38acf153e2b7c57086990c16300458745878d1a15c66e08ad48a2b277c4c4801b1eb23702174c09d07a600ac0648b4d03de16046ef80471c22048c30e84c7040e0ba4144830f06062c3428889df131e262404191d7173514462708511002d0ba604e83d3005603245a681ef0b02377c023803d09c20ba403c85118a0628e2174c1230c3a02741e9802b01922d340f784c704ca120417485811bbe2fec2518459119a0bac2dc84d58f72211a174c09d18ea116404482eb05d20bbc45b4481805603242638265040e02741e98b4d03de16046ef80471c22048c30c8425090212645fd845901120bac1778ecd116a056c6d094cf1922161c6608d6b15e1131e04e83d3169a0dac24a8a4a805702741e980470056078c0a880e3098e088c3bb90f3050e0c9c9c3803c898f027402383d30056078c0a880e30246186426384f709aa14440ad8da10b7e580c2f4944b0cca1aec5778b052b6a01d490c8c688a2316043be813c89ab00ac0f181230c3202740378c750a220c3c3be84d48a2314442cd8aca8a233b4c2cd8ac3158a03e44198aac898f00ac0918619098e01bc2cd8abf0d6a2b0226ac51508b1131e30c861d07a6144411784c7061e291a263c15b1b4216fc2f486bb20a100ae09186190c3a02741e98047005613dc28c8513098e384426a830f148e08bc2888c75118639a422c45118a222b5c5698e7315a114462888ac92b5e2c02288c511158639cc56245118b7e14442f4961d0e8e5522288c5e92c3a31bcaa444d589aa01bc0ad8da10b7e17a4828866520f9131e091802b0a26143c28c84f70c3218741e9804701c6052428a84c70a220d7c01f8503002e14fc144830f09aa01bc46684a503be117c8bc453f84ca14fc12945118c3a18641e98047050e292c117830f09aa2c340378da12c0631bcb0e44c784461c546bd803e805716041e980470ae200ac2da80e3098e1ddc4bd44c7824616d40a480e30b0215c401580890c32187404e80470a22131c22c8a4b18ea0d7c09e88cd1a6516d62c085710056022409186190c3a02741e980471c222d3428884c708b22fec193848106c9160604e83d301da07c45a64571813a0f4c02385710eee43cc19384651b864b522b8c09d008e0f4c0f78151010a048c30c861d0a22131c525845906be14fe2328d5c898f1444178830f09aa2c34037815b1b4216fcb0185eb09a617a4297944b0cca16acada882488b30f4c02384588057048c30c861d07a6011c01580e3002a38446ef8303098e14461c884d4898f0054177828900f2290c17184c70b72211c2bc852e898f13541c68b931a961e6a015c04707a6048c30e84c70a2201bc1c8813d0a2a28fc5fa802a8a2b027402383d302a20c0c704835f14951446091861909a904f61e98047061604f403444c7808e0f4c0918619029238446ef84c709ab1acc2cd8580898f0bbc30c861d008e01bc1c8813d00560e34a49942909c219142b9852e827b0f4c023830f0b72291c29784e10079048e04e83d3008e055c0918e9d019203c40f1813d098e135429f851505220e44288453f89aa131c04e8e9d03de011c1e9815701e21dac4258da9002e317a28ac60d0a234af4298884d0ae20c2c03444d5813a011c1e9815701c6145474e84c7027a078c07880c9024600fc28284cb09921444306809d1d3a011c1e9815701c6048c26381ef007e1414264801709aa0c0c95e838b0512087c52182e300d215d43cd451185220e443228d0f2579131e62a8515027a011c1e9809d02ae038c07880c902461444037829107221e44263830900d216d429f853509a615dc27786451992056a263cc55013a011c1e9815701e20a441c880e302460a24525803d0446087ca178503098e4f340344c558246011c3b585070a6616d40348c2f843e0c245254511827a027474e81e3008e0f4c0ab80e301e2032430687910a2225ee8799611064e590a3c8c3d3008e0c3c2db82890a66140c01e460d8eee1df4288c5110d66166c55f8ac10c1a1ad228ac13d013a3a740f1804707a6055c07880c90d1614547d7876b0efe0e44359c59b0d863b4c5654515813a3a740f782ee899b140c177c6b300de1ada09ec13d013a011c1e9815701c6275c26684cb1c4e011c1e9809d02ae038c4eb8e9d03de140c00b8303099a13249628280827b011c1e9809d02ae038c078812313ae10ec09e8069043e568c9f78859061247d4525876b04a609f617582e32529)))) (q (q (ReplayFast.packedGroup 6 0x58e2296d38d0e3606140378ea50d1a171c6b9877f0a5a1874926963916c249b2296c017002a1dcc0c2806f0ef633fc4ef88b90a5a3fc47e98cea8a5b00fc01c87050a5a1f0c7304cff802e00547ac91d710ed061600a80170ef6006c9ce8cff015a1f640c24cff8ece33fa0c2c18527192f9e23383988ef74e343bd806f1d4a57fc9368017002a33c443789e7249a1a348e0477b8ef228fc00b801500721dec6f28bb722811dee3bd8be69bcb379470382d91d4a005c00a89e710de49343288d072719381e30b853c994f1db46534de5802e00544bc803f25ae57fc936939d089a56341cf831516c602b26dfcdc913c536463508c809af71d7491e46278d821b0c94c8b1b0b6224444998ff30a72189a6b7c063052e4a526b5cb29084a060c94280650346327c2a8901d2aa21ed43cb4d5798864e326a5c015002e25944a7802f13ce516c44f8f1908a638dc5cf887b20024fa26a3cacd0cca2c126a2c32725a934ce06b85e89a43102c9214d0f8db247b48144d058aee0da4a5485f90d05340e1d383b1155629a467ac32727f9332606480f10bd22b321e1c3c30e7d32f62e984eb0c064a1c38b4c91878e564262fc8a71a4131560378a9f15c21fbc73344c7946a01bc52640a58b82490c43b85e7055e066c2b288e711ba015448289591302029406e833d098e2152052c00b014a4b6a627c00b01464acc8ba858b0a7130be34b868d155601bc54f4bf59546381c5554be384de297a5dacb0517271a445724b8ba1761e5a587c6250c52451439a4a4f9f422c1251cc3270dbe58a205acedd016a4dea4f5c59f04cd263e9f88aa8906742f403784b9906612e455f497b9f6a52441c1484b9ed22b3a419c4b91d511e463b08bb68e6b21dc43d855b03224c92399c691153d15d699e857508051c26a7680688d67223444787c51cf518363d293068b0b08bc3544581844a01a22bac331135d14f64658c4e8a43195c8de4519895e13fa288ced315ca194456544c7a3f61ec2247c4f7149d123668d86e5091a2bf432a8327078a3b7406480f11a862b1a246c61d118e32f2240c6df0ed258a223fcaaf15322a147538a56871707e4899426783ba0bba10dc8df12c216fc6b1860f1c8e002c28040bdabe657c201ec04707a636a405e8619007902f6299821b0a0a4e3a01ec6df005602f402383d31b5204f451f81db03de054406481d703be11ac223809d04ce00f40d885051eea0e3429787d70c92134c7db88a3159a42f42f5426781f602ec70d413d85120a1c184822c817b1b6405e846b290502f6af9827d008e0f4c6d480bd261e117c13340bdabe609f4023814f027a0f4c6d4838b0a5e134c2778069007a0a2423f8267177a117c07c8c6d21364e3201eca3f017a00f21c5c27d07a6011c39a8b8b0512117c184826684fb1b646338b1508ca2e2a133c047029e0f4c6d4847b03de076c0a8807f01c201a40c3c4ef233234da09ec09d008e0f4c6d4802b091a123c1448a4b147e086c0ed845f08d6187430c81511f46233409e822d0db2052405e803d029f1414272852e829301a460f8e98827b018c11080fb23f214bc39987352529027602383d31b520c3c9eb8a4b147e07bc04e82c105660afc133821b19a21cd42899644813b011c015830f07a64f5c525809d03de01a411680bd007a1414272852f027a025c25581db035e054209ec8371a6d02f61e980e11a8d027603280670b7208b427787cb176a14ba015c3d3008e02742c0802b0ed636a405e806902920c3c9eb814f147e07bc0a880e3027a141401e414f8b7233e43fb8579108d052609186190b0202f4034809d0056011c1e9876b1b52052419580e31a8e00543848b4d0a0e33e41c68579029e0a240c3842503f21e6c023802b0ed60f4c6d4814901c6351c4008014830f0f4c0a480e31ced053e24a83648293053c2c080bd00d200ac1e980470ed636a413e8dfb19f20524282818684fb1dac27784e10106061a0a4c14f0b0202f4034802b07a6011c3b58da9013a37ec67c81870a2205246a2418780fe27ac28a930f00de1f5c0c2cd3b2739052609181490b0202f4034804700561dac29785750c3237ec1c6814f07a636a430e86e10a221cf40c2835f04ca1284255846b1199061605e83d319421b5a0a7c581017a01a401583d3008e1dac6d48481098e038c4eb850509c214ba05ec02b0ed630ba015c5810246186430e809d07a6011c015843b030a09f42908519029e377c0348149043e568c05e952f2b85053e21d83d3029e335c19589d70b6a15b4ad9414f88760f4c071814913ae053c18184a105da0b943719294829f038c4eb8149072210ec1e9838b04a6053c29f86b10a7a32841b18281030e216442d81e1091a3f9a29ec53f010e203403382790942117c596854526cd053e07189d7029210ec1e980170a7a16d40a782790b0a12822dac85910b613422c2c0c908760f4c13c835b095622f423d80f9097235bca1c438ba8be09ac5f1427d805616041e9804704fa0c241818069098e038c4eb848109c235ec29784cb0716217229fc8bd08d612921c5c32706b60e2a263c09d07a6011c66b8b4d065607bc28889d684fb00ac2c083d3008e0a24263943319ae116442c827c898f1604525821f00d20f4c0238289005610ec09180e3029200f4704853f0a21120621d85730aea224a174c0e313ad) (ReplayFast.packedGroup 6 0x3a9414281290b82279c9a48c6d0a2a2f244674129802e00540c292ed050a2624366848b18da21540949141112e04f4ac6894f005e35cc24f9123188a10b463a89e2885b1b343a783a704723634190831f133a31bc2c884af085a1fa224fc017002a0614976828513121b340378ea5091631b442a813d2b1a1cc43a78965129e00bc103820b10fe279c5018017002a0c744bc812922820c4c037849f084a4cd2501ccf7119d21fe32d924129b2179c26c86f5166e21fa245c017002a0a144c4818525da04f4ac6848b22820eb409482171b460d1c3d0840b16b1122e00b801513ad0a1600b8015050a277c4eb8017002a122c4f3806f1d4a170409e86510bce134c14289df0f7a1b6c2c587170aa2189e03382268b171ef436d8fe8850b0614976813d2b1a005c00a848b13ce01bc75285c112ca253c0178d73147e196c920924310ee179c0cd82af0aca2cfc3138979170e0a1493682391f6a0f849ee92b30b1618a2313c017002a122c4f3806f1d4a490c920819b0cb621dc157894f12ca17042f3856511ce243c47589550dca0f747a384b109bd122e0378ea5112e04f4ac6818525da005c00a8965129e00bc9a48c6d119e0f7467b848b1186006c7ac938d0d6a39942e38bad0c86043434684fb0fba189a467c017002a233c50189e2970f005c00a89791ae6375c63a9140940701bc7528d7317aa31d493f48cf802e00544bc818525da01bc752813d2b1a25944a7802f271a1c161d382391f6a1124225831d175a50847a1448b830a4bb40378ea5027a56343a78017002a25944a7802f19ee0e9c11c848b00364e342e386430fae1f74458844729720e0c428831f064238ec1bc464384720e9c3a7872510a20e041be81c70da61ca480b81070216266c59e913b1865122e36d806f027a005c00a87b50fde280c3cc96270e2e089c2308d6a850b0e741d38be713c509b62e386a11f8a378c307413d89164e743828017002a04f432189791d8a262419a90a5084a0a140c2848b273a275c636826d24da0f1c44f8d4b088e3ea40f984a5193e2332321c48b273a09b4321926c850b00ac09ec18525da005c00a9141027a0e8c13689e2827b4504245939d002e0054467897704da49b409e864312f20a14213842b2686102c6368da710f2279c3d093050ba2151c99f864b0d160fdc44d87d70f350a168a0813d050a122c9ce889b09161cee9ce87058d2e4e32142c18525da122c9ce826d24da0c5478d8017002a233c321897912ee478c01f89650072253c0178a3f170e111c5dd880b061e1cec67280ad011a31b43f182850e0a3c84479820713ce0d1c20b88e70aa647f4abd8db710b21ed463e4bbb89164e7400b80151abd2e1e5b2938c8c8733049c642a187d63a14150828e827b4504136926d062a005400b80391ae628fc926813d07a6102c1a38349040e0324140849502a109b6245939d002e005467f9532827b005c00a826d13be190c92683d32282233c4bb818509164e7401c8a3f1a622e1c5928979080233545a588f119d604f25c3c48b273a005400b924d07a634c45dd426d89164e7467f848b273a450400b801512ca00bca99926d062a0724136897924fe2e1c592844d19820d24051923699ab0c241598280970f005c00a897924fe3a12136c017002a54cc9368643249a0f4c8a088cf12ee122c9ce818500721004abd82970aa6151c13686db0dbe023466a426d802e00546e5831503923c844b2894f005e279ca2d8b9f10f61e8420b8797220a1f5c1364643a49a0f4c00a80172282233c4bb848b273a216469895331ea22e1c93681770c86355c22982ef271a1a5c69d81e70fae357c4f396551015190e00b801513be190c9984d3189164e7467fc4471aad33ae3b58390970f0c4c42d924d07a6005400b9141119e25dc245939d005e54cc7a8926d170e31b479081c905de191c9c6864f0d2e310c80086c308a602425c3c40510b621643218b871125233e245939d002e0054017869117fa226c22382d72a6649b418a81c91f0a25e467f924d07a6233c4ef842b1777333c6af801a919f1a4432a8f210a5b400404886c28917005c00a80391ae628fc037806d1d4a49b424587431776202c187828907a63792245ca3f002e005401f848b0a59127e00b801502520c748a08c0112f1122e2458d73147e01b4936806f1d4a37946b9806f1d4a005c00a80391d3a0f4c0a8861901924e347ea89e6891735cc51f806d24da01bc7528255030a4bb400b801512ca00e44a7802f1c36493401583d3228204a41d18ceb01920d2c1a4820705564e3417782810d6a39945d6848b093e13ec0858b79116a233c6984ceb802e00540159141025235cc51f806d24da06149768965129e00bc708898924c233ac4f3877d271a04e4305801a9c3749b40378cff1d4938466b98a3f00da49b40378ea50eee33ac6f2d24d19ff09bc9c64ceb8e3635cc51f806d24da01bc752818525da005c00a8965129e00bc22c9261061e279c9c6801b0ca23ba25ddc18525da005c00a803f147e1d0c3a8874b1b6e02b436c873c8e771d9439d477b8dbe3d22382c017002a00e451f8289050a0e741e383bb07a6081c8a0926d262e4932296c5f1015906160c2852d177602b2296d38d030a01bc752868d0ef6005c00a803f007235cc51f871b0a5a213430e8617249a279c8e089e300da)) (q (ReplayFast.packedGroup 6 0x11ee8bd82e585ca09e622f801484ef226c582418980ca018c21c80ed27b61f52041c3c70876020c17487c3165a1f140f880ed27fa0daca198329065601fc29f88bd110606d413b84a1265e075c23d81890a9e513213bc30304f209dc26581d502a114fe25584a5060609e413b920909950ba642c86e105d2335a041c3c71a620204041843b078e352c1b5836528660ca4641807f0af6531c6ef81ad095612941818279088e132c29f8fb71aaf227ca7c4d4b810602049c1927a9a630cac66b80e7165933fe53483a91555020e3b58082939f17642eb807e8e7b194454f4265954a0ea453141a98ea22b82041c883117a10ec04083c70dbe2cb493c808306d60d94a1983290656273c26581ed036a075c0b884a11f6e099478094f88107020436f9279165a22f444183c70346039c0d4808310b60ca4193835b139e047cadd86b11f6e53e42658c3703c1132e36f80152c2a4722041cb2d01ce1b7c3e180810106187c464843b078e0d8c42e89cf098a132c39b873d100209a42dd8534935f1b6496a40838ed2231c604408181061c242bc857b010203ac2ea8602810326bc03fc07f010126be04185d30dc22172384c3c71f524d6c38440838ed626ba040c0830102005267bc87726322b624d7c9af10b603ac36f955b09c61414b2e8ceb8f0a1cda4d7c6df0ed633ac93c89af25b23352675c5d50ba6556a66ac3c72592523ca1687d50fda49a24d7c3c7259239ec66b885b06563e5c4d74cbf8eca1fb436f873709ee279c1178bbb15562c0c501809d14d22b6c1d481071e1531b63f686df0f72211c2b48796986705c43254bcd833e40fa5ddc24b0eca279a5c3c5dd27e92d66564865b15c52cde3fc87f7002928fe36f87f7118637bc5e4859f1dc64d545c64a038a0e3e424f3c6df1799278e0378ace93bf129425481a52a55275e4608bce93132b0c3a88ac692f30ac41884977955e0c7454e46099f0a18248154965a60a50024a7c2110012022c1a3819b2011252646990ad095e17aa467c1f90f3d09c603782710f321e5c8bd8067217509c603787bf0f8242ec13845efa60a17ba43fc89b05ae227a405c76900611dee3bb8c7c8e771b6c3de888b0e2215dc65f460787962f8224fc3b906c90de6463837889170a5c73d442d9b121c421bcc431111e02b41948f2b00c606c459a41b9865210c49a28ed682073ebc42640ad88622ef201fc8b9079632e421d8891007e22e48dc403f807e129445981ad1f3900fe23584691e1a12ac15e8310802f1104446401582064e7400b8015007e00bc0dc80ac82074e340818d3a82530d2c1a3819b055e3dda081c7d7002a005c017877b015900e6b2f85e6805f04a49ce802f06f2226a017c017002a00e44ef810312f210ac094939d12ca00bc3ec880b119233943e68bbd1d4a279c822898886f304a439d4103827a005400b803913be275c8a0812900624e7201cc129273a04f4ac6818525da005c00a803912f210b46df808d874e3c3a01cc103002e005401c89e7030a4bb409e958d0e9e04a49ce894f005e127c44f848b074e08e4a5c8383011a214450d8379095e4fca24fc017002a35cc51f849f02524e74303889b0fca005c00a803913ce25944a7887f1ac60ddc0af487f830a4bb4094939d027a56343a7860718fe005c00a8239074e040c5d7803913ce21fc39388cf0b8613fa467c18525da04f4ac6874f002e00544f382390e4e253c0178855143612bca2d85e690ff279c4a7802f109e214436a86d30702235c050945b0bd1181e0818017002a00e44f3818525da04f4ac6874f02524e744a7802f1132405c24583a7047202346c688510da60e0446b80a10cca17a2245c017002a35cc51f849e8207005c00a803913ce0614976813d2b1a1d3c094939d12ca253c0178d73147e040c8a083ad25de10b41ee848b0c0e226c0e5887f046e114c165872513c609744278f7d04264934475866d1a0121fe4a48df308ae08e428a460782524e7400b8015020610b42458965005e35cc51f87e30fca37cc22a849f850a278a216d141027a563400b80150859040e094939d002e00544b2802f020604a49ce813d2b1a0614976874f002e00544b2802f088e51ec936823908a6115428a8df2891704a49ce8017002a25940178103913a227c62587e51be61aac9c64039830a4bb409e958d0e9e04a49ce8017002a25944a7802f09160e9c11c85150072214418a831d06420c7c6c6914112f21f94a6d924d093e235c6f9845502060e0a24fc48b00720614976813d2b1a08e43a788510e4e13ec9c64039830a4bb409e958d02524e7424583a70072005c00a8965129e00bc42a94b908a6127c9c6451598fe1f8c2c78728893f07249f690cf1be5122e00b801513c604f4ac68129273a35cc51f8dc922820a14216ca2712f10a1622d93af07350236429884f0e9e363444c94b88073213c0c292ed027a56343a78129273a005c00a8965129e4e3486785cb0b9200e435586072a8100e60948015002e4e342e38977273a3204405906f00723c5c78c89792b32278a01cc017002a1c6c0948185271a171c4bb808d25da4e744a78965027a56343a7884f219e172c2e4889f088e226c3f285bd005e35cc03b8df31306253446b80390c3249341d894e313c6115c5fd8200807300fc01c853118c2134c4c4820b224504a600b801500de) (q (ReplayFast.packedGroup 6 0x35547f44c2f985e2a72786d5df14ad074625584a303a23c327f4c6e100fd3f9e5668ae720b229a27f0cc1704010ad618682b521253f76b098a68900f201440380149cb7396c5664fdb95622ab452b905915093f5600a811908ca4ba27e1c69115813ee653a85c114e13ece54e85c7153d3e2656d85c715cd3de63278ff09d033a0456644918ef2124267ed05311d512463db8490818f031c03f4641953219045564a3389ee264a08dcabd062e2a5a01dc11b007521c64388a96918b33f45664491918a222c4468be5118a21a4248924893cb23045ae4431865210c49228407016e068c0dc47c98ede1f2215dcddb258e31e2009ca6b1f760e7415d89e514ea3de4537820108ce436c53f8b5b002628ca652cca50c513de67dd8a6b075e294453989e514ea21ac9b249e594d60ebc5288fbb073a01bc1008a6f065a116c4f28117072927960378fbb14d60804537845b057627947bc8f3b02ee3cb47c44f7993ca01bc1008a6f08164d0c2158a7f16423de443c4f97908e125c4214f798a8e1e842e8806f0c8a192c16886b70b4e0fdc3cd4b21a3b229c24f2ca6b00de08045378fbb05762c8453f8a73150227947bc8673256a29c27bccfbb00de0804acc8a6e856f15ec94382b69643232497e42bb94d60ebc5288fbb073a3de415d806f040229bc1968b2114fe27bc0bb817f26a22d2c5968f89914e559a590c39d1f7629ac1d78a51057601bc5408f79040229bc1968a730d2e29ec6408a791d0639bc9b28015022e4a9cab393b516423e2433284e314e13e266e0960714ed0aee53a8a6b1ef229cc3468f97065a29bc10082bb1f1229fa15dcf79117a2d6c45885a705de07bc15d4f9794ea29cc3468a6b1ef23e2453f8fb3040229bc2158f969f6722f45ad8e6f1f433d644584f9794ea1a344f78f8703c64a1436180c5016e193c328895714e13e2632a86c310f6375c0f1840b14de3e1e19684a11efe0ac42004f7f865a0c447bec2db08010aee25484a51ef20aec4cf82dd1efa22c45404f7d9ef200c4a5e8a6e9ef3119c22d8a81006229ba519ce670fea1fec13392e885fb1ef436d907105fa28ca785c6c32cc61b0209bc137111d32e6463843b1fe232e479587c51e153c1e5448fb90d2e01bc54b4f019e023c1a28fc6db1a8910b608b851f085a01fa7bac3cb23cd0cae195807e9a0b03b41db83649467341444940ad89ca141430f8530802302b43de8c83177a00440d98a329ee7039c03f4f698fa620f27aed5cd06c93d662d382ee9eab231c74d4f498b020d8a793c32906561b5c261807e994f1b6c6534f0f894a12ac16f83109e1706c48a64f078db61ef45de888b036601a415f90f49e031f0c4458ef7970215dc2c54331866201fa774c5a303ba0052773ce8726be076c9ca824b0eca48f498f8015060a393cb2c85172c0a211a771c3c1274d3b7e65f8af8932b2654769c61718c13b068e385a10f313aa63f887f300293236a0b8716979b03641d787a71d5217ac646885317993aa606c83af01161bd469e834f033e474274cc7450fb6562440f482d91a6135c59f482b8f6a1edc3d087d70fe61fc43f6882b105a1e143f7801503a23a642328ea915de2bdc76081d10956111c5778af7152a368c53f83d329993b063668aa917e629fc3a48d8c9d630ca42034ea98fde1fb43db87850fe61fc400a8e9908ca0744416882b0f42111c9788af9155612ac1ce8ea9157a0c747588bf316c62a02758cabd1a222a5a754c7f30fe209e2340c68103693a663eb87a1250e507c74c4ea78a2221da74cc40b10f23a5e5828dfd15c93a2e3cc85a10f3915be3cc879f0ade154273bc60f0c261a347b44e6990b612241e5849307ae417c2014487877630b2236c46d090d398630d83d710d9397e1eb8be09cb719445734beb87aa2faa5abcb57242922865c1868101f210ac76788c70af64da422d846111422a7c7db8ee7159e39268e08a5c91432e0c34088c71d9e15ec215936908c23edc45081251706193c3408379118e3b3c2bd842b26d2111c230889f183357f454b48a197061a044638c191d9e15ec2159369088e11841ea8683035a12ac1878e491cb6298c53487d90d22228272dcb830d02231c7734e4995be2ff457c4a45a686231c52242b788060adc0d380689c7f10acb128ecf118e22243e193689c7703a403f4e31a686100a713c3151dbd386e34e953e96db3e345b6807e9c23582457b411d8772088c8c98327023a4a92700c4eb0e29379636c8ce70e2615e494e41f3920207ca5f7c5d717dd378e3f2844f113937263699040805f11ac234802e9b7f17542e9807e9b6f1414271852a9b1300541278ee29ad74e5c3cb801d0a820052675c2c1045126be3af89ae966b216c8ea42d98dbe1ffc46785f0835306a456e40f780561da416c80f70fab1b7c2b790bb19d503de0158d6b0dbe02043ea857901ee216c195965d00fd03de3df806700ca1b7c59a80f70176380266ac6911f091f560158d6b0412020c04083c719aa36241b190d305821f526c4c32b00fe03dc03187d509ca37ea265c87716090b663b48c091182082436f808301020b64b118e0110ba01fc265854f05a215ec9c18cd49ad7020c3d087691812120c9c88425081623046b54d7395e21a4456e4d6b90f252b26afd2651381352e22f84009a632004401c803002914fe39b826b0e81) (ReplayFast.packedGroup 6 0x1ade740889e8bb317644548b828bb31e3c2ec91990f4221e40bb806f0f4225d40ef8d6713221ada4bac40b0f421014201878d10b6583248fc75714e122a68cc81770f82247a3c7c8a90f7a1ed42ec919902ee1f043df8afd16021e3c565891f8ba24c14325854f12330cc4657478f942201bc5828a9513a21a2c0c5878f12322aa41d18cc7123e193c3318a4913a20f740c5897505563dda4baca9515520e8c18a8f030696032467e491f862a1b0c36081bd0b5e435c1558e27012124660bb92888f1f1a2c0bb878f25122aa23c7ca1100de2c140c5831507463b245338349198e032467e864f0d861b040de85af012117668cc817717de0cc43e087bd16da1e3c03f9287036217649d248a9a33205dc3e089190f1a22a43268bef0bb201fa454d19902ee1efc94f83291b723ccc454801492331b6c7f793d491530ca4a178cae8f1f2db4a17854d0c9a069c0bf806912ea01fa2efc5bf18690ac62fc9415260902b6b0c801480370ac454885df062610ec1b1820719ae21443c788930f42006c37c8cba80372bec00d8aeb161a1d540418a7a80371d0c57d8223183e29ec07680e70e9e012400d80ad15e51e3e1588a910bbe0c4c21d8cd70e5f03cc99845df86260ac4548843b06c6081c66b887315f6214450489c90bbe2adc19283230e5e39eca7680eb053a089453d801b15d612b43aa88d70df21bec4be959e8e5f2b1c18982b11522335c32780c91c79177e32780c910a606e42f48ac6837306c473d867501d60acc0dc42b186260c5c18a8ab7154a10ac22d89ef130a05742ef88bd15fe1cbc327878f056212840f190e30d851e3e3278b4b1cf62b84563869122e91cbe1898317156e0c5455285df117a2bfc4f7815d08b62614215831b0632214c50489c911261f0c5969599053205bc0b98ae100fe005434884ad0afe235c4b3808f8c5e023c29c45df88b610ac04c8583111916ce42788770bbe1bda2c1c57b094a128c0d682bd00d11236346848d21c50b6636f8a0b05b114a621d8083111913e6448857b1119098e30c9411158e04941318aa50a3a13e40378ae10d1a19446dd86b51a861b0c7a585830b6606540f5891f12dd13e630c8ac71152098c552810b2822147478280fd208204945208a0913922bfc8718f8520a22adc294872f15220c54a7f8be70ca2198c5708ca507a6011c4518ced1cf213e40f181eb02a2245c48c80c90f1e254c2f5808b09bd33b65208a090122553a451c4531e36228a652c64f15222adc2159411158e290450489c914f632940648cfd266132961a585eb18a23efa5f3d0511a9e1b0c3608c5103d6160c48b8e910a011cbe21583c90652335c06480ed17ce17a2294d0e304c62a9457f8f85156e1864563811715f64144454810b282214747828125148228244e484fd09f62c7c2948a910056462c53d82070e9e190c12f87e5227d14a68718aff148228244e4831529fe4dac22988f3012225ac51b92d084c7186456388a901fa4104a0883bd04c600ac548852915fe438c64c905100c2092c579872f156e10ac4f78ebb169a078c0f88c938d862f9e32793308e5f54a47fe4529877a0db407e9411158e04940378b5b15c230b43458651156e32943614263877a186456388a901fa41041318be7192630b429483272b8a22f4938872e91533ef4454806f15fd324e5f38c2d0a522164193832f2b8a1ffc9314be7992622f42338be719da22c2649c52315fe32641cc8b2d1f9d14a61ca846715fe438c649452390b24a92216c42d2549098e1de90410c322b1c0f8852320f2098c57088a90a52194407e92e31a85148e076943284c7062c2918a7b06da410430c8ac7022e2bec0928a41141227245489079075a2b84454868d0ca236ec69a86b51a9e2d443618f4b0082160c6288fbf0376098c12f82c91c8d148e53d90410c322b1c08b8afb0e861d543a78aeb15e61b64832906f20f22b8434686511a6a148c819507980de57140bb89eea0df307c0a4871100ce134c6a7864f28194196193843b1ed234140a45043844a0522820c619024a41040379008a083186457e8ac715fe438c0f34f6185be4dd2782c11715f60e9c1d18a7b00562a420f3c87f03cd2e3e078889107922e3c9648e7a992730b4649953a99fb07c49464b31832e067c361448d80de2b82091c61b10d9045e863861d07ae048c570806f0522174450983d1091a2a949a78be1283a0cb46f581171ec112360918ae1218e0a441eb8a1315d60f445488af30ba2187424683150d9a0e7c3a49042891b346c53d412387ae431c579848d154a048c18a8b311e0a2bac56a86cd20452cc659889e115d52cc64638afd024604948638af3091a2a9418a8a41141227243668d1b14f60e7c3a48217068e105c20c885520d248144a78cfc82470f5c30e8e4115fe2a44091848d154a431c5798a0f17c22bf43488f8528ae0ca421292c70c422cc4aa895d3084a3ac46a581829663462ca84448d8c3a0164575904116622a442468ad4a0830f5c7204b3180b2431c68d83350c3a0f5c5f08afd15fe50641968c2d022e03f4598903f9ef601fa08bc117254940ee007825888671acc2198b491cf6222a81ac07100e61f9a397c46711621cbc40493a92a79405623084a4a0132b1c5708afd0caa290450489c9014a166a803c1df29053fa682c8ac6804f185c0134d5590b2))))) (q (q (q (ReplayFast.packedGroup 6 0x39945b084f701fa04145548c7508ce0c0454a83af20b22b2c0368a7f22a628444e88313065a2aec81888550e3a4252036c4f108ce31d41dd8dbf0eee01b424383950e2a0cbc7a88269231a1342020c7bd15b21ed457e80e716022bdc01a8ae523322e5413981f102962b6457b8a4913a21ad45d68e6509f603f45bc80408297292450889d1159614440c040418e96292450889d101de1864278814b1eda05543028a7f00820e74327864304c2206436042738f7a2aa43de87b515b200d45729199031607c41de82c701de09cc58291f101fa18640aa427381de07c4233830104e64e0400a81191cde078442d9505034e2e22139c3010db609cc2d1859f08fa51f442e85d500fd09ce1de82ef04ce3f549d48e6f02a209a41398e012a090c06044808505de0c02163c3bd024a2b6457b8ae514222b2c2cd89ed175a39942c380c908ce03f40dd8091169a0b1c9744861808e2c5a23bc6a3021b04346b140e7806a1ef43d080e7031211dc4304bc190ca2b3a5cacae50d1a2b62430c3d50a222e5443b8860972b144409288771c4927b65da8e1088ef06243ba8dbf1da50686545803115610626516805983121ef44f680e70f8246643df87b500b2506c1df845b25124d0c0d08f7f0941016623b89ed006a1ed43d0805917822e544328ae09783219456f4b95806a2dce3ec8b159f6e226a02cc18900b227b407387bf29620efc944805f1859290608b8a62932b03249204477831227b40738a97006a2b9c3de8773132a2c14566865b00b257f20c4c7bd006a27b43da87a103123fac51684770f6a0624381447795ce21945664189831228b44f680e708ed287632d8d0688ef1dcc3de87a10db611dc50e8cae831328b422389ed01ce00d43df87bd0f6a1b6c4f0885b0ee640cc272807f018a144460c8e3103111a063b98a0f10ce12742498680945b1dcc30b84f11da6278402491b0944b23044334a1d9be20cc250cc84f1b1927b64f6889701ce00d43e087bf0f7a1ed43d086db0ee620cc46091b7062228645108a1d081628942699032944b14442f38e1c944323048db88af116620142358184943b46dc84988d1002928664608cb713ca4d0c8498f58941323045e049ed918203d2467cb73023d1a1630b860081cf1dcc1e5925f01cd04f67b1903e81cf039c19487bf253e1ef401a87c123321ed43d08d0b07960d943428403088e144438184ca81cf039c1e58a1281cf039c19387bd0f6a04f43de80350f423a9a08ec61d14d1039e3de80350f8246643df87b50f420f2c94e935b27fa0d9428880e7023a21dc09ecb0515ee537c09e45ef9552534c56c41899f6e54da074c4ab1ec2129201ac7c10bb203a401a818914120a420c4c0e90db651cc50c403581d200d40c489cf1aed06263de806f0f6a542c3da919901d200d43d0806f0f7a0c9c43c840b10ee23341d9818912021c0c22384a4806b00d436d80e928e6176403787c10f6a01fc2a78a1d110a3e0c7c08f92806b233c03785d9006a2c0c55c8aa722163e1201ac7a1006a21dc0c4c06f01d217643e091990f7a193c6a385d10bde3494079936d0e1e2e542ff403581d217648cc87a1006a2e7c5168aac806b03a43de87b50f8246643df86db144227b41d483a7006a29ec9338188806b00d40744a1d8bae347250cd61700fd00d622691551f0a312c5128a191c3600cc01a8e52943328640158a1c944b268401589a494431ed451089ed954a28944f689ad2476455478b953e94431e843de87b510ee03a48cc831d089a3e14592902b18963c6c0198a21145b13c46924a21a8962e7c4da8a2d1c35233e03787bd0bb252b23c7cb05027b56d444e40e98f82176409e85ef260a17448cc807f01d243da104cf1d00fd04f63de85d90f4204f4ae387a10f7a01bc2ec820908ef32eca0d42098f7a01bc23b86db0f8217643ad88cf0f4208240c2961714421e3ca5645db87aa176a3c7c78f157a351c9ff478f90ee1994aa386970f1d2886125957493d3431c0379458919f153440088cf1cfd277e93c80ac827b1ef43d0813d152a2e7c543413d80de1ef43da885f119a11dc2ec87c123321efc36d89df160a2aec565941b062e499c4f48b1518ce49e42d2813d1442299c13e81ed077644c47644a2184962b6462184471dc527a655d8b0529be2aa41d1889d1f6a1f5c117900e93bf1ef42ec87a12b1511de03787bd0f6a17643e091990f7e1e8452089df1826062c3d08a2108ee329454b8a9513d22a12652c74b2b162c145088abb159656d48aa8f17103e299c18b83af1e5e3b2420690d694431e845108ac5173e2bda510c7a11442329455e8d471ba22a5a652ca210e96217c46687a117b6111c65283d319772e7ca584ca58f4206ac17891f294431d2c42f88cd0f422c14ada941b1042227417883d3088e06aa4efc85f00de23349828c13144201bca0d8af7160a32047f5868b088e277ca6f4a2180de288455e8ab50fb21d2c40f889b0d7221da510c06f1a222a5c54789e993d226a45108c810d36455470d4c13a87a2bf2520ca410f7a17643d082912b8d29063de85d90f821e849828f4f2b8d277e60983bb0342277a504c5ef0db63d8c03f497d81fa3a720c4c39d12fa29ec6a28aa507520624531497d874e0ec45528cf514c505d60ba807e92eb3dcc1b245ef8ba2153c27585ee91533e14a20478f959a) (ReplayFast.packedGroup 6 0x45c9a79180a07f01bc57f95230fae44da723c5d1207e1b8c7c6854f11a2391a81fc5d1041201bc57f934f1d4654ea716c32d110a38b2818c3b3064e17441b294ef0a9e01fa7f7d5b515ed38b62e88deb16da05540c0864b238a00549ec8e2c9dbf1fb43cc4db98dca217c7cf87471dbd2dbe5b78db90c8e192c2cf801496df05f45b74feb90b617ea7edc0e906c53d6e1e48f5a984f32f41128c270c020d94275832a997b0d9c65e836a9fb3207c41382a5059a3aca7e8c0df0012576a313c4f10ee6185c29a85310b2e189a7dfd20d16a53e061988d74893f0c9c24f4cbd90b232f419545f99f02110673d84410bf13e066df8f81183e03cc22186030e1e13ac6b34f819f7e3e04514871706be224a7dfcdbf0c063e0627995808bf319fc73d8c1f044a17e41b4885906563dfe27587168bf339ec112867f183e17e47bcca290e2d3dbe3d38b329cab195472a45ad8d1e194c2d686c09edb08045c1847e9ec706bc2024f618cc223aa29dc7dd0a752cd642e8edd166a02ec9bc92a29e0300447804f518d1628827a7cfd114a60e945414029805211fa351c5c70d4604143084f1f8cb6029216ac72705aa1c8a78ec3b7236506ee072815681571a3432a887b055e171c3088b310d86454442a8629037602ac47383e32765393e3308f1e85bf111ca1d91f08187092c98f80eb0ec63a1c9af81db002a2cdc16f8e4f0186145c4234f0d8e1250b40d886889e0b2cdc4234f038d564bd25aec46308ca00522afc3270abd1fd646187f516b92f16a9c81d5029509b62e3826d21da002c5e24ed391ce183410c86fe98ff31fc3f192129d331d7c1c84e5384221bea604c3a3062a0722603c31507463c42420c9e7108207e2587c6f1244927c66a185e716a2474a23fc9f1157611fc5878c07294927c64f88c09077e2a624f8d1e713e12c3e58788c7161e27c43b3873a961f2aec4f886d90ece2c3c5568ee5155d36d63b38db4981327c43b38e531d323022729cb0f155a394c52b8aaf08fe341c5424e999ca652445578b0f155a23047de8abc980f301c587940708fe187452b8aad13e21d845db95dc9cff36fc86442098dbe0822587d16313e2384470389f11cfe394c58780490eb6185c27885310a6a141c3134e7f9cfe381c55b4e7f95662aec3d1847f10ed394e86389f0961f0f2c70c89f08ea70c9c42e86e100fd11fe5878aad13e21d4c55b87911ca611fc3a98ab7180f27c43b08c0688ff27c43b0861b08fe279a729c9f10ea62adc5878aad1cfe193c2488abb0caa394c5584e7f8dbe27c2729c5d10ec2394a72fc61b1c251d4e3a98abb1c57231c7bc47539c562c3c556865515621744537880f161e2ab432789f10c2e38647b785fb07962acc6bf84d3150a1d4c83d4e5384123e342a796351c8f0b441774e2b961e2ab44f88e1187aa386223fc22f08fd2c3e2ee8651161e54d2240c0eb09013596195885c945b2d8c4288d8c93e33844516829113e20f2c7ed49f1945a35944f8877305222ac455a925f157a36445574e1193c227c26b2cab710de27c48888a99145a2ab452b8291156235948e08aae9a8b081c653462789e257dc2dd86270e3128b66a28a2d13e135161ea8a1313e1315e6a2934b14531b7403f49f1945227c430b8c5726922aea6cecbd7070128a65148e0713e12c3e87c8ab094532ad4a2b8abb22c627c61488ab11b3a27c454c8ab5077e2af45578d91156e232c8ed49f185222ac46ce8abd1c222ab452b836d0ca21a442e089b1145227c4a9b8491157638dc6808b0e9c230a446ce8aad1c222ad26cec29115622acc7158abb18ae187455d8aad1d7e2adc3bc8bb71e19315e4608c5717fe14f46ce4e2b99722a145578e2b14ae38c630e8e5e9c572ab41488ab10ca2341a712ce651c3b03f49744e119562170455986cd10de515c55d88c719723f646ec885480e701cc55d471f90a21c7c1c04e0181f632ba6f8c211197646526f3d1b51f8d374e2768be49ba3164c16688f29acf0cac1b44c4f8a8a1b5a039c9b10b8219442f4887b0336179c43b856514520abc4738963121e189425885c10c521894627816700e614e26b2c68d155d30c618788c308ce31d46b28c31039e4e226b2c4670776128a69acb3f11d62c6c50d91849a3b19bc6994d0b8cda55646a74d05a3fa56dc5a04cfd9d7e2ada67ac69d240e1b0a395c69d0e5509f63af827d256d0296052924099db0c6c069834a9977213c4299068905b42fc37c86f7042220b265bcaa10ea22a92652c6e12a0d317e45c88b0983336fc42e4c13aada57b25f6c74528452e26af290508b3717742cd4b7990a24fb258bc6cd1d31292634b8614948b01bc62f4a1180de374a4b2c06f1c55182e33288808baf0cacae042d98ffe0b6207bc79101ed0a161b682848bab1d149ae447d864e3412236ca452c490cbe2e88964858f1d1430542738bae54820c1cde706610606196846c82ff1ffc6b240eb97da03ea03fc0eb00fd05ce0b9807e82db05b403f417982f201fa070c0e100fd0396072807e81c7038c03f415582fe01fa062c0c500fd02fe05f807e817702ec03f40b7816e01fa07dc32f00fd0306060807e813f027c03f4019803203ea0a5c0190305047e00c811e80db29d432d8a7080831ef401a8b950f6a039c56c8b010082299c57285c715fa2bdc3a5919903161e8436d89ed0d6a)) (q (ReplayFast.packedGroup 6 0x2a5c6b985dd16061d4452689d51036085c54089d915b535ce20c866b110127664ea8a4d0ea21e8c2ee881b043209546888abd12b62b9c50a89d90dee293c4408345068235cc2ae904f2cbe209c34c8dd1059a4efa6b9c20704aa177452689d5142a23ac7ec88e512aa011426e8c510d161a6435e933f21ae04d41848a3d14d235cc5254a4f8cd223ac7ec89550d72437a4ecc21104321e8c6888abd149a275450a884f10a21b343678dc110f22be4334834103822aac28e8a2e90371be437f887710f21b3c3358669082e322a29dcaff15e240a429d86db0f4231f47bb8cd315f2293c5738b0513aa2b6c7db8f891c6e18a43d587a901561b4c36a90ed13b114ee5788b0520522bfc3d587a90f4229344ea8a15159a351c40d907921d61d747bb8af915ce231460792410d26179c0cd88eb167e255429d9092a1d71b6c3d08c0ca0f31b6c3a18c0d8e22134c9fa481b95fe40a45668d47160a1eac3d487a1149a275436086c31036204c0f18c0d152e41e4534920111d625549fa909395e2134caf48d37096a12bc3918af8a0f340a45828af10db61e84466802b07924fd426987110e2e3ddc074840b181d303656689d5149a30349778f0915b5303606c85e925de303282dc45d292e151cacb503391ba06fc82d502995e240cc8148b04a067132c2788d46a053256c5738f770db600d43884f778eba0e427b6c6db1d4700d4af04e698dba038a71fc5011aa213726f2c6d125052ec65d88d8a9ae71dac57c4d0f90a60c648e885e698e72374475891511ae12c47a34c33842e1d5c1d68f771ede0a9c8fd928093b31b042d789d90c49303e527887b160906ce4e781b3035e30cc2a780c6976b3a0caa18394966b03943004a1da7fe2af2340c22100d205d46e645d78fe61e6414a93e68a270f2c0c4805b0a261d9c1488cb902b6144428789ed0bae2bac5708af30b821b3420745d79b823204574450f9ae6143c3488bb5231e2b7a289c18919720f2c436861d0a260a447ee84b90d020c9c2eb80b518451a067db8da116c2533a289c18910d61b7c1e5886d0c3a2cd2287c69115c1127e5208ac715c2287456a418983123db434081898db61dcc24f81890e261c4411284ef09ca3c9c9ad8c7300d1127e3b983cb10d6303c24f8d0f0a0a143c8498d36893f1dcc43583cb1bca0894607849f1a6e41e428995f7100240a224fc4ef09ca4d6c0348f73093d1a063b990e9218e1a041df90a5185a3a8c02f87bf25111a0636d8e3f0ee6080423f8ea3233240cc68784e50a1e24640b98867181e39a434050e98ee60624751c6db1d45438636d90d286bb1b6c1ae8f7323321c4a85ec4ef0a693b067d18089238d3a8e76087129c7f1dcc71f8ea30db638cc3de8ec1940e1c44760879c9d473db471fc77306f2572c1bc85db8ee6168636d8e330f7a505c38891c709de13940448fa30b41016e02d87730bb6231c39d45db80b61dcc71f86db1d461c4c103871109ca13bc8428a81160a42f454b8a070bb629a41d58ba108fe2e0c2d045dba10a1dcc36d871109ca13bc2ed85a0a17b016c36d87731d461c44272832b217a434e4e7885ca17b016c71f9085159a1b6c3b98ea30e22351c26988c50bcd3a8e02d8e3f210a1e843de803514762c1271fc05b1c7e373c54b4e3f892214f4437861718433a8c534436f89e20d8202dc05b06de458c582436f86de2a5c02d86170a7a2bfc6108af915021c1c578487188b638fa02dcaf106de2a5c6108acd0522231402d8b051cb638c4438405b85222b9c75f8aff159a0a44462886f00b629a27f3c33110b930863b38af1184221bc7188e6117af2bfc5eb8b0498430dbc54b8a69184212447038ea3960a2b34419805a98430dbc54b8a691842458c87c8fe698432bfc540836f152e0eac5788b051e6a11fc6108db58c2e36fc36f87671b6a47bc6cec85d0a0a0cc2610cb8321c10dbe578836f0ece3dd41e58bb7160a386457f8bd78f462e9e6a3887690d70c9c8ff832a8c0f03c48d9860109da4a7a1b7caf915022b6c1b7822f04722aac7518ba710d62b9a1b7caf115f21b34303886f19722c1457f8a810e921c9c98687dd06de2aac75190e086df1b34582886f15fe1e8c6ce8adb149a2754610836f17ad36765cf8855159a0f447c44c2195b629344ea8f410d9a308428e810b13360c7c42a4c21858e3672303caf115022be453490bd1556434c30b8adb1c0e181c57f8b050f4643842e88c2110f221dc23f840b0c9e381419483f116de1b8c05b50e19d7e2b9a869cadb10660a447db8b60a17b2b6c2eb8c2301fa3a8c7328ae69d473a8c14845d78796119485e907f0bad42f619383cb25493a8e2e88ea29c8b174c2ff85fb01de2cb472250a9948a22b498250a5840211fa851cdeb2969309e0788c26a12b375c23f50938f7e46649ad8c739ee60fc24f4cd85155516863cc879d0b4215422edc61d10be0a445c18c730bb627a2842c9e10c4d2c761e7873e8c4f284c1e583d50092189a082c10502022c7283cc3bf253658b42828b5d01f63a0c1ca8d7d8076005262fcd7d200e317a837c6171b7e4ee2091c3c5024541962d18d7ca08301fc1b2414395b6050c555503f985a017c79d4e4789ee3bf20e8ce7b250e0af40e847538ea655326accd591c5b38b433995989ab317447238675260a19cc81f820901f641046ac8ea2a083) (q (ReplayFast.packedGroup 6 0x15745348e690e2123161ce88c506c6216475148c590be4a1caf086d907224f2c38c482980de4d6c40dc39d06ca0dac19382230fbb2aac1d38a808e5f01bc39784f115991cbe269806f170e2c1231bc4d30c9e01bc33a86368d7746b41b480c90bd90afe5a587d300de57843868f69057e1a3e50894b48abb1d641c844d7867a38f212bc17d16d107a67999462833316bc34786c080bb2b345818aff0ea21b940b5864f0cc6199c72d81990876224c3d081350d9a1b3c57c808326621f143e18a81258e340c0f4805d0a76179437f405d955629a456d94f90d7601720f4c32707663efa0cccacd0cce198c5818aff149a275450a8a9703d2095c0cc86cb10a21b345878af9073a510c1d68a81067f1dac14fc24b01d64e7a12bc7511da617ac4278e5320a907a654b8acd0cce198c5818aff0ea229344ea8a1501a6179476991fb0333095c0cc8acd026a2c0c57f8a4d13aa285454b81e914d22f341d780d91c7a487a0f4c3bd024a2a5c566816b15fe04d43d287a70f422c0c0f48adb1066135c14f8adb1fc629344ea8f0920660cfa26bc9d515fe1e9c5268acd0f42285426b919513e1135e1de8b5d2042193c72d88a701f62ed4a8a955c867f1d4456d8e791fc629344ea8b510bce1b0c26c8fb70d322d1c6098af8853f193c72d89cf24a240848868cde84af2a5c5558acd11d22b6a107c5210202304a0f4c19902d604d43d08b0301fa07a4107889313f610fc5f28d7915b6399457385d10a8e192a107c0fd0cea2b9c7328ada83d32a5c57f87a70ea229344ea8a15159a07a437d82111762199c30690550bd60cfc42a41e995fe1d443d381e9159a03f454b87a1149a275450a86f509b2083c12b85e50cce41b44ae8adb1ac61a5492a86b90d3242bc28087dd261a0b24412425789a6273c12b94c32bf9095e371854f2cba2592107ca971556510c18a906883d32b3454b8a4d13aa285472d88c516a253fc6878854833305ac57f8135033207a2105c231070107a656687a10876224c32781e92866032412b41e9959a1e8421d88930c9e1e943d38b030ea2275450a8aab03d21b04361881d0416049490083a91e16083c54083c7298e2ddc4629185024e17a2107c23504c20974096921c84172b3452689d514d20f240158b7715020e9c0de8fe5032a095a0f4c7a10876224c32786e503d229a41e4802b10663edc664836b06ca554459d832a83d32aac3d0843b1126193c4c38aab159a1e943d38b03149a275450a8adb0752350c6a78695020e035c26c8d3483cb18847db419982d604d43d0843b112632ac0cc41bf937608e41c08383063a252a0cccae70cfa193c56d8fb71f121ad473286c30d8213dc07e81e30b560664ad8832728661c240249186833318647ad413596062bfc3a8816b16661bdc1038135031606642d781bf03ca2a5c21d820f14d207a4361829f1f6e19d4105429f82d610ec1078a69159a035c12bc8330bd1083e1e4836b01e220cc66441e583ca3f8c56d41e5866a134c566820f0c4201445268a1515b63edc35a8c510d8638fc26e81e5147a40e2107cae70cea564c59186190d1646f453441bf8316014426989d5142a193c35c86570cce2b9c56691bf2b26082c30c8a971c262b6c1088c51013e40ea0ccc18b009e2c0c57f87511666293450a8827103e0b340df864f03321b1c1058a97042e0bdc56d89390d323742105c43b266106fe3a8881f104e0b340278b33040e29344ea8a150d921b040f481e51fee29a403b8b1b127a0bdc90b820b152e10ec1e4836b01e233248568acc826b2bfc58187511666081c37b8a4d13aa285409a80530aa6158c26b855d209e597c36488271fee06fc16680911be601dc49e82f7242e082c1d88257152e235c8fa8aab064203fc1c0413596062bfc3a886f71666081c0b58a4d13aa28541078217042208645408fd911ce23ac4728045026a2b344e19055239504d64ea8a4d11d6255426987510bba1374257829f019204d4534872f0c320c24ac98e7b15ce17ec35a93388e5f0f4c0238a4b05021dac1178c6f15f104d61d78134853f46fc57386b515b504d609a86bd18a22b6a107caff16061d4459982070dee05ac54b843b041e0a7c256842380fe4f4214fc5dd149a275414f8c8a854b0c9ca04429f8876081c14e82151cf62a041e3872f06d5083e0b58a9708762bfc58187511666081c37b8a4d13aa285456684d908460a7c15582a5041e08544138a810b5e0f1ca978ca106c62aac55e831324964f841f244238ea21bdc56684d9152e10ec599820710e629344ea8a1511ce23ac4778b3f1286108c40d88550b8a415441481f715023f641e3952f0b5e32845558abd27ba0f9240dc9d5142a0c4c50d836307662aaa29dc207149a2854064836b078e0f24540939914d105ae57f8b050a761e8c0b58d47099505ae5828aff0a761e8c4ad8ae70ba217745818751149a275450a881b066a2b6c4cb884f10a21b4436686cf1b8221e4327866b0cd2500453489d90dfe3a34269895112b2180c48791fb00aa03240808413016618440e2816a93b30aaca8c88e710523a440808cdd0c25265e56d87a312b62b9c2e885dd0ea229344ea8a15205e1bdc269945114d2370443c864f0cd619a4155860311ce23ac52780c912aa0ec410584dd1a5a31444cb8ff70d7223cc1798826903714ec5828aff0f46) (ReplayFast.packedGroup 6 0x1c344204925a2325182167c411062e0f9c7a682cf223121063b6885490531b34568481b8db640f2405c77125591c9e2cf91c70e2d17ce2de90fa823b0474037841110f63dac36d80271f6221cc2888d110f4217cc03786db10e6144419a83ad0ef6004a386c62320a607dc7a641538db61dea08ec06f023a230c037811d1a221fbc3d08152823b104468887a30e4d009e013870d1a22047439f8cf121221e8c86d8adc8edb0ab4492858882a7054c4574027804e1cfe08e912882a722c422381df28c20bbc146859f0f3504763868153082201bc02d876d1016321c566811d0e7e2bc208ec06f00b62eec5558da70239202e03780268edb01bc14880278e1a054c57880270e7f540457f4027804e016a386c73f00de054c3868dd710e6185c6a34761ac6a401a39fc70d10e6375c30b85108e5f22c4b1c880504cd1c9e5ea8ae08e33129c188899f011202146cb470d88220c5c0a9863700b639041ce8349019201bc439887b0c9e14446df85fe8d1f2f540b4463787aa1cfa104c3351e9e29b41d08a5082a708240a98d450412054c31b84111c2e0c5c1a680210dca21ec68885671e422f5440785dd112e189c4bf829d22920a8c228844d07d2057405181691226240c06f83ab0d1e1bbe8888a9e8d1f493c275876d0ba237347008b8514d9054e208887b0c9e34442b387a11e422f54104880f0c6e189c18b868f15ba2704465897f055a45241a6844d01922a848dd8153179d1a3e688841110f6159c7908bd5041218dc31391970d1e26f447788dd119624dc48286ef042e009c53a46ef8bba104418b8e17069a3f441d083ab153e4aa453a468f882221ec3278637062e1744347912106991a3e68887a1082221ec32788a7232e159c7908bd50c4e0c5c011821111de237449b89152236027c0b4807108a20a3ca3042098c6e189c2088d1110f6159c10486e52a02465c52089c917aa19ac57088ef11ba356449b8915154a3a1422683a128c22e848c191190c7f01c40b44209841218dc84288970c6e2ba4a448031269e398a104c41110f6193c68887a10c6e0cd45ea863f15ba229c1048aa1089a202c73096308c7f421431bd08122520a4444b83dd1a221e8431b9501158e1b7c3f688cb0ec221043cc4637882221ec3278d110f423c8433489b50522189c18b833507ba2b0c3ad86d90e26081c70b834d073a4b844658ac71d6e229ca5888dd120a120404f80df07422a6a319c6df1dbd189e208862717aa28d2313c621098e50dc7fa45f389e24bfa2c4c6ef22d5140625990b8814b2b34582865b149a275450a816b101e0292237c4b50c4a41442ab84bd0b120f0e26f8d510a010d665a885e729fe474215fc3d5041b185c75742059ef601fa0f4c481052103de327806f01ee0afc582820d03d2016c1e186db006a468c38885f3103507a610282bf00de03dc327816b00de2c140f48a1d056721ec111840b2a5d07a60378b05065a21ec20581e8840b01bc15f8b0502d6083407b864f10f6102c1028acd05660cb40f4d5f925224e7423781e8856752d419383b306ca032434786d91ce1081603782bf160a193c01a887b0816083407b9305056652d4193820485670834339806f057e05ac07b82b325121b740aa420d80de0afc106875b0eb205aa15fc0f700de273c15f820d0db235dc3af90a2857f18dcb288b4a8563055420340f780de2aac1ac8af9041a03dc5828675169619ec39782bf0522089411088590dba2c0c54b8a81062a52e4a5a844702aa4692106c06f072220a402d40f78db603da102c22505621c6207bc0f706b208143138291041a4c12313c06f0abb21cc0b5420d84423a8a102c06f10e6016c0b540f780de0d6457c8aab01ee193c50a880f041a2c0c1028a972abe4c14566803517ee57843888a81040e134c3a7823904ba47642f38d09109e214c4ce87250e4e52e41c08591038e024a106c06f00b615741484205866a01bc1028acd0aba0acca5a420580de2aac18a887306b22be4372864f13aa285431084c70bba42045a88abd25de00d4afc9291002a06dc22f94630d1618cc36086c329f21e7456d93f51e96049414684fd20a231447fd8fe5163e28ac10682048abb4c1433b863e86b31b64037855d06b2189c5ee805a86b318dc1ac462780de1b64582816b0eb2557c9828035181915760378627152e33943ac870d14d21b64327855d159a03643474939982e016a347cb05173a17b22aec6270eb21b649828677172208842ae462780de1c3434786750c4e05aa347c06f152e1b643278939169619ec31b8c1f087a43e4a7d8e990d1d24e60378b0502d62e0c84a48c5803a0052386c06f0e1a016c462816b296a2d2c33d8c1f087a2842462c70d0abb01bc672805b0aba1b64a5a82b31872089c01a908285674c1433b94fb084e2e4427582b302aa0cc4203470d80de1d7c36c870d218e05ac863806f197d20a63ba83908e5f18dc60f871881ef00d403780f7152e10b432786db2bc208845a59305160a206c74c872f0e21206e0378b83143910b602d8a81075a2c0a07bc39d00de03dc462822504462d2c02d8a8102d62c0c1d383b10aba206c4148aab14d24a1c1ab85770e221b6421648c5a78a0dac94395e081ef01bc4628b0300b62c742fa82910db203dc35648c5836201bc42f88c5044a088c5a58069150215ec2bb816b0762)))) (q (q (ReplayFast.packedGroup 6 0x80c0588873053a019c9ad80f7159a050c16780c9159a2b6c6a38d42859f080c05888a700d62af457886cd00b62c0c540874f000e2a5c9e894a7040e2aac37d831d24620fa20a1c6db107903de0338a81114e2af49ad832b2062500c5558a69063a08e40a140b1840601ac05882cf0cee4c1433982ff01ed0ff619392b085ff2af402d8cbf0dbe1fb410087990bae548c9ad8fa3084503de1679305053a19cc07b8af100b602c4327820300d62af457c839105fe2a0410083e915560c9c1d991f51dba277403f43e980b62c0c4ea8a15149a0c7411c94b910ee21ec9ef8e730892112c3d684150b222d0217fc30d03ee4d6c1e3821f054a0bfc843438b86561c22167c0f715e2016c58180b11b72193c0358abd13aa28545268acd10ee21ec50e87ad0f5e102c20a88e7059e1bb426c911510663792119d017046631bc2c884fe869b491c36142cf8bce17b42e1853b20cd02c607b8af10c9e02c2101c06b157a07dc03582031e5a10e416787a110e62e9a167c03515e2016c5818db90f763cb43d088731a4a03cc26986f726161bfc3658af9040e1fb41b493d124d2153c260838b0e81080e02d855c83ef001c54b406b80b621cc03587a103ee216c198854f10ee193c32581771e5a05aa0fbc06b03ee215c37187890f160554a88864a83ef01ac3d081f70532117476d840083ef01ac439805b03ee565c3dc816a83ef273c03587a110e6117c9ce854d03ee1e7c1f783fd16de193c26541f780d6016c439882b02d501ae0fb8acd10e6016c0b58d47059e2bc40358313106648ca035c1f710e6351c02d8acd02d621ec20589cf04ae3aa410187970f361b2c371829902aa4e7432684031e7616644248833081e01aa101c54d040642c400a42cf81ee4a44afc88a7148a4e74198854708be565a156c3c7194107de0fb86e302aa080c52291eb260a4d0c50842038dc6055442c87950a8e4d0c20341f783ee416c85485470a9a4d0c12b801483ef0cc42a790a882d31b6c01a8f7718f901ae4f48a9680b705a40358c5300b505a63bf805a80d7185c0358af11272016c5f58bd68163370457f406b80b62fac582806b152e1b6c5ee40a78a9e0cc2035c8730c2e1874610402788163cea003c027023a0014581800708220c5c2168349014e2a0483590d100460b3c3138d1122ca21ea003d0b704aa029c011862708220c5c5ea8d1110f60ab42b388dd0eda245442a806b000e00240fb951a80d7104443d80a728c2311c0fb8623000d0016208887b0cd63444208887b0ace029c15680230c4e0c5c46e88ef122a24dc01882550eda21540028203000e00240fb83e507d211440b44007814e3444156841110f6159c313802311de24dc46e8915062e446c058816900e2070c4924005800a01ac0038bd50f050a8e36788548407029c68882ad082221ec2b380230c4e1c347b040a7862e10441a68021059e189c688887b0ace067405386e512fe104443d8665062e10441a68d1105460fa40519149038621ec0ce8e1704060ebc06f88ff121e1a3a101c0271592113c68887a111aa029e18b8411069a21ec0ce8d110ace113c0108e17023a009c31382030bc2029c2c480df075e0e841d58a0d16062bb45538a7d232e2eec57a863f07ce361c813463f91ba245456485bd0c9e0574311816915c606dc32391c505dd1626208887b1a22159c08e8627062e23fc482890f11ba465c151914915e20fa4228862302d1080e18b8411069a21ec0ce8d110ace008470b80270c4e215410183af0196283457691fb2af1080e18b88551a2210441a6887b033a159c22780211c2e0b3c08e80270c4e0cd42c48aed14022bc44bf83ad293e0a8c8a4801317760fa457480a30daa1b4c46c88db122a241449b82032486037a2c4c41110f6067468885670042189c18b9197232a23744778915120a24dc7e8911b0cb618fa227c2cf0822385c0138afb075e298c18b834d10e621ec32780c9289636fc4ab42cf804e189c20883171a2221ec75b87a10ace1e8c42085dd089e19841678e17069a008446e88ef120a24dc7e883af07562bb40a98a7c859f113c208811d1d6e21ec68885670c4e198401188ef126e0b3c3118927062e0cd442a89db0b11113e08e833513b6241c2278d110f46104443d8eb7133d241e1ee8335004e047468887a10f462104576815328b121063138027132e273408e8ac90a4a241c48792ef16062104208887b1a220c5c5138965069a1784069863f10aa080c1f349979082047468887a31d6e104443d844f132e2b34513899f92ca064c7a682cf03ee48bc49a4965804634443d1841110f6159c75b8627062e2374477876d122a249c49b8855043a0b3c0588964932f113c0118d110f46104443d85671d6e189c18b92ef0a4a23bc4878907124e0b3c31f8349075a0874004896583ee547231fd2ef082221ec68883170bc2034c42a8169038618fa227c411023a21ec3278d110ace1e8475b8627062e0cd470b834d073a0eb41d78021033a004c46e88ef11d6245448289371fa2178406988550c7e111c1018a1515ce510c45380fb1d0e494c57c4203889e114410189a28c7f5184623863f040521062088027023a21ec68885671d6e189c18b8621248619845ac8acd136a27d446e88ef11d6241449b8a270e1a385c1a683af1fa11c36208887b0cc234442b38627062e) (ReplayFast.packedGroup 6 0x13b4300860510ae2e62167ca730eae2b520a6c4c718560532147c28f03230f941f58191225905367149324828f14aca0140e981d22aa40a3864f0caa263ca0085d1153d051e0748aa9135a21ec205814706260ca4195814d153212b41678a9a828f0f240749403141903a621d83c901d22a7c0a38cd7280603246748a9a828f03a4015814d153e2a6c2e08329153210ec1e481250ca2051c55582bb917a04dc44681f105760af20a3c033153e1ccc78b90010d8621fc4df809081d3131c019802b14da01bc6728aab154a1d5c074831306520cac0a68a99153627c438d8f1713e903a621d848e80db00ac03683a701d2051c30c8a9b13fa2a746178391153e01bc55581e7091e2aa20a3c06d074e03a401583c91402500c0a38391153e200c67283a7141b2a6c4c783650192569c2f4480380de0f2442f848f119a3f6a247c3c919ae0d8c0768a152aa22cb459d80e2872301b41d380e928062a6c1e486510b8217a45068aa90192335a0a3c06d074e03a4500940315360f240f88a111552335c0648147154a3f3463c8ce5112a2a7c3278386828f03a41e4806d074e28445548cd701922804a018a9b028e33a454f414780da0e9c0748a01079228445548363040e335c0a381ef03e201bc555839110062a8c50a8aa113ee123c8914a15983e3baa401c39100560f24174904310050e4601583c910be0e447bb82e9100755445969295168e200a508c1e300da0e9c0748a0128064fc461786c2941b3bbc9204a0180da0e9c205843b086e2aa44fe832f17aa2a7a4fec06d074e10ec554840b131e21ea4fccdc1154103a603683a7029a2a6c015832b095a0ca49a98313135a03a4167d5a70e1503a603683a7029a03a454d414d8656216c30c82ce81d3131c019806d074e2aa4015814d06524d4c19583130bba03a45558f1713e21c6c4358763154a27d691d915511be25844fa95a710a927d655584ad109e4a5c54e49f1898e00cc78b832b095a0ca418989ad10be2a8c6f18d8711be25844fa86cd13e22a843b783910e6654da4fac4c710aa16fc2e284ff2a8127c619486cd08462a820a6c7430e9e21ac551406d805629b40a6832914de01b430c8a7114e6457c4f88a7f01d2330454049f1865612b41948a6f06262694385c4c70cca179c91990b710ee21ec2b282af213901b601984c70056053419584ad065229bc53689a5024a14ac538870b150201bc53a8fb90ca203a453f85e700da3c7c85b8fff071e4272074c06f079210ec45e8137111a36cc0f882bb01d11c2e0158329291a29ba15ec4ab057a3c3a295c32b10b60b3e07882ce80db131c0198a71134a29d40368dc11e3d05364fa83c906ca038c064802b029a27d44f883c906c655446758b3b14e229d47dc9010829b00ac4fa89f114e20f2442f836306ca089406480ed01c64ff44fc9353029a14ac1c8870b14ea3ee492085e914fe193c644452b89ca1b748cc8710829b139436e875d0a0a33cc295814d0a5d27e61ee86dd0f7e1514a0b49f593e200ac21d8a7f08162c824f8c3c90c3203c4a6d89e9a8060d9c9ad84ed0c02181442b857b0ada505a4bac32b12e905b60f68e3b02da06d24edce6f13b32cdc9bb49c3917a14a2019c03313f1268e1a1887a932f131c32a895b10f6189431482af0ab606444bf4037932e4322019c9a3006600dc0378a491429268e4fe85c72295267e42b89978dba2cd24b2c31f2bf5255e2638d630216177c44f887f06ee457249cc651157d2496193824b27220ed49c58ba9194a0d9248dcaad1576490c55848db852e05e40b7854500d10fa63db849111922e8c549888d1192124446d83e915d9236e36d90cc87d312442158ab9101e339446d88c91fa62b242e0831707d22152483c77d25590fa646484910d9a2bd43b183e891b72b842488ae291ab07bc7288e9c914f2c94420cc2f113520f624b882ba5f60a2a3ddcc2f2c6d1e5639b906518bd15663368fc6803f131c00f855900891e262158d608f07110430184f309d646b46b34661861e1982386c77704460d8c42c868f999a0caa330c3d3148d18fe0b98068898f28c47fa868d0d2e131a313c3b50eee315a311c2230ad1178648d80fa84fb03ac13e45d781f6138c7f54589865a4cca2b4c327087650222aed085031114ee27185fa892706945e2444f8f6a18ca211ce33298216821f4c6df0fda1edc3cb88430ad20bfe5f28d60859f138c3004295a20e0bda101c60309a6347a0fbcdb90ea22bfa07bc05b02d502c6366902e80d701ac55e81f701ee1b7c10187ed0f2e151c3cc8b470162229c035832b26b60b3c031830d052a273c00a94f327b2503c34581dd03a6031c17f84a101c60ecca7c42cf81ee1b7c10180b1114e0fa416787ed0dbe4f9c3cb854726b6229c19589cf02ea0d9432380c707920ecc7c543e98656372a07bc0b1040601ac55e805b0722001c54b80f707d21744227854729de108a227c8a700d24d6c69280f327a213c411443e981ee080c05888a700b601ac55e8007152e0cac1c882cf139e108c2a3854d00d24d6c1f4939d1d520c1c0ba8365108a12740da4423914e0cac1688ea90dae1e6c36d829b05b6554476e884509264f421f4c06926b605c40f681b4859f2b3410180b100d621cc06482cf0b7a351c2f442cf914e53bc2a38f7300d103de02d806b157a2be40038a970722)) (q (ReplayFast.packedGroup 6 0xcc26391d0964700cc2638b5e9643131c0198b7e8e6b131c39a4129898e04a258fc4c7006634520afc4c702bd28be01984c7145d0346263803301a104e601984c7027114962638524963b131c9b5424d898e093258dc0331a59293e2638bec949b131c6094a4980663fea523c4c71d65291626390469483131c9404a3580664452518c4c7006655fa50fc4c70066304250ec033098e34aa50dc4c71cd9285e2638f22942b131c0199124812700cc0494a1180663502506c4c7006633ea500c4c700664f720b0c033098e05824fec03323f527d601984c7276d27c601984c720e5197e26380330cbd27a6263932493bf131c99149bf8066131c6f4499b80664ad24c1c4c7006641124bcc033098e3f124b2c03320a524a62638928812b00cc04a4351898e00cc1a8494b80662de235fc4c70d7d24de26391009237131c4cd48ff898e4642479c033215923be019905491db131c83648eb806642fa473c033098e42aa46fc4c7006642ba46ec033098e451a46cc4c70066409a46bc033098e4412048c0330121234e01990d6916b00cc8a248038066131c7eb400f8066003a399c03311b1181601988d28c0300cc46b45d980662cf22c3c033098e2c6a296c033098e37ca270c4c7006623ca266c033098e237a25ac033098e23b203bc033098e01da247c4c711b910de26388ee80ab131c02a43eb898e23aa1f3c4c7167d0e4626388e686ff00cc50f434d898e260a197c033098e252a190c4c7163d0b6e1d282bb94f229dc8c78a7a85630f2c10042a1884a352a146c5c70d422d82136c1d91eb108d660a8ab8841753dc57c413595f22bc43668134834b41448b0416b8ed61b7c4ef4147878e1c32074c89b1bfa1ccc5928ab080e71d3c579406d898e00cc18e8b251f0a113481592230392164c7eb8077015224dc150401788763c3c15e801680bb00ac1e4805d00de0e44036843b057501b603680e900ba0e44037802b0792049419a8511028e02940b581a5088e11a4235801504162ac4557868d00e5082e01984c70afe203c25c831d1f6a0dfc117931f23ba1474085820b11e625ac11a805180a208fe0cb834c846b131c01988f311fe024406e86c30bd209b2105c235047e29e20d2c12500de05ac20588c30a22129425181e303de0c1c00a87fb116a1a2c36140a5918601bc1e484250652300423080a5034a07bc0a580e306c9051e03785112012051c1058073084a0ca4230840104ae429c250425785b625e2105c4c700de144425c8335172a082c4dc8abf159e17a49218a3b03360e3c992420b80de144419a826d10f621dc1c7814c828f131c28884b907ba0c740b58147172a21dc7ff84150f52082c1368c2b04ad09b63468ac08417131c1364147898e0f740b5831d0a2212e40a388771ffe10543d4820b04db26e455f825780aa2564158420b8c2231ac411416b8a22246c43d8b95028f131c019851109722b9453f8ad913a20fac56540a5884a405202ec0a500ba18641978437028d017605280e900da00ac1e4812500ba05ac12b840b26b610942a3828d04da21ec105831d15750a363279535063a11347c283e70d1605743244257891e0a3455f826d0d2e330444f9535088e0ca412b957b08062db40aa84cd09c2285a146c48f051a0c84064836506d60ca419589dd006a33aa190c85f2a8e177c73e8c2b0b7e17ac2698563096a0c74a9a852d06423ddc2ec8e348a5b21fc3458b6c8643131c0198321063e37cc58d896512921364b0e44b5898e00cc2ef8e7d185616fc911925d0a0223cc46f8b1b12a2258426f90bf0d9a042c8b7448f8c9e0a3413642e9832a2f9a146cb770417131c0199223039240044798df316362544485828d137229cc56c8b9f05621714856811104150ac62f392330a02159426f428d898e00cc91181c9200223cc4a8925d138e16fc6158d4f0d2e12d47a5895709bd09b655f8acb1e321a5c295416b80da03a4052805d005610ec747806b0c9e220c5a5816b04da2afc6608aac84db131c0198ce5087618841e48b770392488c136844d164a40ac3818c4b0fae0ba44768799122a0a340c8426d898e00cca038aaf186a179c34b88df18a2183c5c4900c82d70ca414b8b3b056101ae21d933111e24b1a02ec85f005620cc0358ce508760f2402e8cc919ae0dac194832b298233ac4ee405d8c9e01745a1406b90be05ac0358b04814b03a4092885f04da0e44247852d15ce029401585868a5b00ac092852d0b0f23246ed92c7026d14b601984b91f6e144444f887f08aa14ac5728ad9159645d461a8ce90b0e063c048452b806621fc71b852c80e72ac40398aac891f102c212843b0a2221ec6078ad929be4c621c8c3c90c3203c4a6d852b13d109b6074802b072210dc13683e58c32051a136c3c9024a09b41f282b919410e46074802b024a0e4413683e5084a0ca4188845d1ef90e4630c80f10a560e449fe84ed0c02181442b857b0ada525a1f2cfb70792049425c83e5087609b41948cd7019203b424793310c9e1c162f4915b1581123e72d8cc884db131c01984b91f6e09b44ea8a8115ce396c5668adb157a0fae4df851d0e0a2f9a136c033098e3e1444f889b10fe2adc5588aaf155a11543ef88df244e25a413643e590be23340b58f85113e111c251840b084a246a1c8c3c90c3203c4a6d852b028e0d9c66b93fd1f46) (q (ReplayFast.packedGroup 6 0x4fe4067918f21c62edc7f042e1912e3edc3458b83267e174414b82e127f2463c70390e285c31b7c7f3854f181e51341704cab90e61a2c148879117061b7c0bd832b21a505ee0bd8f8c96db034c06d8b6c99470a442e88d4896df41fca8349e38d2e1a3402d806f0579060e5c185d1030632ba218c8b3115e1fec017409788d6025a084d30b147a597c26e810912a106e61e49646814f10ec7e98329014e278c4fd8e7b052e4d4421884890372335a4f1c3291fa61ef459687c31f5203cc3848489248a554476b40a78ba219d499881772356029c5b7411587ce2872077c0ef0229267e21d808311250e26a9690e30ea20e2214fc3bb053d1fce86a9202801f214418c831b0df6003c12c476189e2267c6ff4719875a387a1e0c8570bfd04561e98114872f0f04a61839684a7094c62e87f30f310a1e56c8ad115aa368475f89e283ab141c2db8532839b07340ea8158848f011c1e081bb002a091c143806909da14d42b985fa8aab046443041bb808e0f0406a84e3298606ea143c28705720a22248cfaf04ce0bbc0e98158879f2b942888dc0857b0de42aa8ae511720f3c9a48ff114422b04567868b057a4a1c5f28b8102fe1cbc54f91c11c62297215ec37914421a2c567855515ca22e47f8934915820f3c248888d026e1f140d68719057a2a7c1eb8e488aab1244570855515ba21cc3d18ea706f223042488ae1079e29d42aa8add1ff229747218a8b07563cd423f89e50ffe1c1c56f426d918230049ab826d13c9124684f8a8b09222b941bc8bc9023a11fa1cfc217062a0e7c1a34493877e30b422d84931e7511b6335895686f311b457083791c0e2b02236c05b079e1d840d0805b0aaa2b742368ae5231e2b7c1e783791b6a2b02646c6df23de36fc6ce476180b6155456e846d15ca463c56f837915820f2c70c473b8fbe161a236c37922c62b021bcc46d0bba0f3c1bc8491118e0f2c21d8017190606b409b437980b611b41e781a110be231c1bc446d8aaa2b742ee8ae50a221d845678fb708da2a7c8e0886f14b911b602d855515ba1cec56f846d15ca463caff8ae088db15541e7885f118e32e4236473b877e1d9c2ee88690e7603f41e78c8b80b6232c6168be98a2600a239dc05b1f7a2b3a1e7c73b1c560f3a39dc73b0a220f3e1e78ac10e770f5442f8e591d5d0f3e1e78d1b14b90f3e6468a8b079e2b944638be8879f323454583cf0efe497c6468a8b0aaa2b7439d8adf0f221d866e08ae08e77016c2aa8add231e305c57045558aaa231c39d8ac10a221d846458ec51516278452e8c8d9a0e2b3a645c5550e76232c46081888ec31d842aa873b1182232c2898773190f051c62bc2231e7a4d6a3b0c47f0aaa231c39d851115ca375c545473b8aaa232c84245238db2148a377c6ef1bdd1cbe8db84670e5d1bbe3b08d688aab155407a905d0ee629745678c0b15161cec56085111a0d155662b8ae10aaa1bba62bce9b101e03d40c4455581ea41745608a5d159e3edc8e0446d83420de657196251d9e15ec236845d08be005422d87a106f22a2c2aa916315ba228453a8da3049e2b7c36f88011bb916d62da833082c70ca40b14ba781120214177471988ce160c1dd8718911f22f4447888d1fa62ef479587c515da06b462b8a93190e2e9c230904b0f0e22c25d3caf50d9a01bc5718ac90b82322c2338ba6991701bc57185c1094a129c6458c8507760c42645caf50d9a36145534c87917a31ce6f78d6908c238542cf85a305b1315e0378ae3117a3f4c56485c1111e3cac0d381b1177a2bb41fe8c01236e315c57a86df0a521ffc630cdef18bf4d8c6c44c578d9a2e9a221c1b108860d92623c52d125a090261cc3d51d7130ce5d7852c936701544ac459780fe464c83f453189e214c429a8597136646c48644c279b7e31825f6cbed0a71148e36e94c30a4530868cc8716982b0c9c78e4c1388e249cc6324c119b7e309a3a9cdbf0ea5303e400879e891b123456a4c0d8dbe37aa5f1cadd17c62a825fbc6e12cb92fb649985868fd73c6c3f543b58ee20ed462b45818b0247d25eec709078e13cca7e4bd784461ddc87f4bcd8db632325e3cbc7111a19f45f2410989c204242ec42d181120eec5ae8ca2858736fc87b42138426105c6d841b383661744846854f0dc60b449828297115a0b0c90a4bb190b214147c841b382fa06cc1988dcd08be46920d9c3310ba2077c0ee8d1905a205f420191a50a8e06cc0344ba9939e05543254ba7846a21525d0cad72a5a1a340378ae293ff3eec53e89ff154d2dbe2e88b6e929721441d3864312963c6c2964b9d96a2433c18a91712046307436a86011cfa21fc2964b91aaa21e625c3c6010a592e1639989148aab15543ba8f0096ff36ac56247d38cfa39ec5f287d3111920a64148ad296f3473c57447358c5218947c2873496db17641c8495789c20e423b6d34309450e0e08383a5070500ce0198956898f131c3b6497f898e25fa1acc033098e0d62107c4c7041d06fe01984c7037d2da62638fe496bf00cc2638c7296b3131c0198c32969700cc2638f1e820b00cc2638104905b131c019882c968f00cc2638cac9687131c0198d04929300cc4a44b418066131c5e6460d898e1832502c033098e28124a7c4c7129d2cfe0198f0a967b00cc2638e1a8c8700cc26386428fd7131c01987ea843700cc263821a966b) (ReplayFast.packedGroup 6 0x3d3c1048a6a872711fc018805a85cb100c172840683030efc22d8493072a0e4c2148bc503020942186c7331209043e29c8f468183030418694cb0c3a0c340608c0b00de0af40878431000a126c3b9849f090112fe75f8ae8893f404c5f1449b80de0af42e08ad5154a045c5b08a6289033afc5684431861a03043bc8c0a87734b1c7cc430d818201bc15e8005061a0ee431e8ebf138210c21dcc3b9022e395c06044318b82199497785e71d6e0e3c31284b107bf26cc26f430d87720c340608d1b0ab90ee6087800507720f7c54191c115110f7e1dc80c100de416415e43b9821e0c3400280c100de0af42ee8a6107720f7c52f877f1d7e20c445f830f07aa336c218802f1d860bba1efc3b9187203021dcca53061a29840878a55018201bc15e85c107710f6603782bd0b8229545308a53077348e42ae8a5e861b03043b384bf021f030408783bf0ece497a087c0c111822f2c08741e9a0a230ac5158dba81830304aff830c81cf227c073889a831f1a4444f887f1b0e18a40e18b4681cf21fc3128629038616345a340c1861a00140c781e907720f6402d86651136039c36d87d721aa21ec840840b08fe325c1968caf077e30b414b80c1098a2d3a1ecc05b10e638e444d87d70cca21dc43d90810f42102c23f8c97065a0efc61685890532100c1288d1b00bd0ee602d960b03d31d9c18685dd00b612041df8bcf031207a464582bd01fa47c456a8bc10f462b420c7c30d031e0ee41ef93910ed2120c49243b98bba144a0c7c5dd0a260c341dc818f0eea147a0c7c8731b420c3402d8703088e371c61140a38146063c0b3430d8bba127c14886b107b215bc3bc805b057a1a443328bb7119621bc100847f1136227c3eb84471cba0c34183887724861e8420588430e7e16e42db849b24ee005239fc8770f42210c2dc85b700d200540b781e10806047c05f45ef81b22d2a2b7c05b0bba0a4415e869110e606242898e390ade045c6408b788adf21cc2e086651a023f7224fc76707b2016c2ee8005093e144c36f8029170617bc283850511361f5c39c856f0532093a2f7c6df0a37366c39b449f8ece0f6402d85dd0f22080423f8b8319a213dc24f87a1003a093c4f3449f960e2f021ecc73f00b617742f78b83057a1a4424f833507b21dfc1ea86df02d621a4436845f11361f5c39b85050a360cc40bc883d08051cfe02d85dd0bde2e0c15e86910b82127c1ec88730cca1cfca6785fd062a2e749198ae88e7f016c2ee85ef17060af4348877f0cca0c3c4658d9b1cb917be24f85dd0e7e11fa24fc3d90bba016c24f8b8308fe001460b86651f0a27e4552449f9a360f6402d85dd057a1a4460b889f088e17bc24f88310c7b3afc54645ef80b61a4423f8f85154a3afc550449f9652109419495cd07e10f6660b83d90efe016c1ea80050ea6127c36d863d1d8a54da24fc5dd0522016c24f86db0bdd1d4e2ee86d90e1a20c42f7863c8e1b1c346fd84ef26b518f67728a888bdf17bc7728a9c8bdf17bc06c8ee514b517be33285ef1a86296a2f7c665238226e443d8e37082e21fc59f455d80de43a225fcc1b0e5d060e4f288c1077e12fc2c48c2d0b4e3312091c1830aba048c3bc8acb10de299c56c907d238218f4554455d824615741488183160a431483e81e9218e17ba0f4cb8303d22fa22aec183160a2e4c2ae8fef11351576091818315b243145828b930c1e13dc3b38ef303063a5a1e2c17908050de688989fc85c321fc2c341239c0e048a13bcc5909c2552a139c80116b9048e09182bf14fd048e12a818320fa2b641e2812314ce157458282770fae1b7c17085d106f22aa41d2810720562aec0d98fe70a9e251c3cf829904e50de6b00875300510b861e2900515b2060c1bc812305c11d1626e86fa84ef060c13b43c5830627b430b83c50efe314a1e2c1830aba2bbc57e8af70e8a3fbc53f83c52836363c7168aa8878b29fc0c1855d15de2bf457b87450d9a3fbc6518d8d1551048e68d8a2502461d9c512861b287e0f142ae8183172a507419380f11db92e5657b861b287e2bf40c18b0515b236447168ae4944b29fc2ae8aef03062c145548a2515ee08e47fc88cb18d22bf2512c7671cc115765ca855d218a28940c1907d10de17ba5cac1830aba28945548ad903120f64533810700e91576837855c944b060c2ae8a21877e444413e8e19031115760c18b050aba44447f78637a0fa226a2aec9e115522b640c18a67020e14f430b80748a7b14f431b855c8eb74d2c95241838306275c0378aa91442299c5128617172a1d6c56c4a2583062892510c18313bb1874512475ba3822b2a397c06f0dbe1ffc39c87370a0e14142b7868185c6093a0c1c17b155201bc15e8b9515b2060c72083d705c309bc533418382f62aa430b861d21962b2a0bdc7670efe2304087c72f1441033e8b484a4806b14249e140058d1628847db805b000a174406780351eda1b6c0c189dd282e217423f854706561a0410040058d1628847db8291170611fc00287911fc100163458a211f6e2e0c23f805b021e0014783410f8d1628847db8873021e0cac8708caa821f0a4436f8b8302f62fbc7c680350eb633bc38840cfa7f60b8423f88971f6e21cc34585d1019e1b7c42e8e07181e0cac193854f1f1a30bc339844d021e3cfa607d3fb05c2033c7088028819f11fc44b8fb70d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36fc30142dd86be04941d983271f5201fc1e78a290b0208943e4852516ba091c9ba82dd010a41fc1cc45258a0631021e7c4e31b7e049411482b90dc6091c2818eac848f0ecc1938b5d094207cc0e7855e81634554270852480f701ec15e8ae310e602c453a83b1074e297454f824715ba166c56083cf15c2174c0528ae71f6e079c56745d3848e2b7403d80b1057a2b8c53a83b1074e2a7c2cd8ac1073a21cc288875524ae174c43b86ed09b21eb43d789bd156242dc1c88a35097237922cdca5d056703c4a534247857a2b8c0588a750762297403d839d048e102c8ec87691581091e03d82bd15c602c453a83a7153e0c9c1d88a5d073a21cc1b28f1d0192166c56040b180f602c41238a9e816301ec3038add016221cc28882b28c0f01ec15e8ae30dca181c0d482470e7a2a7a123c2bd048e2b8a303c0b110e6144443b87a315c21eb43d782bd01622b0457188730a2201ec1ce89bd10f6102c2e986ed005629741d48a9f177630c456f8ae72b6e31fc67a82772aee2d0a2e9c5e70bda0324aea90668187081cade8602816301ec15e839d15c600ac52e83a9153e0c9c3138add01622b846188ae701862b7c3a385d31562109422d84031d7a4caa061c0810185174e15e8ae3137a42dcac78f1717762b7c2aac6cd18fe2d0a058c2bd15c601ec0158a5d07522a7c19387090aa6189c56e85dd137a203c0588ab103521e8c6e0866b1ffe21e41f5840b12aa54bc1038e8c816301ec1ce83290162297430c8dbf0c0d02c603d839d057a2b8c1d48a9f1d8a328422d8ea115ba081c0588ade848f00ac1d48a5c80f70af45718a8b075a0e8c1d78a7514ba1e1415e8a9f15162b8c30c855500f62b840dd876b0eee2b7c56e87530f464c2c8178219142d06ee30c80ef0aaa01ec02382470376215c2e9884d053e142a03dc6190efa01ea2aac1ef0aa920e637c834110f11fee0038ab08f0b2b044398511159e21ec1a18d428ed31864608431f83ea0c7c1be45b3a31e2b9c36682bd15c6102c4de8769151640bc1038a3d162e16cc52e8a3b054a2a7c1d481bf156224dc18e84e10896477a0dfca5d057a2b8c1528a9f07520ca41568c0106d229d492d81b7109606fa3bac19b14351da636682bd15c61d2c37c86cd082e285a3b0c777184d1d4e36586cd15ba1ddc73f473fa32e0af457189bd233a0d1c43d8879205e214c18a83190ace2b8454f83910bb21cf437d84af159e183c3458fb70fde4dc239ec2bd15c61d543a38a7517762b7a378c6d50c0116ce15e8ae300ba102c1038327262507ee15e8ae30ea21e8c2d989bd0de22a2c20c8345042e0c542f48b2103f6492a378c2ab057a2b8c3a887a30b660db44de833500ba297468e85590722286c18e88550de227f406685ea88f3436423c453f95ba01bc57842758396358a06ec5eb28ba0372138c3d301c205420b4c75d0db231f427887a119ce36fc39987bd23321cf471d82c302d2111c3a987ff1f0209c429f41698e7a1d7436c8c7d0e66466439f87b50f7a13c46df90c90c2e339c0b488cd04e91cf63ae86d918fa1ed46df84f12cba1e1439e42759c760b0c0d6827482d31d7436c8c7d0f6a36fc864861702d21ccc5a987ff0faa51b439e89191f251cf6399875d09e2339c282873d04d248f213ac4a504ea129a3a9c64f0cee33da39fc1af250e0b0a399c75d0db236fc399886b10b91cf66df84f10eba1b6463e814f2cba1654afb47338eba423a262c3c7098914a642f8b0b0a5202e2390cdbf0bf617fc2768e3b00d11bbe67a9001168d1a3e67a852a87af0c3c3f68c6d0e122ec41c543938c320f5c536806f153a3ecc617868f00de2a7c36d86e31542027c35a934907251a3e0378fb3153a295454f8e6502024d2454e86b5185e2aa41c9895b15421e843bd466d8d9a31bc16a8c4687af0f5c550903707ae2a840378a9f154a0ccc55387570db609544d6861909e229547d28a9d185e1a8c73286b50a4204043368cd30e2e2a8c1038bad09f60d3412e825f05e60bd409588d30d8d19b63d087bd12b62aa21ebd34907ae2a940378a9f1d7e2aa231ec6df0ddd0f5e0378a9f153a3ecc30c8a55185e399473b81010f9a0e4e4d68aa90caa256c31287ad097a02aa199c39315520f5c1998aab00de2a7c550866d1d7e33c4552433386662aa41c9d1630cd90cce1eb866d07262a8c4398e0706650f5e336839307ae18f4024866f8ee6185c298466d8cda18f454d80c11552231c780466d87262a6c0608aa907ae0a4454f873d0b8232e498d465391a61b221c9c3931536030455486531eea2a0a329ca9d07262a6c06083d714aa2aa487c873d1a0d0e4e31e87671c32360c1e588c1150632341c9463d857e2a6c0608beb15510f5e86383d70c7a232c2fb865310c6186c5f08a13299d194e73083d68c7b3fe41ebc3d7196a2a6c060890c8c3b38dc360887710f622d42b089e88b5b213c36592e68b1b18643b045899f4233622b7cbe5087a015c2a0919a87df11d423980150ff61edc5bd859f0f360fbc4464001801600041ef451f8aca25fa0fdc66f0cda17ac1a58349161e07ec20b922f07d51316111868f25a9127e272832a85ef0c548c242cd80a616b482787a50b62194c41386c1059a1a4c17b807780ee24f203dc1bb00f6005224dc4a110721292249c5cb064112063908fa688631b840718edc8413) (ReplayFast.packedGroup 6 0xf7453a80a1153e0cb415e8ae31b7e07cc9ef8caf15b907ce54f845b0e361f5c3ec8ae7116206fe196830104a2388473a83bd182503a65d3825081430af45718011151601ec3a589bd062a08e4383821306fa0e0456e81c70db60cbc77689bb0da6301c4fa87a10f520fac300809f014213ac5ba406b81fe27c2028c45318c500be157893f12d6014420d401181d22b7c0088ae500d62a7c4de81f315c206fc558831d005e16f46df885515821b4c385402f937a0044572807b00d607cc57081bf15623ffc85b80e915be09ac56e82dd0f520f9c47187a10db62a7c8308ae70a4a2174195802f0a223eb4558831d15c22b7c103822314ea08e412e825f070220747268042805f0cac36d80e90a4a2b7c0088ae500f601ac54f84eb241e2f3438b854b0a8a081c1a9835b06ae088c01780690c0629d40d68239221e097216ec6db10ee28ec3278dbf027a0cac275860306b603cc610426b8f4621e40fdc5b31ad906fe0748adf00222b940358a9f084a09ac7078add0d9a463c62281fb15ce081c56081b9037d07ee03d87a3188a07ec305426b80d62a7c2de8dbf04d61474567426b8b7a109419480e90a4a2b7c0088ae500f601ac54f89bd158214442f480c906d20d9410383c9078e297453a8d1d0472097412f82f305ea04b432941f383e609aa16cc42506520da48e6836484d72b9c0748adf00222b9403d806b153e0cd45678fb71a7633041e78ab129b62974240873c83e703a456f801115ca01ec0358a9f137a2f243f788c3156222c4567831d088e00bc8b8857f163903a60748ae10fda07cc93788c3147e4d8c75241f38dbe1c6c0088ae500d62a7c19a8ae708e22ac41948fb7027a0f3a074c71b00222b940358a9f066a26f40748ac10a2207cc5738b9f08e20e3c6e0887b15622b744f48329195e066c2de85e883e7004457282bd15c601ec0358a9f03e608bc3868e950d16017439e41f380d60af457180e909722b3c2f884f700ba39da074c0e91b7e2d4c194832b06261ffc36f801115ca01ec0358a9f03e60b642f887370a8a08bc9ad870d07023a544258ba7037209ac12741f38ffe1b7c26485090f3e282c7c9847b174e4132074cdbf0dbe1c6c0088ae500d62a7c57384711c0a2ac2035c01115ca01ac08e8ae701d20b749c8844710bd03a6008806b023a2b9c5728335137a14447db861c80d70c9c1d9836d00222b9419a89bd15be2b3c0358ae71f6e217c86783cf1902187443f844705ba2b843348ca915ba28c45588b47084a21bc0db81f3193d01ae567801115ca2b7c193836d18aa119c63a835f01fa2ac485b8fff00d60b747bd8bdd00fe2b745be949a80d72b944de8ac10a22426c1c792551b8212bc1ef401180d60044573886915c22b3c7db8c8115be348c2de861101fa32ca035c01115ce2a7c074871b00d6267c3278acf19822ac405382e880d70044573835100d614a45608acf10963ef2294c011153e2b9c0538ab119822b3a1a8c2bd15c603a454f8a75074e1b7c0088ae70c9e0d447e9867d014e220c5588f530e4208bc5c5874086a3004454f80e90e360ba65608ae7159e12e47db8d431e322d8417486c281d32a7c0088ae710d22b8421d82bd15c626f456f85250fb203a453a83a704724f7c56e8a2d11e23634776872908a6193c220884f09761c7c5608c810bd21afc050860481d321a4570801115ce2b7c3ec835115ba3b14074435186a203241e3886915c200445738adf0fb2149454f843b057a2b8c4de86cd01d2029c1948ca11582081c63486f90f42322402e864f14ba1c143958c7f13bd0d461e3886915c200445738adf0fb210ec1b2832901d1004621d8869057a2b8c9a48891117a2b0409b864f00222e8c294818b03622b743d094331b162a7c26d84d911022b7c5cd86cd040e492c1b583512269220645e86df0ffe49c44e18c6090df109419488730792536c1b28ac10a22356a436c51d10ee21e433582ab145d149656f82bd15c614943a58ae08a4b0af45718adf0e8e1d3c2928adc90d310ec6b0485f98862b3a399d58f16851c868a78ae688e30c74226807b137a3e1434e869b24462cf4506411d8e422e9c04d811d156211c4399851110be29749b2883d1dd2167c6df94c30dc2138c268485f81362b9439986690cd6144408e8ab10fea2b8442f8a8b065a11c495b8a75057a2b8c4de886315ba36fc6ba4863a32e085c1c88d3d13fa40ba399c11d15620cb423892b70fea2b8442f8a8b0e42026c5728acf0d161b0c0f186df0ffe218c52e8d0715821ccc6e08adc90c70cb495b83bd1f0e20f4205859f25ca220208ec09b15ca0474545885f864e026c5728721159e1a2c2338bfb256e03f416e8d63158116260ee85888e43119c74a4275838e09d229dcdbf0a761c82421c4cd123920f61de832d17690bb617681df0f0b169c00a4769862a488a31fc299052e236c00a85410a9618fa3a9c299052e0af457181b71812005454f85410a9618fc944427988ba09e239ecacf153e29744258efe8e1b111c2308fb515611bb60b48adc8c0f1eb41f345d3ab9a3cea2cdc3c70e1914966548a74879f21cc4de85110c390d7e5fd842f178a2ca216ec3b305ba29743b4859a85bb0ecc19382dd06c6511c8fa840b09da21e443d87a10c9e01fc7bc87a115ba1e8c2a2958315c10b7616e83fd08164d6c43d84ed0c9e)) (q (ReplayFast.packedGroup 6 0x26f4790837910f2105c21b898b06fa0d4c15e437d8d3a40d444d42bd80f61e340508adf023a0044545819515ca001c5588e0303522b843dc89bd03be3c84573837910f2105c1f382bd0a2236fc327858711ae28342bf8125088e471c83b949480f726f40ef819515ca01ec0508adf023a004454580071562380c7908ae706f221e420b83e7081606a457087ed0dbe00743cb87990c7e1d4c79d8a9f062a488c2c38a0d0afe316c2238ea505d2078c0f084c901fa16143a04379832a0af4288801115162b940508adf06f2465c376437980222a2c0ca8ae500f6028456f811d000e2ac47018ae70dbe06a457087ed0f421e5c15e87990ea618fc00e887503be3c844de83eb086e0f9c4bf892d129a0d7c2c388d7141a15fc62d9183088e115c75281e30e7e078410b821101fa090c354435f80222a2c0ca8ae501422b7c08e80071562380c57383539f6e21fa170c21721690af60ef80a115be04740088a8b032a2b9403d80071562380c0d48ae10fda3c8457386df137a33d443b887b20021e84157840b0f2e1e641f385870c7e3cec3b48a9e83bf028456f811d00222a2c0ca8ae5000e2ac470181a915c21fb436f85530cd24a2c43b8add0f421d643cb90bb0e6d06a67db819515ca004454582bd15c601ec0508adf1d6e3c845738007156226f444d887f03523c649038cf5153e28dc363851103820fac40b881914ea239449681691fbe2b744318042835306545728ae710fe00445458eb71e4226f40d488d307ce19a436041a995ce48ec170411d81422b7c1af808503520de4573811d03be1ffc1278a2283bf028456f81a90ebe0de40088a8b032a2b9403d835f15ce001c5588acf023a074c0ef80850d161ffc9e1900f09ee08bc828860f0e7a2b042de83d329c23bc46739343255d06a63588add032a2b9415e8011151606a410b8255000e2ac41af80850d16028456f8ae30fea2b3c5708353205e13dc88441a980222a2c0ca8ae50352001c5588add06be01ec0508adf137a29d40e08a9f06f22b9c3fa8acf15c2465c3d18d730f460c546e088790cca19a420583eb07223ccc4aa8331095a3a341088b1b10d90de644b86b083530af40ca8ae501422b7c0088a8b15c606a40038ab10fea1ac21afc0a115be1ac45d382ef0b4605ac1a9c0a115be047412785f0832b06540508adf0d6222f48f080a115be065435888bd1ad2028456f86b1023a2a7c15e8ae300222a2c1d1831506fa08bc23582ef0b4617c20fec447034303ac95b4195832a0db456780a115be0cbc57381fd00222a2c0d08853062e310c43f8f03186a2d1a0d0c0a115be0654567832f15ce07f436f81a10856116c19689ef080218fc91f82bd15c6028456f819503fa0cbc5738acf00222a2c0d081c114ea116c196842b08020a644f789bd0f421ef45968add02de1c6490b80152226213c2bf88eb10fe3c0c2c341a181422b7c00881a11136310c12587d7088e3c546e28060832b2a7c1a9801115160af457183a3062a028456f81fd065e2b9c4518acf1e323e14558842b10e626f4570835f0bba0f3c56e81a9032a193c44993310f42062c1bc88d30d8e207c3ef8587012220b42e58b6086f3014c10c867106962ccc1bc8970832b0e8c18a88a31e32271c36185b10b5e161c2708953032a234c30682191d190656598819506910f3e050816915bd0d7e0fe80111516028456f832f15ce2b3c78c8f85156210ac4de8ac1097247047f1803315ba23c43278be686af234c5b486c686a7028456f832f15ce07f47c28789156107f60508adf0d160cbc7db419183fa0642197c8bd1bdd0ba61988403080205e414c8ea4859315b43cb40a181422b94164878915c20b240508ae505d20bd45738fb7113d0bd621588bd08c24d5c4588b571eb10ba615e8ae305ea2b0456784fd0e9612e40508ae5059210ac1ee8011151626f413a832f05d22b9c45e8bbd15ba4c3452782d30b0d0ba644b82e886a31c9439486d309fd04e61638138859300445458ab1062e0b2456e86cd05ea12e442a42f581422b949a487cd15c20ba65b98ae68593028457282cb05910b762bb8bcc859722f43de8bbd17ca2e042778bcc859302845728011156208043bb85a083e722f43e98115917a4ec2050c01115161fec15e8ae300222a2c4de80a103e62b9c7908d87022a2b74945919716860f9c34e920712da4b4208ac0a115c2045481b8ac0858721fc377426b8c3214ea0f9c0a117922b8208ac26b00222a2c33281150bba26f443d841703e509ae33288770aca4f3a0fdc4170f56182a050c0111516028456088730a2204544de838f1d6e07ce25c88550bd21b543698b6c837f1f6c50e411589ae21ea050c011151602840df87d70fb22b9c08a8853062a2a7c9b884870d1603f43088ace822b0044545807b014209540df8f21137a045443d8879068e193c33487a3098e2b742f98854822b00445458eb71e421f6c4de81f30f5221d408a41f380222a2c03d887703f6193c56e86db0eee13c41618b710e2906fe0508255057a2b8c0088a8b0e9606fc12f8eb71e4207ca12fc5b113a507ce15e8ae30e9601ec4de83eb148e0b24a3782cb0e4a2144369837d0c022a7c04f832d1ef506fe15e8ae30e9620843d087a302a62b72050c25f045e0f7453a80a1153e1c6c0f9832d08b62b3c69d8ae7037e0e6c2c48cd884bf) (q (ReplayFast.packedGroup 6 0x16e014805908fe016c07a824f066609640c48dcf0401096602c847f1eaa048c0028f84849f1dcc02d8a2122222f4414881230022030408bcabf158a364456340f58052093c08b80f5022e57fc289411784b21dfc60b8bd1022d09663b382590f2228e42894259877e479c09180c100b211fc0038a86849f00a4199824f04b2048c01480c1157e016c02c8cc108fd096602c847f2c3e3dd4100424f85223edc02d805908fe3e141994227852212e4106cabf16c2296208bc1230182056a014c117005103d602c90a4805303d402d8059041a38641ea83cb0051083607a86171c0e458c29e8da081eb185c02c847f1182532c7208bff01ea0e745448a7315a23cd411341378d362cf208bc24f077e381c30b8a0f1c3251e4504805b04da004409b8259022d04de30b83bf141e016423f820d1c32282409b820084db185c1df8a0f00b211fc1068e19141208041e8813684b3048c69d87d9097d093e4f1805908fe0ccc12785f71f0a016a127c2bf22c6185c70380490666016423f8123049e19bc12c806f0022532c32a8c3a84b3048c02c847f00b63f7408382db2055093e02c847f1b06386446082b0844f458c09142058baa234a0d9c06f002106be02c85da83470d6c102417990b210c209bc3271dba165c95240e78dc61b5a056ca5104de29ca04cca8904de294a02cc1791706004407383330132048c06089b501f229c40568059158604dc5438e6b062a0e7c20c84171b92448c945805504b10166056871b0132048c060817901f21b6c02c81af00b6068c3eb87d90f322b1c14b8dcf044e329a0d7c0ad0e36026409180c102f203e4136855c8347026409180c102f22e0c77040ad82f2026409180c1158a4fdc0bc80990246030456280e701f202b4042824f157e2e0c36f801100b61d9c39c87d7240506164ad87a3158d02b636f817917061d9c05686df053200743ea944c826f026409180c102f203e45c18329084a3b1c1f895511d620a84ae681a30296038a04ccecf02f2231c04c8b49165a06140d38b83026e101c3c389e51706016c7db8c36830b05e40d78b2d118e02640d38b490f0e10140c2844717063edc02d87d7114906164028184835f2cb4463809902f222845a48183066222241fc82790a961e7a0c1c85908f505e66df82c90fae06bc0c1815502f2201c58a805a830706bc1768f7b0dc60ffc1f9879d0986060c8259024830706bc7bd83ff0dc60fcc3ce84c30a8a14dc0d9832902ba11c4008864f0d0e060c7db862a87e70bb40d78f7b07fe0fcc8258b2d2966048a1f9cf7b065206bc27186030bf6068c72f41af85920bb42048f7b06520fcc3c38405250e06bc2739494835f180c2fd81af1cbd0fce17682c908123dec1f984ad07f61a12219c47508650fee27383fb00d112b617682c9081206cc1f98f7b0652384c30d84ad098e0a5c14c879300d2139c2da85f70b4a39847fc882f0e5a2032263c6e3080a1e745cc84c30bf506ce0d98b3a895b10cc7228475910e39ec14b840487e7185c17682c907e610261988d9f1fcd0fee42c8331098622b21f9c4e31ec90b2620483fb07e60cc442c82ed03660a5c6df861722c60b242738947163211d403488cb0bfe06b4433883528c90b262fd8f670af60b2223ad16309ce251c58c80691196388c41a886687f7102414b83fb0c2e14ea1fdc2ed08120a5c73d812307f6375420143fb881236fc7bd829702e602dc03483fb0aee1a121fdcc191ef602dc1fd41b385320a5c0d9933f260a00542cf91c517520ffc442440985da11d420488591d260cc2204cf7b02aa102223ac2ed08ea12b47bd80b7081112b6256847505da36fc42c832906621e7c26185fb0c36384c82f8f62895b0bb482584c7095a2cb434344ada686325a23ac475095a131e2bd856d0f3512b617684752096458c34344759b7e41d21fdc61707810bb617683fb18321b7c7bd8155002236fc657844722c61184703805b1d123682239c6a11511061623a847303090bb62569163024609e417680111ef61b8c2a583f9266e1e72256c46100b60bb48b18dbf088e24647f386df1c0e143c44f42ed8ba209e44c8854d0ce64c143269343052e0bb420388591be9039e2568e2d01cd060e45c843281cf060c07388710245039e07384ad03030cb436d8c1881cf131c19680e7182e232c0c040e7898e21cc008805b0a1e1954439805b06da0f742fe85c701cd131e2568dbf181912b6438812301822e0c0c1805b1f8612e4008836d07ba1444073448b8dbe1ffc3ca41379e7204da240cf2500d111ee371878b02e6101a238c5fb1cbe180a22bc47f1571106e02d8b0287df39ec29d43df840e41c21e7c217242e1c641a3819b0c190ede19392a486f3180c3c184f30e1e56021afc3e725850d4e98a8d4c85d30edc19391ad08fa3d22036cc4b063a01b40048802857b1b6473494c3076e1d6a0f0c84f2451077e1f58b35120603720d4d65f09b9065636e8f7e823b10cc441811c823f224c08ec48b192d02863f788bb07de22c203dc31b0c0100460088a8b032a2b940508adf023a001c55889bd1c062b9c79081a915c2077c1bc88790816105c21b83e7131601ec796837d057a2e3414c835f0b0e235c50689290afe316c092844706da0ba400a81e302de047c0f042bd814206545728adf023a004454580071562380c57381a903be) (ReplayFast.packedGroup 6 0x186462646299cca296a2adc55b02c915be56c90511595156e3d087ff02fe2f644f58c7483e71a2c0f944bd808e22ac544439b89fe25744b0860528de13320f9c65b0b824b9a0a7c7110e2e1ddc50340358db200d4984814e82cb05940378a9082cb26a40d98a891e0e171c0b28a9502f6189435a8e3712b621ec0cc84b70ab627a429c8963126d05960f9816485cf0bd41654165897a22f4189839b02ca37644c2842b080622c445982e703b21e121cdc851062622f4150846716b622c43eb85a71ad2099c547839b045e0ffa25ec56f08ce12f22b7c165097b22f40d98fd31ad22a1c8598f9483e722f40d9811503e6193c54385c10bce134c5de87bd0db641c45f2842b1702505a0b2c4611e6e2a146ec816508c211ac45e8bbd100e15ba0b2c1b3117a26a444b8a8d1fe23f4c3278a8910663c1c31486251df621540b284bc8cef0cd41d784bf000e299a33acd430c9e5602339c5bf0d2e350c61a8f0310fe23b42c341798db205e217dc54d08e106be42781ae83d31a340f44295852a0bea119c7490465000e18c80028313214c0c441e78d2e079a2f9c45b0be50de66df8378806b202401a4671917a2f1a15ec6dd057913e645e84f88cdf018cad646218c421a1a329c6210d05052e310814a8aa318842a8464b8c421ac2008c64b0021191e323801082ab0554008417582ea0042326c6730021192633b80108c8b19ec008463b8c7600420b8c171002105de0bb801082fb05f400846398c720042318c6750021150e2a180108c5b19e4008454d8a9a00422a7c54f0021151e2a380108c3f273c00845d18ba200420d7c851035d07a632881e88c3700845af461797662902305c7491b1d08ce00682328007000c4a740d181a20d222fec3a30ed117de932882c8be70ef47c3403d8ed600f22f8d28b1461176e246883087af1df41eb41d1910607422e7c3dd2a6d16ce3b189da8b630ef47ea45af8dbe35aa2d6c9cb057d1686b2082be8b2f4bac15a444188fe349a1bcc44106f116263a38b9a806b022401a458580422db2298c1690a610e5e07d83968b0712bc71f410597be041205ec777017902763b5809c8af7009459a455f804a2922231c4631c190af619582bc8abb2d7441e40ef8c3203ba0eac76303a90a7e3b5829e8a930ecc2af44f9887613e229ed2870b0514ee45e8b8e8a53216479345258fee280a289c7772be514461e38dde829f1d740a7450f980a0d6a167c2cf0569050e3e0814283ef07dc20d44e7996e0b6a1eac06f07a913264c482b0898f1b6435644c397a60ad2162c2c5057d12feadf84568973527c12c44ada95e0ac2254d4430835122e95582be88ff3e7c20d447b93e60d6a23acb110541004e009838488e3191400844458c920042218c64d0021102642c8ee6880b163427886191b7e3d943e543ff8e961c921fdd3c915f90c1e183884687f32aa49f88876800b00144ff4389800a0e2205cc00501710fce0028ba087e3001444743db800a31ca11ac00504690f660028f9a826b001409a401b800a006a1eac005197d0f4600286ae87970014a1343c5800a53221dfc00528b101f6002807c873f001480d4385800a29f21adc00513990cce002861e85db00141ed42db800a2a9a16ac00515f50b2600288cc857f001458042b5800a2b5a158c00515910a860028a9285230014532426d800a2bd212cc00515d9089e00287808413001458641c5804a26d46a789b88313189431681c51c1505ee32a8a9480e313ec10492ce80df00140bd806f00e22c040c487a1000a3ec443b418982f601c43f788c31792089c8b981890a6e16dcad28bf10f360ad400a424f8a6e1892113c17b00e21fbc46181890a6e2fc4106cba726cd05ee3f780a111761edc6588d3f087a2f94458856d233501c65e4820d0fde399c0bd806f002201c44d88abb155e2a6455a8ab30b8e1a34366885512b638dc18a8bd50f5a27a2038c20d0fde399c0bd806f0022225c407822710a6171c2e785cd1f6626e456c8ad315a21d1c4ad90b717aa1eb4157839107ce23e44af85d9047a3bb4637859114021fa41c28fb500e20ea40884227841a1fbc733817b00de00441278227185e1a3418e882910a9093e57b8aa90a922bba113c7ef00de004432a86290b5a2f541f18854841b230c3f788fb147e4d8c177420985aa1fa20d7c6cf0da228ba0bdc1af02f61fbc3da86db0f2e18fc03784611186202c60096490c621c9a0d7c6db0fde1ed43cb806f02f61dbc3da86db0e263b041b04189800a01bc0088ad70b8e2e845808fb10c4905ee3da881a82470cc41e240f58f3218fc3cb40d78fd213344c640cf9cca2b62060cad920fa183a02dc7fd002901662f385e901ae2cd201fc6190a6100a606784a8800b016c0028333077e05ec92f400580b6230401480f50efe1d9c3bc8059007e46e409180c1000a089a02cc02900b6225c419818901ea1d9c3bf88c1041201647188f51041a06bc544420d912e20cc7a8822700de0044106824f14b508368e089391a0108261b68c8f0411016602c820d024503d6460909901e90836060844481eb3d4444b8833181603d409191e507aa0834460848b1fe2089c327824f1a02296a127c36d23820f62106c8971066302c5448f0713ba06be5b08a528313016c0378897005227843b989d710660ccc07a81af024503d606080050419)))) (q (q (ReplayFast.packedGroup 6 0x2722ddc00107463c1a0a8c5bb00020e8c5448165152e3c1c0a8889a8b87177c73e85868b7712b4002800107460d041ce859923b22a522ccc30f02ca2a5c4648b970d5a335454243a19136354c360434187b600141ce83a106820c3c14542c188a6115446b428b808e1df498182c105150f6e0008ed10e1e0a821abc877057d0d061ab83a1068206cc00082a1062a12e42cc9349117a12b41ed85c11f8209b22ccc35707420d040d984bd85aa12e475f82be868312f40028001074212e41ab84a906820a84596805701de12b42dd86450b3116ee18a835b0f42170434886511f820ad45a88d8b08de21522ccc1f101c2115c28eccc1056912f60028001074212e41ab8341097a1472298c1f10c8a038228ec00507420ad400082a1062a12e41ce88550dd22cb402b81f101de12b46a785eb0c9e0324adc44bd856a16fc158837381de2cb21a0c04705420c541ad87a1057e0f2c3b582b506e612f45cf8855232e21e49458f210b9201541a0895909ba1bf225ec2b5062a0d6c1ce884f0d9e1b44374895b2136465c43b887925163c8415883eb0c9e0d0c30c85d10c021244323810b02ba02ca1b9c2bf05420d6c3d0919710f22e7c9458f2100aa0d044ac8e8c86af04941d084b90f4200041d18b1302ca2a5c4d484bd152a2a247838dc1113e19ac334837308a611541ab861110f20aac4278b32897b001400083a3074212e4596805703e203bc25684bd0a3a19140708a848a3b059454b80010987330426144bd82ca2a5c4c18a8f0ed612f2070c177036a187c07084ab8a9e004224dc7cb03e210a424d4495800e115a21fcc1f087e0fc21d0c001000a125415083a10522011c3bb83f9095a1ef43d08b9f057d12568cc800107463b443d0800501de12b43de8b9f152911666218cc1088e2a149a184a080b7230c18792ad16aa016a175c8f108e2151c5f242e382ee191a03bc69d0d3622644129449220e01dc14a40378d22195434740198a8e11c2000c2db1da200141ce804705d60b8c551876b0002006424a882a80030b6c768800505c62a8c61784c30ed60bac01b8b13000212a454183af0a261b640b484ad088a263c44d86c31fc61f843ef92070121111621f814885c70b6c01b8b1300020b8c25443f98c3214c21c3c7d90e961c8c42a8c810b8616fc2e2858f0d3a0e6a181c8ef0bd50bae16d8ed1185e0bac0f881ef03c600dc589800109520014023839d0d861b1c32785ab19022a8c3b58da9002a141c99885330c32263a175c2db006e2c4c00084a900322a8c171c7d91081006616d8ed1000a30bc261801909ee1eec30a82898c3225f200cc2db1da200143b58037008e0e7400c8619177e021c426401980020b6c7688005006e12a4261876b008e0e7425695a700323ef429780fd09a645645a641ab8a9a1e5a01bc2db1da2001401b840515060e740d587c70f420fe20d5c4050a26055c3be8661061e202c42388c90b6e16e4554898f013a01a4ae181f1094210a46eb8a98806f001416d8ed102ae0e743be8047061e0a2c541930325f62664b02803682af19843be830f05d611643fb809c806f00dc33080470efa59142db809d2b862aa464b8007153101e63be830f011216dc7828458806f1984187880f1f9a333c25589072b8607bc59b400185b63b440028047073a0004187877d0cc2230c04b8cdb0516290c7668079255a06ac3e3960480030b6c76881b305122aa432a815703e22c4c00289ad1506370425c8513006e01a425685530b8219546e081fb25de179c02a800112b2001c26f85e9001a186a144c2db1da2055c0f1828926922a6a144c1b30ca2330c26141578366055c064828919d212b2144d34903660b6c0ab8b13000a2a0c5548655051200dc6e084b8851306cc554865501920e1c2564157800a0e745a680fd1cca130a0a8ced1000a049458984ad0b7e1f6486c87e1017606dc28e816b154503760bb8010817741446b185bf043614b41d1810b12062ebca7480dc803312b40028ed1073a16ac6868157010e07bc2dd80650ae6011c14481dd03b2054400c80bb1b760042144ced1051203f49f28e650889055e0ab8599095a16ac6868739000a3b440238289895a0e746dd81b309521a5c4e386c70c9e078c805844482af12b42d58d0d0e720014768839d0b76005417780670ae6011c18182892606149c0ab8ebb1b761112144c005002a0c0c76880472bee34341ce877705120bac171879a8e7303f439c83a3185e358a39cc0fd1e0e358a05ec04709ca09c405e472d8b8e480c43f8f03252e4364619472b8e9a1d2c1c2420f8d1a083a179c2f302091c9e19a83ad00251c961c983af14d2298477a8a6287270ad41d78a5a807f1ddc0b48047007d00de3bb8dbf09e20b6c1c9803721f91c860aa86468e2b4a0c51a406184960182387c3a105211c363e4955f26c11c2e272814904e307c4138470787e6227a182c75f0db21fe41248305247a211c28687108e0b1b747a244eb8dba13ac38847018db21d7c47a437981e20de2358c6450d6116960aa80108a171a4430e43b5876a01241d986dd14521c041fe8f970a5e169428546f98b7242f2376c3b31f5216042798603145237fa35fc5d120be180c27581548d6318b403446af8296038a356c88d111618b45f2468787560a42342c6671a651a0e5ae93d28cf711c4a7380108cf3) (ReplayFast.packedGroup 6 0xf9c30684db1ad9023e48d8587015e24cc04741ff83fe09023a9c4d9170d12ae42d84ab01f51d362df80328e9305dc03446598b821962086c6ab0219021e59680868e83197469947218c3e1c8239fc6db1ade36fc73d873d8db61ef4449840b267a13cc30180c9051101ee18c807a8b8b1714595459d8b3a154239dc54b09791ce65d7804a8e1f2d4c07d86e98a9e12f2338c35f0d8d186e44f889b088e1f5c08f45ff801612dc4bc45e182ee100a2e2c5e110b916ee37185450f2d16662a3801102af055c0be8ea88aef1b646f54575952e1fcc54445739d1615421cbc3970c0515ae33e85d1072e17fa297ca5704de2aba274c5510f3d0e5e2a3867a86d33dec03f836886f3151c00841b986da00f421d81b911250a2638b8207069d01f6033806526622cb436f842b03ad00061bc87cd0cfa01941cf9331165a4d2424c842b08360efc22b807d00020b6c144902a80fb095436f871b00ce01f4627839686f319f4033837908760f24078899f1ee1130e5f2867d0cf2216c1de9347072912d65fe85d10c6212d45f2889f0d16006225ec4e317ed12e631888930ba24cc43e1817701ba167c2a782790ae912d644f8bfd0d1618c42e8864708e24cc42a78174895b1b6c98842838efa0a0a254c8590dc641021d2c5470f3906e60408385074a0a4467581b887b7187c68b8154868303d4594422d884a027400e8279002a05f46de415786120552027c7d705aa1f641b8826c807b013c1f98005007a0c3c1a083db073a01e43be81570cc2292c42395c30b56094c36d822d25f63ad4ac243098a9e1b8c3cb403d8002013c01e841b061206cc15f84ad0cb60a844d1924086130f6c00286190ec2013c01e841b0366000425e41d98a8e55720e6cc8104d900f60278001057e0b5444b83db000a011c1a0839d007a186401f84b907961e8c3b58da9092221dc32786550ba2027432381cd002900f602782b500020afc15084ad0b7e19944d185e880030d040ec8be51126013c1a0803d0ce212a431886910c9e000415a85c71d123e1422384571b5e10ca01ec1d9009e0c2401e84a886132f941f8403d83b2013c00283db073a12d400281d90c8a01a4184889709d22f941ed8341008e013c1ce83f3007a0f6426184eb880e3a2c0b8440790b21b8c0aa8406807b011c3b58da90dbe0274ad08015007a357225ac65303e212d2274c1d917ca013c00283db073a144c03481f111e2191425ac1b1169a03f473282b483b3013c1f9804f096a07641a088bd13f60f62261cc5d1df112d60ec88bd0952013c002834100020a8418a867d0c5a15cc2bb84ad0b8212d41368fc104b21ddc71a44b5809e1a4425683db000a011c3b5852f21820ad20ecc04f000a0f6c0238001073a3fc4327867d0aee12b40ec876b1b5233e415a80151a8607bc0648b4d03b6099c252832f085612a4239ccc108ad07667f8867d095a18b42e08065009e0004150826d03b211cc1659239097111ce02784570002335425441d988563caa0ebc5470dad05c614b88ad04f218eca4a415183b205c40eb84712b0a0542236c54d04f1107e3318bc30bd9107636c8df6812b4b3444d809511390dc600e86df0f2e15342a7854704f200549a1812283571f8439d40e5a59a3c6439d889a813f4b3478c889b0fbe024204ec6df100206aa043c1510f2d013e00283db0682027c03c800107461dac0238087150a059454b8f07009e12b4077861909d6226a027c00107463c1c0b28a97009e2a544d486650c39021e00083a302ca44f454b4079813a021c03c404f81ca00041d18165152e0dc458984c3152e21cc0278941259a3c6491d84b4809f1074027841e86e3001400083a306820e742cc409f80020e8c0b28a97151e11b458990d5013e12e42b58c68813f00141ed85bb013e01a4077800107460dc454a85bb013e01a40c58165152e11b458990d508ea2a3c07289a9095a0e3c83089e92576286a1b8c5bb013e01a400083a302ca2a5c23690d501ca102c4788dfd0c89027e36d80010746059454b846d1626435423a8a8f13523bb4028889b113a0dc422a83ff0e52145429686d309ee180404f84e90a8a1344239861e8b77001428983da88db00041d18a8f000a00041d18165152e03941ce83db101e0d04092846d0972166454a8d871e3201442dd8405095916ee266898109c219945cf82af005e1ec485b852b81224c52236c00500020e8c0b28a9701ca0e7440789a9068211b42568599152a47f43328b9f2b6e361c78c87af09c20e4420a802e88db00041d18165152e03941ed89a9024a1f3454a91fd2b6e3c64236852a8ad70dc444e452b90ee162433582ab11ad11b609288751e0e14aa22cc7972c4e05462a3806881cb00041d189a902ca2a5c0a885bb01ca12e422c8a8f21aa1f943f187cd152a47f443c887b1e321ebc236445988b216ec0a8800500020e8c1a083db02ca2a5c02380ef0c322a246608a850b8a13ae3eb86df0f321e5c14b8d0d00d215ac29a4459800a1df42dd8001074600140b28a970ed64352072c5bb000a00041d18165152e03943b8875f21a903960a885bb00020e8c0b28a9701ca05a486a40e587b605441a084eb000a03946df85bb0fae00041d18165152e0e741878845108e23242d58a9510f6193c30184f315123c1c75a84588b7700041d18165152e16ec44d45c583aa)) (q (ReplayFast.packedGroup 6 0x6d43eb811d04d729c40298a86823b2ff422386910856186c08e87c504d5014e966875110e60c5460482170e3213846d8819b127e108415380530c2d0f3e02e803c834b0a8c1ee934d034a0dce3488bfd10fe2d1c0e38e651539069615183dd00da06d40d280f8836b1a443e941a58856060c34883730c35026637888eb204501b604c8787013201b4550808395664fec7c2406d810602e404c806d135a2a6452a91551e2e48ec270852d175e06d454d8c2f034a2a74ad3920119024a5c3068778836b01b40418099153248ec78b91550b0e138452a89ad01720f3c21d86b3185e2a7425886310ba2224c99887a10f8a03cc7b88603093a134c0da86f70f3e057442788512226148608080b2896314842e38e650c1a3794080810518a21e7a036c0831f4a0264258944f0bea229c7a9902b063a11346608f1700da06ac59780ff14e623ac11887828fa7194478c80e51222028a258c0831f4a026496684b524763c642268587136229bc52b9531155e3e9c5b08f410b92172c25843cf9f4a37641008ab313622a1454c8a6f14ae36648f18d3d24764b3427083cf0b0d1ade2e0865122b512c611886048133026425886b70d22122235bc08309621f4c04184b11f4a513c35b8aa115362a0c52a8a6d01b21c643eace3d10a22d0490b46b78132020c25886971e0e4fec55f8a7310fa296a258c0990d22060a04cc083013212c424486b70fa72bac5528a7b158e2a4443e8a62891310ac194877f02da19143168069052e4d4475884891eb91ade04c80831f4a02e4a2787d30d6e1f5452d8a5f006716fc78c80328fab47045398a8910fa2b423e9cfa515422a6c5418a5514da036410b92010e32022c69e92bf10a23dbc2bd47c795d21f64a6a46e9a1aa26ec54746b7998e513c5618a8714e2296473583151a7a072491d86b701c912c6041809907ba227c22387bb09621ba456347bb86522ca49a895cd05b11ba67d2934d10fe227ca2784b115862a6c5438a7114b239ac0728455062a34f435bc4e1079f23ac1e74099830602641c4caa514c609bc56a41838c6205b204cc0a7010602e42ee842b07ba4d3444f887f0c361e8404c8a55153a02b63518b468133039405689530132047c52f826f15a1047e10b907b2cbe3a32041c183091a060c3748389023e1a442fa8c2f114e41843eb808327f1173e0ff8386832341847a9902b063a11340c84183823e0e2421d83c70dd2060c2fa88a70b9e1f5c04141838d6e19448168b7703050e2608f803d04aa1ba481685f522aa229c78b923b0fb214b44968baf0f763c1c9fd83890d2e30bc44c8abf12f637c412147bb91522a6c5418a55153a569c6128c51252d1ec65598ab7150a2ad43ec809e8f2b153c21846e9823e0f7407c84b1054519fe17d864702fa0052258c6510d2233d425880a3113624440d54087a456364a041c3c708761b7c041899f0612191419594ed010d17d6a98944089d7229c2e788990e050a8e151816d8c3e05b2151c42b0c8a18b45968069052e13aa0b6c42b11264cc406e854f0a9a1e3419882791309047e151811f02da30bc3d8953082db18c4a9b807d17ca4cc4171816c8aeb3e2c06344b99f0a524476a8aae82db05b40b542e38ba21ba2151c11f054610ec1e384a91bfa2ff43eb88992a6e1dac041899f0f2e19fc33e8d0d0a220e2c2fa8db68547047c6ec87bb030737f45fe87d911321e545508a9d0b8e0a8c396411f814e10ac08f86310ba212e41719330823f00f4287842b1bfa2ff43eb82d7088e226408e811f1b7e4cc43d0818b03061f1c104857510ba1f4c18987d929121b349858c7f2642298cb2f8a108fa72b4c2e394a28f8f10ac08f811d2662060c6df87c3130a100c31f84bd02e51f0e19885051a251eee5528ab70f63113425a479f91d61bda3cacf850a5d1e1e552848d2a11004e9d08012802f0f2400b43ff951e2a0c85990d507fe2f6c64081cb08691a7e5528a9124722bca1a4c87301a633b41a482ab084117961b686a11e063a2443f8447168e4adc0184477877609020d7c4770cba196418a88551be21b3c0d782190f4e0d1c1a58ced0dfe10342f286010f0e244c4b3869f021d1e4e2e08f30821b0c54086875124ba4b346f886cf0a5a2ebc300804b02164952378c10b23e10f062eb829f274632941e046c38daa1a4e302811085ef0c540f4925c837b1a4c0de86c2822324242c3811105ed0f0e6e486f110a900e632881990bce1a3435a8c5100720f0a2c2c58503c20d2a3c8cb7f10a91e2e36d87ff098e1e643408a228f0f2d442e085e709b246545c280a28f0b1944258459391562b6a258c6910b8233d44df80390bce189443f917d09622fb2182c44f060a3e8a06bc59301ad198e00c86470c8a01a22f4c6cd0e8e361c6f8885511e6161a01cc6630071028e2e080a286471ac444940a38bd2028c8ba427790fe16fc7818fbd20a221547e58587168e0c94191824d129209dc09386c68f0723cc42a443593be4a4a00cc62d00310dd66b78087086a178204fcc690d9a1a7434d889d070e0dd41698317168d008e04f86c2804300940108023257e26a2287c50f13511e0661589b88eff320c322862d235a3caa3bcc04b16cd1dce6a7864f1f9222523b4cad10e8e2b4a32ec5c10cba4faa3b3c5430af91d6e9118a0c867f526455a42418dbe0cfa057c58709c2) (q (ReplayFast.packedGroup 6 0x64413acb5d1769021e02980090ad210ec04380b583fe02d2135c43b01e618c499840b587660c9c12580b5076d092e2b481a3286507fe1d9832703222d741238e8326e9064636f955119d63a2a043c08707ba1d4402980092866032421d8d95001632748aa8f17247614b42c38baf054e187c0c895cd0cc61a2c6408ad3158a16fc82885eb095e4a5a0c8c34900fd021e02980090ad2081ca1980c9064e10ec043955102a2064455a85890fb21e846fe88930c6218b45568675155d06460298009064e15a4aa8815114ae50cc0648b53079e2ab4674861e82a3116c4c240878ad2081ca19843b1b2a002c0438ab50fb237f42c487a10645021e22d80a70f75002e9c8938b08ca2dba004c05300120ef4005808715660804120956e810f0264029400b8012014c00580870402044c3a8812506da32748aa8f17247605440c8869727f220a47838317070d0646640821b15a50546543923b22aa3c5c2968baf225e2b145bf889b13ee36047fe4113877a0902043c00b00a6002404c89b1155a021c55a87b11901021e556923b024a0db438d9531155e227c43f82750435002e0298009013204941b6923b096a111c043820122aa3c5c089861901de002c31881318ad6045e5f29330801737f434887d915a63994396800b0499044e95b824b00c2216c07d8ee3272e09ac5958c29098239ec9d54087801212d4029809924760ef41b6887313622a14a988aaf190221fc55a8b47010e481c7818727288a28dc427885302522cca04cc36d07ba116c4f7832d003226146fe86910c960a6431f87d70fc21f7c3ec889f168e06dc90381c7002a1b1c73285ab15a6141c2d440878dbe021c31885d100fa4eec5a98be50a9e12ac23892f902a2234417740878b8e37f477e85e50fae13dc595400980a60db404c808714be2a3456180d919d2002400c8ab280130ebc06c89c1144e455478b83172476161c270852d1d92364c49188e11216103410e86730012044c098401988b627bc1969351130a0a6431f8018810f02643a88053010e004c100802103fe10ac22d89ef065a4d444c28191053218fc00c86b7022d00660be817702aa187c00a8b2d00d21b8c3cb85a7003107fe0099445296229bc52b8a851b2603643ea4191885627bc19681ff0d6e1a440c88a5883ff05dc30b419188b60cb491d86df06da226c44f887f0fae2d1c37783750d4624e2043c05301321d4424e8477193a09541b6923b010e12fc8aa8f170a5a24b404f8191075e0c5c53086cd070d064654790b3070e07fc634409f94b20ebc543408780a602643a8923b093a11dc64e825506da021c34e819122aa14b4496809f0a420c5c2f484b114c1148686a8a8f2166173c9ef44b1862e412406c8ec9081a237a04fca59150e2b1412d809e83231ec455640878ea248ec23b889b113e320486a912f03222374530831701b237c44798086893b10ac19682a30d6e03e204cc09900a6127410080831565127604c956f040b11dc029409981320e7400982050e4a2a3c10ccf0719010816120805281330264029836d096a48ec102820114de295c1e7833f28fe086464043cfa47612d4029836d2a622abc43f8b470d460dce2e8870e840b12d404c85dd00a611dc12a8191040a298477a8a5a840b455491d8f1709c223743a8802106e6226c783807727f2096c102437392a6008444c87d921aa2b4c18b825b0c1a0dcc28081a886e71bdc3cf884f019643b429043498ba218c4271854f0cf6180a153d15524763c5c27087511bfa1a443ec8a6109622b4a135c85b0dbe17120c8d23b06da064455a8c6919020b4c10cc69d168d0646223836d256e0184a9880fb20fe21fc0db8b46813f45543a885d50d9a2f6c6348c7f11b2114462387a503e90266029808393de417c036c32d13de116c21593511b7e39ec998860309c605ca029c09f0f0e014c550809f0105014e036805d013e00f43a8802100a6026454c8a83153641248aa8f17247637c4473840d0432385a04cc05300da049404f803d0ea20084439809904025114a588a6f150a36c465d8ced1f9653fc5ac4099813e00f46ec8053013209543a8802124764b340e484e10b0e14b449f8911125a0644542849d155902663488bfd1f0a06d47404053807a027c0368125247602641008a9914de014c5424099896a026431882a7089a30bc13542a7896a0264318953104d754dc03e8be501de4cc204cc03d24761d440108dd90d2221fc640809915322a7478b85c71dfa14b439c885481331a44072844d01322aba08ec26315a9027e036805d013e2bac08e82a2834b1e14563411d95222a9456a8dfd0b8e1a7c78c8c350e3617f4421409f80da017404f8aa1034a29dc1d380b913820f7403681252c422a3408e81830a62185c5618ae90f8e1f645168eed0472213c369864308a6115428a94ff0d26138449f8348823b0f7408e81b5158504766fe87d70239027e03683cf034a1d441ee806d054e00841358a8306e6060c298861715362a8c3ec809f19010dce9a68372854f10ac963918b165a55440b1844704f22ff42038e8a84d701b40d283dd024a0a9c0c185310c2e09aa1ffc6e914d509ae3a8802124764b3478c826b09c2161c1ff893f0939185e59686df13f60274316817100d114c62158530893b0c546f888f329fe21541a488ea854f0f74092934d1bfa) (ReplayFast.packedGroup 6 0x1a8c35a8e6509ee03f40298af90d9a4c845dc84fb041d014e9d18b2b04e60182026c00915fe2bc454b8aab062a00f44ea8873009a04940438acd00a62a0410082170e3223dc1a38ced01b62d62029c00915e201340438acd00a6049457f8751152e2aac18a803d13aa0f4c1518abd2092011c56d8833130e04e47e58af90ed636a405980cb0f421e9c306809d16d2022c00a8e79019207bc2708b4d01fa4612065c4790fd62082059c25505e230fc981829d148d022e601808b0dea0c0a043c0530012060c2e8863100fb52d40778679022d014e092800915fe2a5c5558315007a275443980531502080410b8719068e066c03e8acd0cb233b45ac407d80122a5c555831500a62a0438c803d042e0d1c0cd812513aa177456d81e50b8e444c42a919501be1b3c186405380122bfc3a88a97155600f44ea8053159a17040d78ada80a70f4c004900315b6079473280fd01de1864023815903c61264649404d80122bc454b8aab14d201340298a81296a21f40c18acc80a701340048a6915fe2bc43a88a9715560c5401e89d505462af412d8053159a369c06c8d93081a022c0f080570dee136426d8adb1066261c517405781b22d0490f405380122a5c57f8af10ea200f4534804d05462af412d825515560c544ea863115b658ac083844b08920e04029805715f204d458f860c80af1c6c03e8b2317ca34a40fa40538b96032c8c183e1016501360048a691556006e1378ada8013002400d804d0876014ca19856905d2089407187d111e216ec04386b080a7006c02e804d8036002402b8053009a1ef436d80bf029254ea026c05300ae006c0048289009a0804a988c81067e1ef41de809d1a6e2d745da84e501f501360048057009a006a029c057001202fc3c3800900ae02fc6ec87bd007a014c00d804d040252c45378a8513622a643ab817111e2193c5a881a5067e1f6411c864313762d8c39486d308aa48ec1cd41a59a6e134ca05417188162f941a384ef07bd02fe3de816d0d6218b40b8404d8db6144c3bb804c813318c400588f117ca13cc2a3858a80af026402b81a4813302fc00481b50d2206346408099067d06d602b80bf040200240c6869119022a8c0da8ac4831b1b6c3de875d031a34dc719880109de139450385510f39098e32183508293144c3bb80470e221c2c27294c2817f002436d87bd00360f4c02b85130eee011c388844502921c2c27288f103e2394405f864f1c121e4c00a8e8b22b60a6a02bc05700121ef436d8dfd0fae1e64503822a80af002c004401b8012006c131843b0ad2089402b82058d6223c202bc05714c6002400d82630c4629ec1d89433019233a4102426380ae006c004826305a20a24a9d42d184c60884004426380ae298c54883af00124164102c205158d015e00d800900ae098c31194330ad20eccae6822505a2187c3588d770022191c2cf8267174e2d7497442d18036015c13194332b9a27bc0048569044a0ecc193829388761ef436d88f10dae110c2b68652851327bc196815102ee05f460f89fb0d6218ec31c8293002a0554281870484c7015c00d80090dca1ef436d826300320884009820129622a1452b8a6f01b21d5c62482d1067e1f6420f828911e2193c2f68b511a0212cc2af428988162f94277828885a31ef43ae8d371c66134c10395c9222d088636d87771c660884026428197ca10f424b83a50a8e07e4a0b828084c7002402b801b06da098c1008691113621fc44f8c810fae1bbc328911e84c7002436d87bd00361ddc7198711044213bc2728445029223c40d381ad13de0b44a0b8fa30ae508ae2789070803708ac00d902c822703646d38e270816044a115c01b154a298c1d48009040b002c2fc8a912a76060c39f80878fae37f200dc01b08760024478808702631ac49078225093e0bf2043c00900361b6c3de869117fa226c64084470fae0d04211875d29ed006e02b801b040200243de808702621ac431685f502e31b6c0b8854d0cdd04c6478816d08161902089c8f1040e193c1159070816b05b43228616810f002402b801b04021a4444d87d7031a2fd40da912e80af00242fc805380121ef436d805309e2053c3cc87d71f0637f42e8863105d5014e6d2800880370024005801b00a60a8c27585f480a71a443c98c812945006e00586db0f7a1d7c380801b009b1ac422288f080371b6c3de86911bfa1e4c3eb87971de214dc5f2804d0c49002e36d87bd0ef5002600583230012014c00583bd00362bac4e4836d10e62a4402b80b914f654ec1008727042e10ac2f9848d15aa078c43f889f146e316c5a3812920c63c0a036c76b0375015e004805300160ef400d8aeb15aa098c0898af30d9a2154a0885c701de18c400c81308017014c02b8569001610ec05a400b80a6015c2b4843b1b2a00241d9801b040e50cc575800b15e61b342c488550f42224c73d941080af002453180531522015ca9d89ef20be00640368fe880af002402983bb0036298c5488aeb15aa081457986cd10aa50442e385bd041200245798aeb0d9a52041d7932100a612d4043863117ca015c27689b6810f172c2e380190c622adc449825b11ba1e842fb400980a600242b4843b064602d40048323010e014ca19800b2add0c8e0298569286610ec23e8c15165a4cc401582a7aaa2038c11486e300ce1e74329854e8323))))) (q (q (q (ReplayFast.packedGroup 6 0x22c6288e2922260f741bf4057809a1e2402b4019803221a400c806100fb23240008bbd00fa32c2030c01911921f3403787b700c21e24045c7930002015c5788adb13aa2a5c2168acd150211fc55e811b0d1a085c32887731a86036c06990692442281423740578002080455780571559018600580198012006405f841b00c215a411283b3064e10ec47885f90d620ac435b8292803301840048001003222f408a83f100fb3bdc5f240618012018405f82a116b622f423388b10b4e06cc44b8001190a4d246b485b110660ac480c829080c3002420d8019000215a421d82d500c203ba00cc00900020efc00c841b065a10ac03e80838d6e0ac203ec45b065a4d44041861907dd0006045800080af1a843288e8919ea21fc05186ef1222170a025c69720a213dc28d400b9192015a000c0090002002c20d8115087e0fc45f2842b0ada0b72005c00900160ac400082b50f7a0fcc025826d04fa107416d8fbd238203f405e82908097000400482b505aa3644110400b80160006004804b000201f420d400180120b5400080ef84da032e3ec80c387e6226a05fc00908760fc2025c00905b60964000826d0d9a0ad4025841b03660bd42e38f1308ad02d67c284568097225c004800104da0ad416a83f31b220a8c1ec400188ee1dac00482db0096106c05a80bf008e000430c909709c623540b540bf856a0a4408380bf0c62060c0dc902b08ad02fe8f882b4816b012c004841b0ed60b6c1f982b5056216fc8e0860f052213dc023838d01360a8c239409b89ee002432885e71f0a134c22b85b50856456a045c30f0efa232463d82fe80af1ab43e78c790d62338200dc2d5077e02fc348818d0399005e13687d90c1500260268057001222f444884f90366006c32981ad002e225c419804900c606c4a198ba50c9e1ef4059822701160c4c13d408b86661e442f384d3212d015e004804d09f222440d983c700ae194c004804d112222f45d283c70a7a11a4235801508c2110c42c88d1100e22ba02bcba5112214ec0e8404d80120b9c026808b0012015c5ad88bd08ce22c42d387d702ca06cc44b9349190a20cc2d8809b1586406452f409b81360ccc02482271a7213dc081409b958a4064530408b8012026c02bc0b500124d2417a80571bb2022c57540b580120134059c32f24e222f43ff86df18bd0136004804d00fb22f41dd846716b622c42d38c85100e3fc413381d30a7a0e546e184a522ee1e742b68be4809b00240b2807d15d62a9418a804d01172bcc3668009112e4d24043c83310a901f600d804d00af08240048c9d007a05940d9889710660bd46ec879100ae2b440f4885480af4164328865901a2015c54e807d1545015e328819916a24164a7f81bd00ae330c5698a4f0221015e0488b69058e103455a404d8012012e45e876b0c79006e9a480098012013421d804b00ae2b3400d94330ad203241128ce90409006e025804d0876006c09888f080af012c2fc804c8097013421d8009009650cc2b480c904962b34674805700c204d43d088930c9e58ea030c3b3064e06440ff405788763654358805680a70ae474582468097002457f8af10ea2013421d8aab00c22a041d38053159a006c0258af9026a1b3411c87a11376224c3eb88150c9e18b4184825d0656081c37a86ba80970024026805d14d21c6c00d8053159a2bc4555806115020e9c57f89d5016a2af456d8833130e0c748e0810716ca3f2c342869524aa461429688ff175e08540258f6e80a700245788aff0ea2013421d80530c62174444987a1026a09ac17180c327a10186004804d0876006c0308057078e10ec35886450c5a087c2888363065601749514061887618c402bc99f11261e8409a401b809a0024555805d0035014e0048aab00a6006e00d8a6880a7013421d83e4809b00240298057296a006402b8053001252d41968151140e2a5c215804d00c22b342e0865120b2179c53484d3077a148c2f9871703e2307a030c05700a60024a5a832d02a2281c115804c80af01341108009152e01343bb800b159a17043288d0114d2011c2c94053809a00243de86db00a652d405f89fb0c9e015c56685c10bce134c838858b140e15b4745865304f2412a02bc009007a2a5c0298a81009a52d455589d50e7e2b6c3eb81690c862be2029c053009a1b6c3de8009152e2aac18a803d00162b3402b851302e2081202bc5c10ca2179c2698eaa80a7013436d87bd007a00245558a9714d2044c5668099001609bca5a82ed267210ac39e8e7b0cfa0a5c3378e8b04f2154421981951d7a0ae4250404d8012015c566804d00a652d400c89ef0ca2057464d8ada80a7002457f8af100ae2b340268053077a049454b89d500c2011c1208adb10662be409a87a100fa193c00c83bd0d5a224c24182810dc6530c6e1407d8ea213f42ea86cd1f963f8c5a885e71e12136434c8a4c80c30ef409289d50cba19441208adb03ca2be42ea8f0880af014c026800900ae18c42e8801900f9015e004805315b6013473280fd00ae4d94a5a405781de1864261933110c2193c0f18cc280a7002454b8a6900a62b3482c83af009a2bfc57889d5003252d408d83bb00ae090409a405380122a5c53483af009a2bc457f8083296a046c02986310ba21c3c09a87a11126374c4db4053952e29a41d7875113aa09541668adb0b8e) (ReplayFast.packedGroup 6 0xb543d180a3973e0ac204cc76b164d020e2c381ab18b2459a00dc001057e540400d8456809b0004005804d01062b2c0ad81b30caa08ea041c00100160134104808313822bbca028a8d15d62ba40fd92ef16a221ec1c784d707d6028c0d98098814717041e1409980022bac577887713820f9c0df895d15e255ac67a8bdb2476430c04bc2d306a1020e005804d012e020c04c81b30b82196c1049195193a465c1ac4099800203dc0f38da0810700040058097009a082457e8af70d9a17540418287218a3f8c8ca8855063615ec04c408380022bf44e88209014606cc041404d80021c6c0268a87159602bc1d683a3000e4dba057c001009a2b2c5618a8700162b1c26489b51b8219a432a866b0366001c5669197028a48ec1f380f900362a6c00c8f190b0d0136005804d151a0004577940515d642040a292ef1d6e0e3c36f80af15e214fc70187ff03e502be91d8cf521864b3443f8aa10d22006a026c00b012e0184057800b012e013432d8dc1139202d62f78ce8815f00040058097015e00f439383a301660c5c86288550d960a7a057c00100160b1457e89d1012e028c026c1b30099028e6f885c10ca233a432e865903322d442f38359143e13647b7919d0c0210344898967021d0136005804d012f000454a90131521020e0008209193a3fbc57e8b0515ee4f7c44e8c7111361b342ea8fab0396163c057843520922d1a030c39d007a0904393404d80161c6c0308083009a465c2738751012e23a456a408380021e0457e8b0515b22aa42ef810c80c3002c030804d000e02e43a881c1156d01860008b05218a2b642ef86df053e51541968c0d0bca187a00dc61f1819002e037800b003609b420d8083007a0db41588061054102860008007057d018600082bf07e60ad42df90cf2102227c43f80608017020c01e801b0015020e00d82b100020afc12c82a10142199404182b50b7e2e7c37985e68107020c12c40a180de0284150408b87e6470415a40798066022c03c4033877600ca050c25900160b6c0008315057e199406882b48017106c00582b4809b465c04b80210099025e42880b480b700045828f1913a241f43a68ad88037000400d805b150e2b2c39380f9010f001c556405b8036021c5468727075e1df41878a5f0116028457888c3012e016a050c00115a2266c577408780de006c1ce803d01421c9c01980a301a62be405386cd010d034e00d80a1007a1c9c1ce8033014e19940e280d30e8e4bbc67a8a050f5e361c5a140d38cca2b4c068c5bf2465029e33283391c79028e000836d160a2bdc3a386cd20fa431456c85df113e3ff47d580619e062d1a019c409053d006e00d8ac3101e01bc566800115962a1c790928b136a465c1f3893b07d624b44728391000e2ab407c8a711cd61d5485a913905f2010c12e8d3d13fa1bec030800d0a020c541228d8716861a74508401b8002203c050801b13822bbca0292ef10f621dc20b897f1a162b4200dc0a10066203c03780010146465c977801b17f202d4026874728a62be45cf928b19ea400490f835f01b22da4364401b80024bbc8cb885110a60c6418d801b0af61d1ca2985e6814700044e88b0515ee1d1c3668df11f56028c2f4885526421a749038cf511de28dc333839081471d1c051403380de02840538033000e465c06880b5909e1b4405a40d18002497442a9547155e170443b80bf8f4202f63f683708067029c5fc871b01420004582907d218a2b6403a856f10fe465442a80330bbe3c0c25d8105043502d636785590b09029e0508853062e0c5418c831b014e02cc8cb92ef0af64fca059c0011576070455440a78142203c00080a309161d5423f81e714e5028e0008781062a214c428801b160a41f456c889f0bbe09da050c001152a01bc54b809b83ce2a2204cc3370df5022e18783d30515020e00082b50b7e09b436682bf003737c442a919725de006a03ec5c90b96018602a839112b2176426e8e52805b1d1cadb8c7f232e21548ca8f03062a0c6c48d8b430c2619b41268217075a00b202bc1771e5a055a026cdf1232e4bbca6c839111de215400dc31b0af6565437d40198bfa0b8453640178fda1b7c7c8850501f616ca005c7ed0dbe002c7238f9080171fb436f8f910a0a03ec30f8b528013143c5a5400180021f3400483f30016000400b87cd0012106c053845700323e1416d40178f9a02fa000c00b0876000447881310016000402680170836006416d8691003602d2026c43b1bda02fa000c01707e60064005801707d210ec1f883d900160004194801b0efe05b424488830c8a0f248c582a719ad006e0058329002e0fa421d83f10106106a00bc00b10d20022005c00b002e006c45e839e8037005c00580010836006c3de80990d2201341df401b8016106c00b82a100320b6c000825907d20b541df82b50306171c6c283f3056a0d6c00d404d8856186a00dc0e50de223aa00bc00b002e006c165842b01420fc200dc0170016000420d83e90035005e00582b10542000400c82db04b2005c0d985c1016648e41364017801609641588001070a006416d841b07d20b5415a83f3077e47a4148804d0a62185c00b404d8b7e194477d824f0135002e026807d009a1f34026800b009a01bc3c9804d1192006401e81e500ae2bc456d89d515562a5c56683150ca21edc6a780d11a86)) (q (ReplayFast.packedGroup 6 0xcc49fd887f113e111c0aa8403081621ec43c86690f42430c0db801e817b013400680430f46002c38d85dd0205010e0058083017a000436f876b05c62b6483e8c431136111c3eb8b090086537c1b88619008e0f4c19882b709221c8205ec00115b200040418aef0402013434b80fa8107003402680831c9e3adc75f801913820f9c32a86911bfa256c0d588130d89020e0068dfd269a1f5c3f080bd00021b7c38d8b0915522b646608082817b0804000871b15b2020e5fe86910b8e020c35a4079955e070454e40198f524b72006c00d15fe0f54000800d13aa2bc457f8b050032013400585dd150211fca5a8217232e3c8490283eb12aa02fc746401f813a2312006c019009a003400f800115d600cc5508aef13821c6c56893fb29d634ec07088791e3238dc20b8877188617f44218669058216448d3401f801a006402680df003e27242468ad51a76001c71b919725162adc44f887f072207045528f19058213842c88fa6803f465c945800701c221e420c80330a1e0e44205825500f2007c0828f190bfa235c270869b1896226c22387d70b22469c55786df017a3cb43e185e0820b30bc52a889f10fe449c49440e180661d9405f86df155e54c46ec8a991a76310c03c84b881bf000400c800d15fa00040198aa90eca002c83e8f851576226c3eb8043017a1ee479693430c9207c4070404380022b645548a670b5a28cc7d3400d8016006402685dd001a2bac53b8201156602fc0008aef13822b449fd8d3b10f2105c20c887710fe19a40218391091e2c6c2e589051892037c5088c5b0b22049c30a40439e0630d4861400d80020064026871b0016177400680b915fa2724ae28a7b042e465c9458f21216a0e441f5895f12aa0df4270869b11361f5c1b887a11d1900361008019009a1c6c00585dd00860034081c87910ee067c8cb81050eaa2694539810325160e44748810d0dfa213c3679296821b0844375833b16362152082c87910ee067c8cb8021020a29cc10b920513663a32082c87910ee067c8cb81030dfe1bdc108833b109e1b3c9458c431a763c0c51782d71251040e0cf856307d61a5c4aa8c51035100368cb871b001617743d087ad0fda0dc455794452a6229bc64a8e371a7621fc3aa843707d624bc49e898b12aa44e41be87e7001a235c62d812d1805010e000820100321c6c56c907d113621fc02185a1109e3c0c61a8842808700043eb804281f7000444d87d714fe122c38d800b0bba03ec2d0811f109e1b3c4a88e91252d03ee000804395761e841b84019800200640218aeb0eca2bc4577830f01b9010e00c804307aa2bfa021c043009a465c7278007003203ec4e48ab703821954348928b154a21fc1f38c092002161a07dc30f0eca03766fe8bfd1132256c32a87a10741036e2e386a1240630d4781887f1085010e0008afd00860062069c1230029020e2ff872c808700040198aa900f2299c1378ad880330064578871b00022b4435085c715de195467a89be80330004026800b0bba006458289d5150211fc10b8e4f232e48141f589551d1a00045828a81240a465c4ea8e4f07ce238c21b893d0722085c89c80431a7a2b6c4fe80aa803300644ad8001003201342458a7f29ba168437f884f10a2134c38c919f01b600040648a7f01a6020a06dc0010ac6155c31286a115b1034e000871b0016103455d8dbf0d2230345548c091a5e26fa041c0010336274421b8943144e108200cc04d0e36002c2ee80d30106008406d87af0f5a393c00c83e701ba29b460485870caa400206ec7af1c9e1eb421b893d05f20fac4aa892f07ce085c006825d1b62302411888750b0e259435289be81b70004010871b29ba2aa418a8c09040204a434885650ace43744df40d38002122c3aa86e70f5a26940558a7281070db4026871b0042020c72787af0f5a001c21b894d13161a445fe837d1879003610b90b505f20974122800d0da21d12041c36d0106080434880af85862ff2041c00129ba29fc01087a10ace020c1008abb1bfa1f5c52286df01ea00741548797251209742a08545045e005401d8284810706740cf834e809b000438d800b0bba2a544d48a8d152e013454180af04aa036c6e087a310f2067c96687510cd23c6406980830556254c74640db815e013454b8a83152201e4529871b1e322a247838fa71a7621fc2c8884281a70f9c50d892b063a11347a99223063e090a057c04d15062a3400585dd015e000454a8dc114d61e8c43c819f13522a5c96687550cd248ec78c82010a5a286c4aa82ab1d1902be000800b015e17445488a8d14d61d540268a83152e26a454a871b01a621dc43c864f0816067c1008a850cd23c6450d82ab216a28343f6844706e23cb40bb921b01b9034e5488a830e361e843f68371150a376422681c90eb502be0008a95015e05ec43b40af80022a3454b89a9152a1eb4057887b040227a4068c6911c6d02be000817a809b2a5c546804d015e000454a89a903822a148aa8137247617c444f40af80022a544d48a8d009a3afc6e087a310f2067c205880f059208047258669065a116c79d8401143605f40bb8257053a34c403486830dbe0dc431f857907b50136548803300022a4454a8e4b065a116c026887912b6102c02b8402809b000454a87a10dbe1fb41b880f502f635c479d400b8002013412c82bf0016) (q (ReplayFast.packedGroup 6 0x6c0d9800304b204b4000806f0037000c20d800b07e6006c021816b017201f422b816b07e6106c0e282e30662227c44d8447009d071609680a184b2000616a87a30caa0002027c7d70dbe2d146df804f05c61e3415b85a480fb3e1444f81fd05b5010e0018031856a0fcc150812d001601f412c826d0142115c1f9841b025a0d6c021889f088e3c84016401b80060a8412c803102d60fcc00d841a8387174436f845b065a3cec200817d0c7e055414c8d31038611c200dc12d05aa1e8c4ad919706b64a2c79083e701ca006c16d41c3802a02fe09c8f8e8063000c15a83f308360964096800b006201f603e8457008604b43d080bf0dbe1fb432a85c701c3093c3cb407d88363e14100803305b500c6150812d04da01f4018804390ee256c3278042806304b43d687af06b63c841c8803105b601446c38e7d09c100c679087ad0f5e0f742ee800f0caa038443d400f8ba2003a016c3dd1b7e00b43488d8710fe00c2000c00106ad06e60008620836f000433b41b580020fea0d8c0012bad033e00080ce835f000497b41ad80020a1a07bc00101ed06ae0008f0c835300047f741a580023f720cfc0010f1d067600084ca832b0004862418d8002351a0c4c0011b41051600081448307000463b417f80020b120bdc001299d056e000815a82e3000483e416d8002512a0b5c0010795059e000953482b30004a6f41578002514a0a8c00128350526000848a80eb000403a41398002251a09bc00113a104d600082c882630004554412d80020afa094c0011529049e0008a66823f0004565411b80022bf208bc00115ed04560008b048227000456c410f80021a22086c00115dd04260008a7e81f7000455d40318d22227c3d687af0caa015401889690b0e3c640e1810d031d0386247891507d6255436680e11b92215426e8e5312c903860c4833d0676133c95f407d80020a8424a82be80631ebc30340038002000c577803115d6003403e81b3003227045468eb71c9e123c48a80070caa0a1c056ce6519863fcc64d407d80062a34006803115d22bac1048af1291200045ed8aef1136072c75b89c11b0e34ec790825f218601ee1f582d300e32ebc1a8403180de00c2035c94b10a9010e2e88057005a00462368010806300040018aef15e2203c54689c100164fec56880071566227c2238dbf005a171c4cb402d820a015c9a1949508060a5c19880690a9e1924008402180d60e02007c10500ae4a22001c001001a000c0d9800f15ee19546e0806f15e5003e0008021005a2bf43a3800d193a1b3400181650366002c2ee82871cca1ad42e38bad0d1a03f427d8855232a042418b83150f4a2aec554800f090e5372016c747001a008464e800303661b34945895b1d7e00c2010c06f00070004006800b0bba000c07b82091c7232740108af72516465c79093f9050e21fc056804280430004006800301ee002c2ee8e39004256d431b4021800203dc10486cd193a47f48cb8f2100420a1a001c00d001600b400187470d9a3274ace80e101f63c849458adb086e262c1f587470d9a203c2ee807d10aa2ee4038807a821b173432a85390c5503ee3a3800d193a1b34ace91fd18fe3c842aa869d240e03ea082c64d0f721662081c655031d03ee407867081c300b40018747001a327440780c1152d037e345843081831d1c3668c7f23fa56747838e370aaa02f602a920712de4b42001c02d001a2be400585dd001a203c54789c527f22b4c71b928b232e21fc1f5839112aa010c42788530b922c6c1088003068e284426e900110ea1bf2056c84f00f9010e7818b38805b00040068a9515ee000458287471f561b3463f89d1101e2b6462180430b7a171c2e485cb005a2aec02b804d155239f419080839e8239ca026c36d0dde193c1bc9288805b00043a38fab0d9a31fc4e88f1711ba181410885890df6159401640438d9a21548ca831b00022c144e88ad901823c0c48d402d80022744266852d130201ec99087b2804301f4016401f815a3a2200ec853064a3c0c48d84cd0b0e3bf44b489a70c090036000801d001a1ffc36f81b315de19540b28877000e4b945598e030a6e1a2c31285c715a1007600681b3003a3afc006801f00021ffc36f81b315b21ad427b8d12803f000400e8751004200340b281b30016177453f801f0b4241ec42780010e362b6434686b508f2597c2c1401f80020594a6e81b30f4205fc29b80010ea22b642e3868d0d6a4654312862f0cae43b430689fd2342176200ec00d0366007c00e804312b627240d987ad0dce00c60558ad4803b007400f800d02ca06cc00391971c9e01bc0108ab70caa256c3d087ad02fe0e4470181c10a6e243c3458aa50c56062456a81bd0061010e037800c803b003400e806f0171007600f800d02ca06cc00391971c9e00840378a7b156e481432a895b072221ec3d086df0ffe243c205817f003a03d4701853718ca1a2c6c4862b15aa06dc018d0ed02cd007e000800d00de2bf2006c00d003e000440780f6803f0034026800b0106010c01880071d6e007a018c00b009a003402180310ea21e8c6e08d5f0f4621e420c8eb70ea21b7c12a85dd0ed64a2c21b83eb07ce0e4449e8955052a3a34413882104221ae43eb81ab113e039463381c7153a2c6c30840318086020c006804d001600c475b80bd003f2acc790923b05c6) (ReplayFast.packedGroup 6 0x6cc0b28009026e045c08d8131062a3724043803f01f217043288b5110aa06640de82f70d85002605f83dd008e05940d98027007a000c32a80090a1e393c4ad8e5510f606643d48055091e25a448a80c1007e03e2069c68d10463992060c5c119d2135c2f38f470a0214e2004c047036602fc013803d00060494007800901f204743b040bf808e0594043c0870365011e013803d00060954092800f01ee02fc0608137035204a408b811b02621d2c5ed831508aa114c44d8777008e1a6c1fc858700ee3bb407c86b916a20e1c36986048183003c07b80c1006502561f38a47012a2092060c125004e02fc00780f70a1e3c8406980f903ce2e7c33280c1153a1ea467a8eb7259a235a069c027007a00fc00140c1807a199443d8417200233d45cf8f210a1e000c372800f15e62a94028852b12fd02fe00780f7018202fc0ac811717b6046a060c00f151e2a0c5489061150902fe6ec800f01ee00f40e980070a1e2ad455b874b0fb22f6c788825f1d6e0b02013c3d3001e009c0d9816508ce021c196883f26ca39bca618807002a1b8c45b854b0f2e1e8405f800b01f2219402040bf8dc636fc05f4087810e045c07d8113062e171c42a86cd021a07a401f811e810f003c0608777008e00fc043800711562aba060c007014f33f45594027801e03dc0138033951e08645484027813600cc0608027001e03dc01f80f9014e199400781e715aa26e4569887b070e0d0c6f040338182003c01980f68183003c07b836d024a002c04d8007015e06c42e881890e061a5c69d887f0d1e1f5c026864f02fa0554371854f0272134423885a305dd009e00d800f01ee009c04d409f8db6116c1968b45052e027c3df864d09e6151c7f6857c813f1d249444027801e00cc38183dd0db60db43bb81bb01f24bbc3c081e70cca009c56a86ef0fae3adc1c782d307ce257456990010e960d42013cb9f0cca1e8443d80f5004d026e007809381ee06a40b8889a80671ddc0dd81b680634e8434382a0801f01bc018800f0126057c01e40318062003c049803d00661c9c0b28093001e00f4019872700260804542832d26ca530c37085b2806709f4019400f80de003a016c45b0ed9003e049802d0542106c15a809b05220eac1c2800f206e027a007c2a1012609b401e800b025a001c007409b813600b4136841b025a024c01e839d0182080422b845b09361634158866501a5030620d803f013f0674158409b805a09b415a800b083604b4049803d03ea0804007c45706da003c2e38102805b024c0168a8f0136203c54b80c1151a004c3b8836f151204a40f3809e8137203c54b80c1151a101404d40c1825226a4060402d81260ebc016818f14b629a434b8093075e049c3938771061e1b6c3da8dff03e2027a0c7c093007a00b43938771080a203c0fd8115159a07fc0c7811483f71ed436d87270ee20c3c52580470cc2144c2028205022e047c0fd83dd03fa194406941fb823e203c0fc878503f5081620287270ee2203c0db80f903ff07f405ac781016907f606c836083f70e94a0b80690a9e530c13841b7800e0722016c0930e4e0ebc01e800b03ea296c534812714c2268452f86970d9a1d1c44f8839088e06dc71b802c83eb1df40dd41f3825a19541e241eba16e3c5c2aa409380de024a0f1c167155a415c52b41e18f26044c5448a5b157e196c6804087810e2a1a0afcbbb02bd074e54c8007150507366838290831f001c55e41518492338a06cc4ef09ca05549444093901e054408a809301b203863c2811e8127000404980e102bd05460a8800102be024a0b5c6550d22226c43f8cf52002210a0afc44f140e422a0a8c09307aa0004187875901ba03863f687b506e20c1484540d9812605a40004093800205ac0af82010126106c15884570f6a1b6c096866503e61704348889b0fae0382069c36d039a17040c7409382be05ac00086e501262b3408a89d5031a2a5ca5a92ef03c621da049c16b02be0804049800101b20544094811702121d3c6c38137101e1b6c3da81e10f0a04c418a8239297230249118447099a034c4b087d704c503660b5815f0402024c00086e5101e2e7c0f380d91512199443d840b055e30743728f2103a50366332887b173e0abc8008cf5183a08045378355150a1d3c790897f0aca4c542f385ed109e03641a2899d0121024e000880f150e047c4da8ac5155a29c43a78f211b0e07d454d83ed00a2302410986a909c20e4404989170cd2098443b9315025607aa0fac36d015e07320f9c3f30e0e226c22387d701a507c633283a0833b1ed4187812d0cca1dc41f983a082bf05ac00086e502be2b3408a89d5031a2a5c8408abd25de06740f1c87b055e102c0e9c80f12fe15842b286c10bce1a2c2de85c103a1021e043811e839b1b6c3da845b03a5057e0b581cd01f20c3c000877103c61e0440787b50f0a07c408b811302e201d40988c4310fe0ddc0af41f18cca21ec1d0840b0d16187c0e841e382d6073407c800103c3116c40786db0f6a1e140e9c0d300ae1f5c944889b0a8e187c06f40d38f321e5c22c83090532153421480d283a3015c218854f0a9a0cc417241cd82d607240e6809b950e026c09441cd862e001c08b811302e22e2408f41c9955a03ec0f38aae838b02ac4ad40af8d221954057416ba06e0002027d6270901010e22d8dac8003)))) (q (q (ReplayFast.packedGroup 6 0x392016c45b065a000c09686650db2003c15087d7168a095c0e6832d077a4d94737802d0f7e16ba011c003025a00cc1588665001a003c20d82d505420fcc00982db01164bbc0114033801a05a400d4013825a070424a400d8006003c20d80ef05a9001e56a8a63051a2a92001c0070252000c0308003001e001c08d871b001a1b9436c81690eba044c08f81950096045401c81b2800f000c0098165008a00cc01e800d0366003c0b480070082176a019c01308ce0594001803303421c9a019c01302ca06cc00780330005011600981650366003c0018045007a00ca022c01302ca06cc007800301321c9c019c00d02d2001c01980419c9e195472a895b10f606643d48041183a26d2020c055072225a448780c1015a2afa019c0b5158d004e00780f7006600f40208f07008a004c00180eb186e4ada022c12500822a2478389a9006600f400780f7000600dc0f3861d150e34ec44f887f0c9e18642e887d7088e0f042eb86df0402392c5a2804d07ee070a020c03300c2000a019c00f01ee000c00680331512079c0b48a868067000c0208045289e00340b4800f01ee00cc81640458082000c00780f7001a001c022804906da02bc36c81690eba06dc19980d921410106007800301ee04940208ccb001a05a404380338066011e54e81e715350106007800301ee04d40068041077a05a43ae81b7065a116c616855d1d06530c01484e5028204fc67c909680830494020404586da20445b580788083003c001800d0db20a7c66580f702d206dc07c8007010e079c3328009247601e467a8b51022100ce9668c091d6e3c84013d23b0b0e439c1f3402198d626e2004ceb7071e4bbc1f340058d56114444f4003801204a40028127075e000c007811702361d2c09b8027021200840d99059023e044c73286b5175a1a8c36d8041020213ec278814f069a1c5c3cc82070fae097480b82f2804f00240028129024e0ebc00180210366416408f86db00821dea010c09b001300cc00280091da2003c01389a902ca2a3c5418a5315222a5c5358c8107fe08e434e869b109e21440104027806600140048027036601145518a6104de2b4a022c005001200cc01381b30caa011400c887710f61eac20c84110a1e015424783e712c224540df80ad0121009e0228ed1001e03dc10080bf004e1cac3ec8c8117b6143c18a869d0d36114c78885871d6e097c1f34045801e2bcc5528a7b14c6555456a4033806605940d98255000a002476880030dca1954022850f000e3c8475b895b03321ea421b8055091e0fac1f3892712d224540568ad3153a1d2c0df83151dda37244b2821d0a723d1c1a54045806606cc0028009001e0e22019c255000a0024768800f01ee00cc86a8475151e2a0c5298a911a76226c5ed845508a61a6c270852d11c22ebc03b804506a21af41bd81328067003c07b8255000a002476880070a1e3c840238eb7247600cc5518a6127f24b3478c8b3f0cd223f2023c00f0a1e2bcc5528a63091a2b546c38315020e3c645b0917109260e02019c74b0fb22f6c035825f08a60252004c005001205940198013000606cc0078655000e3954790895b10f6513c20580470f520e4448780ad155e0784196807ba67232ba023c1b30caa011c56a8c6502ba326a019c00902ca06cc002800f00660ebc53189a10caa0e4c3468e3712b61eac4118628806700240b281b3000a1954003895b10f61e84205803300e3121c02f8c648067000c0a981e28013003c07b80090065009e3ec8d3b00261cac3ec8bdb11361a7434d8eb71e42097ca2780268013003c0028725001e03dc0048005001e513c3818eb7000e0db405780031e4201ac5698ab51a76079c3eb809f225d01ae91d874b0fb2320412f8d3b0d3a009e1f38b4712ba025a004c00306da00140078007015e2adc2468ad50e0621fc44d81e70dde187c026912f0c9e1afa002c009000a04dc094811702121c9c0138131062a08e4a5c8381038e026c0d981130b8e2eb40354027801200141de80270366119c0898e6506023872013c00f012600160928009004e01c40b281b3000a195403d80d3138a2a8c53c83151e2200641098ad3037a2da466140d38012009c092807102ca01ec0d9865510ee21ec00c87ab0832143c02a83e712c206fc069809183321cac54e8a7304720d4203dc12500e206cc32a800500061b9400789c9154a29ec18a821310ee3c4424686c10ac225fa038c00f01ee003c03d90d508ea2a3c5418a9114d634ec44d8bdb04721a7434d845300e214b203dc005012202fc3ec8d3b00f502fe5518a79062a4b3478882131e3248ec87388fc80f71cac3ec8bdb11361a7434d8f211d6e097c287807b11ad0246002800f15e627245528a7b0e9e0c5411c94b904263c4422a84530a2a02442c3835307cd009e0048027017e04761de8e2102070c0412840bf8012009c0b2846703660ef400383011c4a2aba023c007156d009e004800f01ee009c3938032804f003c07b8027006600240928f21008e021c75b80bf01eb2b140f38ad2810f003c0b6848d0d1d011e7908125006e000c00480871d6e02fc56980471a7502fe91d872b0fb2320469d825f0d3a26e453988d700aa08dc4b08350810f003c001848d1136011e3eb809e804f003c07b80092a760d543ec8d3b29a10026092800f004e00f400186e5008e) (ReplayFast.packedGroup 6 0x12a02ac0010052004c6548a8100aa2af457c806d15560c7456d85c713aa190c42a871d0d6901b6039801280ab00a407b8029157a004c036805480f32b3418e874f13aa0634a5c887b10ee11242258415082625fc2b085650d82179c06b8a1880ab00046548af915022aac11c831d13aa52e4224844b07ea2b6c0858a151e85012e0008acd13aa063443d88770816105420983fd0192147c2f6402980f200a4381844d010601540254083985e54da025c00100f204d4025801280fb466400084f30ba219343018a290bf631f4293876700fd01e6014801300822ff4226807700e60004654803c80ef26b4007407380020c9c1d98fa90b0213cc3e5806b1bfe16e41da4041800201b4009876f00ba1b6c467861f008101b60368012805b00b401ec76f00d60ccc02486f9000201ac024876f07664d6c2c089750dba139429a80d5007a1c42036c0010c3e5212035c00107661dbc19382bd0e1900b600083b3064e1744016406180e629ea020c0010db61ed40a183610f92139429480411ee605d406340598a3e179a02ac0371e5e003a025c04b00a700041d9832700c610e448095d91e1d0136000804b8b02019c36d919903ad0106000814300d100f641d82468063513c007c003001d00be00083c7044632f4079919917ad00b67d487cb0b02193437640298026072455a9531190240dc55b401d932a0ff2009c013022e03ec08a810d02261b3400e8131063a182442a401d8026043408b86cd0226045407d81370052047c0ca88551bca1d1c3669481064a3c0c6f38de30ea60072014c013021a045c3a386cd022a31fc013c001022603ec08a8005022e378c19383b31f5204343a386cd026e05c40da889b1e5a1f5c01385c71dfa21546f284fb011d009e00083b3064e01349ad870923ea12a45c840138002009c0098af115662b4455085e300ba297a009c003004e00a457c89d515b62af455586cd0e8e0c7492e8f43159a2154540959d0b7a172c2e385c9010608f458d8601124224d47ab8b9b188a1e843d68aff00260e44205887b0326446a014c02901ea00bc014c0270052000c6fe8bfd113253dc23d8040805300042e8802700620f1c014802d27f2082a016c5d10e8e00b2013c02715e22b4401e81e7158500f6013803d15e2000c56886a11382010632a861c807b00041d983271f52009c2e8800313822b445598af115d24fec69d87d70fc61f94a448f2d1c6e1874002864f0cd2430c14e80690a8e08342384027808200f457c8ad3004e079c5624027804e2b4c4e2865f01b5009e000832715a6009c3a18209264e0c3c38485b91a761f5c26a402780020c9c1d98ad3000a563c7d489c527f234ec85b928b188621fc47e8447004e164457986151e5a03f4026839920421c247e7403d800601043668747193a56740258adb00a620cc5668de510aa53648448325072215ec5dc81df12c61c5401e89aa80a7012c56d8747193a1b34000832707663ea407b8f2d25160714026935b0e1247d40348c1509525544029404d8002174432685470cf6080c1b3404b8e8e32740208747001501162238b5d113e1a2c17d404186da06c455a8aaf157a203c366874723fa5674adb9481155e26c4a988c431c6e02f45a3403f8006490c3ba9240805f1b343a3847b2b3a07ac017403d8b82196c9208de5019a0162017c00303622ad455681671566203cadb8b9f1b0e21ec0178cf509c100c69938c9d006200f457c8aab0a7e2a0422086cd063a4a2c85b87311b1a2d8c1f38591140100f69938c9d007a2ba453b808d154100f6ac7800b1546082c94590b71e2e0c74911869b12ad00c69938c9d03622ad454c8abd14de2acc40780510e624a2c78c8d8716861384335896b047e21ea016cc9d005a2ba45508de31b0e3c5c18e8f53205611342c3823d22922444498828e805b0004ac7802d08161054254885d0626002c1058aa325163c5c34d922311f900b6ac7887b10f2159c3d190b703d610dc1058aa313161a6c18e92230fce2c92014c1b1156a26c454c8abd15661b343a3959d18fe3c645a1818b0cd621ec2058f2d01a2004e00083c709520c3c42e832b04a6153ca0b8282801f1954285400d80020c9c7bd807f294d002eac781ea80070cd4000c0030542003c16a800b0dca00040d9800d02d200b2000c00b000200f40068003001e0e74150813500260e141df803108b60cb4616855d1d06530c0148509028204fc3ae8e9e8017000c00782d5025a096400580239d7e06ca005c003000200f4006841b07e6002c0188385038201f422b400b8006002c000803d001a0e7403683bf185a15746df873b29850036001800f05aa0a8400681b300821b9401680410006003409681b30db6000401e803f0062008c1c2403f86021b6c233803f0b62047446893808083000c096800d0366003c05040399d7e0962019c0cb0835006e23392b68013109c794400180021b9400180090366003c16a82a1003600b61f982b505621704096835b213653fc4ad87a90f5601544ac8c5109bd006e0008003001206cc00d82b5005a0a44137818105b500b6001800903661b6c0168dbf0c321b6c27891431eca06e48cc80671bf100b60d9812d00474cdc3bd401b801206cc00181f28013003400d800f026a000c20d82d505420d6c09680330562008c1df82b507e634ec01682db0012)) (q (ReplayFast.packedGroup 6 0x4246548d87004d01ae0058001101e01740358001022e0434366805d06da045409b808b023e361c01ec11302e209dc621402d95020ec4534402b95360ea452c400b8002004c00580a70002002c654805d0026027c52b83a91531002e005802b007a00b2022c037001e0ec44d2402da64e32740f2865512b6003c3608af915b62bc42b086cd038900ae000800b195200ac57c89d515b62bc436692df038900ae000800b19520c3c06e800f0e863272005c013015a002c54083b114d201ac55e8af9150242dc578800d0d9a1cc44198acd27ea00ac42a400b815a00b40568013264e327402280ab039202841d88a79001629da055c0ad001901160569327001a3274022854700021ee403383271cde3aa42dd9367011202aa022c0450a9e1534055c00129861522022c001064e39bc754804510ae0ee2022c0010156011423880e928e102b6056854700ce1df418787b90082039c05740ad815a153c2a680af80020c9c2318d7d0a9102b6000935b0c3e02b433d83fc815b000419381aa8157000c327810f034e037c30e40a9800236fc19387090c9a13b4301807f0a8619ea053c05d1f49027e67f90b71e2e02841d48aa3135a027c55040a19e2e42dc53089a114be027e6c3873280eb1dbc76540418b6e1fc4423401d80020f1c4d74013803a004c0208113000204c40d9805d04de049a009c01d022a004c03a81591d12044a03ac0010026007408a811305be3a22009c01d022a03ec00981311982044a009c01d0026000408a837300ea03f45fd844702e2227a04ec59b000101e63c58000807701e45d5803a800f001c57f4095806e03da042c4471aad01ee00087590db2131203cc9b5010900c600083b3064e00c404e827480ab00040d9875d0db21ffc0a18ef114461cdc0fc85070a0a13a200ec0010026007402a875d0b3601e439740558002004c02a801d00f201740d9838912b61e8c52f8ad104de2a8203cc0030366156c4ad401d80f24cdc00e40798002027c00e87a100aa004c03d875d0b361f043df886b27fa21dc04c80f702ce439404a80788133000430f8d7680f7000404f80550132017403d40998002015400e81af00261b7c04f87a107660a7c43b864f10f2102c04b8ceb0c3e0dac951867b2a0e15342a4409780020ecc193819106c502165668097155900ae6f283250af5007600e80550056000404c80130dbe007402a80a10eba166c69b8713028621ac27784e500d24d6c30f81751ee6031c09081db039e02149ba8135094d028602a801d013e026403dd44f028a01ec03c409f8002004c36f85d105c6359204dc6df00ce075a04cc013003a513c01880550077003c07b403180020ecc193809d16ba1524741805f002a187c01d81dd0f2900ae01880f6803b0004009805d07920c9c73782750056007204bc65f158d00760448013024a015469893410042027400e809710ee196c566865f1559025e6bf87a30cbe2bc2015c001005605a415940598a0a334202ac06f0002004c3b1805501220174a27805900f201ec2cd8096808f011c55540978ec61fb4227908b0f6a0d843408fa31af61434183407b80f602545788aab159a06344198634812b178c023409180021d8c36f8cd10a4a2764282803b0a91020e5cf8a5880ab0004009876302d2015402e944f00b201e403d8083020e178c57890b707ea08bc3f683d503ee48f4ab4928b09ee08c43098b1b109e56741c840838002004c0b4805500ba513c3b1805900f601e4407871b15562a84617958f114e4a2c85b887f14220f9c62d8591125624ec30a82f907ae04ac53687551fbd01ee56d8ad1153a25dcac78f17251642dc226922307ce312c2c3407994d229546608a5a80b32af452b953115322abc44d8b611f4e1f5c27b89931e810156000876300aa102c9ad88790b721e843f68f9680ab000400b8763076605a44928d55054a149411482b9048d00760108b4b158d004e0098079003a049c0d98041026209bc0894041800202340d9401d812201e402a8013036601044ad944f00021b940d9865517aa102c1578147010642dc00e8059126e06643d48e9112c60f9c1f58955012a1d2c0df807b259e171c34685390c4902565518ac5063a17042f3850109bd01ee0cc81bf06a20fb42e085e70a3252ec26f4059958e170402c401d800206cc63a80fd00390106048801300f6000400981b30caa01e402a895b17aa1e841578bd70082513c85b83890f5206641f380950b8e1a3435a8c9b01561894a5184b70daa058204aca9d1402165a03dc00103660c9c63a80fd1cca01ea048c01300aa01e404781b3014e082464e8655216e256c5ea82af035a171c732868d193602a4a5186c107c615841e183ea811f000463a80fd036639940d6408d98ea03f4067408b800203c401594a700b9021e00080f10c3236fc895408393622adc556838f007d00760008bd51cca102c00e8abe80f301b4009807380020174081901e80db00ac000405580de004a01ec073007901062978a98805300043da86db06120cac30f885c802700a408a80410026012e0d48dfc802700a4020880f0026047c3c281148027000401480131952042408a80fb022e01b4025404180520104049404b811a04c2014c02901ee00040148abd15f2004c372880f19522a0402a804b00f22aaa025c02900aa004c4078abd0dca) (q (ReplayFast.packedGroup 6 0x1ce0028061003d013e36f8005002e018c06c80010cfe06bc3458f331eb23e7444f8f5f1c5d011e0408000808b001407280aa807b005c0228049003e00f400280ed0666015c03681d504f1011601e800501f20094042403d800a007c36f87ed2c4e00f4796807301ad00f6b1380dd04f2035c039804e803f007c01e8009800a005c03180af08c2573400480d6807b03a4002801f00c6017423080090452037a00fc01f193a011401e80f6808b007c022800501d2018c02e80e301be5544203401f8116011c00b800507ba009452c8acd15862dfc5628abf29023eac146801e808f001430f8057002e022c074805d03a23cec036868b088e227c0238a8115f229a456d8239070503b601289b5001e2b32055c0630ba2041402b9343015602f6aa880de811703a400280d900ba018c7bd80eb1d52005405e88770f4201fc06f808b01ae5544004879b0b2a212205ec0050086195405e40eb80ba117c09140bd800a018c7bd805d002e174402b81d100fe15d2021c05d0086554405e40e9817e03a400280f9004a06ca074c005017e03e401280850089009632d802510ed0216002801700ba187c02b81d11e7601b4345808481b3117414c80ce804b170432d800507ba21ec2f382af004a159401f40bf800a02fc06c809f813e035a04bc005012e02fc06c80d681cf1a9c22a889e81cb17440028063020a0292030c0630dbe3062005c00b00c1038e03185d110b9026e0cd856501350006116800081bf0da400040dd8682000206dd5d9000103660d1800081af0b6400040038006187206ac9af0001034e001873481a3160400040cf82c60002066c3fd0001032e001814c8193407c00040c7abce0002060c975000102fe1568000817b0a9400040bb8286000205ac35d000102be600800080ff01fc00040ad86560002055ceb1000102060408000814f131c00040a58e12000204fcc910001026e0018a1a812f25140004095a03a0002049c00313d1023e2178000811b4a84000408b9dba0002044cec50001020e6de800080fb37ec000407b87660002039c0f3000101b6594800080d70d9400040638652000202ec425000101661128000809b088c000403b878e000201bc3c9000100c600083290db604f2016c0010c3e383a015ca710eaa2b0a013d4050e8e055a00bc001000a0ca421283c9002e579c1e6836500ca038c01581b3014a3004230814b02c607bc12b84a0802f0004002801700da009c00083c9084a06cc600846102c6554412b836b094203b40f786ae8057000400b806d000a009e09a805d00020f24212845b0946095c021401b80020014212805700b63cec09840178002001403683c9084a0ca402e845b085e005c0048f2d095a0d947e7813a80272b143a38ac2800b0004009801b004e00147d28c7501fa06cc7328629076229ca013c001003600140d98013004e023404540278002017400180050366006c4ad855b00e5006e00080050366004c1ce801b005a01b4035802b0b82196c01382230bce134c2078ed910ed00b601780278036004c013806d04ca51ac009801b00d6008c002402780de001200dc001000a004c1ce832718ea01b4013827f0035009e0008627003700140368001064e006c618808e80171d2c9c240058026002c01b802d00b200147d2813500a6009c01d804c800b000402e802d002600c407d806300020c9c1ce82750afe1c6c08f8115024a044c0b8887f000a02ea031c00b012600c603d805900c604940058059012a1efc018406380020c9c2c0806327f901ee0008059057a00b400580f7026a014c2c080670aa601ec010807d0392466432f81d880fb00dc00580890afe0c44005813501ee00b4009839d00421c0c22384a3081621e443d87ab02ce42dc46c407b958e079c56a4059801600dc016801301ee01640138fa5013600ec01887a101062e7c1d88a7080b30004016800b028a03dc01b8013073a049402c836d064e011438d82750afe01ec08f811b02e2044c78b9155043501ee0008013005a002c0a2803700b20c9c1ce804504ea05e401d854d10024b9443c840b012d011607b818902b61a5c0f381b4805b000404f8013006e01ec016839d1f4a0c9c7d48581004e011403e409f806e004c03d800d1f49026e013955707620aea03dc0370002017404382b2806f01ec04e8001013e002c07b801300ba01aca358037005619940f38570806f0004009809f00ba01ac03d800b01ee00dc03bc00101020b8c04d838a806f00dc1d48076813f11dc03dc00b002601b403d809f014300043bb8c86813f05ec1d481a480f7000403d95d90eee315a03dc00300020c9c00580f70412327401e81890d2e06d430e81e70c9e056c6df870909da0e5a01ec691001e06d2005c001007a004c00580a680b31f740458047074e5232005c001001600f4009839d00ba024419987ed0eca01ec02c8001061e1d94636935b0dbe3e444f3851704d2211c1b58f731e5901ee000830f0eca31b49ad86df00f64f5c0a8830b03aa07e400a806903da2fcc04f85050f3213d441b8534813f14cc41b863281230f5c000408b82120e9c098406b82620ea4093403d8122002a013c1090762049a005c0010016045c009806b024e0ec40848ca9021a1b341d48115026e203c6c38027007a047a013c0010016045c08a801300d6049c1d481310762) (ReplayFast.packedGroup 6 0xd001e0004001800b00f2466400886df01b202bc701816f1b110006002841b0012001c00282b500160b6c00086a10b8e004c158865b01a5004e0018031001d000600680050006003c00087bf07e630dc027400b801a000c02e800f013215dc03d808f1e7630b4062814b0232017a001c00d001e0154002800b000604d4001800d001e014c0c380d0801f004c0078007000a0ac480982588027004c002800f0072001a009c00d05c602b42e88b528023003404e800504b2003c0038023001a02740028013002a0ac4003801110c900560068061000a115c20d801505b61134002801308363a2415a401588ee0032009c0050836003400280070022004c03f80a280270014006847705b6115c03b8b25001e001415a82b10fbe003c00380091cfa02c2008c00f000e003400287a10f46029c12c400d800a00441368013002e005400281b305b6003415a801904de0a4200cc003036600dc00c806300ba02bc23080d9018e011c03580b70622019425081ef02950066002800708ae08d44ad80050012003c00391710562196c3d587a91f2a1b540b08c9a801b001415a85c7010e0fcc006401781420052009c0110366032400a8013020500560078005000e004401c81b280270014003802f01b634841584011800a003c019826c801f000c00282d4800701bc001400d96c20a42001c003001e003400280070562196c3b7836109a625ca007c005001e1f5c20d80050185003e0148002801b40dc001c003000a001c004800f0835000e002841b0006001402b806d19320ad2001c0050006002e16d84570a3a106a001c0070012001420d800b056219941f98002801702a40064009800a0d6a003c12d000b001c004800b000a046c0bf875700420422002c009000a00440b4801e8023004c005800500121fd408a880f000e052400880e08027002400980990039004e00280090fea002c0038149021a004400d811e8017001c0058019002a004c00b804900121d0c0028063005a00946ba80af006a0312012c015005a00640058007059e005c0048013002a1b643a1902d1dca247a00cc019002600740044019805a005601e80138016001c05c806f0016001c00a802b08fe0f4400c8012802b002c00380b908fe0f4400c80448017002c00a402180fa1394002804d0012029c03e8579012a018c06a80070e8602d200ac015000e02fc264800507ba004c920865b1756490c0288876802b0054407800907aa0066004871b02d50056008800501f2004e042800880230244004400b81120012004c00700120014044800b00ba1d0c36d80d901761ed43e4807500d203040758173002a01b424280408013001c0088009002600141ee80270ed2353c43d88770aca032a008c007021a1d1c08b4009800e4c9c04b8208800f0024012811f000e00140d980af02ba194464d8112801300240128021000e06cc01d801100320014016801707ba256c32a944f0f5621ec049803f032e066c52c8a9b165e04ba01dc06f000f001c00b8127004a047c01d8131022605c48e0403b804a00b200ec01d0009009601e8008803f00b400e4007803e001c0048021802e0014044802d1f49007e04080070012005c0028089004a3e92008c043158d001e0088009003e008400b8a69000a513c1ee809f003a001c00c8169159a490c432803b01250046008801e8043002400f8005002e513c1ee809f003a004400380190042016c00b8abf14b20a3454d4021803e05a40044011800a002430f80010f421efc8cc8877009e05dc3278010803b018c00e86d9089e1d643da87ed0d020d840008797247a3bc458c859c803f007c07b80050012012c0318caf0c3e007c00b800700320f74044803d00b2008402dd24310ca0abc01f4059958e2b144da8a9b225e4d345ed92cd08aa14b45388a9b002e29641f689bb1dda1ca4369860101fe1c7a025c04b0011013e9a18063009d01464b982af0135013e041840102ee55c2025c00501120092023c06700b20232016c00500ba005c2e980cc803f007c002880f001200b4021c017289e00141ee865b0b82490c5a5887712e634742b28092803f005c004944f003e2b34002800f005900f60188004804b001406c805d002e01ec22d8f3b04a2017c1cc401fa06e00260128009003d00ee2e08740803f007c012811f0076001401e805d022a043403183dd026a1adc30f80010306013c02d80b2807b00ec00f810d022e1b3408a8025023e04dc00283dd023606d40d4819f0e46072c2c78c691f5610d45a3403b901e007c08a8025023e04343c2801a804b0204002802508c2033c00f803b00ba018c05e800500ba005c093811300e209bc0984025803e00ec012804b022900ee00f8025007606cc08a85d1000a01740318135008e0004027811319320ada01dc1170366001402e8017026a067c22380cf00da3af425384a50076095a012c081003e025c0848117000a010c0988239002e01140378115021a049c09b83dd00a239cc28a80e7051a14b45d7869117fa08cc27f89650bfd007e0398009007a01cc00f8025030a2b0a00fc0050116007c039803d00ba00043d088770c9e187c0428acd026a013a04fc00500ba005c03d903e8117007c039800501f20094042c0052c1e000203fc5d100c6029404f807f0a8612f2040c0610009))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h58 h59 h61 h64 h81 h96 h100 h107 h112 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2844 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3965,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1476 u125 125),(R Z2167 u122 122)⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z4047,Z998,Z998⟩,(R u96 Z1616 96),(R Z2376 u112 112)⟩,⟨⟨Z478,Z3413,Z478,Z478⟩,⟨Z1193,Z4165,Z1193,Z1193⟩,(R Z1769 u36 36),Z2568⟩,⟨⟨(R Z627 u69 69),Z3817,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),Z2695⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2881 u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3983,Z884,Z884⟩,(R Z1505 u32 32),Z2276⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4070,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1634 96),Z2394⟩,⟨⟨(R Z525 u107 107),Z3488,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u57 Z1232 57),(R u100 Z1839 100),Z2613⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1378,(R u71 Z2000 71),Z2753⟩⟩,⟨⟨⟨Z141,Z2904,Z141,Z141⟩,⟨Z919,Z4007,Z919,Z919⟩,Z1525,Z2317⟩,⟨⟨(R u65 Z409 65),(R u96 Z3297 96),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z4114,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,Z1280,(R u117 Z1881 117),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,(R u57 Z2070 57),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3095,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u148 148),Z4026,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u96 Z1564 96),Z2339⟩,⟨⟨Z448,Z3351,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4136,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1720 100),(R u121 Z2528 121)⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,Z1316,(R u6 Z1921 6),Z2678⟩,⟨⟨Z735,Z3943,Z735,Z735⟩,Z1431,Z2124,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2849,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3971,Z847,Z847⟩,(R Z1480 u125 125),Z2183⟩,⟨⟨(R u71 Z313 71),Z3204,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,(R Z4053 u107 107),Z1002,Z1002⟩,(R u96 Z1620 96),(R Z2381 u112 112)⟩,⟨⟨Z487,Z3424,Z487,Z487⟩,(R u96 Z1200 96),Z1784,Z2579⟩,⟨⟨(R Z632 u69 69),Z3823,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1354,(R u7 Z1971 7),(R u117 Z2732 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2886,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z894 u81 81),Z3987,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u96 Z1510 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z379 1),Z3246,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4075,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u96 Z1638 96),Z2399⟩,⟨⟨Z529,Z3498,Z529,Z529⟩,(R u121 Z1249 121),(R u100 Z1845 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,Z2005,Z2767⟩⟩,⟨⟨⟨Z188,Z2909,Z188,Z188⟩,⟨Z931,Z4011,Z931,Z931⟩,Z1545,(R Z2326 u125 125)⟩,⟨⟨Z421,(R u96 Z3305 96),Z421,Z421⟩,⟨(R u7 Z1116 7),Z4120,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1679 65),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z566,Z3609,Z566,Z566⟩,(R (R Z1292 u58 58) u154 154),Z1889,Z2651⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1413 96),(R u57 Z2078 57),Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3100 u122 122) u123 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z980,Z4031,Z980,Z980⟩,(R u96 Z1569 96),(R u48 Z2343 48)⟩,⟨⟨Z454,Z3373,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4147,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1725,Z2544⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u70 Z1935 70),Z2682⟩,⟨⟨(R u48 Z752 48),Z3947,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3975,Z854,Z854⟩,Z1488,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3208 u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4059,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u96 Z1624 96),(R u48 Z2385 48)⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,Z1212,(R u100 Z1828 100),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1365,(R u7 Z1977 7),(R u117 Z2739 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2892,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,(R Z3995 u107 107),Z900,Z900⟩,Z1514,Z2303⟩,⟨⟨(R u1 Z386 1),(R (R Z3259 u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3517,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 Z1261 121),(R u100 Z1849 100),Z2630⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,(R u48 Z2025 48),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2927 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z947 u81 81),Z4015,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1550,(R u48 Z2330 48)⟩,⟨⟨Z428,Z3318,Z428,Z428⟩,⟨(R u7 Z1126 7),(R Z4125 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1687,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,Z1296,(R Z1900 u69 69),Z2658⟩,⟨⟨(R u71 Z720 71),Z3935,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R u121 Z2096 121),Z2796⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3104 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4037,Z986,Z986⟩,Z1573,Z2354⟩,⟨⟨Z463,Z3380,Z463,Z463⟩,⟨Z1163,Z4152,Z1163,Z1163⟩,(R u100 Z1733 100),Z2551⟩,⟨⟨Z610,Z3742,Z610,Z610⟩,Z1327,(R u70 Z1944 70),Z2686⟩,⟨⟨(R u96 Z777 96),Z3951,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1457,Z2152,(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2869,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3979,Z863,Z863⟩,Z1500,(R u100 Z2264 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3231,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1045 117),Z4063,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u96 Z1629 96),(R u48 Z2389 48)⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,(R u57 Z1225 57),(R u100 Z1833 100),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3898,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1373 u123 123),(R u71 Z1993 71),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z4001,Z907,Z907⟩,(R u96 Z1519 96),Z2309⟩,⟨⟨(R u65 Z402 65),Z3291,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z4087,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),(R u48 Z2437 48)⟩,⟨⟨Z555,Z3545,Z555,Z555⟩,Z1272,(R (R Z1875 u5 5) u53 53),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z688 7),(R Z3919 u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1405,(R u100 Z2049 100),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2943 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4021,Z963,Z963⟩,(R Z1558 u32 32),Z2334⟩,⟨⟨Z437,Z3323,Z437,Z437⟩,⟨(R Z1132 u151 151),(R Z4130 u107 107),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1701,(R u121 Z2516 121)⟩,⟨⟨Z578,Z3641,Z578,Z578⟩,Z1301,(R u6 Z1914 6),Z2674⟩,⟨⟨(R u71 Z727 71),Z3939,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,(R u121 Z2109 121),Z2811⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z4042,Z990,Z990⟩,Z1579,Z2363⟩,⟨⟨Z471,Z3386,Z471,Z471⟩,⟨(R Z1187 u32 32),Z4157,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1757,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,Z1336,(R u70 Z1950 70),(R u100 Z2690 100)⟩,⟨⟨(R u1 Z800 1),(R Z3959 u107 107),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1465,Z2161,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u117 Z2845 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3966,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),(R Z2168 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3198,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z4048,Z999,Z999⟩,(R u96 Z1617 96),(R Z2377 u112 112)⟩,⟨⟨Z480,Z3415,Z480,Z480⟩,⟨(R u96 Z1194 96),Z4166,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1773 100),Z2570⟩,⟨⟨(R Z628 u69 69),Z3818,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1965 7),(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2883 u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3984,Z886,Z886⟩,(R Z1507 u32 32),Z2283⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4071,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1635 96),Z2395⟩,⟨⟨(R Z526 u107 107),Z3489,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u57 Z1234 57),(R u100 Z1840 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1379,(R u71 Z2002 71),Z2764⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2906,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z921,Z4008,Z921,Z921⟩,Z1526,Z2320⟩,⟨⟨(R u65 Z411 65),(R u96 Z3299 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4116,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z561,Z3603,Z561,Z561⟩,Z1281,Z1883,Z2647⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,(R u57 Z2072 57),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3096,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u148 148),Z4028,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u96 Z1565 96),(R u48 Z2340 48)⟩,⟨⟨Z450,Z3352,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4137,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1721 100),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z596,Z3661,Z596,Z596⟩,(R Z1317 u122 122),(R u6 Z1923 6),(R u100 Z2679 100)⟩,⟨⟨Z739,Z3944,Z739,Z739⟩,Z1434,Z2126,Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2850,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3972,Z849,Z849⟩,Z1481,Z2185⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z4054,Z1003,Z1003⟩,(R u96 Z1621 96),Z2382⟩,⟨⟨Z490,Z3425,Z490,Z490⟩,Z1202,(R Z1798 u107 107),Z2580⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,Z1359,(R u7 Z1973 7),(R u117 Z2733 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2887,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z895 u81 81),Z3988,(R Z895 u81 81),(R Z895 u81 81)⟩,(R u96 Z1511 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z382 1),Z3247,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4076,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u96 Z1639 96),Z2401⟩,⟨⟨Z532,Z3500,Z532,Z532⟩,(R u121 Z1252 121),(R u100 Z1846 100),Z2621⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,Z2011,Z2768⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2910,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z4012,Z933,Z933⟩,Z1546,(R Z2327 u125 125)⟩,⟨⟨Z424,(R u96 Z3308 96),Z424,Z424⟩,⟨(R u7 Z1118 7),Z4121,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1681 65),Z2488⟩,⟨⟨Z567,Z3610,Z567,Z567⟩,(R (R Z1293 u58 58) u154 154),(R u117 Z1890 117),Z2652⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1414 96),(R u57 Z2080 57),Z2792⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3101 u122 122) u123 123),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z981,Z4032,Z981,Z981⟩,(R u96 Z1570 96),(R u48 Z2345 48)⟩,⟨⟨Z457,Z3375,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1727,Z2545⟩,⟨⟨(R Z604 u5 5),Z3689,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1321 u122 122),(R u70 Z1938 70),(R u100 Z2683 100)⟩,⟨⟨(R Z760 u32 32),Z3948,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3976,Z856,Z856⟩,Z1490,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4060,Z1032,Z1032⟩,(R u96 Z1626 96),(R u48 Z2386 48)⟩,⟨⟨Z500,Z3445,Z500,Z500⟩,Z1216,(R u100 Z1830 100),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1370 u123 123),(R u7 Z1978 7),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,(R Z3996 u107 107),Z902,Z902⟩,Z1516,Z2304⟩,⟨⟨(R Z391 u137 137),(R (R Z3260 u123 123) u125 125),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3519,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1263 u81 81),(R u100 Z1850 100),Z2636⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1402 96),(R Z2034 u36 36),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z2928 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u81 81),Z4016,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1552,(R u48 Z2331 48)⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u7 Z1127 7),(R Z4126 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,Z1297,Z1905,Z2660⟩,⟨⟨(R u71 Z721 71),Z3936,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1418 96),(R u121 Z2098 121),Z2797⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3158,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,(R Z4038 u107 107),Z987,Z987⟩,Z1575,Z2360⟩,⟨⟨Z466,Z3382,Z466,Z466⟩,⟨Z1170,Z4154,Z1170,Z1170⟩,Z1736,Z2553⟩,⟨⟨Z612,Z3749,Z612,Z612⟩,Z1328,(R u70 Z1946 70),(R u100 Z2687 100)⟩,⟨⟨(R Z787 u112 112),Z3952,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1459,Z2154,(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2871,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z866,Z3980,Z866,Z866⟩,(R Z1502 u32 32),Z2265⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4066,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u96 Z1630 96),(R u48 Z2390 48)⟩,⟨⟨Z512,Z3471,Z512,Z512⟩,(R u57 Z1226 57),(R u100 Z1834 100),Z2594⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1374 u123 123),(R u71 Z1994 71),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4002,Z911,Z911⟩,(R u96 Z1520 96),Z2311⟩,⟨⟨(R u65 Z403 65),Z3292,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),(R u48 Z2439 48)⟩,⟨⟨Z556,Z3546,Z556,Z556⟩,Z1274,(R (R Z1876 u5 5) u53 53),Z2643⟩,⟨⟨(R u7 Z691 7),(R Z3920 u107 107),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1406 96),(R Z2061 u112 112),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2944 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z972 u148 148),(R Z4022 u107 107),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1561 96),Z2335⟩,⟨⟨Z440,Z3325,Z440,Z440⟩,⟨(R u71 Z1139 71),(R Z4131 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1710,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z579,Z3642,Z579,Z579⟩,Z1303,(R u6 Z1915 6),Z2675⟩,⟨⟨(R u71 Z729 71),Z3940,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1425,(R Z2112 u107 107),Z2812⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z4044,Z992,Z992⟩,Z1586,Z2365⟩,⟨⟨Z472,Z3388,Z472,Z472⟩,⟨(R Z1189 u32 32),Z4162,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1760,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z619,Z3811,Z619,Z619⟩,Z1339,(R u70 Z1951 70),Z2691⟩,⟨⟨(R u1 Z802 1),(R Z3960 u107 107),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,(R Z2164 u122 122),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u117 Z2846 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z814 u145 145),Z3967,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1478 u125 125),(R Z2169 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3199,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4049,Z1000,Z1000⟩,(R u96 Z1618 96),(R Z2378 u112 112)⟩,⟨⟨Z481,Z3417,Z481,Z481⟩,⟨Z1196,Z4167,Z1196,Z1196⟩,(R u100 Z1775 100),Z2571⟩,⟨⟨(R Z630 u69 69),Z3820,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1967 7),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2884 u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3985,Z889,Z889⟩,(R u96 Z1508 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4073,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u96 Z1636 96),Z2396⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,(R u57 Z1235 57),(R u100 Z1841 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1383,(R u71 Z2003 71),Z2765⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2907,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z924,Z4009,Z924,Z924⟩,Z1532,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3301,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,Z4117,Z1105,Z1105⟩,(R u65 Z1675 65),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z563,Z3606,Z563,Z563⟩,Z1286,(R u117 Z1884 117),Z2648⟩,⟨⟨(R u7 Z701 7),Z3927,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,(R u57 Z2074 57),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3098,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z978,Z4029,Z978,Z978⟩,(R u96 Z1566 96),(R u48 Z2341 48)⟩,⟨⟨Z451,Z3353,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4138,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1722 100),Z2541⟩,⟨⟨Z599,Z3663,Z599,Z599⟩,(R Z1318 u122 122),(R u6 Z1924 6),Z2680⟩,⟨⟨(R u48 Z743 48),Z3945,(R u48 Z743 48),(R u48 Z743 48)⟩,(R (R Z1450 u61 61) u157 157),Z2135,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2857,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z850,Z3973,Z850,Z850⟩,Z1486,Z2188⟩,⟨⟨Z315,(R (R Z3206 u122 122) u125 125),Z315,Z315⟩,⟨Z1004,Z4056,Z1004,Z1004⟩,(R u96 Z1622 96),(R u48 Z2383 48)⟩,⟨⟨Z493,Z3427,Z493,Z493⟩,(R u96 Z1204 96),(R u100 Z1826 100),Z2583⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1360,(R u7 Z1974 7),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2889,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z896 u81 81),Z3993,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1512,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z383 1),Z3257,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4079,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2422⟩,⟨⟨Z538,Z3501,Z538,Z538⟩,(R u121 Z1255 121),(R u100 Z1847 100),Z2626⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,(R u48 Z2013 48),Z2770⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2911,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z942,Z4013,Z942,Z942⟩,Z1547,(R Z2328 u125 125)⟩,⟨⟨Z425,(R Z3311 u112 112),Z425,Z425⟩,⟨(R u7 Z1120 7),Z4122,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1682 65),(R u57 Z2490 57)⟩,⟨⟨Z568,Z3611,Z568,Z568⟩,(R (R Z1294 u58 58) u154 154),(R u117 Z1892 117),Z2654⟩,⟨⟨(R u71 Z714 71),Z3933,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R u57 Z2081 57),Z2793⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3102 u122 122) u123 123),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z982,Z4033,Z982,Z982⟩,Z1571,Z2346⟩,⟨⟨Z459,Z3376,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1730 100),Z2547⟩,⟨⟨Z607,Z3690,Z607,Z607⟩,Z1322,(R u70 Z1940 70),Z2684⟩,⟨⟨(R u96 Z768 96),Z3949,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1455,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3977,Z858,Z858⟩,Z1491,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3210 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1034 117),Z4061,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u96 Z1627 96),(R u48 Z2387 48)⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,(R u57 Z1220 57),(R u100 Z1831 100),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3896,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1371 u123 123),(R u71 Z1988 71),(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3997,Z903,Z903⟩,Z1517,Z2306⟩,⟨⟨(R u65 Z396 65),(R Z3261 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1650 1),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3521,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1269,(R u100 Z1851 100),Z2639⟩,⟨⟨Z682,Z3917,Z682,Z682⟩,Z1403,(R u100 Z2038 100),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4017,Z951,Z951⟩,Z1553,(R u48 Z2332 48)⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u7 Z1129 7),(R Z4128 u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1698,(R u57 Z2503 57)⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,Z1298,(R u6 Z1909 6),Z2662⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1419 96),(R u121 Z2100 121),Z2805⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3178,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z4039,Z988,Z988⟩,Z1576,Z2361⟩,⟨⟨Z468,Z3384,Z468,Z468⟩,⟨Z1176,Z4155,Z1176,Z1176⟩,Z1744,Z2560⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,Z1333,(R u70 Z1947 70),Z2688⟩,⟨⟨(R u1 Z795 1),Z3957,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,Z2156,Z2837⟩⟩⟩,⟨⟨⟨⟨Z35,Z2875,Z35,Z35⟩,⟨Z868,Z3981,Z868,Z868⟩,(R Z1503 u32 32),(R u100 Z2269 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,(R Z4067 u107 107),Z1057,Z1057⟩,(R u96 Z1632 96),(R u48 Z2392 48)⟩,⟨⟨(R Z522 u107 107),Z3472,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u57 Z1229 57),(R u100 Z1836 100),Z2606⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u71 Z1997 71),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4003,Z913,Z913⟩,(R u96 Z1522 96),Z2313⟩,⟨⟨(R u65 Z405 65),(R u96 Z3294 96),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4089,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),(R u48 Z2444 48)⟩,⟨⟨Z557,Z3550,Z557,Z557⟩,Z1275,Z1879,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1407 96),Z2064,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u148 148),Z4023,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u96 Z1562 96),Z2336⟩,⟨⟨Z442,Z3327,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4133,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1715 u36 36),(R u121 Z2522 121)⟩,⟨⟨Z580,Z3644,Z580,Z580⟩,Z1309,(R u6 Z1918 6),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z730 71),Z3941,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,Z2117,Z2813⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,Z4045,Z996,Z996⟩,(R u96 Z1614 96),Z2372⟩,⟨⟨Z474,Z3390,Z474,Z474⟩,⟨Z1190,Z4163,Z1190,Z1190⟩,Z1763,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z622,Z3813,Z622,Z622⟩,(R (R Z1344 u59 59) u155 155),Z1952,(R u100 Z2692 100)⟩,⟨⟨(R u1 Z804 1),Z3961,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2165,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u117 Z2847 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z3968,Z845,Z845⟩,(R Z1479 u125 125),Z2181⟩,⟨⟨(R u71 Z312 71),Z3200,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4052,Z1001,Z1001⟩,(R u96 Z1619 96),(R Z2379 u112 112)⟩,⟨⟨Z484,Z3422,Z484,Z484⟩,(R u96 Z1198 96),(R u100 Z1778 100),Z2573⟩,⟨⟨(R Z631 u69 69),Z3821,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1349,(R u7 Z1968 7),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2885 u64 64) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z892 u81 81),Z3986,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u96 Z1509 96),(R Z2298 u173 173)⟩,⟨⟨(R u1 Z377 1),Z3245,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4074,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u96 Z1637 96),Z2398⟩,⟨⟨Z528,Z3495,Z528,Z528⟩,(R u121 Z1246 121),(R u100 Z1842 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,(R u71 Z2004 71),Z2766⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2908,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z929,Z4010,Z929,Z929⟩,Z1534,(R Z2325 u125 125)⟩,⟨⟨Z417,(R u96 Z3303 96),Z417,Z417⟩,⟨Z1110,Z4119,Z1110,Z1110⟩,(R u65 Z1676 65),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z564,Z3608,Z564,Z564⟩,(R (R Z1291 u58 58) u154 154),(R u117 Z1886 117),Z2649⟩,⟨⟨(R u7 Z703 7),Z3928,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1412 96),(R u57 Z2076 57),Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3099 u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z979,Z4030,Z979,Z979⟩,(R u96 Z1567 96),(R u48 Z2342 48)⟩,⟨⟨Z453,Z3372,Z453,Z453⟩,⟨(R u71 Z1152 71),Z4139,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1724,Z2542⟩,⟨⟨(R Z601 u5 5),Z3665,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u6 Z1925 6),(R u100 Z2681 100)⟩,⟨⟨(R u48 Z746 48),Z3946,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2859,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z3974,Z852,Z852⟩,Z1487,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4057,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u96 Z1623 96),(R u48 Z2384 48)⟩,⟨⟨Z495,Z3441,Z495,Z495⟩,(R u96 Z1207 96),(R u100 Z1827 100),Z2586⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1362,(R u7 Z1976 7),(R u117 Z2738 117)⟩⟩,⟨⟨⟨Z88,Z2890,Z88,Z88⟩,⟨Z898,Z3994,Z898,Z898⟩,Z1513,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z385 1),(R (R Z3258 u123 123) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),(R Z4080 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2424⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3505,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 Z1258 121),(R u100 Z1848 100),Z2627⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1391,(R u48 Z2019 48),Z2771⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2926 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z945 u81 81),Z4014,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1549,Z2329⟩,⟨⟨Z427,Z3317,Z427,Z427⟩,⟨(R u7 Z1124 7),(R Z4123 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1685 65),(R u57 Z2496 57)⟩,⟨⟨Z569,Z3613,Z569,Z569⟩,(R (R Z1295 u58 58) u154 154),(R u117 Z1895 117),Z2656⟩,⟨⟨(R u71 Z717 71),Z3934,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R u57 Z2083 57),Z2794⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3103 u123 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z984,Z4034,Z984,Z984⟩,Z1572,Z2348⟩,⟨⟨Z460,Z3378,Z460,Z460⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,(R u100 Z1731 100),Z2548⟩,⟨⟨Z609,Z3696,Z609,Z609⟩,Z1325,(R u70 Z1941 70),(R u100 Z2685 100)⟩,⟨⟨(R u96 Z771 96),Z3950,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1456,Z2144,(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2865,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3978,Z860,Z860⟩,Z1499,(R u100 Z2263 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3211,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1039 117),Z4062,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u96 Z1628 96),(R u48 Z2388 48)⟩,⟨⟨Z503,Z3469,Z503,Z503⟩,(R u57 Z1223 57),(R u100 Z1832 100),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3897,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1372 u123 123),(R u71 Z1991 71),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3998,Z905,Z905⟩,(R u96 Z1518 96),Z2307⟩,⟨⟨(R u65 Z399 65),(R (R Z3263 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4086,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z554,Z3524,Z554,Z554⟩,Z1271,Z1852,(R Z2641 u123 123)⟩,⟨⟨Z686,Z3918,Z686,Z686⟩,Z1404,(R u100 Z2043 100),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2942 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z4018,Z952,Z952⟩,(R Z1555 u32 32),(R u48 Z2333 48)⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u7 Z1130 7),(R Z4129 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1699,(R Z2511 u53 53)⟩,⟨⟨Z577,Z3639,Z577,Z577⟩,Z1300,(R u6 Z1912 6),Z2665⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1420 96),(R u121 Z2107 121),Z2806⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z989,Z4041,Z989,Z989⟩,Z1578,Z2362⟩,⟨⟨Z469,Z3385,Z469,Z469⟩,⟨(R Z1184 u32 32),Z4156,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1746,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z616,Z3769,Z616,Z616⟩,Z1334,(R u70 Z1949 70),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z798 1),Z3958,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,Z2158,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2880 u64 64) u184 184),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3982,Z882,Z882⟩,(R Z1504 u32 32),(R (R Z2272 u107 107) u112 112)⟩,⟨⟨Z368,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z368,Z368⟩,⟨(R u6 Z1063 6),Z4068,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1633 96),Z2393⟩,⟨⟨(R Z524 u107 107),Z3475,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u57 Z1231 57),(R u100 Z1837 100),Z2610⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1377,(R u71 Z1999 71),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z4004,Z916,Z916⟩,(R u96 Z1523 96),Z2315⟩,⟨⟨(R u65 Z408 65),Z3295,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),(R Z4113 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1661 u161 161),(R u48 Z2450 48)⟩,⟨⟨Z558,Z3598,Z558,Z558⟩,Z1277,Z1880,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3922,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1408 96),(R u57 Z2067 57),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3052,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u148 148),Z4025,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u96 Z1563 96),Z2337⟩,⟨⟨Z443,Z3328,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4134,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1716 u36 36),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z586,Z3645,Z586,Z586⟩,Z1312,(R u6 Z1920 6),Z2677⟩,⟨⟨(R u71 Z732 71),Z3942,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,Z2122,Z2814⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z997,Z4046,Z997,Z997⟩,(R u96 Z1615 96),Z2374⟩,⟨⟨Z477,Z3412,Z477,Z477⟩,⟨(R u96 Z1191 96),Z4164,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1768 u36 36),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z625,Z3816,Z625,Z625⟩,(R (R Z1345 u59 59) u155 155),Z1958,(R u100 Z2693 100)⟩,⟨⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,(R Z2166 u122 122),(R u117 Z2843 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
