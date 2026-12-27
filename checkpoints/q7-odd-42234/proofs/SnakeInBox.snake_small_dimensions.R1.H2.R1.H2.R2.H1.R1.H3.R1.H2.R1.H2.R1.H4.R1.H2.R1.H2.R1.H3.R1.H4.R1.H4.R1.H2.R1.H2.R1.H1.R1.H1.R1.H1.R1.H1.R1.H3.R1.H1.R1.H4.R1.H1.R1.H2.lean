import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304358969585) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (lf 12685107381) (lf 122610245066907)) (node (node (lf 1679533) (lf 3211553) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 17046839422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 59930162520133)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688745) (lf 126458065109076) (lf 62125695688745) (lf 62125695688745)) (lf 128107668906183) (lf 68726792429645)) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (lf 104465954029718) (lf 5436448841) (lf 132507057856689))) (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 14228185172) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 696397)) (node (node (lf 1433735) (lf 3522857) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 1612345298024710182)) (node (node (lf 10256777031044682629126) (lf 3408215) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 15705260122) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 1957999)) (node (node (lf 12684861595) (lf 3441021) (lf 12684861595) (lf 12684861595)) (lf 2039993) (lf 5704933443) (lf 1859795))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 16912539772) (lf 96218610196643) (lf 96218610196643)) (lf 17114325179) (lf 52232909938767)) (node (node (lf 1543675923) (lf 3211577) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 132506789404873)) (node (node (lf 10330428900450345598996) (lf 3514795) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339638579221) (lf 16108044400) (lf 31339638579221) (lf 31339638579221)) (lf 7315497029) (lf 132507192058063)) (node (node (lf 86441664369572614550798358) (lf 1187845) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399003) (lf 5704933397) (lf 140754200363192))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 31339370061861) (lf 1187926) (lf 31339370061861) (lf 31339370061861)) (lf 17248526497) (lf 6376005665)) (node (node (lf 12013756563) (lf 3490115) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 136351925076026) (lf 4228243495) (lf 4228243495)) (lf 1035941177349128326) (lf 130307900334283)) (node (node (lf 7969822190145161560200) (lf 3195245) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 100949364644900102929465414) (lf 1974385)) (node (node (lf 10805813401) (lf 1089622) (lf 10805813401) (lf 10805813401)) (lf 102816351084699) (lf 1540282755446358086) (lf 210015244632126)))) (node (node (node (node (lf 286727) (lf 17249050873) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 1187975) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 999919527894007962)) (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 1603340847750594628)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914660876304) (lf 138552693194836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 128106595131529) (lf 139104396091627)) (node (node (lf 981886983952621714) (lf 3375481) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119913) (lf 101553901283135817486237712) (lf 141303419314353))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 774711505958748292) (lf 14630838362) (lf 774711505958748292) (lf 774711505958748292)) (lf 1432179320012783646) (lf 1024029)) (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (node (lf 1053944578930204834) (lf 119858042454056) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926681079912863791333380) (lf 128108608643239)) (node (node (lf 10671546515) (lf 3391835) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 69826572574799)) (node (node (lf 846764701413228692) (lf 3359103) (lf 846764701413228692) (lf 846764701413228692)) (lf 12416622761) (lf 5839151123) (lf 2039929))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 10201735192) (lf 127005338443943) (lf 127005338443943)) (lf 17114325151) (lf 69825364451359)) (node (node (lf 3422740499) (lf 3391803) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 131953475846196) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 128108608430249)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286613) (lf 136355548954736) (lf 33538930286613) (lf 33538930286613)) (lf 15906480331) (lf 140203773485287)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 32439015923739) (lf 119311307530389) (lf 1153058409375531192))) (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (node (lf 10920688686960707141640) (lf 1187940) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1153025970829459632) (lf 6913040483)) (node (node (lf 29138736029715) (lf 3293509) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702695) (lf 13422477384) (lf 11879702695) (lf 11879702695)) (lf 44535120453641) (lf 129207851638955)) (node (node (lf 50031738707987) (lf 3211631) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 16040730831) (lf 62129722499121)) (node (node (lf 2885984291) (lf 1089636) (lf 2885984291) (lf 2885984291)) (lf 846779546229620890) (lf 1540282755446259734) (lf 141304358887647)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 11275395112) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 999919527894007962)) (node (node (lf 385055) (lf 3211559) (lf 385055) (lf 385055)) (node (lf 1342104577880981547) (lf 10201366552) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15235375299) (lf 1603340847750348836)) (node (node (lf 7822230220957683957892) (lf 3342673) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 15435874390) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 139104127639725)) (node (node (lf 237595) (lf 3473785) (lf 237595) (lf 237595)) (lf 1405189058262892568) (lf 132505178579145) (lf 8892402629997261095088))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 1826911)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 131952670539816) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 131407143526567)) (node (node (lf 13745439023113) (lf 3277149) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 16643981412) (lf 12148170899) (lf 12148170899)) (lf 129207314768067) (lf 13503521126143398363182)) (node (node (lf 4228128799) (lf 3473791) (lf 4228128799) (lf 4228128799)) (lf 136901614280873) (lf 14698586323) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3326223) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 12080783412) (lf 15503515811) (lf 15503515811)) (lf 17248542909) (lf 140202699612319)) (node (node (lf 82814444134824463330082835) (lf 3277117) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 136904835670185)) (node (node (lf 119307280507017) (lf 3506533) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782372) (lf 139654620758136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1062963875027697860) (lf 140203773485231)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 972894631594852500) (lf 17181941996))) (node (node (node (lf 1286289) (lf 3473689) (lf 1286289) (lf 1286289)) (node (lf 97318121824421) (lf 1917073) (lf 97318121824421) (lf 97318121824421)) (lf 1153024871049330848) (lf 6913024035)) (node (node (lf 46732801155093) (lf 3227975) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 15705112648) (lf 12819226795) (lf 12819226795)) (lf 1477220814650114056) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 3375473) (lf 102815008792731) (lf 102815008792731)) (lf 12416508055) (lf 14966972615) (lf 1657386792661942320)) (node (node (lf 3422871587) (lf 1917061) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 136903761928345) (lf 140754603065566)))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 12483354682) (lf 55528894308389) (lf 55528894308389)) (lf 16980091053) (lf 745501)) (node (node (lf 1302673) (lf 3408169) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 136349643374616) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 56631493189671)) (node (node (lf 47830836387863) (lf 3424597) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686381) (lf 16912449622) (lf 16174686381) (lf 16174686381)) (lf 1486230763086635074) (lf 1135039063399415980)) (node (node (lf 237589) (lf 3219847) (lf 237589) (lf 237589)) (lf 12416622745) (lf 1080978823225868432) (lf 811091))) (node (node (node (lf 1105927) (lf 3326217) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 16107233392) (lf 56628003266595) (lf 56628003266595)) (lf 17114325167) (lf 8523604055)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 102266661453876) (lf 7315234853) (lf 7315234853)) (lf 954875284410613892) (lf 1044962122311188646)) (node (node (lf 31337759301641) (lf 3408225) (lf 31337759301641) (lf 31337759301641)) (node (lf 12550824099) (lf 131956831289446) (lf 12550824099) (lf 12550824099)) (lf 630859) (lf 140203907735787)) (node (node (lf 6375596059) (lf 1105925) (lf 6375596059) (lf 6375596059)) (lf 16711622809) (lf 14698569875) (lf 141303956185273))) (node (node (node (lf 7379382255801213173892) (lf 3522835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 13422960712) (lf 26940786663461) (lf 26940786663461)) (lf 17248542881) (lf 1144036915530023070)) (node (node (lf 14161191059) (lf 3309887) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 12483067962) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 1117020816129196200)) (node (node (lf 7969714099905612644488) (lf 3424615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464596172608667668) (lf 7449747535) (lf 9372026984762366017710)) (node (node (lf 2214830105) (lf 13422862408) (lf 2214830105) (lf 2214830105)) (lf 103916399648923) (lf 118761551593620) (lf 140754468831420))) (node (node (node (lf 1417349) (lf 3195163) (lf 1417349) (lf 1417349)) (node (lf 128104984289445) (lf 16644186232) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 15504007331)) (node (node (lf 86321931657363) (lf 3424585) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 62129722662989)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 855785096216887446) (lf 1712209) (lf 141303419363561)) (node (node (lf 11208532131) (lf 16644087928) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 136354006106264) (lf 140203706269886))))) (node (node (node (node (node (lf 286725) (lf 17249067257) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 139271) (lf 12013854883) (lf 12013854883)) (lf 12685107373) (lf 122610245001371)) (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 59930162520101)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 15705210964) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147913) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465551376534) (lf 62127843418185) (lf 141303419347153))) (node (node (node (lf 1597603) (lf 3326211) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 704519) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 1024085)) (node (node (lf 1695879) (lf 3162411) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 109962437656616) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 1612349146650951718)) (node (node (lf 87421443301523) (lf 3424599) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 131956025983066) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 69826572574823)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 12416524441) (lf 5704933395) (lf 1859763))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 11342766243) (lf 17046683655) (lf 11342766243) (lf 11342766243)) (lf 140200551866543) (lf 69825364451415)) (node (node (lf 1812111379) (lf 3277113) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 12080414772) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 132506789404841)) (node (node (lf 10330428896601853558792) (lf 3195235) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661834789) (lf 16644915320) (lf 33538661834789) (lf 33538661834789)) (lf 893005) (lf 132507192058031)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 46734814781461) (lf 140754200232120))) (node (node (node (lf 237573) (lf 3162391) (lf 237573) (lf 237573)) (node (lf 26940786647049) (lf 14630469649) (lf 26940786647049) (lf 26940786647049)) (lf 17248493745) (lf 663585)) (node (node (lf 14161240211) (lf 3178821) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 138550948364346) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 130307900137643)) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (lf 6936804533563976614036) (lf 14027448523) (lf 62129856946257)) (node (node (lf 725166411895472272) (lf 14630469637) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844221098) (lf 12617996332616565440534) (lf 210015244501054)))) (node (node (node (node (lf 286739) (lf 17249050865) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 10200743943) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 122060489244826)) (node (node (lf 253959) (lf 3227941) (lf 253959) (lf 253959)) (node (lf 32438613270563) (lf 116558433779736) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 1603340847750594596)) (node (node (lf 117110136348821) (lf 3359055) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 139652204838996) (lf 97318524526761) (lf 97318524526761)) (lf 128107668971721) (lf 132507057873101)) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 114912858317001) (lf 132506789224625))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 810740302977712260) (lf 819207) (lf 810740302977712260) (lf 810740302977712260)) (lf 1564859) (lf 8389304397)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 11275108392) (lf 1417261) (lf 1417261)) (lf 97926681115943859833552900) (lf 131407277777095)) (node (node (lf 711652314142883974) (lf 3440987) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1482931) (lf 15435874404) (lf 1482931) (lf 1482931)) (lf 120410416439491) (lf 69826572574767)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 6107586627) (lf 3080313))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 11274616849) (lf 15503532199) (lf 15503532199)) (lf 12819341497) (lf 69825364418639)) (node (node (lf 5570224147) (lf 3440955) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 136351522422836) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 136905372803273)) (node (node (lf 101715094462613) (lf 3391845) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638464533) (lf 138554572243056) (lf 31339638464533) (lf 31339638464533)) (lf 14027432133) (lf 131407411994831)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 117112149942421) (lf 2072701))) (node (node (node (lf 630813) (lf 3375385) (lf 630813) (lf 630813)) (node (lf 10920724715757726105608) (lf 15435874321) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829459616) (lf 6778806339)) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 119860189937736) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 1071986469458690250)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 3422855203) (lf 15435874309) (lf 3422855203) (lf 3422855203)) (lf 855786745484361882) (lf 136903762026697) (lf 141304358887615)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 745557)) (node (node (lf 647199) (lf 3227943) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 8338874188302428700867) (lf 1892455)) (node (node (lf 7822230220957885309060) (lf 3162451) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686383) (lf 1917014) (lf 16174686383) (lf 16174686383)) (lf 8560262142083443769480) (lf 139104396091597)) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (lf 1405189058262794264) (lf 941365585509941392) (lf 9445818464107209818288))) (node (node (node (lf 1220741) (lf 3178761) (lf 1220741) (lf 1220741)) (node (lf 25841275035683) (lf 1916935) (lf 25841275035683) (lf 25841275035683)) (lf 1564847) (lf 6376087639)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 136350717116456) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 131407143297191)) (node (node (lf 31337759301653) (lf 3342685) (lf 31337759301653) (lf 31337759301653)) (node (lf 1532083) (lf 16912449636) (lf 1532083) (lf 1532083)) (lf 981897982156300482) (lf 13503584177088541343790)) (node (node (lf 6375612447) (lf 3506559) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 14295916739) (lf 25233924152))) (node (node (node (lf 79791760605864921497911300) (lf 3358995) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15503581351) (lf 12482723857) (lf 15503581351) (lf 15503581351)) (lf 12819308721) (lf 139652943790286)) (node (node (lf 10134659219) (lf 3309885) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 1117024664621465800)) (node (node (lf 119307817394325) (lf 3539301) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608782356) (lf 139654889193596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 140203773452495)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 118761551708308) (lf 140754468831420))) (node (node (node (lf 1417361) (lf 3490073) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 16107044881) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 13060754226330580041762)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (lf 1477224663142154248) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 3408241) (lf 120407194837147) (lf 120407194837147)) (lf 12819259543) (lf 16040714439) (lf 1657386792527724592)) (node (node (lf 6644097059) (lf 16107044869) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 136354006204616) (lf 140754603065534)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 13422362631) (lf 55528894341157) (lf 55528894341157)) (lf 16980091037) (lf 8389353557)) (node (node (lf 1433745) (lf 3424553) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 138548666662936) (lf 129205167038635) (lf 129205167038635)) (lf 55530505150531) (lf 61029808136231)) (node (node (lf 47830836371475) (lf 3473749) (lf 47830836371475) (lf 47830836371475)) (node (lf 16174686377) (lf 17046683734) (lf 16174686377) (lf 16174686377)) (lf 1486237360290627659) (lf 1080994218401956012)) (node (node (lf 499741) (lf 3375485) (lf 499741) (lf 499741)) (lf 16711622837) (lf 1728595) (lf 811059))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 16643981319) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325151) (lf 6376054815)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 109963242962996) (lf 7315365933) (lf 7315365933)) (lf 954875284611965060) (lf 1071984270166769830)) (node (node (lf 18143619751945) (lf 3440993) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 136354877866086) (lf 12550824083) (lf 12550824083)) (lf 5436448837) (lf 132507192090831)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 981901281160872082) (lf 141303956054201))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 14227767313) (lf 31338833174565) (lf 31338833174565)) (lf 17248526521) (lf 139652943691934)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 126456320278586) (lf 3154468903) (lf 3154468903)) (lf 927851487757353094) (lf 1117024664621220008)) (node (node (lf 7969822190145161576596) (lf 3457383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995733) (lf 6375989319) (lf 8855513644349823500462)) (node (node (lf 10625473221738958618640) (lf 14227767301) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 52232641470535) (lf 2089087))) (node (node (node (lf 1679493) (lf 3277083) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 16912449553) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 15772442819)) (node (node (lf 99516071190675) (lf 3457353) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 14227783764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 62129722662957)) (node (node (lf 102815008776339) (lf 3506545) (lf 102815008776339) (lf 102815008776339)) (lf 104465954128038) (lf 5436465225) (lf 132507192074417)) (node (node (lf 11476967587) (lf 16912449541) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 1794139) (lf 141304359002361))))) (node (node (node (node (node (lf 548869) (lf 17249067249) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1187847) (lf 15235080355) (lf 15235080355)) (lf 12685107357) (lf 120410684874907)) (node (node (lf 253969) (lf 3293473) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 55531981545509)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (node (lf 11215841098488869093392) (lf 131955623329876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128107132035269) (lf 13429734148748914294828)) (node (node (lf 981871590655615122) (lf 3506547) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 7583965261) (lf 141303419347121))) (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 1106006) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 696349)) (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 116559507521576) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 13208364209366475784230)) (node (node (lf 10268893331) (lf 3473751) (lf 10268893331) (lf 10268893331)) (node (lf 3557187603) (lf 136354072559706) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 62129856897103)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 16711622825) (lf 6107619411) (lf 1728691))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 17046757502) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 52232909938719)) (node (node (lf 5570207763) (lf 3309881) (lf 5570207763) (lf 5570207763)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 136904835915977)) (node (node (lf 10330428900450345598984) (lf 3228003) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 29140480991253) (lf 16913350780) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 140203907735759)) (node (node (lf 10805829783) (lf 1187973) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 5704818709) (lf 136904768684216))) (node (node (node (lf 368645) (lf 3211543) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 14630920282) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248428193) (lf 193520355377184)) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 131407411962059)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 14027448519) (lf 62129856946225)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 855787295844221082) (lf 1540282755446358038) (lf 1720444884026638398)))) (node (node (node (node (lf 548883) (lf 17249018097) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 10201653272) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 122060489179290)) (node (node (lf 385031) (lf 3309861) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 10201251864) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 1603336999258325028)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 14630469718) (lf 11879702701) (lf 11879702701)) (lf 7969930299079227113608) (lf 132507057873069)) (node (node (lf 1946378261) (lf 3424633) (lf 1946378261) (lf 1946378261)) (lf 66524279021593) (lf 132505178595533) (lf 9445818464107210014928))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 810742502000967812) (lf 1106020) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819325103) (lf 8389304349)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 112713432342723) (lf 131407277777063)) (node (node (lf 1253401) (lf 3178845) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 1917028) (lf 12550840499) (lf 12550840499)) (lf 129206509461699) (lf 69826438291535)) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 6107586579) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 11275477032) (lf 11745419427) (lf 11745419427)) (lf 12819341489) (lf 69825364418591)) (node (node (lf 3422773267) (lf 3506491) (lf 3422773267) (lf 3422773267)) (node (lf 15906218149) (lf 138550545711156) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 136905372803241)) (node (node (lf 119307280507029) (lf 3424613) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 139654083887216) (lf 33538661720085) (lf 33538661720085)) (lf 15906513101) (lf 131407411994799)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 119311307415701) (lf 8389500989))) (node (node (node (lf 630829) (lf 3408153) (lf 630829) (lf 630829)) (node (lf 10920724719606218145800) (lf 15436226662) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970829394080) (lf 6778806307)) (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 13422592072) (lf 16040468655) (lf 16040468655)) (lf 1477224663142154308) (lf 1071986469458690218)) (node (node (lf 10404368998033204142098) (lf 3309935) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 6644080675) (lf 15436128358) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 119311307448473) (lf 141304358756543)))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 745549)) (node (node (lf 647215) (lf 3309863) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 15704719384) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 61029808365639)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 16107044950) (lf 11879686313) (lf 11879686313)) (lf 8560262142083443753096) (lf 139104396091565)) (node (node (lf 270365) (lf 3539321) (lf 270365) (lf 270365)) (lf 1515701) (lf 1080978823360118928) (lf 9445818464106941382832))) (node (node (node (lf 1351813) (lf 3211529) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 1917063) (lf 56627600613411) (lf 56627600613411)) (lf 1564831) (lf 8523604059)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 138549740404776) (lf 7315267629) (lf 7315267629)) (lf 918844288368394372) (lf 1071984270166999238)) (node (node (lf 18143619768329) (lf 3318163) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 17046683748) (lf 1466531) (lf 1466531)) (lf 1053955576194228418) (lf 13503584176538181550126)) (node (node (lf 2080595991) (lf 3539327) (lf 2080595991) (lf 2080595991)) (lf 12416524441) (lf 14295916691) (lf 25233924152))) (node (node (node (lf 110512261243017) (lf 3391763) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 12483436602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248542905) (lf 122610177917086)) (node (node (lf 10403094675) (lf 3162431) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 12482953274) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 1117024664621465768)) (node (node (lf 119309428007061) (lf 3359079) (lf 119309428007061) (lf 119309428007061)) (lf 11363446580124630417428) (lf 5436465223) (lf 140203773452463)) (node (node (lf 1318945) (lf 12483338298) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 972894631594852500) (lf 17181941948))) (node (node (node (lf 1679505) (lf 3522841) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 16107315312) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 15772475619)) (node (node (lf 83418980732527781374738436) (lf 3375433) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (lf 1477224663142137864) (lf 1941613)) (node (node (lf 102814874558611) (lf 3441009) (lf 102814874558611) (lf 102814874558611)) (lf 12013854871) (lf 16040845519) (lf 132507192107241)) (node (node (lf 6644129827) (lf 16107217008) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 119311240331416) (lf 140754602934462)))) (node (node (node (node (lf 1597575) (lf 3260675) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 13422878792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 8389353549)) (node (node (lf 1695889) (lf 3457321) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 1612349146651181126)) (node (node (lf 10256524826167014998022) (lf 3490133) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8855234388183685070992) (lf 14630551642) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486237360156401730) (lf 1135037413930401964)) (node (node (lf 10805813403) (lf 3391869) (lf 10805813403) (lf 10805813403)) (lf 1515689) (lf 5839167571) (lf 679987))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 10847144904496058220550) (lf 16644104312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 12819325103) (lf 8523604047)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 116560312827956) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 1071983720075411622)) (node (node (lf 31338296188949) (lf 3473761) (lf 31338296188949) (lf 31338296188949)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (lf 663629) (lf 132507192090799)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1744981) (lf 136904835801273))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 31339370061863) (lf 14228267092) (lf 31339370061863) (lf 31339370061863)) (lf 12685025441) (lf 778321)) (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 15704997946) (lf 4228243499) (lf 4228243499)) (lf 1035937878814244998) (lf 131407546245347)) (node (node (lf 7969822186296669536392) (lf 3506535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 7449731143) (lf 9372026984762365821102)) (node (node (lf 10805829789) (lf 14228168788) (lf 10805829789) (lf 10805829789)) (lf 105015911276699) (lf 47834326425623) (lf 69826438225983))) (node (node (node (lf 1417373) (lf 3522847) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 16912621692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 15772442787)) (node (node (lf 117108257235091) (lf 3490121) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 68727060930637)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (lf 104465954128022) (lf 62127843434569) (lf 141303419347177)) (node (node (lf 12013838499) (lf 16912523388) (lf 12013838499) (lf 12013838499)) (lf 11658617006051033448476) (lf 6107586587) (lf 141304359002353))))) (node (node (node (node (node (lf 155655) (lf 141304224751857) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1105937) (lf 12013887651) (lf 12013887651)) (lf 16980091067) (lf 122060489244874)) (node (node (lf 385041) (lf 3522851) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161584323) (lf 59930162274341)) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124826914795126800) (lf 136353669906516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 128107668906181) (lf 13429788193594314162220)) (node (node (lf 981886983952629915) (lf 3252619) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339638497305) (lf 7583965257) (lf 141303419314385))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 1024077)) (node (node (lf 1695903) (lf 3244331) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 11274993704) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 131407277777123)) (node (node (lf 10671562903) (lf 3490135) (lf 10671562903) (lf 10671562903)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 62129856897071)) (node (node (lf 12684861589) (lf 3539325) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 5839151171) (lf 15168323762))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 10200743953) (lf 11745435815) (lf 11745435815)) (lf 17114325167) (lf 69825364451407)) (node (node (lf 1812127763) (lf 3359035) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 15704948788) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 136904835915945)) (node (node (lf 10330428900450345582600) (lf 3309923) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286629) (lf 17047568510) (lf 33538930286629) (lf 33538930286629)) (lf 13758980293) (lf 140203907735727)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 1531270608053633044) (lf 1153058409375531192))) (node (node (node (lf 630789) (lf 3227927) (lf 630789) (lf 630789)) (node (lf 10920724719606218145828) (lf 819217) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 855787295642878112) (lf 1859683)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 116561655005256) (lf 11879702699) (lf 11879702699)) (lf 40136939708425) (lf 131407411765419)) (node (node (lf 50031738740763) (lf 3162479) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 14966989007) (lf 62129856716849)) (node (node (lf 2617548835) (lf 819205) (lf 2617548835) (lf 2617548835)) (lf 855787295844155546) (lf 1540278906820018198) (lf 1720444884026638398)))) (node (node (node (node (lf 548899) (lf 1157564759124410608) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 11274616839) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 120410617757850)) (node (node (lf 647175) (lf 3162407) (lf 647175) (lf 647175)) (node (lf 1342097980676988962) (lf 119856968712216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15235342531) (lf 13134568224772871192612)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702697) (lf 819286) (lf 11879702697) (lf 11879702697)) (lf 8560226109437932765320) (lf 139104127639757)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (lf 1405154423310975000) (lf 132505178595529) (lf 9445818464107210014896))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 810742502202318980) (lf 15435874311) (lf 810742502202318980) (lf 810742502202318980)) (lf 12819325087) (lf 12839492371139302883356)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 15704850472) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 128108608413863)) (node (node (lf 18143619768341) (lf 3195229) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 16107044964) (lf 12148170915) (lf 12148170915)) (lf 129207314800843) (lf 69826438291503)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 101716973658265) (lf 102157552558725185994768402) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3293455) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 12080021521) (lf 127005338427555) (lf 127005338427555)) (lf 12819341473) (lf 140202699612367)) (node (node (lf 5570256915) (lf 3522875) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 139650057355316) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 132506789159081)) (node (node (lf 119307817394327) (lf 3457381) (lf 119307817394327) (lf 119307817394327)) (node (lf 93089501971846011145191444) (lf 138555109113976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15906480325) (lf 140203773485263)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 11584834534455803985946) (lf 118761551708356) (lf 208915598770236))) (node (node (node (lf 9887797121271134814212) (lf 3424537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10920724719606218129416) (lf 1916945) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970560958624) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 1071986469458493610)) (node (node (lf 10404369013426501156891) (lf 3342703) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12819308711) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 2886000675) (lf 1916933) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 136903762026649) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 12482723847) (lf 55528357437477) (lf 55528357437477)) (lf 16980091061) (lf 1024091)) (node (node (lf 9961593105864873607174) (lf 3375401) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 131951596797976) (lf 102815948431523) (lf 102815948431523)) (lf 42336097181763) (lf 61029808365607)) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 16643981398) (lf 132503030833321) (lf 132503030833321)) (lf 1663051) (lf 1135039063399416012)) (node (node (lf 4093878293) (lf 3187075) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 1080978823360086160) (lf 9445818463007429755056))) (node (node (node (lf 1613957) (lf 3227913) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 16107044871) (lf 56628003282983) (lf 56628003282983)) (lf 2089151) (lf 6376054863)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 139649252048936) (lf 4094009381) (lf 4094009381)) (lf 954873085387358340) (lf 1071984270166999206)) (node (node (lf 31338296188951) (lf 3375457) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466515) (lf 15705358438) (lf 1466515) (lf 1466515)) (lf 1679437) (lf 132507192090855)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 16711622825) (lf 14698569923) (lf 141303956185305))) (node (node (node (lf 6198790635083801870468) (lf 3490067) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 17248542897) (lf 139652943790238)) (node (node (lf 12013707411) (lf 3277119) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 119859250413626) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 1080992019110232232)) (node (node (lf 6789122479188201341064) (lf 3408231) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 6376005711) (lf 9372026984762366017742)) (node (node (lf 2214846489) (lf 13422362629) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 117112082825364) (lf 16980476092))) (node (node (node (lf 1286277) (lf 3162395) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 16643981329) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 15504007363)) (node (node (lf 83418980840616371454885892) (lf 3408201) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452263) (lf 138551887888456) (lf 16040452263) (lf 16040452263)) (lf 119310502125765) (lf 68727060930661)) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (lf 12819161239) (lf 8781650092566125297862) (lf 132507192107185)) (node (node (lf 87650737709102135901454371) (lf 16643981317) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 136354006204568) (lf 1153061708313116862)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 14227767303) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 8389353501)) (node (node (lf 1302663) (lf 3506473) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 98967321215016) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 1612349146651181094)) (node (node (lf 10256777027746147745798) (lf 3359063) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (lf 113813212455107) (lf 1135039063399170220)) (node (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 1515673) (lf 6107603027) (lf 203416228479026))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 16912449543) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819325087) (lf 8523603999)) (node (node (lf 1204243) (lf 3178809) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 12080300084) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 136905372803303)) (node (node (lf 10330320810210796666888) (lf 3490145) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339638579237) (lf 139653412798566) (lf 31339638579237) (lf 31339638579237)) (lf 630853) (lf 140203907735783)) (node (node (lf 6375858207) (lf 139269) (lf 6375858207) (lf 6375858207)) (lf 34638710399027) (lf 5704933445) (lf 140754200363224))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 26940786663433) (lf 704529) (lf 26940786663433) (lf 26940786663433)) (lf 17248526513) (lf 778273)) (node (node (lf 14161207443) (lf 3457347) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 1035941177416278150) (lf 131407546245323)) (node (node (lf 7969822190145161576584) (lf 3178861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 7449862223) (lf 9372026984762097385646)) (node (node (lf 10805829785) (lf 704517) (lf 10805829785) (lf 10805829785)) (lf 105015911211163) (lf 52232641372183) (lf 210015244632158))) (node (node (node (lf 1679517) (lf 3178785) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 17046683665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 1053968771877191842)) (node (node (lf 99516339626131) (lf 3539273) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688749) (lf 14227898452) (lf 62125695688749) (lf 62125695688749)) (lf 114912455614601) (lf 68727060930605)) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (lf 101167016493206) (lf 7583965263) (lf 132507057856721)) (node (node (lf 15235063971) (lf 17046683653) (lf 15235063971) (lf 15235063971)) (lf 11658900734477227884572) (lf 12765570287405265141786) (lf 17249067261))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb4235846d073a0bf462643bf877e058c40b8c5d13a5317e3ef82e508513176199837d18af116c1f2481798ae27ea1dfc163077e31444e78c2b063e0c844e9840707c90efe03189bf005a00ac00089b70ffe202c3d789ff13e626244c586391062209c4d488b50fc61f7c1728729012e212440d8817139e21e41aa8359077e05aa62dc7af181e1f8a62cc5e10aba1f7a62bc02d1036273c5ec8bce98ab1ca43ef4c53906226a43f14c51882e0e542354c4f863611ba626c2651395312e199837c989309ac4e54c45805e00ac6224c4789e2272c263824b13d531162ce85c698870cac1cd837c988320ac44e4b95880e2e5261fc4b10b9d30f63638c3b876e1f0261cc6310fbd30de39f87f2986b262c619c99f13392fc61d687c097b710c45b648938c6a1f8a40dc32b072a0df21e3c9cb06f300b401482db97e209aa11ec89704d5001609b81b5022a00144ef89cb046200b4015823d13ee0e945e9837f0702273c18f83330846274c1bc8359116a209c47b83c705b627aa1e3c90b005e00a43638b5d097a135427889d686f30fb41f989fb10121f5216dc063137e00b40158003000226dc1ac88b31062231c48f83cb05b608ec4488893102e206c43c884b02da2f8404b423d847a272c1188063000600044db842305c208ec448881710f205ac1e383c117b6273c195839706f108f64e5823100c6000c00089b7186630d411e8891102e309c43c89cf064205aa61acc330f3a1ec44c488311352255448f879b17be0c7c03189bf000226dc6138383139e0c844e9816b088221e44ff88170fc221243978096917b20bc45e4c339856309c4e74c3193161eba617c419010530b660787ae985700b40158c298f62262c4cf88b506a9309e195839706fd3096416891c9847209c610c94b0d19307e40487c2983b1a3460dc5c7129e25e448d4c19923a250445d4c17933e245a60ac3b10f89304e5cc88b898231f84607c989181b26ac4d44c078cd2301a605c69d18132f344c44c07805e00b43468c05975a1ec2601c98d131e25d2454c8a902d92fde262869c97e719a4346490b9372009c483c337066a009240fc9bf000626dc04b823f109614764c38892869f2024146c3a10f8100161468231026e06d408a8063137e00b40148001136e00144fb834f04de225c44c8831104e26a445a881f13a605ac199851d10f20e0c2a988170846110442489ff012e0b8c3f0481f97a62ff44e7456186420d521a7c23117ee0b545e989cf00c626fc00089b70ac2025c424881710f205ac1908bf5069e1a661e586419062231a2b0c5530ac11476199851d070515864e089b907420e0421a84330155001609b802d005200145f9451d938226e421f843d0155001616a89df026e06d408a8063137e000c00089b7000a025c424884b102e206c43c88930f6a05b411f89891062247c4be89a90b4a08c431985e10d361a643ef89ff086e0e0c18f879e800b06d4320800500cf20c44c487b0800b0b540da806700ca018c4df80050002242c48f8be102da21dc43d8813103e22b448383070e4a14742b0464185aa018c0018001136e08fc44788911026205c45688790f6a05b44c4898d0b4a19044188829123e26a44ba85e10aaa15743ef89ff00ca26fc18386170ed627ec600c6f517ff1ffc3e84bfd86422fee016802b06a92fe61d087c297ef108c1d0838097eb0bf40ea83ed07e627ec1d0880908e12fce1378bf197ce22725f7c4f117d2227a5f6c7290fc12fae2788be9905a23f25f3c82b13221ec25efc4cb0bc2157c34e4bdd9246263c4d74bd5875a23c640687c08793212c1e2c98711e10a360da82db051a0f141e48231026e04540328063137e000c00089b717aa05b44ef8bdf069e20c448f8be1012e2f744244be593ae2f8e26384f097c3169432084cb0bc10d3e016802b116626241a789cf17a61ec44fb4bdf85b6019400189b7047e22445eec817114a0a3a5edc02d00560d3c5ecc7b117572eac45a4bd7882e11c25eac2db00ca000c454c87b103e22a41474bd386560e6c1bf428d80ca018c001800102d60a3443d8bd192d622a25e7c32107e60d425e6c9ab12a92f2e251868c979319a43454bc78826020a5dec57317792f163aa857301552f0e15186f29783091436386b8977f1cdc3794bbd85f202aa5ddc8010fe12ee62a482c301052ede2a4860e976b15243e84bb38f4a0f643054bb1897a2ebe24a8492975b252c5d5c99f13152ea64bc895a974f2e243084ba58b6a1e9a5d1c3e503a6182a5d0c1810c152e7e21783e4973b11041f24b9b93221a245ccc82b129d2e5e22087f8972b0ccc1f24b938cea1e9a5c8c7390fe52e3e40b80ed102a00425c6c83112292e2e418891f0bc12dd6008821b16e92e262dc85b700492e1e2088b70970b1bb437982cf0a92020a5c1c33307c52e063a8874f01552dfe4248b7d80de20f640b883c902320440084b7b8cf614c43784b798cf619f40124b7780222dd60378811132e20ea5b9c9550d392dc6388870f01052dbe297864f0c0d2db6196840107c92d763d18b5c96d714ac2494b698022025c40a899910912d9e424809696cb20a44d04b638f3e1eb44be89ab13112d8624484850dd52d7e1d1815e96bb092c35c4b5b84460da25acc1090ba9158626586370afe15825abc1830026020a5aac03301aa067c0c180990105) (q (ReplayFast.packedGroup 6 0x272c11883789843092c5fac9eb0f56262c413894b19952fae431899710fd2f962ab8c82923b0ea462748fd805e00a465c4851865a10041b2482587520c6c23347bb812e20944284137913a23ec623400593be04540028385026e1eec47e89cf070e272c017802d0f8232bc61e88f713d6279c4138669184123f608a89df000a04dc3dd8cb5106226a462188c7886e27fc438c423194d20b61f983cc8f770e14016802b0f7620b44e788091006203462589fb13fe27cc4e9863906420fcc311835713b622d42f5882713ae24e4436c5870cc920b63dd8c4308462024401880d13f627fc4f98639194e26a441889370cca161c31189d70bd6276a3ddc3850f8a1eec4e783871396200c40686c713fe27cc4f589e70c72018e3918cad00c61f7a3ddc3850f8a26e4017802918862f4c195842305ea1584401880d08a227fc4f98365194e07e44d4825510621b1447a8cbe8ac300bc0148c650d8e275c5f589ea800b00a4015811513be00143dd83a11896274c2b0814710da273c1d08c4b13a60c84016802b00520d5445988b5117620c4413882d118e226447b891d18c632cc11889cb070209bc2118bf5079921b64ef8115000a1eec5fc83a10f8200a4096802d10362f4c1958cb1084610dc2198231106227fc4aa8cbd139609ac44f882d11fa2f944f586c518c2275a2b0c02d005621b44388827105622d444e88fb188e1582630c02f0052225c44f8831105a26a447e87e30bbe13c23ddccd30f7620244018c4b13f627fc4e9863919a2273c40d8bd3084608c465389a91062225c459894918c1334e4048803074227ec4ff8c4b0c72274c66889cf047b08f43e24cd1805a0c841f98bcf116622dc4188829118e26a44d083cd07a21f7c3e7842305121c8437a837d13de333e3d186ec847b200c4ff83a1005a00a440d8bd30656108c22882310fc60d944d48273106208f44e54ccd93d6332e65689e699930e143e14cc78846310a662c02f005a00ac31189fb0faa1f441f684170dea273c1ac85c71172279c3cc882b129e1a3a661c79d0b8d33061d087c4997f275c65cc58709e9326620687d698e706041f548a1882e1f52417c82f11412e9e39687de9137263c44d4063981a2522002c005022a277c03189f7174e108c64c8c72995b00bc0168bf2974f058c639838d0716272c4e789c11372206c6138433086e10d412189ff015626e401387ab131220c44d487e30c62190c4f789e30a5e2e9a63ac71318e9313621b881a80c700144ef8163022a018c2118c43139e0e84625837d0702274c3d2890b189a0f043e08c91070e32d44e5883112aa32e2626c80918990f0e5b288b680c7277c002811507860e1403189ff100610dc65a8c43070220c44e78955070e1f0465c89ca97d732e42638beb12b9018e08a800513be0f0c1c2812d195a32d441889551352018c4e78387139632f63e08c3d0da21b344f589d713e6279c2638cbb8e462fbe334869c80c706d408a832b17a6310c63f823108661f0465c89cb197627ac36289d7036a00bc01680290fc6018c2ef8bef04d132ee4e58231005a00a45f288fd105a227c0318268997308c412586d113d6275c4f384c7196f19a43504cb5870a04b447a8cb1139e0e1c4e58cb3995e1f02658c94911ea225c017802d00520cac5e98c4318fe08c421987c1195e272c1348be513d61b1435f89d713ce27cc27a87690d212f964dc802f0052009c3498255003e07e41b28369082a043c2f58be4995f00bc0148c3d0da22f944f54cad805e00b4404880d13f627cc31c87e3135220c44a489e70dee1a42655cc4513b532a633487230d3d0f0e014802b028e21c4415889d11f621ac41889a91952311c4e78c9110da209c45a802d0742312c4e983c306a9312e2158c4a9903092c35b4c47805e00b40148bd3073608c43e08c8104d6311c4eb4b9d86662e72654c80313fe329e31c87e280c7018c4df8001136e1f8c3f0864b0c860b644244ca58ae61e52651c7e1194326a464fc831193b26243d54c9b8ea61fc264cc38507160df419589ce98e700ac0148c72992f092c61345618ac2273a64ac7df1927303449b4c91805a00ac014814706b231f44364c8f85ea02aa646c82912752e365c689a8991712f434e4c89905a264c3d74c878c7a32163328c838ab21f7a640c02d00521b446244c7f875a1f0a63ec99f116931ee61687de98f3161c4f94c77933e252a63ac715010531ce3d7814718e3264c637c94110e530463d68723182131b636587be98d712cc2e74c698f5a319e414898c90ef265c43b4c658da2305262dc7e30abe1f8243cc32d07c9212604b816d10920efe4cc8878800b06d408a8137000a277c0ea83bf084610dc21589ff13a618e440b89f70742316c4fd87e3135220c444b88b311ea24544a48c6118c700bc0168029188a1f0c4ed85eb04d6275c4e584f1098e30f44f54c618856274c40689f3005a00a45e789cf17a63124016824b13d6279c62ec6f71791316e016802b18b6273c190835518a622ca62dc3a110121f04013841706562f4c1b2847103f209cc1628228902f18e462d43bf82c60efc4fb83a106fa0e043d283351216205c626c9fb0c2e278c4f785310c1d205e4e089b9101211ac23787c108320ba413a831d0d7e09521dfc02d005600a43d7898b1322209c41588b5113a0efc40d89cf06b2) (ReplayFast.packedGroup 6 0x1d44e284e10972143a69dcd2b14e134e60af8a48971b02ec05c838517193236646898c9a6f108c3f14d3584320d62699c21917e534c61c687b09a5f32cc4c44d2d8132282406f812a9913179464489269a5702f405d87390e121e4a694c3ed06a1349e390869c9a4b02ec05b83a51061348e2dc81829a430ec43e04d1f83ae199268eccdd0d15346e05d80b7070a20c268ccbad0d15345e12886bc9a2b094435c4d138ffa1f42688c67f0f4d343e31c87de9973128c65c4b6596ca2532686c3ed1a170e6c19583649a13161c3b54d078b0e1dca675c0bb016e33aa682c4c70d41340e05d80b7049609f2680c40714a933fe1ca847099fb12843444cfb893212fc2784cf98b4e204267bc4950bad33d637a87d699e7171c3128cf18b42168c5bb4cef865e0cc40124ced8ff61f4240ac99910292dfe5bf809696e7131c2c3876b12e226ac5b94ceb874a0a1a674c59d14c1339e05d80b917193396077835299c70a043908ce184621a7a665c32114a9331e318860a997f20ec0374c2f8856119a603c43108d92fd6364838d14992f9e251868890270c94408c81310212f1626385e0971b10dc2374901812e1cc4427893512d923f64cb890091f712142a384b8918f07e41b88368916b16c4305471590161c5244ec39d1063092c142482b883630ba414c24f0d6d209e1ce837a903f01cc03a80bd0e3a1e5a38ac7d10e2a1c4c04187b388361f522efc387009a051a1e3c4370fe9056e08a8001078e272c0ad8389139e206c4ef85df131220c44d488c68bbf1eac0004503882e0d9a1bcc4d70d69056e000815b139e00144e387af1316209c1cf88b517e9056e0008be713be0f1c4e5815b13ae01944df802d0052000c4db889d11f609ac1378be311fa0b5418388ad1026223c11f415b800a271c00089df171a276c2f683ab022a04240ad81df03aa05741e389cb0bbe27ac01680290f6626244c5898d132220c44138829105626a44a5893b113a09ac137823105aa0de44ff8c87103e329a1bcc503178a0de435e85090f4217525e2c9c113721d543a980aa8a0727044dc8bc50a060de2485ccc71169207e0dd881e8bbf000460389e6878f04541e383850002242c4eb89df19961eac65f89eb131212f42ef824b10620dfc1c089a90f4610dc35e89ff19bf1c843ef43c7800a271c1d18001078e273c48589d713be0454016802b0f5e332c4c589eb104e092c45a837f063e0d521e3c005138e0ebc48589d70002277c1e38ccb13d5242e0008005138e277c670890a98f30c6c234490b99be277c6718005138e015408a802702be05740d1890b13b6044462280d7122a20c44d48115118e0df25fac11518f1242e000890b0d922fd266ecbad0f55242e08a8ce3000a271c02a815d01fa242c2578cdd0a21242e4dc8027121533760008ce3000a271c02a811502be05740ef80fd19ca2fd263ccbfd18f1242e012890b19b933964e089b9004e135c26a80ab004a092433c828505da1ada671c0050746271a66fc001000a271c4ef8cdf19c317b448b4cdf8002277c00289c7075e015408a815d0212245a66ec24306fd245e4ed8c45122e209c66dc98b0f55336631c8cd799421f8a66acc670f5532fe0178029197d334e4bc88fa99a3136435e87211945332e6588be299930cac1b44cbf89e232c647d882b13221eaa655c4830b9d311e11886bc878f000408a832b06fe08c412583c697c700bc0148be2971b1ebc622894f982e262a1bcc02f005a279c34683790cce0e4611886b6826f0e9c3e1411f8cea1ad2000c9f7026e000400289c7023e0e44664456184620dfa1c8c02f005217bc2f889db13ae277c6238c44823f0e143e04001826e27dc0008385022a00bc016802b0052047c404880d13f627cc62589d306420fcc1ab88b51172209c41588f7129e32ac65f411f870a00144e388091961018e606899a8003273c09b838513ee00144e38115138226e40138b8d0f6e0004401880d13fe27cc31c8c4317a6018c2b0845900b6057a000c137000a00044db811f0722218c4cb88be99571b146664b8d971a277a09bc9f7026e32aa662c83112aa1a82655c005138e277c1d3802f00521f043e185f11956275c623c9171236209c41588f7129e311c27a4cab8bde32aa657c739177504de4fb89df198a04dc4e78005138e04544048803101a27ec4ff89f3195e18e4017802d00521f1403189d70b0e13d462588f713a6209c45a8bce80c71b144f3806313d5331e4cf889898f3312c4e94c47988e31e2662c005074e271a65ec639194e32d65ee85e0847b263c491413793be08f463f8005138e04542f789db026e3312659c9ab123d08f64ef8005138e0ecc08a8809100627ec4ff8639195e08f209bc91b105604da5c6c005138e0ecc5c689ff0ff632c64fd87c5195f17bc31189da971b00144e383b3022a331c3e285ef13b631145c68ca6990708c45e94c49979a2522623c6bf199930860ea815e800b045400289f7188e0e341c589cb139e308461348d7812e10a4426896b11ad311e4ef800513ee045462389ff0f5e10dc40d89cf005a00ac014898b1322209c41588b5113a0d5418f837d07060e741188c48988f00b401587af1316209c45a8c83188e273a641c7af131220c44d48c6390e2206a630c4c70d39313e2d887a6988f2ff41aa89d3063e312c215839d0706))) (q (q (ReplayFast.packedGroup 6 0x333c1f14e7b80de129c41f88e7930e239a73cc3ed01ce0d4a472c99911c939de20387d29ceb03643d34e738da217c43e34e71897a17a2737c0d5033e0442736c1fb045939ae02a81569cd307542334e67840608041f14e6580aa17c40af4e638dea2672031c0630f9d26764cf899d0f9d39863a487f89cbf0a8c1f1495b865a0f8a4a5c7230f5619a44c58991133e25e44a5897712b61a2c3b6869f041a0bf44acc23104f9248e0e1819d03c5247e3b6820d05fa09f2439cafb06660e746258873160e2974510837b048e247c585824b160208c408a892312b22c1472ec6cd0f812566199839d189604541bd823104962c044398b0714ba2884123891f16162bec4918aff1952255c4cf899d12b21f02727c3ed0f9d256657f839d06660dec13a846907da101c58486f70f9d248e1ce880d1c9e2c144d787230c72263c49189590bca1e6434f4d718ed625566b88954923f200c48f4e5b8da21f12439c87315f52de62968492923f1fcc3fa857503a202aa439c87316160e74199837b048e312c08a87ab131626244cf89ab133a247c5bc81c903a22e745ca87f507da2c2440287cf17132c145c0c6f715fd2de65108a5d01562de43fc8b8116052de6318864f0bca26362d28afc90e70e74199837b04962c041188c4b022a1eac4c8898912f226ac4ad891f10e62b9c26386a10f32179a439c9dd14ba2884199839d18960dec123824317121c841258b010e462c14581831b1cb62af43d481150d9e2de454585f70716264c4a08873131226ac48f898d131e24ec4c5899f133a18e42f484bd1cba07540a28665009615e42894e5d94ba2774237846710160fb4202840316121f3c04186f50b221e425bcc6cf06660e74625837b048e090c18d8e5b024a01545bc82870e320a6c1164e5b88022db423383e301b607240ce829b16f202ac72d80830e161baa5c4c39d06660dec1258b0104860ccc1bd8231144227743d58d591322190c4bc8afd12b61a7c3338b889cb7148c2968083004a10140ba83e49cb31f3c72bcc3312e53956118811507011c661f583e303422e1238bc71701021c626aec0e31ab9394e1828097108e22b2476c99711d9394634586910cd6129a727c80d10062c145858d0f194e1c8c2118b011c9b092c1bd4e4b84a20e0a724c07f00fa1c6a723c5b10faa22d4722c607059e06845da80829c87131c71fce3f0f5539063d78e3f9a5e17a268ac6791a2938f626d85650ae61e4271dc6370cca38e62aa85e09c6f116c228837a98131eb460486a09c6b0da41b281a7021d38ce21a812706f938c62a685929c5f1b34690497f92fe1e7a716c4a315d5323e0238c8e9c5711046fd4e298e8e389e22187f29c4b1b3461d4e23888e1fca710c4490fe9304e10c8c131ab5387e51e80aa9c3b19a459b4e1b8342183a423c997108d304e60983509c33121429a4e17964a17ac5754e158d3a31243444e138066069c63a4d3f8f3e34fc2f04e11806600dc2eb4def8e7e37ba707c6c11b4d20ee03787311076259e4cb8966993f327c48f4e0d86420d42705c6fb0d1538263fd87f09c0f20043df4e05901a1e5a701c6cb1b95380611886a09b2f02f405b84bd098e365a6ffc6691b2137f66c28a809bf70ccc1c14cef938a28246774919931e24626fcc3e10f4d25364c7894c97132e243d3486f931e21ba6f8cdf1136137de40187c29beb203463f48f9931e23e26f9c10306cd37c65d4869c9bdf20143f84ded8e9237ae21b87f89bd31ba41f54de78e4637965368de38cea29c2483c9c51412241a6f0c3370305377e33486f717cd377619987a69bb71bd439086ec9bb327145048cef0f4d375e1da84669bab366c5404dd384320d526e8c4c71b9f178434e8dcd975224926e5c0bd016e282404e85130a2a12bc270406780ce25526e4cc0f0fbd371e05d80b90846360a6d4c0bd017636a26e2ccbb1a921f8a6e1c1591491369e05e80bb0dea369c3c84dc1901629d26dfc97912ed36f62638dbb8b0e13b26dcc32d0f4d36de19887a69b6b18d46ac4db3882e29426d8c4c717dd36be39184c7196b32d43ef4bd7817602e41d68bd68b77007c01185ba9097212c04b4c0b98161eaa6d6cc350f5536ae04b884d12d621a408e4da98e42350c3c94da78e6e29c26d2c097109a25ac44181da9b470e542334da186561e9a6cfc38b0f5d36763a48a709a370e3468d8a4c9b371ffc1e34d998f5629e249fc941127d365e2868a589b2b1ce43fc4d938f4a14c45bd83e10c21364637b86889b1f02e405b83b30bde35aa6c6c4bd1b1704542f44d898b361e9a6c3ca791b0b200c05d80b9086e360e1d0846e9b0302ec05c84670fda11c26bfc1150bc935f622087f29af732cc49b4d798d9e29326bbc6f50f261ce45384d75813a026432d4d738ed626a64d48d71935625c26b7c75f0dd535b61f684669ad704240b04d698e4635626b3c42b14a9359619a87a6978719f45e14d27897a349a6afc0e71abd358e39087f29ac3040c1b54d3b8ffa34ea6afc4950ba935766a087a69ab708645e44d5999421f7a6abc7230fbd355604d8073004619ec37987a71aa70ccc1524d5184b21db26a7c6f50d110f261e480969a9b32343d54d4b81e20d526a4c9af1a8f263c4ac4d458cea1baa6a1c70914e1339e3ff8ce69a83007c010867e9a7f24844cf897e9a7b02f405b809d1412) (ReplayFast.packedGroup 6 0x3c4e30b8b249e23159c2b885129e1f0a8c38c4f0d8b0a15fc5bf4f0b821610541b34f09871a01341374f078c2e2ca2782c1c703c53c0e17982f704153c0612786bc9dff0a8c74c86ec9dfb3a643754efb8ba6175c25785f89df302a42b68ef78de626e41524ef58d821ad2779c5710ada124a778c5670b2d3bbe2b884e09ddb185c5904eeb839a060a774c6790cee3b7a768ced116813b9e2c3804d09e53b962ba875f1dc7029432d4ee1806a00cc1b446578cfa0cbc3d346538cae029c3294edf8146027c32d4edd8ef21df43754edb8b6619ec3d34ed983a204aa76bc6770d693b561b3836d065e08a202dc0b700b53b4e0b0850900b53b4637b8b2c9d9f27e453c80828313041c2e981a90b6a0622762cec51d9b1bdc765c61716393b2630b8b0c9d8f19ec33e8024933f3b144cf4ba586622e92762c7cf07e63b0e30b8ac09d830af43764ebf8c2e24d2736c485096228b250cc01f066228625cac6f71585291635b86bd0a021b6a520c3f30dee28941e187ce947b011402383809473183c5168a3580fe060a518c049008e1af2516c6eb13721c7a514c20106f5289610c8bce94431bac4dc871f0a9e176250ec5b10ba528660818a1586d20d9c1658228942306bc4234a0d896a173a504c5eb140f1b143e249bd8a62124a4dcc6eb05861bca4d5c6ed0dd61e9c2988207066e25124cfc61715ad266610b8bc8804b27d4012498793c2261a4c2c9dd1309260e4fe8982930327e44c0497f940225fa4bec9f112f925e64ec897892d727444b54961939225824a3c9ed128d25164f48944928727344a1494193aa250249ac9e51269265e2158b9481572714055492f938a24ba494c9c31251010e0188042807326ec01c48db804e236a4c7c0351cd9016e018805a80af00c402b405980620162028c0af00a1013e057804e80a702bc029405180760142027c03b009d014e01d8052815726f4055401d803a02aa00dc01b0155006600c80aa804b28e40124987944a00924c2ca210049260e5208024930328f4012497f948a00924beca35004925e650e802492d728540124961941a00924a3ca310049251651680249287284401249419432009249aca29004924be50480249253281c01240a18142009204fc09f004901260248024808f011c01240438086009201cc0390049236e4dc80248147028c0124045808a0092037c8db00dd004646d80109073236c41c4097926a025a410c9351041221649a8884908325ac420482392d6208a40ec96b1039215e4c388569033261c40c488b930e222a433c98710cd217e4c3885e906f261c41b4673933219ca493c99912c1244e4cc892e9207266448148a59332229242ec99910b916be4cb85ae91ab265c46a48a3932e228a447c997111d218e4cb8862910f263c44348e1933e25fa068c99f01a123764cf89289193267c464487d935621f2422c9ab108907de46e81f6838323740e0484f91ba213a467c8dd119d21d646e887490a72504429484d9282213246fc941124d12064bc84808f3f26143cf488793021e7a43ec97d0f3d21664c1879e8ce7250c3394857928a19ca42ac9470ce516be48985ae8903237c240485391c212020fbc88703ed070643e81c081a32154068484f90b20342426c85701a1211642980d0812f213c04b4841909a025a037c84500dd20fe41f806e90472104037401190460042410c8210021207640e8010903320640084e158cd2385271ec0491c7935760708d5c981319a46044e038bd6380a463c335118d207e05d881e9ce70eec7394e4b866a392a732c3bb1cc938ce1cf8e32860f02cc1834bbf8cea2efa184c0b30611076e05881da81eb00ac07a40f7805603da182c0b306090876016821c843f00b410f4121807a048208ec03d023908ee01f823a847f00fc11f44cd80821332268c04109a1133e02084ce895300bc25444a7805e129a255c02f09552f0633c8bc080a300a4028404f8052013a2c4c0b50b11014e01480529cdb0afc7364ebd901239da75dc3ad10a12f5e4048bd69c6302f47184d2b8ffa34aa692c6c71a49165e05e859689c3012427044db8092136a26ec04909b9137e02484de896f00dc25b405b8086016a2ccc0bd0b31164e05e85928b2b02f42ca410d80660432087c033021d04460198110863b02ec18e40578086015a02cc04300b1078e05c81e2977b01245de412b808a04aa089c033022508be01a822e84ab011c12a44b9806e12e225ac037096912ee01b84ba845b00d41164229806a08a2115c0350455248e05c89229cdf00cc7374e198a8e386247dc03711f53ae61998e4c9d6f01540af4eb58a5e181a759c58b0a193ac62ba85670f293abe272876a9d5b14bc33a874b0dd521ce21588729d5714bc2bb4c9399261992754ce9f0f5d3a9e02a81609d4b30b46874ea38dc6183a45bc98f116d3a860ce846a9d3f26744c54e9d839a0f9274dc0e902813a66385870d01053a5e37a876c9d2b0a6c1f14847908e025a749c5790cc93a4627984f508ea12aa747c63f0fc53a3607783fb06a539a617e8e689d1706641a9484380de24d44214e898c8616942f04e8799aa25d2742c61715f93a0e2c38d731a1d25de234846b05fa07543b9866512ee25e449e4e81838e11ba72cce590ed539fe3348afe902b205400848e9926a23a273ec305107b01bc41e88ae999f)) (q (ReplayFast.packedGroup 6 0x8644fd8a7b147e03bc0748fb907da383445c8c7d1882334c7a8826b19f62f942c38f9116961afc59e4fb988d611a40ea82fd04de226444f8c7d127e38341f78fba9da72ad45848219064226bc4d9889b116e24fc706835507da0fc41f78fbb01ce2ad453e81d51f722a6c2f783b90baa3b4c3e44fbb93f629ec332853d126701bc499862e9f73075409d83a108e20bf41374e47877a391c5408e1b1615391e7238f4090930b7c4244e458faa1f44722860a9c8f0c841de8e471c353ece2b68e189c8f1f541f68a611aea22d46e38163194e3ecc1e64e1b8faa1f4416785b11c22391c70d81a701062ed43078fb781aa3baa70dc2cf0b6238442e985d70bd6153c25a8083090a386a7dac7370d693ece46789b49f6308647974faf8c4a18845be4fad87123e2e1908f8a9f570d543cc85c30d193ea630a8b7c9f4f1e643454fa58b0213d27d1c20f042a33c27d0c4a316613e7e2d085a3102116b62d688189f3b08643348d5b174e3e6e3468b670a822df27cccc77043219a46ad87230d1a15047aa8f978e0e01bc4b24f95809a212c27984f5078a134623a84d09f2729ac5178b7e9abf31dc63e868d1abe0d527c8c237046a2da27c7c1d508d93e3659d8c0f15593e2e1f7821506a13e26137826d03ce08fa7c3c6151d213e1647688e29f072d042c38af097172e2c4c44f8197ba1f7a7bfc3b90f913df64708f7b935a1f7a7bcc57309b53dce57889d914b23cfa7afcb4114ea27d479f4f4d9022216c30c86151e9a085465f485787122ff43f18425084e1f7c3cc87af1312264c659893f0bc217947aa804108fe1a542ae8f5f1096083c42b4f6b91c2336a4bbc9771a522cca7a1c3010ee134a64f48a6594d23cfc59649779e8616f478b897714ca2c9c5668b4f13f62c6455a8b530b4a303c10c8d2894cb299478fc9e11ee529967b58a651e3e27927bbc427084a2dfa78fc3210b4a21f44c48f1f0f562aca7bac7a306f93c7e19085a510fa262479e8c0f87121eba532cf171ea6303c4f2c9e514ca3c7a607cc0f1ed134a64c58989132631f46598c0d127e17842f28f5f0fc5303e79e83890f5e303c6944f3d93f229e479f8b429a531f8c21182190f320c842de8f771e7a31f47ba8f3f017202ec53c846d071234a27bac7e3004e27e41c487af13123dd44c94f3d93161eac3ea87d113f229e479e4f778fc62d0c4f783890f5e262c4c4899318fa3dd6659893f0bc23d7c2f249779e2e25dc4f08b191ee7298479f8b129e8b2c541d08f25162125de4bb8f449ecb03d440e8860907b20f41834f258d7e1f024bbc5a512ee108c7b28acd147e29ec4fd8ab516a60c8410c8ca7135e22dc11e88870bca19ac33686190c2a3c947b3c13715353d967b584230b4a0c847b38f691ea60864336866b084616943d48ca7135e26cc45b823d127e186430a85e10bca3d5402080011e4a04dc7b2497792ee3dc67b58acc9edf0e841be4f6d822a0df27b5ca5113a23cfc563497792ee2ad47b4c9cd1ec3293479f8aae92ef25dc7b04f6791c226b43f18f529ec30c842d28f6710fa23844a489ad0fc63d827b3c6150c3208642d2866b0cda3d9c51f8a7b13f62d4c65389af026e22dc11e8a9b0bca3c961c381171e4a38327b3cf530cda19ac10c83210b4a1ea465389af135a22dc11e88c90bc2179402080010faa0fb41ab8e0d079a03041c38167102a219408e41378bde04da7b2ca951492272479f497784320c842d287a90b7a25dc43e879f11c234fc4a489371166237c4d685e500023d7c7b0cb5304323d827b1c85f107d3d86798868a9ebf06ec7aa8041084a1f7c2ae8841108e21847a6c3210c32185465f83ef06ae3834060838701e925de10c83210cd219ac3368f4d147e29ec4fd8b3d07421f0c3e08a090bde1afc57b8a9b1696161c1c3804d1ea231f4706835507da0fbc074897710220fc47aec543197d3d4644c893904de19947a7c2fd03aa11ba7a6cf4f18fa23747a98669043216947a685e1124a334c6e383a10f861f042f785eb1eba3cfc3ea89c907da3d427aecb3715e22a5435f804d16823d6e2c384f29e9b19ac33482190b4a3d6c7a685e49eb7010421284270c2a186446f8cb3136624dc3ef8f550aba3d5c04b87bb108225b448488830e6214642c385ff0cca0f040ed8f51870e38327a6c4bd022a0e847a687c107020df417b86ad1e713d3633486671b8e3d344f68f509e9f169449085e51e9e17827acc6c50f7d3d5e02084250fbe15741e484ce9eab02d405886649e9f12f44d68f4f1ea728045408f3f168d3d3e33486670fbe1c847a789ed14da3d4679f8e1c9e9f04547a6ce4b1b8e0e841be87a5066e38443ea8a3117d620aa7a5ca65003a006400d89349e9317c409b4f47864223827a1cf430c263d164f28a65164e3c7e79f8b2082d73c7c0b54f4396123d064ee8a5d16063cfe3e887d51e7b106c5b84f3b884a36aa79cc33504a92fae5da84930a9e1f420b2c1af02ca05a40ed8beb02393cde0ed882311053cd62678f33802223ca798c6f50fa13cbe1908c7d11c20d54706866b0cda03cc07683ef1e5b20443108cbe9e572b043198abe9e532c2c793c61316513c961f78b769e47184c5924f2195a6184c56b4f1f877e2d9a78ecaa50c262aa278dc5a50bc93c66643862116fd3c5e78b86350c722c3278bcb1b0c662ca278ac2950ddd) (ReplayFast.packedGroup 6 0x31042ef8fc29e9f031c09045df88460e841c3828d1fd22bdc02685df1e9e09ba7f4c6c50d962c6459e8b4b1fcf18e46ab4fe38bbe198c27a4f699fca0e1c078832106aa22ec63788b3181a22e462083ed1ed23f0e6538b189ed3108c1d0846908d60bf40ea82671caa050279dc38713f629ec51f8d9f13163cbc599491584020a921a4cab51ed20e141c48b4f069204b453d8a3f06423f8c3e1828d163217c431c859d15ee2ccc10c835701e603b448a8921135a17842f284c3194e246e2138f3a922b128c4fd8a7b147e31dc47086910cda19a43358621167a206435f883f0df62d2a1a4cab51ed20e245a7838506920d1c4fd8a7b147e0c843e18b190be218e42ce8af71666128c2e38915123632cc606887d173217842f28ca70fbe19a426181bb084a3f0a7b4cab51ed23f9610c8b329ed33f8c7b48e0c9fc722ec61288b3181a32cc0968a7b147e0c8458c86390b3a329c2f085e50fbe21f4213842508fe2ccc2ae86951fb13da655a8f69169e0fb44fd8a7b147e2c6431c859d1fc61f8c4d68fb116653f8e58c859d077227ec53d8a3f084611a423582fd17f2053c1c08b3304623ec444c82669ed327ec53d87af131631f47c58a3f025a3c647f08425084e26246068993127e391c6944f198f5e262c63e8f8b1c8e264c49f8989181a3c647ea49778b3a2c62254ca65095225da7a9c0f301da32fc41f8811106e08d4028826a895312a47a94f3d8b3a2c6a254c4a91ed1170e31c8aa68953170c2548f3c9b8f0c845be881507de371a7ecc7bb109623cc433811d01da133c42ac4a30b8d170e25483211ed221542e187af131626444c4899318fa3104606893f17f6391c7c5835501e23f645338a2b1fc23c6621384251a5334a40ed8f189fc30c843d7898b18fa3e2c5fd8989181a264462087e10fc618fc31e8fd71f953f661908c7d17f63b3c797803b007e09aa767c0af016609ba2e1cfd90846109c2128a7913f221542e18fdd0fbe3b3c394871516913b3e42a85c31fba1f7c5988a77147617ec4238ecf117222cc620864114ee28ec5b383bf012e25b444a884b13ee0c847e5806907de3f7c2d085a302da206414583d09fbf21f43368669047e1cc418182669fbb18e458b4fdb847e099a767ca7713ee0c847238f8b1c1a0d5465f83ed01e214dc54c839f08d611a40f08ecf05921f427ecc8550b86329c58b4fd785b20b8c1334fcd85be2dfa2e1cb3114ee28ec4fb8321135e26b44a688b71f62170c1aa4855864200b410c820f042a2cc43d7898b1312264c60b8c7d181a24fc7238a6714563f347ea87dd084e109478c8d2903b603c47e58ba70c423e8c421847991c2171c23c88549fab1ebc4c48c0d0fc618f431f87e1131631f472388c9182e08541078219005a0c843108faf1f46210c5b388e10e5e0b7c42a847907960d342e34fcf88f223822e1c7990b863cc43474fcd8f5e262460687df0fc218fc31e84251f973ebc5b34f2f98fa31dc19082191f563cba6e3c0c7079934a67d7888089533f543d984a90c7229844f08fcd0fa112a67b483870952371c52487d10fc62fe42f886f51f9626bc52c8219129a3f42254c3211ed212a41c38d290fa23f2c7eb894912a232cc6068c25127e1f8c21384251f9e167462285e11eaa21f4020855d0d2a11fc3368b671eae205425180ed0b8d12a63d987d1095218e4272ca6113c23f32254c3870fa20e143ef89af136226cc4a688b7047a36fc49f87d507da12a41ab80e709ca02dc05c8a4902ae04547a08a6089cb1bd47eb8bf913d21c545488b2f0be21dac2c38aec89530e1c0168219041e08541a5823d12322c3c7aa859d0bc218943108faf110e17942e3804108fe32fc0378881102223ac08d84a903b613943324fd78dea1ecc348868b09463f5c5b88e1d15e21b141464fd793923d244ec4fd59ed234a47ea86391e3d3f3e4f08fce9fab1f447e58fd51b8e1f543f183ed135e22dc7064fd59ed21f4437a83210faa0fb47068c1311722e647ea8f3f13da0a343628fd113b13f56146868b0d22387425186c515e13f0e1f883ef1f853f4e33a86ec9fa3128c3484d29843234a27e5c9e914d21ecc7e54fcf8f663f365b88b129f972dc45964fc98eda1dac1808f0c9f8f19f414c86ec9e8316742f24e4786420fc4079835294cb25dc7238a651e822d4a7e2c01d0032011a7e1cb67012e2df44b687310df214fc3484f419ea23d02623cc4704d53d065848ab51e822cca7e0c3bf114a0a3c1e88fbf818605b27ccc04d09e93d065a785b107121ebc4c48c0d0fbe1c843f18423131631f47d68993127e31dc4fd8321077a08647de835507da0fc40738b451f322cf433a87a7066a0cdc4c185310dd626e437986f5054a1a441738253092a11a435b86bd0baa0e7c28085f894cb29947a04f9b8df216143b54ed3843219a46ad872f1f3529967698a651e7b0e2479e4a659da61f541f68f3d1f7a16c47088a649f7b08647dccbd91c193ede37a84950d213d9e10c86909ec3106c4158bb50a9e183c7db85d69da716c47088f609c8f25dc2fd8e4716122d4c2d88ed31ea318e458c4ed396662c2455a8ed3070e3d9a769cab516122c6410c83211da6329c21183a1026e1f0c54d85eb15ee01347a88355117222ec6208c6f04d639540a14f5196122c6409b8a9b07421f0c2f58af7009a0a3465384270846)))) (q (q (q (ReplayFast.packedGroup 6 0x3fe45b3823d1d37157464ac5e90bc2032c08e44fd941e272c5258425084e0c841f984fd0f5e262c4c48993186631f44648c0d18de18a43e78e0d06a6189c15c80e91d362df44118cbf10861f7c5b3887b1146258c394816d0e0a0f44109828e89fb283c4e58a4b07e61ebc4c58989132630cc63e8c0d127e18a43e78e0d0c4e0ae464242659fd60d24132901909fa0e1c8058425084e0c841f98bf90bde17ac7a78a47138e2a2431c8c951342266c4d288b7047a303449f86270c52321480f821510ba39561ab902301e9325631c89c7148e1094213832107e618a43e78627204a2df47fc88b7047a395464a901e9cab210c4b18b7d16ce18e43948e550e0940963818a9089fb09941c38afb0c72296c4ed900b084a109c19083f309fa26844cd89a5116e08f4606893f0fbe189c3148c85042a0d5c81180f510b6218c423811d0aba17a2811c0c10b521792642cb7d190a2d9a27ec63914b6276c8058425084e0fcc31487cf0c4e1bd480d8b7d10ca22047fc8b6703b608f427e89b3127e38ee3328e3b0aaa16a408e85e889fb13f43ef501b8e062bfa80cc3491fd609941c48b07070e2a647ee8a77147627dc212842706420fcc46688b7047a3e344d2893f0c4e18a48118389160e16c480c821906ae039c2e94f8d87120e1c466823d116e3f74212842706420fcc31487cf0c4e406c49b8c0d1f1a1f7a811c5ed15ea407c80bc85d16fa405c810c21506ad407e4408b6703b640762bd8664a0370e241c38a77147627dc58b901904321c0c1ab8b7d104622045b3886103b603d42d48e3aa0330e245984f8d87e61f3c3138629119a08f445b8fdd14ee28ec4fb8425084e0c8458b8b311cab0864381835716fa208c5b388610aba03d406085e8919b3f7453b8a3b13ee109421383f3134218a47fc87cf0c4e3e345be42659122108c13280b1015e02cc52d83a1026e291c52f86391eaa24ec437889b028a39541364265884617ec132886f11362334467803d007600fc0a283a103aa11bc17e826c919f0fcc19088b71d1a38341078f8b17f6109421388cf133619043138ff0919f0fcc19088b71d1a28947c58e0d17f6109421387cf0c4e400c65f8843108e258c31e901907a2233c4da87df0e521c1280cc8b717f63a343138cbf1146403e107828e919b17ec4664ffb97f23d3e2f78a8c990b18f45f286271e6e1992466c3f3116e3834107832106a63e2c5fd8425084e18a43139003197e2df441188a3110221840ed80f5000e211c31e828f07a22334467893f136a3212132c5fb119624ec4d089af1ffe22e445988bb188232cc6378ffb04ca010401e803b028a197c2f48a2284cb3d1431383f30f9e18a42fd8e9b04c93d160158029000a050a132c7df19660fcc3e786270c5217ec34b8be5174e15743948665084a109c1f98265042a0ad47a285e90f8f04d41374265864232fc421883f10ee22c44b183070e0a08647a285e90bc2045c09a85a702da099440c81ef07a113f658183a109f91a5e212842710822d9c43d869689fb1c842a98ba70e522c0458286750d7e1ad43c686eb0f8e151427e85929d37109421383210c7a18e432f884116ce324443d886916fa0abc1e8816d1e9e3a6a7fdcffb2017287c09b8a0a9ff717ec7ff88b9188222cc4d0862707e61f3c31489af119610942138ffb201e3fe43ef900b0d2e04dc4e346978c4e0fcc3e78629084e0c845be8215055e1c0c15a83d102da033c005800d10fa19cc34b8266a01717ec4ed900b15f5403e212842706420fcc318863d0c722d9c57d89df201d3ffe1908bfb200d22464488fff1341224680a88911fff22dc6338a251ffd405e07a80c50182179458b501587e629dc7de8a66985713d452b4891864230ac448802b005200145fd9013917631bc0a148919196189c1f98629084a109c2fd83211122002451d87af131631f47c58ff1a0063fc2448c5fb200e22f44ca88b91882232c1f987cf0c4e18a43d78b0720262d0c4488f8d8e062cc2448c9af0fbe1c8446586f5084a109c2fd832116fa2d9c5d38f8d0cea1bb4144889107a1404e212842706420fcc318863d16ce403e5be82af07a2058c45a50079196189c3148425084e0c841f98e0d1f16400c1078ff190863fc41e84c2b9856401a802c425084e4012615c3210c7240448078c2b13ed4046020803d1c8228ea807c62707e61f3c31485fb201540367068f8b041e2dda805c6391196109421383211ff63fe45be8f8b055e22cc1e88cb302da40262d480c70bc9401e3138629084a109c58b89df144640163d7898b18fa3e2c5be8b670c7a3fe20f9c1f3047d22465be8843104622444578b6712c621ec5d3872902da0c1c382800b04323f6a801c3211f160d4c41180c3200321ec0b64fff8f5e2cc27fcc9af127622047fc8b669ffb2f647d64ffb935e24ec43d8877108221fc31e8ff997ca076c3324ff783b638ea7fac9a1116e3fce5128b349fe322ac1474fef81da0d5a34ccf8b055e1a644594fed8642391c1a980ed02d93fae311834890b32ea442c4c598c9631627f4c55d0bc13dc63808b7686930d247b84f618fa21f542d88f611c893da633a86bc94cb2b243918ac48bbf19b43358814895318e47a0434994ca12a455a8b5306922a6c7f285de9e7716842d188148bbf03c419083871e762d3c7b48353117631bc4598c0d1172) (ReplayFast.packedGroup 6 0x1f0c56185eb1576013482490450f9e26844d1894d11f236fc8258b67012e2df44b689990e620c0c683504b97ca15742795045949e284c4e787030dee4112824c3ed07ea11ac5be892316ce22d42a981c70cb5411e3818998a08b2df45648b670d7e2e9c562503d826640f4821c9af18ce40fe3d58acaa07b04cc5658349077a2b3c3118abd149e284c4e78a9f207e0e343d7898b1312264c6198cb3127e3fcc3f18629084e1094313903d159e1f7c39087e308461f2c2a98c87174e157439481d5158a2b1c564867520860fb43e786f50dda0b0421081a1116a196c05281d11c960a92821c67514a227442368313063240dc55f85e9022a392c15286ed177e3a642988173013e04040d45041949e284c4e78425207b40f45b3503f959636b45278a13139e189c3148ff30fc61f7c2138425157e3fe481ecb7d20770fd43e78703158540e62a28592a06f294400c801d003625aa81ac1af03b53fd6365828c9fe718e455f4133869204cc78381330692269c467813306920e241c38617164a13bc09b8a8e919f04cc1a488cf134f185c55448cf82660d244678617134e266c6068feb994e2c324d3c6170d31233e27783bd084e10947df87a9119e22e445e8cd3134e267c31485430c2e278c5138a63026e0e8454787c31c2e2c34026890b16fa40d2467c4ef1f7e185c5138a631ffe04dc4678a8e9f7f185c5eccb2514c6278c5ec8c69200d3d665808723160913be3118e8482673fac0998ab7161613bc1c483871fea2d42277cfeb02662c2c2d88ab714fe27fc2fd832106920fcc2778629205a2d447f988b9116622ec45e8b9919a6190463789a7079a0f2c3e782af0c4e208c43d80c7026e2a747ac85eb15f201340a2814303ae3efa063c1b5018e05b27fac137153913be7f58133156e0d247fa8b0b156e16c48168b510bf60fcc31487cf0c4e13bc45c88bb173231046698c6f206e1c0c59a5037961629fc52189ff16fa04dc54e8f59163617ac57c804d1fc640d417082d704d940d65b390338af6130c2794fe3837606c40a24f598ba6173c7ac80e7092a2be40268fe29eb3173c24a8f59166a34cc59f44ef94fe290c4ff83211c1a3e2c1a9820f1086039c45585d30bae2c6c2f785eb092a2a7457c80e9009a40342d384bf2052400c1e888cb11f208f4277865d0bc1400e0db9002a05b0fcc7de8b34a0530b741474fcd83220f32485c2151f160ad4485826e90932f641a941339fd617ec190834907e604cc4248aa51496272c7e683850b861f8c4d789ad136608f46338c33119224fc31487cf079a0f2c31382af104621ec3d58ab3051a1f0c2f58aa7154640240b681b5035a17a433284c70b0e40a2805c5ef0f853fee00d89429f9b272c525832107e618a42e187e3135e26b445b88c91c1a0d4c1e683cb055a07a406186271086208c455887b205a05b2454c3211316262463e88c9181a38341e587e105723f32424c32107e621244548389070e3fec3f189af135a26cc45b823d119224fc1e683cb186617ec19083f30c521f3c31382af2062402c5fc902b8bde3d3c7aa89c7205540c62fd89f7147629dc41f882310be21ec80c8b16a037006c4c04ffb8c723fec7ee48a98bf60c841f9862911521a66314832107e61f3c3138699204e1f8c4d789ad136622dc464893f17f638341e683cb041e3d54421901aa04f18e44ef8a5f0c7218a45119026a037400c455902ca02b17ec19083f3202a22a64d0899b116e19046068e0d1f160d4c1e683cb0fc21f8c10780c305be18fc45450158bf60c841f987cf0c4e1a6480a901b0fc626bc4d688b711922fec70683cd079632fc1079003114640b6048828ea03718e44ef8139204e1ebc51d48498bf60c841f989db14b6287c424838715f618e465389af135a22dc11e8c33119218a43e783cd0c4e406c815ccbf104620fc43b88612033402407a816d06ae06d410785e90bca11f440c4849943e296c4ed85fb203218a442487e3135e22dc5128afe909318f431f832107e6409c4d0899b116e19046068353079a0f2c3f080e91091409e31e863f06420fcc3e786270d322df44218b6712c6409c3f089af135a22dc46490030799409e19083f305be1cac1e58705119622dc512469986421a6280cca5b13b60c841f98afb0c72329c4d788b7047a3e2c1a986292046189c7b1cf6301e9099652d89db0bf62c1c1c487af02730c841f9898b131231f44648c0d0c520f343f186270c7e400a099cfeb0bf60d24213842504ca2a948138ab307420a343e181370bd62a0c5538aa3205a18a45078a4b0272025c4b68b670c72272c19083f3203226844cd89a5116e08f4606893f0fbe189c5be813306ae086c5554133826604f42f48665098e161c39841398c72130c2bd902b0fbe26bc47c823d09e604e42f4502d941e292c19083f3205a210404b8b6710f622ac314832107e640644d0899b116e1904706835301d205b41e8902f83d20ab414750199396292c1f987cf0c4e4062816c639098615ec81587df135e22dc47c823d06a613cc09885e8a0571ca4396902995621afc55650278bf613f41c58425084e40966d685c3141e272c525832107e618a43e78627204a1f7c4d789b3116e08f449f8aa71c7621745be82b91ca938ee432888116ce076c71d50258c52170c50789cb14962a9c7fc901996fa1c0c5554ff990ca)) (q (ReplayFast.packedGroup 6 0x31f46948615200926d63f18f5b071210942138c0f131626244c98c6718fa32cc49f8bfd1a523d5480289b51082220c0ed8fdb8a7a19924dac7df0aba321c0ed887f10c632544da426384c63d6c7ed5011809a412a7f6c53f1f313f7e12986bc9fb7367c4c9893f131232cc4c58c7d07121f8c3ef8321136a3f6c2ae8c870bd204bc1aa821910162cba7edcd9f132624fc7aa83891b3e262c63e8ce517fa31dc0e08425084e3f6a131c3891b3e262c63e8ce517fa264c49f8c6f131232cc4c88c411b7e31dc0e087df0e421f8c394872304c63fb401d803f04d608645154263a0223d5463e8ce5084a109c8228f0d16fa150c3b98c771eaa31f4672904516fa14fc2a18f670b620c84587826301ce3f7c2e9426398fa0d5410782630286045c40a85a711c2413623f85e09fbf3d548228b7d0a6e16c409685d71df63f7a452c38920221eb44c5899318fa24fc5fe8fad1eaa2292807c24d06f5215e6cf8993127e3d544c48cb3131631f43f184270fbe0c842d288e10bc2215c33586951ead3fb67aa904516fa185429f85431ece2c727efc4951eaa41145be8543096a13dc2838f671656047c5964fdb812e25b44058b2f1da61cc27eac19f01aa0432745d04b1eed22963ef87290fc6109421388a48b032df40ed85810cc922964208d291106414a090c63902422c5a268c82b0fad04867a8863902422a9a16fc5870ed61dc415a830482433a2c1c587af1316264c6378991188211e40e081210fc20b7c78b434d809a13cc26884f485bf0e2c4648631064222d40b183d3079a0fb43eb82df016202bc0a3834d1d9d0b7e16f86310b62181c45a8e110c7218f431f8a2314c22d9c4528b13051e14c45b881e502ee261a7adc80b146d04860e0838b0f5e262c63e8ce517fa26446df86390c7a18fc31a85bd02661f740908f5b144e41144058b7d16463e6c58e4f5b871633945fe8f5a82430e2c3d7899318de02c403080af028e051431780e9125a218c0904f5b8b6238443ee86390c7a288c530904510162df458a85370b0a20ac67a876a9e3b010401d8f5b14353a2e31c8479163204cc78b86390b86297c31c8a230712303c4c58c7d1a522ff44c88dbf1192070431888b502c6197431c863d0c7e16f41908e8b0fc20f4c16f8b6710ba2294147800b041e03d41aa4e8ba09e26d2694c3211d1526d64058b149333403c1e846739fb2002c3394479826626d44cc8f1d0fc61f7c694838708f22c244ed8a5b143e2c1c57e8d9f101607044c58b0518fa1ca46728f199f52411223cc613164a189431084789a531f8c3ef8d291612276c52d8a1f160e2bf41c4880b160a1ca43d69045131631f47d686191f5134a63f186130c4a18844f18a2714c62c941c48c0f18ce40124ccc6350c7a278c5138a6315522bf45928fd5038226647d79044936b0c8409985fb136a1f8c3ef8427084a34a455a8a4b1396283c5598aa50c4a202c558872916ce0efc7d78fdb0716367c5d58f189fb71f7c52587e3084a109c50787291082220c0ed8aa70b3a1eac7d1c7df0e461f8c213898b1312264c4708cb320993c661f783210f5e38347f6898b055a23241e84d298fc6109421387df1a520e1c78c8b0913b6296c50f8b071b3e0704405898b160a31dc63e872919ca2d9c5be85430a7e3d9c57f4f19870e1f8c21284270fbe17ec19086250c4211e45a789f7147629dc4058b490e521c8c5b3884b012e0efc7d7851d12da0fbc10a83031f1622e44598c410c823c641e8816d00163f6a78cca3b13ee0a2c79d8fdf166111e607883870fc6109421383211b3e07044c58993182e31f449f8bfd06aa3d5410c820f1e32210c0478ba71f4611e2694c7e3084a109c3ef83211a522c244ed8a5b143e2c1c1c4880b160a1ca43d688411316264c4418c7d127e3eb48298e8b87e23a2a829c1db1e1a1992694c7df0fc6109421383210c4a34a45a789f7147629dc4058b490e522d9c4208faf11060fbc10a81db162e1674828835701da246c2f2892111c2177c59850518fbe1c8c3f18427116622ec659887d209b24fc2f0866508fe161c7ab4d298fc6109421383890382303c4c5899318fa24fc5fe8f551a5240468088a22936b18e45538639136a413457d504f8fba41143b5854316f941361c3865f01e241340578a77028e31c4607504d8c723f5458b49b58c722bec31c8b1714be26d281ec4bd1ffb13cc52b49b58c7218f41c481c1181e262c63e8bfd1f5e26d451190449fab18f431f8f19084a3f524ccc389181e262c63e8bfd13313f86107835499cb0c841f88ce49fab03c41c3863d0c7e0c846cf8f191316023463e8fd506a93c6607883871b3e07044c5899318fa31bc5fe8fcb007a00ec0a14ec38b0e1cac3d58847132220cc669804f09e526d64ef8a2313330e2478c8fe08693202c4fa41c187123ff2099c34902663b0c0998349159e188c54f903d133226bc4d689b1136a21bc47c823d1a8e30cc6df86270c523fcc0e0504987ea1f3c15783ca83832af45278a13139e04dc54283a10f821f0c2f58abf15760134819903b16fa20fc42f904520922d9c08c81d7038204fc80480f6a093412456485871e871cac7a150498d7e2b0c56284c70e5e2fba822c427084a2d9a4ccc13306922b3c3118abd207a293c50989cf153e189c3148ff30fc61f7c1468423084e109409b8a850742) (ReplayFast.packedGroup 6 0x30cc46486290c4e224482490310799224609c8121156608cc27e89ad186616f47c644fd827204845598233070e2c5c31486271fba1f8c21284270fbe16f453b8a3b13ee0fcc19088cd1ff222dc11e9016846708cc145c623160d08ce55982331e25085640a90448273048409c8389042a09963118aa4842b04e40908ca10712170c1c587e3084a109c2de9024827330b40908139134e283c4e58a4b0bf613f43f18c5b0c7e1ebc31483f3131630cc3e78627115104e609086230272085430b826515f908562778623112104e609082150c6a08cc5ec87af13c6298c09c42338c5216f44489014842b16f43f188911f7d04860908133046632845598b4f1d160e141c3880b1fba2d24583821506422cec4d68b170b3a371a10acb071e461a4c2fd8b070c4a2a645838a77147627dc55989b3127e26b446489af047a22dc1908b170b3a17847a088e108fe04547748933077e031c7d783ef042a0f441ab828b171d3ba6271858700b617cc61086649d1704841198ca115662c1c58b8a77147627dc4d6859d1f622cc2499c88111de3fdc26748638b720cdc3d34233846618e458b82330c723ba4553423382420c844998efb169e2c941198b3b135a218c6e3c8e1114b19a459848638b4a2c5a119c133101608cc5598b49162e2c944d683210b4a23843338693153229dc51d89f7136624fc46489af047a17942f0811508fe3d6c1c28e8b114a2bd42c38615200a130c33281af03b621fc4408863108e0474212800b1b8d22962f688a49d171e942da85b31d160dfa7adc9af047a16942f085e5136624fc45b8f8b1eb618545be888111de3fdc2678587206a19927fbc9b3127e26bc11e80931fed08ce099880b15662c942de82329e330e1c2de89af11f222dc02685870c2a3e6441f849511ce175c74880e71ba508ce5a489af116e0e1c7c58ce514ee28ec4fb823d113626b41908b170b4a179447085e1022e046423f8f1906023d34107823304cd3c665a4838714ee28ec4fb89b3127e26bc45b8f0d0c2a199465f812f1fc2204277dcca102413ba674d8120926704844d78c6712662ad46078b4e926704cc0908ca11566202c5a48efb153216c44d9893f136236fc4d78d47129a0ef458b893316761c8c7748f1915ea161c263877104ba1a8a78cc5ed0b9e12546998b309dd32a6453b8a3b13ee16c42fd85bd135e22dc1908ee915ea161c26389af116e3e2c4d9893f136236fc11e8f5b1f7619940d785e89dd317b42e980e71ba62cc2499ca7713ee2acc2fd85bd16923c647748af50b0e1dc43b583030a8640144994ee994f216c470885ed1dd2174c2e788a50c0e134407e84af0cf2028c70c50058b0e06543324ee99c2217b42e988a501fa3ba27ddcfc91f53150c4994f5b935e22dc6944f198b62384439087c716853bee0908ca1135e22dc4a68ab30bf60e1c7c58ce514ee27dc2de89330a7e150c7b38b309d3726bc6338c0e89a316c430390050a521b7c2684663866a14e633e87a688f30e247de8f6707da33d20e0c5390bfd048623c85bd02660ef409087df0e4207045598b4f13ee27e451d8a7710162d243918b431676198c3e38b25162e215e30c88569d1709444c048a58f4e173c19b8335095e260242bc7e3084e10943ef87291082220c0ed85a5208a240c42e83211e32414403683ef042a0d5c07a800d02d2408c28c892111ba17fa3e3c6750b6240143d38337066a413c5184663877a1f7c099880b16921c8c59d8b4313f22acc390812d04c640145928387169229dc1908b170b4a215c331821506063e2c45c88b320a2310465987c70bc9215e19081d920a23392331c7e3147629dc3ef8b490e5241144fb8fa884c7202c32986750b621e9c19b8335114a28c20e0c12108f216f41318a3f14f627ec55a866316323d6c1c48a7b147e1f8c21284270fbe1ebc0e0898b1312264c63e8cb3127e34a47dd81db10fe218c74d88468cc7098c55a838913f629ec51f812108f216f46cf81c11316264463e8cd319ca198c77d8b271d16215c58c4e8b8fbe1f8c02686151d153bee55a83891b3e262c63e8ce5038231dc4fd8a7b147e1f8c21284270fbe3bec4fe8721168a40162d886750f4e0cdc19a8a311f4714c430346638cc6194a7cec04d09e1198e1318ab50712367c4c58c7d19ca31dc0e0812d024227ec53d8a3f0fc6109421384790cc63bee59e8f9d1665198e5a285b10cea1e9c19b8335130614c477d8fd50c1d098e09087df0e421f8c212842708f20c8409983bd04c6292c507880b15621ca43918aaf10822ab444186750cc641548028aa715521eac2d287e3084e3e8c30c81daa0ab194c33a85b10f4e0cdc19a8943209f3be4298865b136b073430746638266202c5588aaf0fbe1c8c5568675141e272c52587210b7a0c841de812d1b3e262c4c48cb3136a4014554904f0b362384553904d0cc5413e55787df0e462ab433a8a0f1396292c3d38337066a250c2398663154d3e1e1ba86bc8cc72624659899119a6262c3f187df0e5241144728723084e16947d188e10bc217947ab8117026a198c2ef8f86a00b16c430388b50f4e14c40708335128526d640586530cea16c43d38337066a250c452c5310c1e1bcc4dc8fd5054a28741298a4484c711e4090813304c6229409984790242098c4da4d5f843219a46af4f5b87121f8c607898b18ce))) (q (q (ReplayFast.packedGroup 6 0x203434b87e30fbe1ca43918bd9047a22dc3908425084e26742f787b7148e2a5454988410cea21a435a89ab897a32524cec3f3133a18a44d5499d94ce3d5437b899d127126ae2fd891b084a109c1f98321208a211c42e887f0b7a26ac10c8e5493571f142d886d715da2cb442b86751272398c4d54bd98fbe1ca43f18425084e0fcc49d89a10c521f3c3b18bb19eaa3694332491b884a109c2de83f30642138c50489eb14d6411442388e51656086437b849f1342266c4a688b70c823944345835700da01ac3368fc08d2f2c5454b85ef0fc6109421385b107e60c8434b805b15e6246c4a688b7047a2cbc10c835701ce05742ea8115092a17943cc868c923729cc4f983f312762684314901f0c4e1f3c5be8703165d1a5e53989f30fc6109421385bd0642138c4d38b39165e2e9c10c8669208a211c472849f134225344438d5b0d1a169c38084a6893f0fcc31487cf0c4e1c0c65f44978bf609741f98321070e18a424b89af135a26cc45b8c33119224fc5e78bfb1f161a641078627084e10947aa8ff0892f0e1c0908133101a097424b8a37148228aa24bc12104ba04cc40685fb0fbe125c39483871482246c3f144978fbe1f8c19083870c520fcc4f98a730742127c579804d0d2e22dc47c8bcf06a6412c10780e9208a20545c784971f4928e62f489fd924a334c78e491b916621bc45b8f4514ce232e8228627171d22ce2128427070e18a41f9893b13423d543e788471ffe189c37f88bb197e31bc7a246979196268480388b911663104669904b0d2d127e504891b146e127a48dca410e462caa24fc3f3064227cc5398b39165e2e9c60990450e021c0c5be425d824204cc12e880915690976090813304ba2024584880d1696127c7a889b3127e26c46df89ad135e08f44fd8a7b147e246c54d89fd17622bdc2c386210ee21994312830106062df451c901e97630c844898b3d166619a44bb88e093fb29ec51f87210e521cac3918b45167a19d44fe8af70b0e19943128da5147306bc7a08b1893fb1b1435a8b19097a26d62ce85e0923726bc45b8321070e03c44da46738b0e1c8c3b5449f9ea220345a589fb14f628fc19087e30fbe108c213842507421c843948723168a2d9c4208b3d0cea220c4fe8af7093e2c642ce88571276246411e88871e82178448d847f0ce527f653e89fd0d8a1ad435b84d509ae09441298983140f3f1419b812906f9269e2f88a06922717c4362890b874e1f1242bc5870cca40140ed44fd8b0e1dc224fc587009a0e1c3ef8729208a13f445b88f9171e127c7cc44fd8b0e25d47d7830312161dca12ec25d12262c9c31a8121026620345a584fd153617bc1dc8857135e26cc11e893f134e016c57b8587163216942f28a218cca045461049a790ae26bc090825d122604cc59384fd15360ee41908b2714122c6459e8a211665215e090825d122604cc59384fd101a2d2c31a89fb14f628fc2de8857163113f64068b4b0c6a27ec53d8a3f0b7a0c841c384fd135e22dc47c823d19ca3e2c4d38af7009a161c78c8f9909e6166c2da85b308ea2c644c185e503ca045c7a649a7864217ac45b83a1141228e459e8b330b36269a27ec387101a2d2c31a89fb14f628fc2de87e30fbe0e8421384250e421ca43918b450f76411459e867511d6282457b804d0b0e18545c788b91882334c27984fd1d212e3e1c38ce51f162df2510c5a5134f19a444349338cca18542c0c1d716fd13f625e8219188d0976090813309fa244c7e189af135a26c44a688b711f2351c6df880d0b022a6c1dc8b4b119227ec53d85fb0b7a0c847a889a7144224cc7f2825d15ee161c3b58fa907e23f3212ec9fb147e16f42718a09167a2ccc3348dc51f3632a4470868d08ea097411a84a70ee2238c2bf88ed102216a42664a218bde2d2c4fe85b10e421c8c5a28b3d0cea1e9c19b8335146239b42e749a78bde2d2c4fd8a7b0b6217ec2de83211f162e3c4d38af70b0e1dac6948fa8934f2d2c4fe85b10e421c8c5a28b3d0cea1e9c5998337066a086451883550a62039c51045818b6217ec190838719ca3e2c4d38b4b13f629ec2de8a390bd6160457b4b8f94122cf46af8b3294730e1c2e980e7136b3f941aa49a796961c843918b45167a16c433a87a7169627f41d08337066a28245188af70a6201342c38f99176213ca489c121101204ca454ccf50ed916062c38fa90ed513f60908133084e13f44d789b1136622dc6df893f11520e141c38809101a2d2c2c08fe50642244c1f8819906ad244e1c38a9b0bde27ec53d8a3f122524ce181876d0df62cca489c5b10bf616f47dd85d301ce23322c0c9fb14f628fc2fd85bd0fba1ca42c0904500d201b4489862e919b0c841f79020915304cc09084fd136624fc4d88dbf135e23e445b8809101a0e845a58f5114f628fc7c5832117f6109c2fd85bd115216047c5832117f634a47dd458194f628fc21284270e521c8c8228847167a21fc5048af7200a1602454ca7b147e3e2c1908bfb084e16f46728fbb14f628fc21284271e1a1ca43919045167a2df45048fed15ed13f61de84fd0c72202458c4891890613e425a44fd8fbe1c842d8880d10122d2c3918b45167a19d43d38337066a260c119c531147204e64da86068243048409c828b0272048478981391566048411983871fba16f41f9832109fa26bc4d688b7047a) (ReplayFast.packedGroup 6 0x18d43b78bd8823f1f7c3908723158e047c56244d1890a11e62a384b484c708cc56587ab0466098c4c48c0d131631dc0998acb153e2b0c4058ac90b7a2b3c5278a13139e27441de84790fc61f7c21384250e421c8c3948ac716ce2b143e38c1311ca2b0429e87630c321342131c12d04c513466108b7c84c708cc5678ff3131230344c58c77046604cc54f8ac310162b242de8acf149e284c52889cf13a20ef43f187df084e109439087230e522b1c5b38ac511ca098c2688ac10c3218545be86fb1843085c7284c1384661eac4c9893f131230345098acf08f20e425eccac11763182c7ea85d688f308cc7f98ace87231f8c3ef8665084e10943948195176108ce0998321007627fc5218a7f156e11e41f98bd916a230841c38a9d101a2d3459a82190dee1f3c4d089a3129a226c45b8dbf1ab63d9c3458357167e199c335866d01ce304c58584a3094a08cc07980ed15f220d440c86c500a220fc45c83030e420e441344c138bde304a610cab717b22d4459a8a41101a2d32609ca1d1e0d2f661c4902c88f300ec0998b53101211e25e8c86909d911e601d8ab714fe290c4ff8b51071211e45858c0f13163cbc59a4b8f8b0a15043b54a0b897e098223cc03b16a62adc5a88a0b0ede11e459a4a0b80762d4455b83890f5a262c63e898916a60c845058b3504323ef41aa83f108f232cc2de8a4313fe166c43e8b1b0cd619b45c4d0231ec9282e01d8ab716a20e243d6898b18fa31dc4c485bd16a629fc52189ff06422cd410c835501ce282c5948b89163511e61c487ad131631f4190821906aa039c63b8478971303a465983210b4a21f42f2866b0cda3d32505c5b108f1267e3348b3e88f333dc23c48b38a7e3d9a12ec1bb108907d60fa828e846708647f785de82431bf43b5403b84ba00ec132803b04ba0484099823311662034558491b8a8e183a459c8b3194e2a9a459c3f3135a30cc3e786f7155508ce01d81210266203412e85c307420fcc5588425084e108c50789cb14961f2c1de86270c52185c5548233135a26c46198dbf0f9e1bfc7bb8c4710861ca445883050ee108ce2d88ab1139a1f7c3908723155e2ab433a87a7066e0cd41198a3c807709740908133007622cc40686231236266631c8afa92370fcc3f189ad18661f3c3118b88919b1b2c3e248b3901a22cc31c88cb8c462bea1e1c3c306a522ce465899f123626744cd8c0d0fbe268411e88b7116601a44668623160a1ca4822885d01ea408c57d48b3923626744cd8c0d0fbe0c841f989a1116e22cc3148998933f188c50f499d8c46296a4ccc6270c463ddc3948b049237109421383f30c521f3c313862313b6296c50f8b050dfe3ddc411872911061f7c4d9893f20a5232e212842707e60c841c38629119626844cd88b70c8230344598bcf06a63e2c3ef820f01e2296c50f8b050e5241147bb861d1f81232e19083870c5210941f987cf0c4e188c30b89db14b6287c58286ff1eee210c39488ab0fbe26bc4d688b711922f3c80189988edf16c478b46998e5a13146f88ba684c3169c2f0403b82420974099803b1e2e20342d8876f0d32125c31c8f4f1446297c31e863f07e60c8431386290cba174c07388cb0fc226bc4d888b71b7e0d4c1ab82610ee1232e1f983210e562d9c46587cf1342266c4d288b7181a24fc45988cd1909232e37f86f713ce2df234cc6391e9e16c458a8a230d3122e618186ff0ed922ce015802d06ad1a6631c89df0cba18a43138a5f0fba18f48228f770d32304a3b7c63f0c6a20341f98321070e18a424b876f204e26844cd88b70c820d4c5e78f8b079a0f2c074820f02da21ec5e88c0d0fc21cac147486f81661dc23b7c7dd070e18a431c863d07e6189c32f865d1922297c51190451eee2e3c34cc3030dfe22e46df876e892f18e458a403b84ba00ec34c8497135a30cc7624857898e17a224bc25d0076125c30b8a26892f1a643ef87230e521f8c090825d007604cc24b83a110de269449f8425084e185c531891b10822bac441885690df0ef4314899f0c4e185c37f89e314c63dda34cc1330242097401d880d04b5125e40683f306420e1c314825b092e26bc45b823d06a62fec07486270c2e289c5318ec9201a169c8268886892f0e1c52087e30fbe1ca45158387092e21bc45b8f450c2e298c46544978c2e22ca12dc617164500ee0908133101a09741f985b1092e00ec4d789ad136226cc45b823d1a8e30cc4648dbf127e18a43e7862714161bdc1d08a2b07e61f3c37b86ff0dea189c31485b10bf616f4190899d0d320f341e5902b0ba6039c1ab802d04b609841078bd90e461a8c34f87710cde02d42bf8587107e0f1440c900909992f662d885d301ce0d5c107802d0bf616f45ec8771016a20fc411885f10f640645874bd985121c84395828f1156210c5378fd314d526761f987cf0dfe189c3148bd9084a109c2d883f3064230842e980e706a60d5c0168261188e1dc439087290e462672623c0b51e1930862f78f551c76271c5be4a0b864227cc5398a970bde174c07388cd06ae210c10c869792c61c1201dc80d0fbe0e8434b8041007a00ec5058a370e4628bc4d38a1b1446161c27985e910d332cc47a469787421f8c3ef85b1101a1a5c39488691e9e2f644d088b714be41143148c138c4e174c4ef80e7119a2df25ecc3f30f9e1bdc58748698742)) (q (ReplayFast.packedGroup 6 0x49c0ab50258f4a38443fd87d11b360e8421b828d17f21fcc3ba8575204a409c093814f01560bb42375027806600c41c0815705ee077c0555025874201e403b80131db23c142fa838108de1b4417b831c9e6b32cc43e85e70bca0c9419184750ab63cd2810c3b3203f04241b350198bce405e6e686a0883f13242658b68883b107420f8082a02b05e4307501389061382807c3e505820faa803c76b18061eb2801c2191fed3ffe33387a11f761a227fccc7712e53fde4a688b71fe71a2c7f7c79b06a12dd61098b749fa71a84118837b06fe11240954fb58cea3ed2757c3f90e061f3a503c66d064623824aac6f70cd21c8c50387df12aa1a746a389751fd925563918a070fc2255421187df0cd21bdc0208eaf0ab63fbc4ba8973129a351c6338c3317921a246568ca90f9e11d4118853f03360adc7e98ff711de13342ed8ff29fef14fc11881e718ce108c4728815094e168c7f9c7ab110e29dc18f8343149e3fc61cd837a9fa701047e94fef8e46281c3ef86f71fdb19743b54a078e4619a437b89af135a26c44a68d47186636fc5e48689195a32a450387cf10de1db415b853f05aa066c73e4eaf8e4619a437b8fed0fbe26bc4d8894d1b7e3abc3444fed898e297c39186f71a12010439186690dee25d44b98971129a30cc6068bc90d1232b43e787e1056e12840cd89551fa72df47e949558e461bdc17082d7195225543b64fe58cee19e44be4fd38ab606fc5b34fcd84960e941414fc381d20c941a94bc79e162f1a77bc7a31ded3f0600d801d00893efe39b86b69f7b00cc01b85d89f7712542e74c2b816a02bc6154fb18e122d0a7d4cf77208a14fc79d85c69f4b07047bb4f8d86321e4a5d5c0f11b3e2eac1a94cb58e52130c65a4f879b5a1f3a0f6c1ed043d00a62ce8c88800300ac014800117f6404c4e34f658dee1dca7adc2c706393d5e37b876a9e9b150c34bc8430d2d3cbe30e861f1eed2e2e3d6859d171521562ce80f110a93c8e245856b09b53c766a3823d1a51306660c85c69e331f7c3918b369e1b0fbc1a94efb9b7e1daa437c0b510dd3ba62128ec58e561f8274dcecf1d17086453349ab90ce26aa426c59f064203b40b4884c9cc7010401e85e69cab09bc71dc26b05aa0c1a6f8c06f1221371e25286f91ecd37164c58c0e82673a6c3ef411f826607cc406811e9a53131c648c69d0f32178208fc233159e3fcc08f4b9592de2f6234dc335201d047e08f8233159207cc5678a9f0d36138c2c3805b19221f8c4d88dbf1a522e543b54d2995921f8c4d68c3312de26cc49f89af047a1a6c390872b0e461ca45638d291589357e2c386270cca18a42c04d298cea161c5278a13139e2afc80286270cca32fc311861703aa211c55e8ac103ae06bc2d88a850bd21e9c1dc85ef097a3e1c0af4c9184662b3c54f811f03e62b2434d8587149e284c4e78c910fbe26bc4d689b1136623e46198dbf127e25bc3b586fd1a522afa6a8c8e7107d34a62128427200a3ddc5be9033009a407a648c233159e2a7c08f81f315921a6c3948587149e284c4e78c91134626946df893f200a189c7bb86ff19ef0c0c3b94c919426293c39489cf12de30863138c138c523dda5ecc6290c4e32fa4b7c3f50f8f1bfc3e7469b95761a6c3f189af047a1f1c4d88dbf1a8e25341d0896f158a2b0c503cca90dee35445e4496f9412188c55e47c78e421c8c5638ac50cea1b1435a8abf097a0e8450489b515791a6e5278a13139e108c21383a10d361f7c4d88dbf117218a45ca8fc88d3729444e887210e462b1c56286750d8a1adc35a825104a6135426b8a07008d07ce08f87cb04662b3c099880f1fe607cc82187e283e73fcc0f9439187ea1f3a0f9c425084e2b2c5278a13139e2a7c0f987ab131626244c98c33181a24fc314862707221eac3148989181a262c61986270fbe26446698427202241020f9ca9f207e262460687df084a109c5658a4f1426273c0f9838d0f56262c4c98c33127e18a43138391a07632120f9cabb084a109c3b08acb149e284c3d689911312310465981f307221cb4423884b106622b443380510d3609b413582b1060d1a6e34d8c95157d0e465428abb0ec2293c5098ac507221b043908a5113a2154c56386750d6e3bd4128825309aa28c47e283371c6507ce3d6898b1866293c50989cf0c52189c0f9872d20763dda0f9c9cf149e1eb44c9893f142618a43138989196626446208721084a1d8456286c10722321c2ae81f3158e19d435b8abf046217a409a826b056220f21c8c425084e2402131c96f0e6107ce3908c870aba2b1c33a86b7157e08c42f4813504d9047e1198133159a20241198acd159e04cc08f81f315962af454f8a4f1426273c4058ac91fe6161c3d58993127e26246068991188236fc31087e30fbe18941c887291eee0c0c78482b90ee507ce1198acb159a047c55e8a9f159e04cc0f9838d10162b243d58989196630347f98a4f14261f8c3ef8427084a1c8c394884b10ce2afc7a08c95023a00347ab41f384662b2c566811f157a2b3c0998acd10162b247f98a9f0f5e262460689911882262c63b8a4f1426273c3f187df084e10943918729109614745618fcb06061bec10b826703e61a2a08fc23315962a7c13187ab131230344c88cd309c604cc4058ac90db6161c6098587159e04b40268f9909e6125425e811f0c62) (ReplayFast.packedGroup 6 0x30e434049c59ee227241b983850026005c00a902b065625ac8128981071227343d28e1113ba41cc4c48cb30e421a0431885751f5233c40554681938a01dc03c807b0026005c00a83331ee227241c2902b16ae40944c086810f4a366c3058a011b6a24d21b9cf7113921e9470889dd20e62624659868106e628046638fa920da0e7c6cd84370aea409a836c68120b71ffc829c4370fe53ea608a905a998f0dcc50086810c62366a1b9cf7113921e9470889dd20e626246068017002a004c812898106560ccc4ea89c500f201dc03d87db023e0e8c8158b5706e636d466387de86e7004c00b8015066627548398989181a3a3c07580251dd20cac4b5898b18fa31dc1b94f718f4a38444ee9073131230344c58c7d002e0054009902513020cac4b5833313aa1a0418f838b01e233941aa835307da0adc3eb87d50ffe28047b88e8f884e3a3a7b8c013002e005419989d501d600948398989181a3ba437a898b18fa31dc8128981065625ac4dd8027188e401c1b9c72906e627a2746c38b17550dce4e189bb16ce211c00b801500260dcc0758025063e270c4dd80271d1a177c37d86f910fa32fc79d80f304260d52786c7290c7a1f7a746c373063e26ec01385df10fa1a2c1098f3a9bb70f5c1524681802e00540098680996b192c65a48cf861e0bea1b9c017002a004c1b986818d02260a1b9c017002a004c812898106e61ed44c48cb3119e1ffc6cd84370c621fcc4f085750b52179408a811713920e7c81348cf8026005c00a902513020dcc07580250f6a2624606898b18fa305c195896b06662754005831f138626ec0138a010076233c4a38c110e461f7c31e906d13ba03b47238f0d1f51233e0098017002a0e74812898106e603ac01287b5132236fc19987a300f200c401a824b050609f436482fd061e276415285870ee6376c3b8484d8eaa02aa1bac3f31d510dce4e2807700f201ec0098017002a0ccc1c2902513020cac4b5838b139240ac5ab8389139a1e940198031006a1eac4c48cb3109a055c08a837506e6278413e85a90bca0c3c31886330c7202ac49a8a010c2215bc3fc484d909a0e1400a8017002640944c0832b12d60e2c4e4902b071227343d280370066053c67880ab119e271403b807900f6004c00b801506660e148128981065625ac1c589c920562d5c3d28613126a40b43054cf1848e10cc1c0484d938a01dc03c807b0026005c00a8333070a40944c0832b12d60e2c4e4902b16ae275418f87a5006e00cc01885d502ba277408a89e10b4603b43d5898b1312264c0688cb3109a4024663ccc7126906f65be81bd16cd03ae00b8015002603ac340880b13051dde15086ec8d031e942dfc017002a004c3118e11130903ae3bb8385002e0054009902513020c7c3d28e1113ba3dc44c187af1316262460b8c3318fa27a407589cd07520ed44b589611d1a18ac83a40eb93d2005c00a8013204a26041c287af1312262c63e8c1718ee0c7c2df887d20a618b4315866d0cd60e1418f89c31376009c3e687030d061a0465f83510b8e20444e880eb075627222dfc017002a004c81289810f5e262c63b8799138626ec013862b0c5a16fc344868d0e0608446785075870a270c4dd8017002a009c00983a9076a25ac4b08eaf01e232fc1aa82131f3e21f434285c6a0a70c7c82990619ece0864826c5c506a93dc683087d09aa71ebc4c04777802e005400987a5006e00cc3bb88cf8bae26123bbc8cf1402354c21b87f30fea1d1c3a287771d0202aa6a9c7d11aa627a44678a01002a004c00b832b12d640944c0807900ee260c7b88389139a0c6c1998437084211a27b8c017002a004c8128981063e270c4dd8031004e00d43d8898b132231dc63e8ba906a20d4c10c8213043603b407989cd063641ac36786c304fa27644a38231094619a4350868909823dc26a9c8cf140200540098017065625ac1f687d313060fcc4a084311c521fcc3fa846b0e8a071c05548cf802e0054009902513020cac4b587a300f200c401a90731316264463b8ba9119e0e244e6831b1aa641aa6edcddb12f9233e00a8013002e41cc4c88ba9131631dc3d18079006200d482688cf0636354e36786c313d209f44ec89470462128c334869f0d1225f439086f50dda0bbc6a948cf802a004c00b832b119d4136195906b002e005400988cf8fb625ac467904ca0d700c401a906aa0e7005c00a8013204a1eac4c050718432346668c87aca0df074c0e683e6a0db1e94708506b86360a1a82dcf4113c122267cf88890439371e10c89c31376009c6e3905b179541a6335866d1021306610c8c18a0cf168c2d08b74a0cb18c46cd8a009833128c5e583550f323062831c017002a004c35f86cd128e34cc4a150618e1227c282fc3bb0f85416682c8024a0bb1e642e3505b8cd619b45bb505992aa251a82bc6c520ab20243e0505386562742828c6b70d7a1b1426d504f8862200c3fa504d86662502825c6a102323e42812c7a5002e00540098e1113ba4094821c6231305410631887f4a07f1bdc012503b894a40c624e8b76a04b1e9470880150026005c195896b066627548128a0110120a345fc90310bea1b4401d50318742409419987a51c22277400a8013002e271403c807700f640ac5ab90310c16184c49a50358e963bda818c7a50ca6196c816c56d0c1d40ae019803103be))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc44c144e793d2128c00a8013002e25445f484e709d916fe10c8c190f362f2a0f9c1f313f2004c00a801720aa16fc4c141f393b231e44f48031002e0054009803503e62734141824b0462251c60484e7898e261a0f9c0eb006600d485689d9219231e44f487b5131232cc4c88cd31882262c63e8c3318ee005c00a80130432434486584a103e62f2434589ed219e25f475790d50e12260a0f9c9e904320cf437a89f10026005c00a89e913b2095c07590d5128e07cc1bd82311812139c13541f38f5210ac21b81f313a9435600b87370cea3ed435b823104ce0bf471e50cf93d2270c4dd8017002a009c00987990f3619b4334835106aa27b44be81971f6a32fc25e88110182179c4c350cb93d2086400b801500263d9c3468bf30dea199c4f6897d0e6e3ed435b84bd046213b4133857905fa1e42864c25718f227a43da898b18fa31dc00b80150026009486489851dc225ac10c90cb0dea1be437b86fb1c22433c868c4990cd61a32867c013002e00544c1896b219e4344869c19b06b1434603b8017002a004c0cb80ef1c1a27244a0902b030a265a867c013002a005c4b589c3004e32fc41188d1219a1f4c1a850cd9376009c192832310211f4e0098015002e260c1f683ff0fa61ffc08f50cb802e005400989e9004a31e43da898b18ee43244c28ee112d608644c48cb3132231046df8c7d1386009c348868b093212843cd835106aa065c708893513c2432c65f82b304de13ac3b950cb93d2086463e8c770d161e6c1aa866d1376009c40886332045432663c89e90f6a262c6198c1718ee03ac0198017002a004c01a84a321923d9c4e889c506c6393c4c150c993d2128c00b801500261bdc37d8983138a25ac10c8bcb0f32171c07680f31b8d431e03c80150152159c2b187f90dde11041524561822a1582862c6430bc9430e4f4866904621a7c654872114021fe43188fa8a1833b643fa50bf8c861f8a85ecc790f6942ee2d290af8c66179263cc017002a004c63c90bb128d31e61c28017002a004c63c8985215e2604770896b071227340758e4d194242c285dc017002a004c63c8985215e26041c28ee112d60e2c4e48389139a27a401880350cd21eac4c88ba9217a17b485d89d913c20c6c2638e0104f942f60098017002a31e47de8984a17727a43348693006200d42f689d90da627842638e01050542be1c28017002a004c770896b19e625841c389cd1fa73f3483c8947004a27a44f0866919e60054009801701d63ef42f589d9098e384449a85a50c66373c2f08723124a28045d48fd2a08327a400b801500262024401898312aa2802679c5ef1f7931e663c8a0119e626b44908017002a004c8208423215d41061c280eb06fa045425489e098f333cc490838518f227e4075843710060df408a904113c1427e0e281e299e700540098017070a31e44fc8ee112d603ac6798a01086e200c1be909f12c20e1c4e690bb03a21fd284fc38501d610dc1bd8803205642ec3f9884d802a213484f50bb870a03ac21b837b1006091c3fa87f3216b15d40554cf3a16a0054009801718f227e421589d520861f6c00a8013002e0e14770896b10121f046798232a16b1f6c00a8013002e0e1463c89f91dc225ac85a803b1282188c4c190b9901242de20387d4a16b31e44fc838501d627a400b8015002639346798947216a00944aa9055130542d61c2906aa167200c3e05041a0823d02770c0eb1dc133ce4f48017002600547e689470cd2305c63b838501d6270c4dd80270d9a1b4401289d909462f2c34482b90df23b844b58213069633ca7e6c031006a3b0e3638fcc98f31eac4c58989181a3b0c1c280150026005c01a80eb00660d8c4b58389139a31dc4f489c31376009c8588e4d2166251c3cd832506460cfc5e4868d0a86127431186251032260c41f8c790df60092858c017002a004c2118437140242be65389869d8742c44e48385002e005400990af12d60e244e686231306101c4ea8321216600c401a844d1d860ddc13e50b393d203ac00b8015002639344a3866913c2167447050af802e005400990aea163005c00a801307162744857c9c5208542b61b489d0a15719bc3388818a153181c2ba86eaa14f1d3c32787f8a14b06c40d987e2a1471fe43bc87f4a1430bd412a509f85ee095284ec39f03c5426e4029052a1330fb42038e0d13a9425e1cb8368a0bb128c82e8be6a12b10341b5509388860f8a848c2a107d5423e445821ea11b156c34e484d8ea62132845c2ef0dd94226150844307d5421e5c9897ca10b192c26185e0a10734bc5e250818cd6206283fc669128d41f636387c4a0f73cc434443c387861f3a83cc6cd20d541de38088b28f8f0fe43e35075894214f427650738f5e41b669785e68b7f005c00a80130b7e3afa813c5b10bad409607889c3004e171c0cd853f1ee30ffc41188d098f3202c63c45bf802e005400986230b7e16c44c2444b86d2112c1b54ec3806600c4227844b02ad38462d88e1087fb208c46883fc998f19443034c3988622d5e20383e2938b03ac0198035082e0daa340c40107c50dce176831c81d73dc48398989181a004c00b801506662754195896b01d6009481289810f46270c4dd8373071227344e2906d14023a3c34087230e5227b41258c810d7a1b2425e8ec313b11a061b989c520da28048398989181a) (q (ReplayFast.packedGroup 6 0x131c3b2c5a50c661782273ce930a1907ce3d58989181a224a03dc017002a004c03d8986815720145c8407b93d2005c00a801300620e844c08669072a25ac63c839d128641c410c87ab131626246598991175231041cf896100f628040f980ab126907ce21b89e9002e005400981f30ca2366c3fa8983100a40fa0f9c437002e0054009894313d219a4075812b070608c4426869f04ce1fcc3b2880513e902ae21b89e90cd2169450388e1064a18cc2f281190d2603ac4e189bb002a009c2f285e1022a107c1c182d304a901ee4f48017002a004c01883a113021eac4c48cb3181a262c1ca896b073e25844e189bb004e18e43f187df05ca01ec49a85a519e6281c2f08119022e107a03dc9e9002e00540098031074226043d58989181a0e544b5839f12c20e744a182190cd231e4838898b006618e463b8bf30a82264c6378cb313222ea463e89c3004e01ec0558119214a390c2f48f410282132425380ef1aa101ee4f48017002a004c4c0866912d6250c8388219138626ec01b80ab00f61a7c3f0823711ad01ee391807a8157005c00a801305760d6407884e680f7270c4dd872f16ce249c4f4821917e615040138ed30e0e01e61fd80ef06b100de3ed811e8067192c5d3403181d6005c00a801303e600cc500843706fa0dec03c89d5130242f44c48cb3138a00c43f987f503a22132018c231086e31e44f480370062005c00a807b00262014055894704aa302405484bd13b102ae01b803100f6094c05587f90d661d4c4ecc5950a1d02ae08a8017002a004c05549c58066280421b8017002a004c0f9807913aa260485e8989196603ac1be811506f6271440286d504a61ab43fc80ab83a202ac32789e1217624d24e2c033140210dc00a81f300f22754075837b13b227d436089c493b303ac21b837b0ec21b5435687f293ab0054075843706f6200c85986c5138b09541b1c2f70fe501e60758033140210dc1be81f3002601e44fc88031ce6430203cc9e9002e004c00a80eb0066280421b8e4d128e07cc1b180250cd20dec118837d138a1f2c63c90bd181226444c484bd175232cc03c869e86c71b3c83540798e42091c03c80370062005c00a807b00261d84861871f130a25f43fc81d10156431c28685ed1db100ce4f489c503e631e400b8015002600cc1b189810f5e26445d48ddf0d9e1b2482c436393d2005c00a80131f9a41e482c403592aa0092019c9c513d207cc00b801500262754012895513da00cc4fc8a0913b100ce00b80150026250c4f489d5004a271437b81f309c631e407589c30066009c01a87b51d52262c1f6819b18ee30cc63e836312d63abc83b90711ece01bc3cd866b11d6418425349d5802e005400989d5128527767de825493ab27544c889c503e642f46e349d58ec227140f98c7901d6005c00a801313aa2504215837b046227744c090bd131626246198c0d1f523b844b54fa981d600cc01a840106c53b864f48c411732270c013821920ee3abc3148267108622c418382d905ae1f824eac9c503e627546e3c9f913bb23342f589d98c4627724eac9c513d231e43d7898b18fa289477089d0938b31e400b80150026260c4e28fa91402371c82a89810f5e26445d489d913aa047c6efc9e90062005c00a8013006a0a0c835824b0462377c01249d9802e00540098dc720aa26044f48c791f5228043d78989181a32cc4ec8991175203ac03c842b132e101c1f1837b05de08c4491846b08ce202c18e80250496377e65489469b8f3ea400a8013002e27140f98fd313f21b4440487c30be2047c6e389411bbe312a7e9cfa9140200540098017138a07cc63c87b51312303465989d91fa640ac211842b13aa047c36786c9004a30444a3502b802603ac095837c9fa73ea450080eb086a0df408a89e11fa612a44ee4fa981d610dc6cd8fa903a20df24ecd02b13b23ea607584371b361ffc1bd87f305ee42d24ecc0150026005c0758a0121620df408a89e119e612a449a84e79c2226120f9cc79006600c400b80150026276427389810f6a262465981f313ba27842f990410c4627244c1815d022a3ea42549064a08327a42518c790f6a262c60b8c77138626ec00b8015004e004c3118983138a25ac078905d0b8e150c312879920ce2f2a7dec2f72115273623584670f12203a0f9cc79002e005400984e713021ed44c48c0d01d607cc08a90b106f907ce4e6902b002e005400984e71302278463c81f30f6a262465980eb1fa6280421b837b217624d421b8017002a004c4c089d9208218c43278e430156094c4f649cd802e005400984e71302278463c81f30f6a26246598dc7139a045476c837720823ef450050418fea1fe440286ad0da53f4e00b801500263ef66798e11126933ce2d290c4939b005c00a801309ce260463c87b513123034075837d084610dc6538a0089cf07cc4ec8c7901d6005c00a80131dc225ac273898519e63ef43db89cd1b8e377c625837d13aa10dc1194ddf80f20054009812b06ee02940e2825508de1afc18e4dc781d6004c60cc37b06fe27c621a812a939b005c00a80131fa5139e4f480150026005c770896b09ce250c10c89cd12a622f43118983101242643ea49cd93d2128c00b80150026418c2df8f67004a03cc07686fb1b8d139e4f484a3002a004c00b8fcd20f2251c01286692082161c2738ddf0d12) (ReplayFast.packedGroup 6 0x17842ae8900a05718e43ef85e10aba133a762c2d71d8930563638c1499232f3465987050bc217a439687990b4e16a48254705979a32cc64845ad85720d1403788e112ca1a0c38245ab8b5616b2812c32d203d3f4e0ce818482d717fc0db819102d53f3612486b699fb1c0467e41dd901a3f3423581dd01053f36406831908d13f161f983f911ab10a446a8cbe9f831ffc711c7551c453ef64018c3c9f5300bc01686909ec31adc35a84d504a2012279fc6831fdd3c3e2d8902d1169037e06f8ed89dff292400d801d0032258260cc7a518313bf60d3810c9dbf08c453486c714da1b4452c86cd14ea3b7c3db90529dbf1bd433487211dbd3bee1b480d917713b7e34f8d4712ea342274cc0bb016e0a043de827c84c311d41304bc78136026404e859b0b6217843198f4a8027004c5e3441d80261072749c0131f8139160098e449cf3004c7e24e7380263d8271ac0131e7d371e0098efe9aa7004c78740a1802602826a8c0131dbd31e60098efc813f004c04f40458026011251ec0131479028e00980a2808f004c023404980260122518c01314611c66009871898eb004c74c4bb9802638d25c3c01318e920ae009882a8e2b004c38a4b8580262ee2041c01301052dc60098b8493f3004c5b849c980262e1a3c1c7a50bae04dc086471391c218a423b86270c4639ea1adc0130f4a0124021892f13f21bd44a28e7906b61c4c2f58981139200943d5898b18ee354c2eb850f1c261e0c3ea49c980262514024835b1cf21c4c2f5898113f21bd40218d510f56262c63b8d530a1e153473947138e261f5474980130e261f543d289f91e6a175c02380490f460d6c35c8947128a1bd402187ab131631dc5e4820d1392042c4b58d5b12860a0423182829393004c4fc892f13911c4e00987a513f23cd42eb892f034e27221adce7913f21e9438985eb0bde1edc79a835b0fa91c4e0098e7913f21e944978dc70faa1c4c28385d71c26069c5b88c788e27371c3ea89f90dea24bc3898efa86b7175c0d3835a9e6b153c25a47138f4a1c4c70984b50bad3bee009897913021e8c0238049004a1b4c2c386bd0f561c8477d89909b8f004c4c0894513f21df40128dc70ffe3b7a770c32b021939e600989f9125e272400989f90f4a173c2a784b5092a174c4a286f50092010c08581a712d61f5473985131cf22e644c887ab1d2720244c04e798d123d9c33489430d92251a739c01313f2028c3c185949b8f004c3d2898713f21bd4051892f1b8e169449a860b0c0e152429a8b71033e175c2e984b519ba354a6e3c0130f4a27e44978dc712fa2dc438784b50bae173c3d48e11820e17e26efc6430fbd371e6e3897c9bb717b40864dc780261e9402489f90dea1e8c023892f13aa2dc44b58dc70ba6173c083849512c2367c4c58c770d123d9c3348943128e1b2435c4dc7802624bc4fc8b71031627544b5870f0f4a01244c387610dea0c7c02180a3007224a446d85ed0f5625842ca898b132226244c9838b18ee31f46df8cb318de354c2eb850f01ce067c0a087fd06aa182c10c821b126a250c31990bb0d92178408b89470992107c40887271f3632fa6a9c0130f46011c02484950a0e1a2435c907e9aa3004c3b089f9125e1f5479f8c79859e1e9438d8e490966173c2eb85ed06b70d6c0864b918bda05624fcc7d113f21f5a500c2c11bb527e6009845108b628f24fac1a1030527b639086bc93d30afc15249e180261c843918a31128d27661b3836b076208a24eac013008e0114195839506fd27461cb822893932dc44be49c5894a12745ba49c38b621f5c73c85d690a72f7c264851b10a526ee2f3855b0bc906ce11b8fd70d3d050608c85e50366050210bc21704222dda4a7c39d08563ae23fec21306460d523e4c43706930e741c040eb929e171a03bc0f1138900c636687c8804f19d43a68776802700c4009839f1391004e0188013072a274200bc7490fe500563fe87f28027005c00a801313aa261401389bb134227a410d803118f2005c00a801307420e744c089430f6a262c4c88c7d18823eb44a080771d5e260a03bc42b01d601dc0098e11080e265c0c281c903860e0c118826705fa0c0c1a4846c937700c463c8017002a004c63383a11aa51f4e0e4812a80f71b0c64040278026005c00a89e900f627b40188c79138626ec01383a1073a26044a182190f6a262c4c8898918ee31f462087d306b20d4470680ef0f361e744a0868b0d1a1bd42a08cbf219a43444bc89d90dee25f44fa86750e6e1b0435b89e104623cd4098826a93b3005400b80131306101c4ec47d398f2005c00a801300620e844c089e9073a250c3da898b18fa086403d89ed01d627e41aa80ef01d21f4c2cd90868fa731e400b8015002600c41d08981073a250c3da898b18ee0cf45008b910dea23844f489bb004e19b4335882111a61f4a5c8c9e90432270c4dd80271ece1a2c336866b103214fc41f4a0198f2005c00a801300620e844c089e9073a250c3da898b18ee08644e189bb004e1f34345866d0cd641dc5bb49f987da31e400b8015002600c41d0898113d20e744a187b5131631dc10c879b0d161bd43e689d9802a005c00987d7130527564f4803118f2005c00a801301e20e841ce8981128608643da898b18ee305c63e835506b21e6c3ce83210d160aec3e69024938b128c60d85be909b))) (q (q (ReplayFast.packedGroup 6 0x2ea476f84231e9626c485f8a80917b29b45aa85eb1a7a1b443db8a4d1ab61bd437b87d114f9044e5aa8a05015a270403a895112a6309445e811319d229746c28a590be22984524859d01e2189431185c714e229f433a867d0cf624bc69e80bf0da21edc4e28a4d0faa0e1c6f3c3ed06b1361603a8b55022633a452e895117d2128c530858709da131c6f24ce98f4217ac69b85d6822725445f48c2512922f3419e8b550cce01cc0388a710cea19f4536822d0226296467485ef14c2292426385870d4213cc118804d1d322932674c071067a044c52c80e714ba128c67485c6822717c42f5811296ab378c5348de714ea2d545368803150225546c24de7901a2d526e9c4890971365e6f387de9b0b202453e4c498302183a5aac7c3070a1efc3d0809b013201cc04e807514d22d546cb8a7d0faa1f441f686f50e3619ec1cd9037189229742e785d31ffe12d407389530da222f469a8a4c989329a404e809b01321efc3e18b5514ea365c53e87d10dea36145408de700e601d438d8675073640dc536867b0cce02f405b85bd0972370c52c86d10a1a293425e8d5b189232ea6e1c58709461dac7fc86889b2f36145408b5514ea29a44aa8de496ab1efc3d080750d9634dc2e78a5d16aa35de3118a7c9a8702f405d8d769a6f122425a4c07817602e46034b9189123cd25aacd430fa125662378431084117761908d668ba3182c7a545cb86663b6c3d385b5125d15661918fe082b3303462a41319a6e05642ee85a70b521e743cc859b0b9629b40988a690f562624606863916aa262c63b8a59182e26446698cb312b229743f187df05ca06ec63e809b013202746cb90371b86156439484ed14ea125436185d1149a039c5c84dc3940a02b44e08b67109620544338213192a1a341c584950ffa039c2e841598b9629b453487ab1312303431c8b551316056452c8d3719661f8c3ef82e50e4206ec63e8a05015a026c04c89c1013a42142f0884b097a12fc6cb86bd206e092c5038a4d10320e2410c80c1064a0d526cbc7ab1312303431c8d370fc6108c655c1151035256608a84a31b2e294429ec7e30846206a0acc5cb1bc904c62e58a6d1bc62d5452c85cb14da34dc08a89590f5e26246068cb31322334c620898b182e02745348639026229743ef87210d6a136c2d98caa8263045450280b9016e02b44e0859d094617842e384bd097e039c0cc902302b2292409884f50a7a1ae4118824b149a085c1354d97817202dc2ce85c701ce03c46e14959817202dc4ac4d39993e179269bcb5500ea29a431c87ab1b92262c4c4872118ee32cc2f28f410b361e6452e8a710b9e125425a8d4f16c12e461c48dd296ab172c5368a05017a02dc4e084e314d218e45aa86c90d821eac5268a751316262463b8cb3172217a42f28dc9097a1e642d485a70e521434267849511de1a3410888149723172c5368b550f5626246598c0d132231044c58c7d18ee1b2452680b9016e04545c88385071a34e25c8c11514da18e45348b91149202dc05c815901ce057c3648a4d017a026c04c809d1a6e0e642869037092a08648454b91822a29b43608a750d92293431c8a6909c602f405b80750232045c69b850d092a365c5c884b90bc211cc5368a710cea281405689c10fbe1f8c39087290d7a08c48304d378d5e13544838d370705365e3608a7514e21b245268495095e13e43ef8675140a02b44e087210e561ca435e8b6704a2177c497868d04322e945284b91940a02b44e087990b4e1f7c346872b0e5208445b44b558b9618e45348a6d140a02f405d80b7015a270403a85130a2a12f4241849509722d543d7898b131231dc6068cb30bc217a43cc85a90b4e04543ef87e30e42108c17281bb120e0e0c1258a4d0d121a3437a82110f22205453a872916cd2d5605d80b9016e026c04c809d070a346c524815f02c2034c084892f04a240dc1428389149925661c2815f1a3629222e5c63914d21eac4c48cb313222ea44c58c770fb6027404c865b16aa292485e8959017202dc2cd8bc7178a17946cb8a59022a172c5c849598cd23eec34690ad041a19a434980bb016e084c10c8a4d216a131c52c8dcb0d9e29d465483b512b142d66598c0d140a02b44e085e10bd21a8438285a90b4e0b8c3968ca7103242c60dd884a96ab29a43d5898919661f6c04c809d0cb642f485890b51f7604b43d58993127e2624606898b18ee19a450280ad013602644e0809d0d121a3437a82b903d63d2c5aa8a7d1a1e255431487010066329c397806f16fa24445b381bb214a390c860c5890cc92d5603980750fae22d45aa840d1fa907ae3d58989196630344c58669140a02b44e085a5217e33cc6da88e10bc20b9408c811703d6107a85ec09b0132027403a8a5d0b3a17846cb84b911f6121c30986071e9542d62e990b18f5626246598c0d140a02b404d8099138202742cd85b50b6216cc5e385e5125e3d2c08c811703ca42fc6da82e5083d42b652890998212174a845c68d0f360d52843c5132026145283fca7d12aa29d283cc895047541ae3d68c091322131c5d48a5919521b3c53a5067885641940cf8b6ca0cb0e541b35063883627e24adc40d12b5418626788ef11e620543dd821105ae099a23ccb6108f141661bf90a106f9412e010810ea0830a8c378440b8812102c041502d85ca18e4254859d0376) (ReplayFast.packedGroup 6 0x196c31c8d9703d629d47a588bd0f21270e2d68a7d14d2044c53c86dd092a199c3d5898b18ee300434446dd817a02dc04e8a710cea19ec36e89c309c2143a4e1c7a10bae173c538867d0cf624bc07e81130bf11b7604c809b013a1b747a585ad14fa1e842eb8a6914e219f433d892f020640dc07e8a49022629e41c580e70cea29b43d5898b18fa1ff44c98c6f131232cc4c88ba9017e281405689c1138629842d281410c66178420f8ce31a563eec3978a8099c7044c53c87ab131230342d68a7d14ea365c6ea49c38dba026404e86548dbb16b453e87a10bae29c433e867b125e03f4524811314f2027404d8099020640dc1c587ab131631f406a860f0dc2270c3eb83211a0117460c083e88b5b044c53c8cdd00ea1e842d6862314ba173c69b8a69091212542e886670136026404e868d0d121bdc53a8a710cea19f44978103206e372c10c8d788ba316b43d085d319d116b604d809900e602745348a710cea19f433d8a6d125e02fc2e883851d3240dc1168ce30dba29743158a61022629e43d5898b18663abc63e8c1719d603c40898a790f56262c60b8c7d18663abc67580f30b3a26446208a05015a27042d684a3093a27146f88f53149916b60798c770cce02b44e086890d1a1bdc2d64ceb8b3a281405689c10ffa171c316862b20611b7604e809b01323a6481b807314e219f41168ce3022629e4534867514da1eac4c58c330ba20e147578989196626445d48c7d0cf624bc05f86dd0f42199c2eb80e701aa034c3fe88b51e9629842d288e10642295430e87a30cce169467586a10bc208c4321838308822a02675ca05015a27042648cea9f77199c50280ad13821a7434f8a61098e16945f084c914b205043678f911499338e534811314f229c433a8a6d0f5626445d4898b18ee199c05e80bb016e01d424a8d370d121a3428386f50dee086453a8a4d19c61e4274cca69022629e453887ab131230344c58c770cf619f449787a10cce02f405d80751d323eec2eb84951a6e1a2428386f50dee298453a87910e421ce46878a809f7719ec33e892f14d2044c53c87ab13163a642e88c330dba1e8c3d080bd0176026c04c8073013a29741d4822906d60fb430d8f4b0c0e1b84372845b0f9e1e4c37b8a749be3044c53c87ab13222ea44c58c770cce02f405d80b718ba34745e58a750dea3eea2e8ca69022629e433a8a6d0f5626445d4898b18ee19ec33e892f0f461e8433380bd017602dc6f885d11d320da41068c5d1a3a1a3453a86f5092a175c52e8bcb1f772964367850f1a4e1e4274cc6dd0f42026c04c809d01aa040c3058a5d0c363d2a2e8c6dd0f461e8404d8099013a286450a8a5d01aa186c2e84df194d2044c53c867514da1eac4c88ba91882262c63e8c77132a19ec33e892f017e1e8c3d0866701360264039809d206e08b46f886f70e021c0c53a8e99149a09541c48a2504321a340d98495052207dc24e8a5d0bae034c1bf41f7938202b441f8a0503ee08d440c429198fa0fec0cc835883ef281405689c1107e32fc40c88a306460a440fb4e9994da199c05d80b7050e09f4367823114b21a842638a609be3044c53c867514da1eac4c88ba9131631dc33d867d125e02fc36e87a10cce281405d80b7015a026c04c89c1013a34743448d5b0436084c24a853f149a09f411886a108ea204465f862d0c3e29747a58d758bae035430546dd8dba35d23cbc7a3073a0df238eca790262298236ec6dd0f9601d40398df114b21c7433d867d125e044c53c8a690dea18c433387ab1316262463b8c3319661a2424a8a6104c21e5a702d0830f5537c608984e30dba1f2c3d0807300ea1c7469b86230cfa19ec52e892f0b9e175c4a9c0fd0bf11b7636e895314ea02f405d8a710e7220143c94de39be2162269ec90f0b11254e3d089530b9e33a63118a5c92a7254c08987a10be617e42eb80fd1a7a29c25aac6171e95254e534811314f2298431886670dee1eac4c5898918ee30cc6598a710d1219f433d8261125e1e5e29f84e30f4202b404d809913820274311862914ba129c2eb810311d640dc757806e8dbb122424a811314f21e84333807514d2374c25a879714ea1b743678507149a174c3d5898b18ee1a3410c8a7114a219f4081892e8f2f044c53c84950cce1bdc66e86888dbb02f405d87910fd21e5a089ca6916aa1e8c3338075022629d46f18a6d0dba17ac6748a6114b229c4263867d0cf624bc06989531c0a1ef4366905892a7027404d80990dba01d45aa8ce914e219f433d892f020640dc06a8de314da17ac52c8a61098e34dc3d086e112a6183c4a48f4b19661d92702c0bd01761e4439087390d3a2a046c2cba91362343a36eca5d14e2044c53a86dd16aa1edc05e80bb1c0a36143c94e05822629d436e8b550f6e1dd43e88d768dbb044c53a80bd017629c436e87911b0b1c246bb46dd822629d405e80bb0dba381269ec67d0cf624ba089cde3022629f453689551bf922f637286068227044c5eb8a50822729c433a8a6114da044c3338a05015a270403a867d0cf624bc05f88bd14b234dc4a98c2514fa1bdc67e8c5d0d12086c109849919d72064314883e984b20243e8495394da131c33e867b125e01cc19e822d16aa1e8c3d086670136026404e86f50dc21a246ad84a3149a297474c85ef0bae08c47ea80d30d4233ac1d2837d0c1e)) (q (ReplayFast.packedGroup 6 0x228422a83671cea043a3cfc20d1a391c7620b80bb01720eac23384230b5a29e43d58989181a329c53046dd87560cac80f45c9882e1f5c2ee85ad14f2105c67a85bd0fb6044c03980750dba29d438d87ab131626444c48c771b7e2ea4606879f11d229b45d2871d0b9224bc11181f90cae29143b78cde91d319a43918bc919761a7c3b6876b1f3611d416a82b104b20c142c384a711d222c23cfc5ad14f21b743d5898b18ee01cc03a871b0bba105c67a8691041a17260898ba50e3a24bc67786570b920daa38ec32b1db5182663b86888bbb1c742d6ce0314b236a452e807300e201d42ee8609141a2f1c8578809101a1e7c53e8a750e3e04346d38a610b5a3a0a5e3c5d90ba616cc25a45ad94e2027404d8099206e1f6c1dc87c50d8e08cc2d68a548f3f380c52c85dd101229f46d380751b5229743048a0d1b1e298452483ad101229f44068a75140a02ec05c80ad0132270431c8e8302561ca4395879f08ce108c65389ad136226cc6198dbf127e1f3c68382b31abd1e7e2288c428c131774530860917ae0eb453e8da70f3e02ec05c846f08e2108c1f68063194d1e7e6d48a5d14c229c42ee860917ae29f46d38e0314b2026c04c809d101a1e7c53a84db1d061c842d98fd916a91e7e5308e0314b2044c404880d0f6e29f453a86b51b4e1c8474146099b52297453085dd1c062964089809b013202743048809101a1edc53e8a751b4e3a0c30b8a710e423d2c35a85b11fb2136a304cd250bbb380c6d48a5d022601d453686691ff242d453885dd004216d425a8e990bad17765368a610c72296426385ef0136026404e80750256182481b85dd0b3616c42d98bc71b9e24bc29988df0e421e7c5e18cca8c1302ec05c83ad08de108c65389af17a6351c70045dd8bde02640958a6d14c218e452c84c70fb6027432d80bb0172026c0388075206e04342eb84b5090a0e84625846f030617743048d3f0b4a3d2a85acff917f142be09b8c7f0219283601085b5141941fe010810c9ff32024406907e9c0736a452e85eb1ff229b47018a7512aa29f4856c80917f13fe66d48a5d1e630e845044da99aee36a45368809187a2f5c3ed80bb01720e8423884071ff136a61d090ad14ea1f6c3118a7d17ae20246d48669017602e4238840714aa1f0408f86d114b23cc46e150ad813a026c04c862314fa2f5c81b88090cd202ec05c83a108de17743e08e250d96293452c821917962524530859d10f936a66d48d76a03b18f480e50a18cd21a7a841c6350fbd41d62d88f4aa0c30cac7f84da78dee29d435f8da6a06307e41144ff9823e29527f4c6fb197d36a63918a75100e36a27f0c7090fad3f660898071004214c430386f30c1e37e47754fbb850e0a140fc822c9ea71c243e84f398e561dc274cc0d70f4d2fd65fa8d1a9be316943218bc49bcb060445a461d8c3e18745be4dd9940a02b446b4dd58ebe1bb26e5c01f030536ce3f18d97837617926bfcd7f02bd35e66ce86bc9acf0df479c83809a57131c64888f49a4b1f6c05d80b91a4a0e8408f8d6708dd33ae2db87a699d3046432685e499cf0e747264cc38abe3fa262cccb3181a31625d0c5b917412eae0898a710c0e14c46ec45578aae157c3b54a5186560daa429c053028d172e2ce8cb30bc217946068a05015a2704334847f0fbe1f8c395872903762d9c2ef81171fb116b608987210dda0a8c2e54113822637920f5c4a3117906f61b480d3177104c61c58bab01e2330a089ca69022629e40988a5d0cce281405689c114c216743d5898b1322262463b8c1719a62ea46598bdf03d629645e58be70946131c5e282b90b8e1a7435085e720ea066417181bc83d7027434985ad022629e40988a5d14c21eac4c48cb30b3a01d46e987a1017a02dc04d80990a1e07ac08a85e50c6229c433e88530cf624bc7a580db0c15214e0988a5d0b3a42ba36ec80b114116b624784e083d729a40898a790f5626445d486930b5a29f43d181eb070a0dfc1be8231040a42843678a7519520a066738a8083d729842d68a7d03d60a0437a87d71b6616b453e86f50fae0fb40898a790f56262c63e86dd1c1a340236eca69022629e40988a5d0f56262465989911752262c60b89930b3a199c50280ad13821a1c15c82130b8e150c07980ed107e32fc40c88fd0c26214a140ca69022629e43d5898b18fa31dc34987a30cce1a245e4838314e219f433d892f017e083408985ad14fa0a0452886dd0daa1c24671c7d108a21f5a36ec0bb016e17161cb827c850304c452e8a69140a02b44e089c50b8a066c2ee835283d729a40898a790d261e8c04d8231040a095413b906b06fa10dc5404131822629e453485ad14fa1e8c3d08667017a02dc04d8099013a01d436e8495091234dc0f585d301ce29c433e892f01a603f40818a49206e0e2c3d6898b18ee31f4344868d0dea08643eb8a4d07da0d4c1908a550502144c5308131150211044e1c38304ee0df2140ca69013a026c04c87a103d6174c36e848914e219f44978103206e199c0898a790cea29b424a80fd14920e2c3d6898b18ee1a3410c8a4d00e608b403a8d37017602dc25e84f9181208c414041eb83d629c245ec7ab175a1a320f5c11314f201d436e8d3714c217b45248507092a29a43d08667017a02ec04d8099013a19d453687ab1316262463b8c0d0d121a3437a89c31502) (ReplayFast.packedGroup 6 0x15fc16a81f68d5f08cc39080951502300403a8a6d0f5626445d486690d3a12f452e87a9025a02f405b8be70d12296424a892e8467025482d8a8083ef01d453687ab01e2264c6378a05015a27046ad8bc904363ebc7e5883503ae214a03ac12d0e3a296442284e911aa08cc0fb8075141907de38e8a5911aa1abc0fb4a0d817a02dc497c5f70a19241e00f820311d307e45dc407580ea12e447d84871aaa29c2119c6ad0d5608ca46ac4e9108a1c7452c8095150204b46ce8113017a02dc03a86b509aa17dc25c8514908b29c438e8a59025a01c442280210b6612bc76d8ee10bad211604a8a810e921c7452c8113013a01d44838b930b6216d4299892f0de608040fb471d812a2a046c3871d012a2a043ff88448e3b1ea427188d50e3a1b6c09680951502026412584370f92339c06ec0dd02551c7646a8a7514fa1bdc03980750e3e161c2718113013a346c3da89911b7e1dac39086b50e3a29c246ac8d5012a201454048d5812a2a04422c5ad14e11c7637585cb8916136a2e4c66d03ce1a2a2d6c437002d13ae53c84e9812a37f20fec437104d07de0fb8a7917ea025454081f714f21eb44c48cb3046613540fe8907022a10dc1c14233822602546bc8a8083fb044c26a89071b1212f42f38a6083ef044c04a8a810d8a367435b40958e3a2644620898b18fa027404d80990b9240dc2d68a79015a27040fe8a4907160254526821903ee1e643ce9071117a0d441aa8d4b0576150423b83ed01de01bc4218cf511d622c453e84a70dee013471d8f0883ef07dc536809d013602642e49037012a293410c85ad14f207f4524838b0e3a262c6198c77140a02b44e0823314fa18a47579077140e20fc274879b064a41c440c86f721a229d47078a5889d3270405685ad14f2027404d80990b9240dc0fe8a4907161c744c58c33046629f4757862918ee02545269077107e281c10c8c7d140a0d5447080e9210108ce0fb85ad14f2027404d80990b9240dc3ed809504662954526821903fa29241c5871d131232cc606898b18fa31dc50289c1080e13a41aa8d4b01ce03a452e8cf50fae41c47db85d90cd6177c4778a610bf2138c81544e98b5a29e404e809b0132172481b87db012a08cc52a8407149a07f4524838b0f3633d483841f7813a026c04c85c9206e1f6c04a823314aa293438e898b18ee356c37a81f714fa127e20387d683ef07dc38e898b18ee027404d80990b9240dc04a8a4d1ab608645f985410cd207f45248993127e26445d48c33140a02b44e086291d5e255450388e1197e01bc1928811122211d4868869d0e5a3b4c2c481d70c7e19920fbc71d131631dc04e809b0132172481b8095149a356c10c85ad14f22fcc2a0899118822ea40fe8a49071619a40d987db046631f44ca879d08ee0d441aa82bb01de03a40fb40958e3a262460689911752262c619809d013602642e49037140a02b44e080951d1e13a427585cb14fa127c5eb88468b970e7405d80b911d21f8c3ef84230e46370423744eb94da16b453c871d1312303404a84e91d1e027404d80990b9240dc19081fd14920e2c4c58c7d18ee281405d80b7015a01cc4e0839d113a340c36486c3041a08b452c8a7506aa43440f28ee901d22da2274c0bb016e18f45d387df14da1ca444e86c314e9025604e809b0132172481b871d131230344c58c33015a270452a884514fa18a475784e90126025462d862711a913a62d68a79013a026c04c85c9206e07f4524838b0e3a262c619884514fa3abc3148257132624fc6378989181a26445d48c7d140a02b44e08b89141a1c04037884316fa244444a839d08560ccc2e58e4d07da29b479f8bd716ce075c31f86650fc616247f184eb09d222f4350821304752f5e39787e105c24282506c38b14192e262d68a79013a026c04c85c9206e0e2c53e86f7141b3aa41f685ca908b101c2e545dd8afe1ca480345cb817602e41ce8c2e83fb07f45308a5d0e3a26246598c0d013a026c04c85c9206e18e42ce8f41194e1f7c62c85cb03760b941908dd88b97167431c871d131232cc606898b182e027404d80990b9240dc50280ad194e1f7c47086690b9640b20fec71d131232cc4c88ba9013a026c04c85c9206e16b453c80bb016e01cc2ee85ed14c2296431c8a0b171228341c28389149a07f45eb81e50cda08b4681827d14da08c468241fd996601cc2d4902320122f144228a6d022a092c681837f03fa08b25ebc5ad14f2027404d80990b9240dc5068389070a177453086390e3a262465985ed14b2282c0968c0d1322334c50289c110222054419804f20662f5c53e8ca7140a02ec05c80ad08464114680846697af1c744c58c33013a026c04c85c9206e02b44e08eaf17b1283604e809b0132172481b871d131217745308639196617b452c8a0b171216f4096839f14192e2631c8cb3181a281405689c10f3a0c941918ca70fbe31642f2881905ca42c2506c6390e3a2624659898b18fa027404d80990b9240dc3ed80bb01722e245068a4d0466086452a8351085635b25c4c09d0136026481b8a0500e62704106822d06a20d540f28197171128362d68a79017602dc681828704fa29b4118906a8b93283452e85c914fa044c04d8099013a185c7a585b11b4128362e48d7691d318e4530471d8b5a36622e4c0b9082e02ec6d1871d0b92105c08980710656)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef60388bbc810701c40414b7180e22dc24fcc07113f1272603889c8a16316745b150af84362f2415d8350a1031b043a084d70d7541d60388a610032007400d80490d7541c63d285b30b6a0da41118044a0830e64820506b859608b280dc071003a406a70fc0710c9e194470f505b8f42153c2eb4c2d985a42fa205c071081541060388013203d40e608283ab1da940b633b867912853fee03889f90dd93fe60388411081e0f5404185290c193fce038801d1ff534e6038837f0d7234e435b4e9d83a63a722bdc4c50af613ca7f2c6f10dd60bcc1524fd980e2006c00c801d12813ede3758fb70ddd3f160e88c429f6f19f417882a49f2701c44048e349f232ea44d88fe680630edc40680309eff15ac24585329e7f008c29682a69e73029405484db1e0300840954ef98eaa1fe26d2c1c91b493b863348be69dbf05e41f44d258d9e34922c1c583094213b274fc7450fe13a6621d8439206d39e628386d89ceb0eec75345638ac640e2736ce4b013d38ee08f8ab89c1f25545644e0383a60df2700c247104d37f61228282919f07e4467822e9bb30e841bd4dc18ea22b1a6ddc53109b536a656c82191541369e56f86f715b1369606d81829b47128c6dd4d9d80e200647494d998cd21a2227dc4fb09fe15426c7c5630a8a16526c4c8fb0c0d361e123837a9b03111c3a887f297a3167426384a30b0e2f445e24d7985f21d6a6bbc74f168935b63a88b449aab01c400d801d0032260a6a1c5110a26152c25c4d3b8dea1bac7684d39839e2ef2697c20d18b934b602a82869a4b01541424d1b85ee29860388a609a07011c02283829a03095c01b403b867a00ea3acc071033e020a3abc75701521d62678c3fb1f8933be12b811e842f00b410b49c5805a271220fc041083d00ee3ed803a999700fc7c84c8f871241c2645c0b11b4930be2448e6c980f27ac7c94c018aea3be25fac6791e012eae33e9040971b1d247b44b89873a33c20fac2af03e9245617789149403081c50049e983f627a2540c6751fc929f628885650a2929e6038801b003200744a3437986f229d23e9c0db0fa529d60388019003a006c5184a719566092c59d4a6d81fa0392534c071191d298600d8e7894bb2c245a984a91631296608a8d3881330cac1ca809894ab108c3f04a4d9942343a524c3390f4d28360748354940b3b1479c407180e229a24e0c33308820dea4acc5e917ba329a497c01f021923a63938fca837b0cac5dc81bd003e41621e1c3f30785235631e8ba690a704241d783688e3b0fcc3e744e987520d92140c5ef01770eec3e240b986761e9a05bc2b70566099a056c2030f4d02764068f7e8137200c09b4099886e0dea04ac48b1ded01c6274807080eb07ec1144071812a2a0405b87ff00e101ce645850c80e301d4524839f050229f437b8095150202ec05c80710862119c1f68e9f1b3101c604c8095150202ec05c807300e2108421b846681330a0453e86f714f201d452480951502026c04c809d07561eac4c58c330f9e185c05683ed1e9636045d54281816e0254540880514e907de2f685d282270a8c37640b794f201d452480bb0172044c53e80b703ee0eac23883ed1f0d07de04a8a81013a026c04c9037171a29f403a8a4905020ed452681f718610a0605d80b900e601c44ac847083ef31f461980b7012a2a0451281f70f9d044e53c809d0136026438e9037050229343e887d50dea0fb4089428180ea29241d18280903f090c1bd4281812a0a0238ec0950d5e2a02275c7ab1a5e42ea119c3af0bda04247534113812a2a045c682190f5a262c05ecc7718fa3fca05bc09515021bdc6a18a7480eb01d45cc89910f5613aa056c09b01320274311861720ea297203ac07514da19a404a8a81015a29d405b8805012a2a046a1868a816f02f453e80ad14ea0254540809b013202744028d43016e08cc81b8219149a1b3453c838b022508ce05e8a7d012a2a040568a75100a350c05d80b909d229e43d5898b18661f3c1f68cfe82270dd47548a5507da201460340bd815a29d404a8d3b150102de04a8a81017a02ec3ca8739103d02b603a8a6d0cd202dc53e86f70d12125404a8a810136026404e84e914f202b4311861714ba3d2c2d885d7020604b404c812b189902b604e809b013240dc05b8a7d00ea29b43d5898b18660e2c31486f71ab63abc4c88dbf0cd21a24089853f015907de52a83ed180d02b605b8a7d00ea29b43d5898b18660e2c3148eaf13222ea433486f70d1202b44e0806f11d607dc38e869d08ea129a0fbc0b714fa1bdc03a8a6d1ab61eac4c58c33071618a44e080ad1d5e01bc4758cbf111e31741098991175219a434487270e4a07dc253847504761a82089c6f70cd202b44e08cfd0b0e341c5be9007115e1c9c18240b7812a2a041198a790ff61f4408986f500ea29b404a8a810136026404e90371ab62f24526820d074a02ec05b87c10f863b7c13e4113812a2a043fd87d10ec202545408075025a044c195839b18fe1e9c3e08d2d17a63b7c36b90590bd6211600f88e88467025454082330d5f1ffc4504233813a026c04c90370d5e1c8411946af8d5e16f403a8a6d0f5626445d48dbf0cd2428434e8f9b108a356c344876b0eda172423a858705aa129c471888f0475211604a8c0115011c7603a8a6d0f5626445d490a11b7e19a45f3876b0eda) (ReplayFast.packedGroup 6 0x46ae17c82f10dd946a68b18023097223ec8cb807f003e060c30681f30cb5469e6068f19168d465e0e981cb0c1907ce22481f2a2c710ac8b191970a0e029c2d8801f1e1e46742e951a580762b728d1d1992343047c5728ad915b6255456f519f866a46240858225010546760cf8182a33715bc3c95199823e2b8a8cbc0a70856458c011801f096a01fc0c18f0e9a0b2c6c59f8d0515f145ee08f8ab915ca36a48bd51958a0e174a416c321105902b605686bc81d703ac3d55193960a167458a51918c462c0a8c7c11f15b946362ce8b12a31720ac3eb5189a19645961ca8364a2c710ac0538023003e108c24a84b911f612dc03f80810a0e060c8c291630d961b1430686310aea3edc5fc8e1d10122d147689164a30f188c57f51638856029c47d801f004612e403f8183230a0204211860d0aea3edc6719162a30b193c30651838c62455a8bdd1811c3a25348bd5181935e1f8a8bfc68d158e0864557445388aa114c3c9517d8756407a8bdc68d165945e670e8b2d117a2d0a8a6c64f0e8a45328bbc219117945d61b2836b0732043a8b8d171168945ce1d88c38a2e338747688b41168e453c78c4f519ea22d4a8b7c639161d45b631c8b10892f125c5a6516b898e2c4a8b4c4c715e1459e59c84c715e5387670e8b2ca2cb45843f1914f935e25348a75163968a2c4c5a187ab1312303465391618c462c2a3abc7570aed457e31c8b12a2bb108c8abcb470fc626bc6339156a2b719e43d351598d222cb28abc7ab16854556121820aa2a70d941b583af021d292633c8a48a2a318341ea87d6a29f1a24596514d8c0e16c425c84b70a9613e42bb49e193c21c8c5408946806b00d44a2514b810614a463c4edf88163b7a8a4c1cf03920faa8a3c07f01021082033c06721413e8e2db8fa2a21f006c88751458dee347284ec469213a11b284ac32d2129450e2d88f0f1c32183a8a0c5d701ce212289fc73b0e7a367289ec4ad0a1e15142494dfd844637f289dc32910f944e6113836c906b20d40275137866e0cd41ad513595363b9c5a55133866a027a898c39f070100563a38014a25f016413e512d848e0e0a895c44708920072894c5d7029a173a5aec6c909aa2d72893c3a322454496187827ca2471124890c1270701444600e897ca21b4434888511f9a361ae288ec6790d7a1d043a1801aa2370e74867511988560f9288bcf0508d94456125839d0d86444e69c8ce6a223074c2ba82f9221f006400e897ea21b15d40e982f90035442e21a8a6906560e542198d9d06fd44263a6874b1b39441e3a087431b39222e445883ea20b1cfc40287f6a2070cac1cb8e4ca203007400c801b130d43fe28f85770a96124a87ec41503c543ee2398518a1f31d1c3a28e92a1ef1d3c3fc50f586560e5c6c350f38cf219dc02250f19772043c877c07d045131c61c6804d0f6a31c40a150ed871a013416d43798d6e094c1bc50eb858a0c722b2c56509b543a6129844706f5439e3a987551b3943965698b01129e2a92871c331065e25fa870c59d1a7d437e174831ca1bb1bbc37582090549436e1cf8c4aa0db167483687aaa1b338a43f987451b39433e125837e8f131e243be82d0a197105420980829f4b3e943054fb98b6222d47d2c60702f23de629480829e5f16dc2dc89469d2b103c74a4f1f8da217ac1d287c49c0f3064121804698b717ac3658e0696ef111c77c43cf87a60f3c193832907ee0fd45bb4c3984460d92324c6b71ef21ae230ec6f51a1113964c5898918663034272861d0e52191c3ef461d92de3cba272c989181a3ba44c58c3312de1f8c62d86490c3a2d9a1e0c751162505460a890cb163107ce223801a83130a7c00d415183e6054420b83c082a307cc2d88c390b6a16cc4c387a5157e13941c2838b07122a345538e330486209c1bf8b131c6a38dc22b845904fa1f5c0a8818913f1139661c8ad5161e16c458685b50b66261c3d2859b09ca2c6c3ff8f1e89cb2afc19087ad0076262c4c488e1181a19a45888245104e108c44943c1a19e13943eb41f3a1b22afc1068715162a16c45868c3915aa297c51189df0b3607cc7dc87d70faa1bd43ff8f17163617743d6898b131231f446e8c0d1c1a186444983ef07823e927dccabf041a3ee20f9d0d9157e16d42d9898703f216c458687a507122a9c41384371636108c0f950d9882e1f5c3d28b1313f20e547854fb987da3ee286bc7550fe5435621e801aa19f1e94085836aa19b10142018082a1931044861c40f010530e661c90c31312303458d85b1161a16d42d989870f4a1e8478b88930fbe108c3908d53162530e686487a5219630e458c50cb8b623b22864c5b50b66261c1518b12a187430c3d750c78f421d4c3fc85710d79430e1c285b50b66261c3d290c3157e0e2455382432189430e1c285b50b66261c3d290c3218b10ac1bd50c3870a07e442849018fc2316c48050bd852e0f8a85ac73b0e7a0062831d0630cf619f44a150638dd61bc4179873b1fe501c6038906283bb01c40ee401380e2004a20ec07108393a4e0388e929c8b01c47224e1b80e2386a739c0711ce538d60388e349b8f01c46e34d5380e2354a63cc07118f1006e038801a803301c400c401d80e2007238cc0710e3131d60388c749c2701c47094b8780e22e1a415c07110551c560388714970b01c45c2405780e2015a02cc07100b1)) (q (ReplayFast.packedGroup 6 0x134430350a388a6428c8fb8747100a1fca8fdc219159947e61898792a3ef193c3288b60a3eb00640c151f38c0e477c0538e188f131e2419a83370142027c5b051f1848e0bea8f7c3ad06cd479619691e4a3db1b2c25a51eb8886193c00e51d78912475a6c8cb35169a36445a951e98d9e12d28f3c945117a26028f2c33904553ad63d1867d1d693aae327874f1d55478e8d987ad0c13262c3048b2c88f30cb423c51e1852e25f28e0c11f1fb146263d386570662027a4bbc9771611458e1cb8cc8a2a30cac8c4510d841602827ffcad3161600ec55e4fb7873233227c6c32b22a13ad6072809e9cf3432c1b34dd384961af25b0c01d12c3006c8e6491b9aba060a3c4c335066e028a23cc40b06d5114e23c8b610b62114c3eb840f08220f5448d808288a73edc5b091b908f21e244b091db08a6458c2118dd3095e2514051897f130639e436586c5004a255453c4e7992fe028c31891c09ba746e48ed86310b62108c2688eb50c1e1c842ba910d07be007437889790cce19d453c87e7135e351c630910092c310f423c478996c246e42d8847908a6458c24a8fa317423ee445a860701422514051808105360f5426887d70a0e14146aa8fb712fe3ffc37686670cea174c53c8955004a1b2c367901b12863e346e98789173208ac4c88e791a6225827ffc97f0142028c21187211e2a328c80d4fb7888211e26e9cfff0d1a1bdc106878900492d8623c845322c6108c47d91971892374c5b08eb50fde15d400e8631096e028c8ee8f158d961b143af4eb58dd61bbc3d083df0c1d2d8617c8b610141374e303860d0f420f7c3784d378b723ad400c4ce38396027c2dc860a88f3338c78a916308a6374c8dc85b123be34dc01080191e1e15d48e2919508f134de8b184531ba646e47db85b11a6e12bc6a851c199ae406a69bc4d10c1e060c03f807d1a6e3f927dbcf1522c6114c6e991b90b622dbc6aa916308a6374c8dc8f150b622dbc00e8019128a29a40248b8d14f219a47ec849523be1fbc3f6859308f2141c25985d31f1a260436586d10f8600944a183851482470481b4f8d803a006445e87ab131631dc34486f7004a1b3c4a18219206e042c7c6808288f311e47db84b4a3bf16c4303860b09a247148ca4f15a2c6114c6e991b90b6202a417c8f1508f2141c2e991c5116a111c32d51bb96622d445a791bb1675374e47d91971e2a28d48e98607180215d46e98fb781023eda51ac8fb146a007430784b90f4202047f24f1585f23c547db51dd9302335c4bf4ed597423b5430351db803215b462451d9989225f28ebc33319d531262dc8c48a39f2cdc3918b409ac30cc46b0401386560e5400983649f3b2bc45578b3716263e7454a45998b3215da8e4c75d14e9455e8ab8ae2a35f46241ca854719924714306515d95c22d4401d8acaa2b3432c1b5515780762b327cec4c71f393d167a289c6a29f46945634f2f823e2b925fecbfd13a5114e79785b108a6458c8a181811daa181c1ee84410b621e9c2448d509dab386424280a288a7338c797916322ba114c8a786310846125476a85cd22ae0e848ac86c722e145668d98b470fc626bc4a69159041a332408f8da99b522ae28a7c423092a46bc70e8b451da22d1c8a791aca35f16c456e86071c32121426880a30d9245ec50c811ea2f70e548c75151872a285276ad1b9235d114e8ae8f2f2372108c24a91510c6247242e6865b0aea159c22991570d9a1afc40687930632113476a917aa39318c48ab91c3901a2fe28e0c5d317a64264081812aa36b13e48d051af8b62174c8e29142a343120c26d518581b604aa8aecf2f22c6450c0e5915d0c9e111c8e743af875e0d9a2c9c5050a96164a8aecf2f22a3450c0e591c50b62181c2a3848523693cbe8ae88fb1e5e45443e887ed22c646142db91aea30b23ec8eb91838c1e06046a84f2fa30a45748b191c32342460c1998f2f0b6e4702797c4b70d8a19fc6ee85b91e5e260c01a897ea387458c8ae9185230623ec36584b70b6e122430783dd0f4d460e8d088fb0846460c5d086070b6e25f28d0c8fb232e47548e75185a2ba23ec8b191bf0c1e06041ee91c10141457647d919722c6470c8c291a123b228d48e986070c6230948ae51ab8656140a8d0c8fb232e475451a91c90c19461647d9197084646148ec91ab238a28d48e9860723060e8436586c50da22d148d0832b1429476647d860f0c1a16dc8ebc5b91aa1461647d91d5146a46128eac64f0c0e474e2db85b9014546168c291ce946b007400c8a350971474626390e0a39f00748e6c01912f9472e4fa87d6a3931fb43e851c3a2c6470a8e3c20d04f9471606a919ca38746fc22380a5015223ec32d8606a38312243d351bf8b6e16e405051bd9da21f3a8ddc955169146ae25b84bb004228d28bcc4f9090612da8b1d1ab22c645e48dc90d4a04b08941684e79a04a42641d78e78a357458c8bc91b92356006a8dcc1d3039622d28dbc7cf15b20fcc56151aba36e19f48d551b7814a45e42d88023003e450c0c1919d00fe46d68ca84b4a3630a7410551a98886111400d5179a352458c011849511f612dc27c91b122f146ce7688b44a363074c86a51af8fae0f54307517997560ce48a8860d0c0e05fc1ef87a1003629a417c844304162fd410691790d962d1c5968b45166e25545a051ad8fc61f8424b872322d9) (ReplayFast.packedGroup 6 0x1e942d885b90fa21f5c47d8a1d013e044437882011c6d0876445821c8f130664075411181be0c2c2dc85b1097201fc25b8507143a027c28487891b4e1f443eb841708b6118408881611c0e31a26d3c0a5014e23ec22986510c1a1fe40e48e4b0eb5287618585b10972020403f88fb0b721e8450e86eb0de239b47f24a1d81be0c2c2d885b9097201fc25b85070fa21f5c50e841708b6118463481111d4e381a50ec0df061616c447d85b9097201fc0c1860d0c621f448bc87a50b361e843c484530c9e1fa448d8b430daa1eac4c48cb31626179408a89c2923729d45fa8a308617037c18580a702723864294918a86170c2c06f878908a6246c3698a1d0966462a51ac0d30089287625c88fb00fe181c3078de1030648ec00f864f146a1d44851491b86161e242298ead245a48c436d91df09f248bc32d430ba3fe1e2418586d30a0e287425c88fb00fe246c307430b81be1e24229830b0fae483c8a181a10a0e378467386da86170c2c06f84b70d9231a63eb8417231d0c2e5ff80df8f12114c24a8c6906161e842d885b9097212dc47d807f01021bac3788b5f1fca080473680a70f4a037c3af86511d69037e3d287490d92369c06f8eb5a4321832736c183031215d43064b5f8dd60bcc378430b98d21e242298e6d24621b4c5af830b247612cc91080a7014a07440e381cd0ebe49046a88eb524861e8c4e15243901e1bb416082bd08d93ad60528083054a040475a86eca48319f47e386ed122a0d22910c78918d239b491886d30a0e2d7c18592212475364690a85d2806b006401a499f966a267c6c840359aaa29e400d8035221d48ee25c88fb00fe020430781391dd6007c772865b23e31bbc755c0a905490c2e6348e6d24621e24369850709f22d7c2828eab08a6125491d830b23e148fe66e8dfea3e319445708b311c3e2d3c59d8b490ea219a437b921f0d12174c4c08b990206268c38e8aca86171e246348e6d24621b4c28384f90a0a3aac5af865108a648ec25984950ba648fc0418cdb08a6125463b8dff0ea20c2c14a91f09bff00646ff523f82021eac4c58c771bfe1d4491ed21f014137fe6aa8a79003625146ff8024a477194425c88fb00fe183c6f08e92a4731c8c52652378442082a908c6070a5e174c8ef9211246b02943af523382fa027a899c3372265362637b871c96bf31a430586071cda48c43c486d30a0e362425985090ba6477c90886e50392070c8c48b5f1fa948c63648ead0cea134425a91fd0dd6183c03f874d039a47d2917d22f1cc139b663487890db61b5427c8453092a39b49178da71d5a196c33a9188a45f19d475680170ca21fa45c686ed05de29d26d3d199023e457456c8aa11b522ae46d3869107123012736cc690c161e2436d86d50a0e48b422985d323be03540e48e6ca45b19d475684b911f60204378813903123f92634cc69230b16c49134e93a30a3a4a5b2cb650e3948ae5a28add0e3a2b1a8dbd1b30f56262c63b8c33168a1a248db5185848e0dec1c183a3230948963aa82490d7948063fc91f3a412181a634c78908a6480491291f32286483c0e68507096a1b4c03f8c68a453089c1b252279606188c5a25225a366125425b86c91c3a2d0c3d5898b18ee2d143449186a4031e2422986db0a0e4804907d1f32286481c2e952098ade3862634cda518d1480636a84b911f601fc303860f02723bac06d8c699bc248023c4c78908a6125463487a10f4a16c42dc84b9096e23ec04086c10d9e1bac3788edd1fca1ce43bd873b03f6062490b839508de077c5dc4c69a4121e2424a8c69027214a447d84d123d2141c360920f0ef61b9c90b85d3243b042c08190cb0106409404f520f8f1231a409c84d10d82141c29491e911f6482424a85d3242e042c081920ea42f047c5708ad9154236a455c8adb0712485a634c78908a631a48f486cf00fe02042a391fd0c1e3bac06d801f0f2e3f9285ac3f307a131a6904878908a64874390873d216a1cec68d913f0036443c4c08a3523be18c46345223870a0e0290ec7892426141c904921d23be48862e992150a5e196a90fc67d03121bb290ec4b911f6020430386eb0dde19f415280a90cb5486e0b9817d241f483c0415219839205f41c18201013d485e3d68bad17e5485630392070c1d484e26886d90e6e3512908c60b23be1d6406a920f9f8e027a906d1c506d548263c4918d8e72426a851c8fb146a1bbc30782ef1b4a0e0a3c4c453092a428c3c487a50b6216e425c84b711f61b3c8c640df8f4a0e0c1bd839901bd463603f918d2411482e1be837b008a09346ce518d9aa2463c8bd837d231a0dea904c60d1b4a206c8c747898e2a1e2250ed143143a481e0e691c4a40b3574775520389921782900c7a70d520e0a634c7df070226bc1c28c688fcf35243f3504184a60e0a749c0191d2629841c14789a3fe428c22992010d821b3c90184b322f648143c49041231d48163c4918f1432354476c838103f20da40858eeb2285480e25c88fb0c1e01fc7758da5039a007c32d80a904aa45ec1c052018c62125426884b5096e2d1c03f85370c1e3bac6d280e124061b0c90052038db20e0c3548ba5231d463658188c701ce2d0c8c680eaa4032d0c70e87ab131626444c48c7719a6303461587e3165a22f4344802d05722d145198add16262cdc0198c12a3ff181c8f988faa3fb))) (q (q (ReplayFast.packedGroup 6 0xce44c080a1244630aa667cbb302fe3a4a615cc051bfd141614b80df20863e9414d8a4908a61b5420183e3199e47943bd82d0852f0a5c06f8505080e202c3ec42979c2a18c42828a492506079424a82970d9e2d145a187ab185638743d5898b18ee2cb43e686889857262c4c889891866334c65987cf18562cb43818a33166e27bc5898af11c86282c5e28bd90196204214bc0df208638547d9860f02f22924941833908a61b6414b8fb30c1e05e420192869c2b037c94183392086114c70a9284a29b08140a5450581be410c2298a49250614148a68fb30c1e05e4369849f0c620ce45a29201237a0fb414bc3e3052e4a1e04184b3244d48064cd8c0d168e47de8e787dea29b0ce4942829707c6103c163914ca3c7090c91b514da3761b5411086d30a12387424a87a7040a478a282d2832086037c22991ff02fe4a1c28286cf09a2453400d8747053a090418882fa8a0b4a1c52486d90a0a48048fb91f98e8e20148fc5201a086114c900528781be410c8ff817f25060ce452484530daa48043278e92a50b181c305854702f2020a941d04301be3b54940cfb323b1488e0228047244549fe0bf83eaa45f410c06f8fa5081e1f5a756cead08a648bc27c84da9493410c52480df24ef19d46ee4d178cf2345a524d04301be49dc8a18181149225f293ecb4315e22d043d58c031a0d49ee2b885750d7949de93b80dea4f30ce493a5277893e489a93ac6792362093c00d52698672496a821c0df093e410a8c2c27305f5410e2d888fb0b72037c8c28bab208547ee8fd8ab4a3c709f41c291e2a4b70284051809f2391481692d8b04a2e3101404150978106385620190bc99330a8c1f544b9a4d216c406f832d08a6125464c84b9212e141c2e687b70f7a134425a91fd06d21e9c6248139010207fc1148979014225144c180a3130e354436386cd14f21fcc01284c70e421bdc70a509781be49a42d8832d0ba6040c84b87a722b619d44be5097a4d216c42e9810301be12e4229909709a247f49028d510972125406f9269193216c484c84530ba6425c8fe863109a248145d591710d9a2d1c7cecb131a5729bc5198af1166e27bc54a8aaf1a563e72902c5b10ba6040c196864f2409425e085832d0966102c04183e30f4e0a5c14d867e8973037c93485b1065a125425c85070b9a13446249097172625f42d8832d22b5479e196840122f9425e19686d924ea387484b820d0446479a84bd0970db149d61968bab130225144a38669117a484e10690968973037c93485b108a6174c0858103097249d4268813924f21b0c9098ddd0cf2028493b5279a4d216c42e9810b08a6037c25c810324ea440c36d527781462d8225cc0df24d216c42298c992132174c08581030972151c307892309661b6493b8401104912e619684b8a4ef0cb424a86d3096648fc20590bd010549d619684b30973102c04184b907c549ce1b5815506c949a606f88fb193231249349042a4e3461c5995043a0862612934cbab244d48fe4c080a10146027c91f526797ae2dfa902cc430736490c90551b1a362006a8f0c73922951a9e3758b5f0ebd12e614d91e081bf037c61280df09721a9c36284d1096a36443de84d100fe37842d8845306fa369430746a781be12e42d886a7240a1b2c8f684d100fe0204303860f02723bac32d801f1aba02a439d923a9dc702a4771520589721a9c90284d1096a01fc04085b123e3181c30781391dca3bac32d801f23e2357291dc2a50ddd36462d88d90a40b1a9c06f86d1240a468a01ac0a10146027c01a521192aa2b62902c507097216c42e99261097212cc28385b10ba6042c04181030d4e48446a88ee51f8d46be129837a89731a9c06f84b70d961b4436291a301be12dc36286d10d9612e403f88fb0d4e114c8d787a10c0e183c91d9204a35f02041d688fb18860cac7f89243206246bc1b286311dca0fb437591a7968a2d048de91a7133549862d89215228638646b7c0a7238933b65af90a91add1a9e06f845319da498436284d1096a12dc03f85b11bc248543d385d30d4e499a676cced01bd498622980df24c249a4937c50724db0e846fb526b8dca1e9a934c5b109a212d48fe807f0c1e194432792151dd647d42e98d5d0ea2499e3db87f2a4cb0cac1cd8cc90f4e07fc50a5263866a0cdc012526188a6037c25c84b700fe020428386cb0da2200c63f87f50fe6451c328837308d211b41dc81e2a4bf4964580525d91962c6292dc623169549663118b3c9bc31e9430781391bc1495e1ce8468a4ab2cf458c8b4b1b7a2bda929c1271b3944de89b87a682970dec0a58382a4a329846ce8380a2d71eac4c88cd322d5493e1c58a94a49b16e4634524b95be00ec564524981b60112923cae30c462b4a921c1d1248549167ee8b50a48707243064f3d9e7a2c2a920c19d1bc109ee4e6827b08d942a629790a8a4630c34168510d83124432916c63915a913a619584e88d2b1a543ef522183423782886c6ed1a3644343af52199a360e028b5cb3715e23e0c8b584eca3ff182c307864f1c3145e61e590a3836e05b2634c7a5070629846348046a0531dc415a876a9e070f4481483cc97f72fec4e74eb5873a28f2750c7ab098e1c144c44e6d83423a826d3c7e908d931a63d2824d070528763d28f03237d0c2e07880ea822311a423683b51245037e06f830b0f42) (ReplayFast.packedGroup 6 0x2abc64783890e061c043d6898b131231dc659917f162618e4314806f04c2478647584a6a18324448604ed38e5a3b4a8eed10b06f9476e1c68a94a3b3040c81351d7932236fc5a08f830ed5472e0bc8996a34f18b43158cbea30b17b45ac5183824a01128bdc66f0d392d662d88b58a2ef013454e51758b62042c2eb4f4d83323d328b8c0e9199545a61f9832107952a161c4838d150945361f486e31892183c3d285b707d20f94151842323b944c67d2860d0f4a1b8c1f4512fa39e1f82161c40305860f8a88cc17922234334886c33322314356328864f21a938a64028e29239943560509110a187188c57350bda3b62e8274fc64f1d3d418e57b84c716310f761ee852b0c21410e21f90d48ba30cec2e84c53a2be314a80dc5b71f3b182c30381790a4a020a6edc5b10bae376c2e74b8388562e0a76ac01920353ab63d283ea8eef1cf43bb4e938a5e1cec3754e5f885644c270ac5cf0bae04242fc4dff8a5600726fcc87907d20bc41534da798b2301a699c3ad1429340e86582d0999f16dc00e817f0c2130ae59d8ab3166234cc5654bf38b0e2b9a5d9d1cf168d164e12092368457433414d813304560c6486682d0890b43341f343d78c9e194486b801c833b0cac8ba40ab815600842db848509120f5c0ce860688a717bc84c43d78fae183c09c87a707b227d20cec3d70156121424480df033a114c91384850b6e00842c945059c3a14122c9c60f241e3bac3db87bd1cd90aa68b48dce84f72b1c7b38aae833b02ac24285b7033a181a13bc9f52419067605584850b6e00841eb819d0c1e04e48e5419d87ae02ac244848508a6037c13d85930b6e121409c864f003a008c010860f1dd601f4154819d13ea09dc9138a51895e1b6a13bc277061e369a2c9c27b0c9e164c05585b7090a04e48fc801c84f702ac24285b70c1e0f5c24480df242a04e42298bb300423bac0ce807d13ea008c13d8229168e29448a7427b901e09ea5d9c49508a602ac1eb85b7090a04e424480df0c1e00844fa8eeb033a27345d986c10d9e0e5490b4bb3939a2ecc361917a97671b645cec31b073a119a13bc30f08ce09dc17d4a49957a086455248fb8fae12c4861475fa44a1b6a2b3c403052648c22a3c73112ce2f6225cc59d1789103e149918505a10f5e8eb80aa852f159c2ba879281bf16dc09c90a916be0072055d04301be12e4229829707ae02ac5d086071daa2ecc8fe88fb0a0e174c6ee914d1df902ae1eb82970156410c06f84531f66312430783d9081e1f443fd87b90f4e3544102837a8a0b2cdc5a38af116262d048e78f9118c1103e06f83d720860a5c7d9860f07b204e462480ab0972114c940915b081e193c00d85050f4e07fc102854724de12da2a3c5470a0e174c0a58efc8a8f1b5c04d830f076e44ba282c8011c51103e06f904307ae0a5c7d9860f07b20fb4940915b0c62469c14b80ab0c62125436586cd0d7e12dc5a3880d026e3e721ebc2972086037c22983d71daa4a1419c90bc87af3ecc8ec833907c608246ee42978156410c06f84530a0a0a5c5d086070c163e949178bb302fe0f6c16583d724d61fe21ebc54723da14bc06f83d70cfa49d488643d78a8e47b429780a10ebe292437642978a0a02ac82180df08a6418c14b8411081e1f4404187fb0a8e460a14bc45301be418c14b850507da12541eb8ead1856251c0128983128a19a437b86891732268c3e743d788a6037c831904307ae312470a8a498cea00d21ebc45301be418c05590430ada37a426886c507ae1e9a282d04301be114c3eb85051f4a0a6c5c1475f9e2a1342282c45301be04cc82185051856011c0228b9d0c1e3a4c52445058a0a114c06f81330156410c3af8c490c1e00d433a8a499bf21bc23afc60309a20f94362833b0069141622980df02660a5e05580df0d96134462489450d9a250c35f8947092a12e44b5821917e6252460680a301420114023904323fa18c409c91ed010201fc2298e5e81570a5c524904301be114c24a850520c602ac6818ccf1bd2312430781391302028405183db24461eb4377898b0ebe31dc3f487d11bfd333e24a8e150a8e43248318ccf185648fa681ca490156114c06f82970a0a418c24a8d031bd21f5c624923e9a072924055845301be0a5c2829063208612548548d0318921a9c37587e90fb248fa681c297149202ac22980df0a0a418c24a86030fae0f9419d923e815702ac22980df052e141483190431a05418e5d586031931340e83187a31bd231246814de98f46180c6f450639c2a151c70a860306660fac14d91708157141431882972086037c2298133015647a403f80810a8e312409c8981008e011405080a324461eb44c48c0d1cbf397c749c7a30705397e8f0914b19be443a099c3391cbd02ae282829701be12e422984950156199c3d183e307ca3a74374818120c626044b59177128902ae28282972086037c25c8453015618c4099860307ca0cec6a84ccf9c2a180c64c90a90c620f5c1f5829b0542020c0d38e93199e476a749c981128e00944bf92231bab1c8c63d43d786760f5c0508dd48267312409c86eb20c626044b5897f0e4204ca5cec6031739385630783db0de1326619c8c98999f07440724c2b8ca20cec0c0908923b5141614b8a492086037c22984951742181c3058fa5245e151c297817f053614148f48ccf07c6)) (q (ReplayFast.packedGroup 6 0x24a44c1863d0c7e1eac4c58991131248045d48c0d23d318a49334c2b80261b3c31887ab1856262460687771f4a485c15191e8a42f1e943d086ed0de21c8430287e108460faa8f4c5b91ea2465631189848eef19ec2988e930eee333a8aac7210fc13b7e1968edf010530ae18b8fa324be0a6c04086691855453633e8221067245527d8c67d0eee006a615d0cd10e60b442e8820d044207ac4bc481388120c5c14d822705a1004e00988131f62004c5a1801318562b845a788130db231d408f8623141e2c1a615c0131686204c8ca8c74933b0cb4205914c90271c540098b43002626748ae86d9002626745598b311596204c92292750b7a2d3c59d866914ee27dc27190cd24d626bc4a68c2b208e18a483b806f11d6129c23b8887063e10ac5bd4d5382fe22d268fc67d0672354a4cec013169e02ac5988b3b0cd22acc53b8a3b13ee1b642718761102649d48c28a99248a2c5c4ce89af136625346a3893f208e48bc314919f0c4e24460378b7d1222347a8cfc72d09961a7268fcb670b12347a4ced0cb0fc6108c19583951e1627341b381e3038a467c05291e8930f098425348138026170e583822b8c462d3a064c43f087a3b52009c6d9102603242e18aab00261bd43848c751666283c56183890f5a262c619871d232a2b62009c5c30db2204c06492750026267491b92168027170c55580c910261b640098ac3023e0e2456c87ad1312303493585c31556004c56183890f5a262460688130192047c56c86d924ea18c44c387210fc2108c1158fb88027170c40980c9166602ac5958a2b14ce279c36c92750f562624606916f174e1f8c211926f15b2189c8138c130026467c1558228a50f0a6481245c38e2a170a8f4c2550701170e36c88130192170c63a8a0f023e47a48ca8adaa3d31b64507811f0dea19a48ca8ab9191e2a828cac179080a4432507c5b122ea042c8ca45c38b861b6440980c924ea283c55691e9023e2b1456d83890f5a2624606926aa3d302ac8c28a93071a1eb463d89890e4230343f1842324de0cac1ca90cb139a3c2c7828de4941f1d8436c8813019249d42e180ab23d22ad4507811f15424a0e866842b233949ae3ef87e30e42108c9434a0f9496283c4e584e30f56262c4c88989132618a49008ba9181a24fc5eb8ba71cee0aac8ba8082a3d31d8436c8813019249d42e1926b0f561d8427189911312310460691e90fbe1f8c3908423250e46644c88ba9245e19a48fc898b18ee32b49415287a4ea43345bd822b02661e8c19d8fb90dd614c46a8526b89c61eac8658669131626444c4899318ee2ea4606893f195a47e49178ba70fc6108c937928714f62b8c822832b072a004c49389cd1e1608340ea808317923f6c9355287932624fc7aa9283931631dc8239201131230345d38993127e18a473b45c38db2204c06492750b8645b293ac70b0a52164425985508b87204c06486310b861c3445a875919ba19a46a790268b87170c65092750f554a062118468a4eb02ac33488130192262c4c88c77175232b48fc922f24ea4a043ee869d1ea2411c9009283250b18e452f52838ab606fc04b88d9182610a2940c66913222ea48fc898b18ee32b462087e12502047c8cc91e91572411c314863f1da54a063f087210c62379293ad0cd130e1c843f08423233b0ccc5bd4de5916a3e8c8ec9027243646724c3c6311bca3ee431c89868193032438a925e81931c540645237a1923f8290bc11f15b13fce00c8ff2a29716442a8499d883a1f5a064d271246e267406490679a9a3d52064c99d0db2138c3b080c9143e2c244ed87ab131626444c4899318ee48045d48c0d127e18a4823922f174e39da064c7ab01920e341c4899d1026262460687df0fc61c84211906700fe02048a5867d0cf6188c5668a9b1306049440d5067933a03241c4838510261b643b08989181a1f8c2118ba713222ea4917866923f2264c49f898b18ee138c3118acd20ce432c57189cd242e3a3c0ea88470cca243648685888193267433487ad131232cc4c58c77195a26445d491f918f61cbc3968c0d0fc603243118b18a4df102c1968b7b87ca0f8c0bc8b7a933b1c544ce526b85561c1a4cec99d22d93f5e7eb87e105ae0b84133499d933a48de5528623156926763d5916f1ea226744c58c77208e48044c88ba9245e19a48fc8cad246318f431f8b670c522df24dec67b137948be11b872f2141485e58484a5241b150c3445067a1960cac215906707c62dee14d8082930f0a6c7e38b7b130d480663b87010a7e36628fcc041007e1a828f4ca4f07123a6a4afc5290aa1204e36c876110262cb4557915f057e257c38a8989181a47a45a2495f955e1eb41c2838d152a0cac8c2895f203d47a659b87df0e5e2e9c4f78a3314de138c4c5899318ee24fc82386290c4e39de0378b7d12222d9c2c48de7a14a19926a7c4951a9e02aa15fc715244d01d615f807481933d04858859d037603242f08097083e236419384288bb71294380868888fb156c2ed847d0999257e865854f0155204e70e876123d21f2c5378a3313de2cb45638aaf191e08641c486f50f5a02ac4c58c7718fa1a346f385411606127440588131f5a39dc56e481387121c1c4af8963108603cc2ac881306a9379e81387d701ce379a8f6d0270bda3f528f4cb451c3a1b6427191910b7a29bc4f78b2d158e) (ReplayFast.packedGroup 6 0x1b6408f87ab131631dc6a7902702162d1c93a90cb1a4731d46914fab8bda42627cec39514313b860098e13a2c22d4a6f2c083044e4542693cf9f2276204266ec013168e2e8466e8fa3219a25fc3858c2a9a4716c43038529116a3e8c0558de50ef61b9c81391d90eb240944bf4cdd97423e8c4bf82a3067204cc1f481cb02f231d46934ca186720fa2064c1790c1e15b406483e498430bc41f24c13815615425c3c6071a4618325bdc7d51ea61f445c38e130342450c813481f98ee31f47d588e087a70ea4113827c8173350405c43bf868a03aa009c7150025063e56a8321157d044631c8ae8802704445a180130d9e063c0888b2d166e2bc458984c71c861eac08a899113122ea46068cb70fc608c40f3c423069106d63818d1d056e1f3a088c18f00261b3c1e985b103ce27dc51d8a7716762cc457a8b4f0cd21a640888ae1162e131c40f89af135a253411e8d47186623241df8d4f19fa34a42f483910c5238543978b7d15962d9c0da882c903f131c334869914ee28ec4fb87e308460efc490895716f617a23c3c335103d0efe63b8c3319fa258a088c1e700261b3c57a818f169e2cec59886690d3229dc51d89f707a616c408889af135a253411e8d471866353c67e85c5162e38546948bc514162b2c39785a90c523abc41f8cbf1032211c0f281ab130242f47718ba083cf0f4c2d8818f00261b3c2fd81e713ce299c5158b2b15da2ccc3d5898b131230cc4648c0d196618a43f18ba70c4e1e1c56c90451eee0efc1fa87cf0dea0abc0558b0f1c2a2f147218ac30f3a031c85a41e799421e1c0f383d3031e004c36787df0fc60b943d5898b132226244c98c3319a632cc49f8f55182628bc4f58b3d15b62c4474786290722189c6038c850aba40cc64381350bd1304e4c9893f1eaa26445d4898b18ee1f8c21185b10cd2353c70a8c13174e19a44c88ba923f2262c63b8cad18661f8c900896315722b547578e4303763f1a609cb19098e390c5bdccb712d7045411883488f0f328408845c58b6214c480a8d0282230f4c2d8818f00261b3c4b587e308461f7c39085b10636171438585290c1e154437783db0f0e04424cec0b5015e297c26384f292d702ac268901518e9079e0c780130d9e2bdc0f386cf15a22bbc52b8a1b13ae33544d089af07222e9c61087e283cf004c3678af715de0f4c0c7876103ce2aec3d5898b131230cc9008c0d1d5e18a44eb8a5714362e9c3ef872f0f56323473b4927a19a2dea0f3c5b10d9e079c493870b01563852493d26f1dbe020c1ef9175133a02aa1e9c3d30b85204e1a285c68b8b43348ce43d3831e004c36787610b8a204c51f8a7b167a2ccc57b8b0907a62b8c334869903d61eac15c8989181a1f8c82289270c421c1a409d18724be17140c7866910261a643d5898b132226244c98c77186648045d48c0d127e32b48fc87e31eaa188c56989638722304a409c0130d9e430a2e2c0130d9e171457b8b0916660f4c59e866903d60ae453d89fb0ec2188438389630c4a210a2e2c0130c4621ca0c7c18f2489079e3868812831f063c596818f168a079c0c780130b8a1eaa444c5b10b9d171670e898b18ee353c36785c5131630cc56e888907231c0c1c845c5931230344c88ba9131630cc2d8863114de28cc4f78b3724022f5c4b588b51742181c7ce817902fe25f4041852100360c4412085c5158e3abc91845c58446409c08480590b8925ae1558889931230344c88ba9131629bc51989ef166e48045eb92308eef089c27443d399ba3b820f3d227031f18c400986cf03ce31d40c783d324e1063e0f38c750dea1ddc31880130d9e095c0c783d38b6222d4303819f09a2409a0c7c18b0f56262c63b8c33031e3b8438e9246831f1eac4c58c771f5226246068991175230cc0c792470f9e0fd431e863f0c46189c5808a1f14b6499a0f3c96b015618c48aa9130831f2c2457b8b3d0cd207ac3d5898b18ee3b8415c8991175223242518ae314f628fc4fd87610bf618f431f818f0c421e247cb418f8f3a168c44481e703d242843ee872f07a60f2c420818f200145562d888b50c0e14a43ac9026a29b3abc65f51318c724972693c67d1d26006c39e921e92d702ac3bb86310ec20aac4b589e714ce2ccc56c863d0f56262c4c48c33181a18a49388d2715861c7431386969a4f2b645158a6713ce020415586271bca304c8aa4d038cf614c42498d2718f125ae31887771a0602ac00988b5229a1eac4c4877901aa409a3bcc8b51f460c5c03e80810156060c4b5921b0396070c898877908de0ed477e9026a29b16c4303852f116a3e8c18b807d0102379439e86e7204e48748fa4fc793a6285c52991e915b5340e3bb86311ea2004c3d589891f4601f46818fc712d616e43058da502fa2e2469b4fc78cfa0a647e38e930e7a006c89991e29a073e8c00983170102089c8a685b90c1605f469b82951a0545368ca867d05320cbc8f1496b92d6027c4a089470642060c334887d0b36182a898c22105320b427d8c67b0a6226e23bbc63100261b3c3bb86f50e1a31d47dc81790f56262c63b8c331f623b845994fb18dea1f3c1f691309dc32cf457b8ee116111dde3bb916e985714a45d547778c621ddc0098c2b0b6245345d088b50c0e251c0bf852f1f6145363188fb9053645343188fb905360aac3bb92170806174290bc03911b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x387459b8b410f3e409c7ea88b50f5618c44c48c0d1e311e7e3d58991175232a48fc8dbf131631dc6568989181a2c0c8e7886f1e3244bc786865d0c7e0b848148fca8d4f0e2c1908e8f1dd23c347468d4b056e3f2a285c0ab036a004c369850b00fe0204294895f0b161a9c3d0849f23e1142e8c581b489cf29cc4f98a3715922a5c5828adf1b3e0e2c078832113162d8c40f88490b42168c109821b07e23cb20f3cab907162a1a039c073168601cc59d801316921c8c33480ff15961b4c0da8fdd162e079c38789f909ce17b4583859d02be446457044e780e603fc5658b3b0cd2079c37a80130daa1b4c7ee8b490e4601543cf87de83cf2c5c00986d3036a3f7459d8b490e4602ac27385ed03cd139e58b8fdd16762d24391888903cf2c1c2ce849f15c2057e7a38f7a80e7004c36a86d3036a01cc59b8b39145e29ac1da84e302be142c2f685070f562c048b68b11131216746068cb30bca045489889f903c239ac07380eb093a3c348d687df205606ec751415f876a01548b68b110f56262c4c4899318ee32cc49f815f0156353c4fc879903c235fa0afc88916023d042ce81150bc2057c25e81d509cd01ce00986d5076a1b4c02a90c300e61bd44a54073923e430c39180130daa1b4c03985ed0f5626444c48ba9181a32cc654912504622c4c31c84a90fca04540f3407380261b5436990c3123e02ac1da805511122c0c3d5898b132226244c98c77175232cc49f8073162615e431c8a210951247e86180130daa1b4c0da83b500aa267c28585070f5626446df8ba9195208c448f86f522631f5c4af882a923f1c8c48f8edea24b343c57d499f80261b4c0da899f080e20ac20c841b00e214a405585510b161a9c3d091f0933f430c00986d50da6015489286f5133d44963eb81b4a1c7060405150c380261b5436981b501fe2d041da90c3080e20ac038852901561544285858b0d4e1e843e8921508c23a9a861d0c3092e356272fc2311cbd430e5648a3713e629cc334872d0e5e430c2f687ab160a2c544c5898918ee32cc31084a90fae1bd44fc8d1d1b32062c10d89c516fa046c5b350c3876a01543eb89f903c205840af8107022a2c143d58989196612a458a50bd8bda173a3cfc9af136225346a38dbf0f3d40962d881f69dbf19a468e499f8f561c8c4c5899118ee36fc5d4879f8ed615e4039c6690e46353c03943af93f21f5a07fc1b500261b541d78b430752105c4cf83a9044603fc2db85b913a903fe07f91aa875f06d400986d5075e387420b879e875f06d420b80130daa0ea436984e3075e1f5c37a8edf1f3b08344cfc3650f4a267a76fc7ab131232cc606898b18ee34745e487990cd629ac5178b3922da2c445498f0d0fbe40ac6748ea38e560f224cfc41706ca0db419780ff882e1f5c38789f90e22267c07f92150a6227524cfc1791d463b7a1d7c41706560eba3cfc7d70dea1e7c27443af8fae0ebc08289f88ba30cec0c085d107ca0bc421790bc836b004c8dd87ab036a004c59a8b4d16a62cfc33486d50da63e7456786f713fe29fc271898b18ee267c62e821b06851c4e4dc8fb8868730cc3e783430e253e765a68b3516a61bdc59f866913fe29fc8dd84e30752188c3d591451316083463b8c3310a2267c572862912de1f3c31383ed107e0d9447390e308e6129a0dac013237606d473bcb2f139b2cac391916f1ab106d600991bb0da6138c0da89cd0f56262c4c4902518663034659895514d627ac562916d16221f7c3f18f0d0c523abc3958627197e301c47681bb0bca17a42d384ce939b004c8dd87ab00261b541d486d309c646ec0da898b131230cc606902512aa1bdc73b8a6b145e27ac7ce87e31e1a1f3c211862707da258c4e68adb124621e2812cb3d1ea240063918dc89cef255492f85b11f5506d653989f3146e2d2c59c8497162a19a43d5898b132226244c98c3324022ea4606893f0c5206d48cf8bd71ced0d161a2868c9f8f35a459e4f9d967a1bdc31e863f0f56262c4c8865d0c4e18a46198dbf0ee61dac3e782d90566301a4b5c42312d5090612091249dc30a8c1054d23834606941b34779960a255458445c5962a255458c40138e2a1de43188013166a2cfc3348b51148627fc53f85fb16a617143678af90f56262c4c8898918ee30cc4648ba91966353c3118b0b1a462b943148cdd159e0c8475788e117b221dc58d8d051c86282c2d480c7102207bc85a4d7586420fcc5e78353042640bc0628f03214645a2691cb51166a2cfc3348af90f5626445d48631163634147218231022a0e7421583809a07031407a4cdd8b6238522e2c01316a61de459a8b3f0cd22d4436c85c515ca047c8b085b10f56262c4c88c771752353c7ce9027168e042c93a8c751a06432c0418d5106324a1a2e2c6d909c6004c55b8b530ef218c459a8b3f0cd22d444ff8a7f19ba16f42e28acf04320e2464787ad0e021c0c4c5898918ee32cc3468b1b04c20a4473d45c5966a2cfc334832d08023a743d5898b132231dc5d48d4f23b2196c2b68575168e17145e1897e99bb004c8b047798e2a004c59a8b3f0cd22d445a98cdd15ca3b842d88fc70f56262c4c48c771866353c6918acf0e3a1bd45a391551aea1de2691c013166a2cfc3348b510f56262c63b8d4f1dc23374813810b168e348c20991549f8f004c7708cdd15ca2cd459f866916a2) (q (ReplayFast.packedGroup 6 0x1ecc3f887f5137a35e42b78b869e5b39243eb4f19814e008429581830c213a8e1108d77002539e68f688889aef1ffc71a4d758a7e4832656cac30cd22b124dec0a7014a1d6a3fbcdeb00250886656822100261fdc6bb87f505f226f23fbc221002610dc3fb4cc78a5e28b2656c22100261fd43f882f9195a489c3a7912b089239e2656c01304421fd4224894a8fd715bc30342218fd6088491347eb836635d436a8013198e1c843a887eb0f56262c4c88c77175232b459e8b331aaa19a4850869d1a9e08c425e81b51c2132b60d98d750442004c66387510f5626445d48dbf131630cc63b872124be3e8c73c81ab248e48148c3896f0cd232b437b91f90f9e1e7c3b5819b188d39e600c801b232939de00c801b207e25126bfc3a904460db2663cd75002635fc6634e53875239e26bfc1b31aea1b540098d7f0ff108860d982211aea394c3ad80a51295394e009894b08761fe2110cd7503661b540098221167a2ccc3d5899117521b9c7d187f90e421d448508d55046238461ce913306f5331e3fc86e7887226f2110c01303661b546ba8d7f04410b4618a8466844316c43fc894b1f4622d4663817d02e614a436f86e7013e020c110831505a2116c3c34d7f887210ec22b8455003a006453c8a610036251402180250cd2471c8a24d7583661b540098437073a1fe43c3856f23a9344e03f8b8699bb1d1c21c87f696f7173c70890268f172e8404f4781a06e0fcc7ec477b916a409c0e591c48e2710048f3911689cf14bc38941b38366004c402843709ce387c36cc7472135142e63a8e9289cf1fdc39c8b42852320141e341b38e2a06cc27392268367139c009880516f62d145898b2d0b7a38743b087db0f56262c63b8d4f19ba1b642718d13086206cc20091e716da248c23687810ef61e2c18c87f70a16180c2a841b3966e1eac4c58c77155e411c4c48cb313222ea462089ef14de2b1c8bf83890432323c14881b30e022df4037896911d6129c23b847517be1ccc34e4d13955e31f44028b7b168a2cb456e8ce9158e0f1c62683952136194450c90f899d30e245124cdd802620145bd84e71c3a2cb458987ab131631dc6a78989196626445d48b45166e1d843678af1098e36c467e86a10e42107466e8ac71afa2d144f78a6f15ba18a417184c7119231f461987db0bf60c8475788e116fa208c421891f10ca25a443d88ab0c621ccc6ba8093071632525baca6b133a295a510c01b003a2512507cb0115f636c457347758fe21dd468949bd889235524cfc3b508dd257e2218d1f0141252e8ef891f8b62182c8e285d681bf19ec29880de8a17283c04144e7a31a004a20ec43b0ca21fda0dac5b7137901ce1cc8a14802701cc5a38073166a2cfc3348013169a2d4452189ff14fe06d436986d504ae1074567850b0dea27e40c584e7161616c441c8a9d0716367c68e898b1322086c63b8dbf0f3e353c2eb8fd5116a3c3c32d81ab188e401c3b987251ca520e6083902489cf19a43d5898b18ee139c19285a311c11e7e5d48dbf0e4e428416a876c8ba31be465f87fd06aa3e7c34385c6883b01cc59a8b3f0cd22d440da80130daa105c1d487d70dea3e7468e440d8b621f543e8840d083a153c2a483c9a42a409a10ac3ef05623832039c01300e639dc59840c98e4645bc3ef407380e603245a140ff9e661332064c0731676004c5a487230cd203fc5658a77147627dc0da83c90dea27e4388818b00e2085458380c915c23f7458b815f0fbe16a42d389af136225346df8bc91f362dd2064c5b11f7205e42e880c90c1e0ce4298835a842b062c37a87230cd229dc51d821515c21e7c2d085a309ce252460687df0c623e8c2cd883889cf19a4273483994ee28ec4fb86310c7a18fc303860b0a5e05cc0bb8ed513020b4c0f28b688f3f057c7a389731fd91a9e4e487d4879306d405583c90b62409c24f85dda31614a490a43c980e62cec0098b490e4619a407f8acb036a2c1c24f83c889cf2f244e2868887932b847ee8b1703b316740af407383b22cdc07f81d9158a01cc549838b0f5a262460683c922da1f7a1e4c1b503b2004c3cf86d309c603fc0398ac515260e2c3d6898b18fa26246068b390dea17742738b0113f2062c6598a2f14d61cac35387990cd62c448158ce907911a9e5628a93071617743d6898b18ee34646a786890436409c7ea88b51e1e196c0d5853f180d139e4fc8b3913d628bc53586a715b6272410ac1792219076600986d50da6138c07f80730f3e1bd412b8215158e2d0448f85bd0f56262c4c8899309ce31dc5d48c6f00d62a546cc8cbb071607640778475028e129c029883911d5247e3d5825709ce1894581421580261b540da80ff0f3e1bd412b89f90316247c10a87ab09cf1c8c4c5899118ee36fc5d48cad17923664437876d171e32a4109821b05aa210c83c421580261b5412b81b501fe01cc3cf86f513f2062c48f866914e627cc51b8a971b3e262c4c889891a3a31dc5d48c0d1966084c6a78d9909ce16c48138fd5034e125c58a88b51e1e183c130919f0cb61b8c8378adf1e8e46b42d4821489cf1bd454b8d1d0436367c4c58c7d071628dc4f98a7313f2062c3e58b0509ce12944e283bd10863f0c46983fe923f19a45648a65149e273c3d58d1d1316264463b8dbf17521db47cd8ca90562172410e479f80e603fc00980ab0a16) (ReplayFast.packedGroup 6 0x21bc7e451aba41e173a728cfa91ca1233e4c788ce82b3192c0ac4d2b872a34aa8cec7a324d137e61968df8815b19e4056503980fa40e2680c33d1a0108e633882389cef007473b4e11886a3842671c1d319c5465e2db924ca32b0ce48d843c386420f0a4afc75112bd0f4e18a83d2a16b0c8485a517f83a647aa8b9c32f22e529b62da8a6ca2ab16c430745598712156222cc4591141371e33e8dc699bb201466e4a1d8f422872898c395235544be2b884da9e7f02a479f43d987b24882895c1c324813f4e0e18fd2a1c30c8443e4fed96fa32fc5b3823910213e464d68e8f1ceb366c5a84d2d876a34b2393ccbf1f96204431d920284731c9c11c869e9b871e7c7e54c8381863c0a26ec4dd1f26320a6bcc5490e3533e60a690589907320c40484dc9907320c01a8bf10f820e948c74c839b36137260cc5a919f12ee62f88e7497671bd43b5477596be27a43784077870e01da26ece9f24be1dd45d984dd1666430c566866916122b8c0eccb5316323d440ec4bb38eea13746418b3289bb1dd426e47798ef22bfa478c2cb0105216619585b90b6e30647498bb88eeb0e8401a88f0844303540cf810e806b088401a87750b62386c3db85d3116a173c0cf80ab13f24982403c0f115291dd63ba8807006a08843fd87f51c1238d442c4775806a088440387fb0ee921666bc856f0ff61fd43e88e491fd9201e1108035100e3e4c5964807844243843688807225600d442c8b01167e2bbc507c761184a202471a86f51c3a473c6e14859844200d43348761184a202471a86f5158e2ecc5078ae516362be479e832110b1283e50786691b862b44574811103b1283e57d8f91141d43868958221006a3d4e7c9918e900f44ac11088070da21b345828b2f15922ce43348adf06422c5424b916721c1201e01a88070e2a2ce2403d12b006a088440386cb15be2cbc5648ab1232619a4190887d1292356c37a8c24900f088401a86d7100e44ac08f8f5315b944ae110878300693fb68cb8b86912f2c0c2548b128f07202445040359fda00d20f9c03b158900d60f98b3f22562b6c1108035158a00ec36883a50f0500d60f9912b112e00d459b489783e644ac44b8b36a25707cc92f4d6188d611c4219831c90b3216463041f38442114c0f98d610da23a7c8d1512596962ccc57b8b531632445e2638f91197535861108d6108a61b5c1d281f30f0716c445a894b027210d40b9817d039213441be85cf0f6e1e0a6b0cfed1ac13fc600c89449ac3358411086d108a63fc426ec4dd22c143e69258b4ca1872d2c3918b52a0f32cbc3918b34a07f029c91a4ff1966618dc5844f1985ee359a6b0c1f308a6468a01ac2210da216c48fe82210da216c422991751ac2476401a4d61836a3c6426f4d41875a37da44bc4530dae16c444b80ab096612bc38f82cf059a358401ac6570069225e22982210dae17ac44445059246119a0f9c32b04420e6c0f985b108a614143d388971a8240fc33f820503fe2f4c7f88cc908920424095503f86561e9c2488606912f0cac2d886570fee3b6c36891fd112e1edc2ea8103146a011c5e94897912e1fd2282c5b1207e1c5c05585050bd6173a837c32b014a10d412a8ff08a0b141481fc32b0b62195c3fb8edb0da247f48ec80349fdb3a7c1104f9d946a2852474c4a315f1225e3f887510e9e112468d8d9d17a51dfe3bf8ae483e7114c110889716662c2431b86d103e62d1231bcb190cd22d2c53d8a3f13f62bdc2518bd124aa18dc31d88f711ea31dc5e68bcb0d1236c415c88e883e7225c59984530442320c3fb87a10b7216dc4c181f3014e1d3c2978d13198d07ce195839b03e6310c7f8920b03f2049c0de4c8396962d4c7a887230fbe26bc11e8d4714ba32a408a8c829443006451048978442225c8b08e9f90060f1a722c20d01ce332244bc45309b91dfe9088ade89bb461c311877888a708843668453195e137456d8e450efd13762298221195e1b3426e88970b621fdc79748978442114c6578e1309bb114c1108caf0d9a225c57184dd1c8b16c474f44dd912e08845718453195e1b3408f822108a6203426e48978442114c3bf85b1195e1b3444b8e9f15b1225e11086cb08a61dfc2d88caf0d9a225c74f8ad0912f19a4110880d08a61dfc36687611f3a274c5298ad51542285c722872f1f862ae46d48897026e2a1a44bc639098e19a402683871922252444b8cfd208e18a441e826e9f8716c43fb4f9d8442114c3bf85b1195e1b3474fc7f7023d3a4e0fc80468eff0884406822108a632bc36692470efe047a65ec4c719791dfe110845309bb0eb436686cb17f20cac3fb85f50f4216e42db8e3309ba34ac297873b1d261dfc2bb4d2b8656442c90547f7875a195c19592650f4e416433d8a3488a72cdc5a287f7168e088436586cd0fee489c59685b11c3a2bc456e8b130c721a6408f8453162618e42638aaf14de28cc4f78a951a56324425089491336411c4b18629194e32fc4d7823d1a8e17a49178119108d391656a8d859b0a31824e1c9a10f9d1fde11088010fe21d1c74f87f5089207cc89591cc883b16c4722428b937a1072110c221168608840098d77169e1fdc2d8828a8fef004c11087f70e9e1d4476a843b03661b547d189c30c153dee7d192330c15270e0e4913313853cce2b785349d4701fc29a422183663a8c11080130ffe))) (q (q (ReplayFast.packedGroup 6 0x48343ae8ead1fea28740bc860507c6154447852219a3e1d3400d511fa23e246a90ec4db12361d348e3921b8c46355290bc28b24232e84540520f8d6e093c100927f20e9483635e891b040249fa905c3a51d71480e6d18af0a3d72bfc5878b3522de26d28eac6b91a361ad25e0c6c709b62f048ea51df8ade15ac35a45738d6e15cc35c51d589b6011c35c51d1874a361a89fd13f18ea1bba8bdc2e707c5432619c80a098e70cec639508980c61f8a83dc2cd04593ab67fa8ead0c153fd65d0829d0526406c0504ff195b22b6c5728adf12aa2b8a7e2c059050d17162e28b109f232a4c54b8955152131a62db91d3008a31a27a9cf5302fe2e8464c809e9ea7029405387b29e0b11043fa4d798faa10646bc920c9c1f2b145678acd1c1e2b0a2aac31308661552773c07f00fa1c7a758c4a316052dfe4f78a3314de2dfa74cc9e71456299c5bf4e8198ba2cd272ec3b7101a397273ac3111ccb091c1424c2198420fa229cc3390a7138c628985110a961652715c3a51cb5122628884891a85361e199843d1b0d37e63eb855121910b2e165822e9b9b10f421f8a6106fd12ee2a784ba8d4f1a9c3e84dc1808a011c1bf455588de11a40d281e2851715541458b02985720347fa428b8c460a2c2aa87151689155614587a901fe0ccc21589270e1630ac1d0837d141e2034712828d17f208ac12a86cb014204942fa4445966a41e4687428b8f5203fc2228555100610c43fa828b0fe6193c68d8dc08aab37343d490b901fd11163d480ff1bf2200c2aa875b088937e67c98dcd8ef2188c3d480ff167a2ccc5a58b5308560e846258a0f022a08c452e8dcd195137de31c91f6888b111461d4dc1874227026b6c4410f0d33ae5d0901b12f91e2e3ad801b23521e2a3bcc77916012ede5db871e99c3102c04181791bf125fe624897e987729846ce8e2a984b403c1534a0f86660dea4ddc4c922f5257e2638ee6888b194422287f48ed316e46ee42d785ae1da45b381b10cc9232e23a868c914b010401e803f20311f0e3e1878b14421d6e3ad833b030242223c5c17f19321e2a3e1c4432352111400e8ff08f17029432887b30f1502ee2f886d101751ece2988cce8eb71d44150895f0cf614c437945558a5e1d3c5e191d48a1726ec26743638fc61f7c21187211a3d08ae33d8cea81ff0d8c1158b5101fe2b2c9228b0716762cc419583950c462d3c38a841716920d94391820d09bb1f7c4d7894d19ea2f22115c36301fe2b2c58386af04550d8e07f875b0aaa497c07f875b0aaa19a459980ff0f660d8c3e180ff0eb61ecc1b1866709ba20341958e25051a2fe470e86cb0bea40e4719850b0cb51ece656875b8eb62b143c1925e8eb71d6c3c183630f66137431887c316a6430c3ef89af047a351c52e811519c22f4a2e2c5c5161d1f0e31187830ef11ece40683630f0613743d9865b051a2fe471286cb0bea40e43e192268f671ecc26e47c38fee1e8428547b383a63f121b1c4dd0c9e194440183ad086e41841b192508eb713743188ab9157e2af42ce875b15921ecc5678daf15761f0c7c988091876463a3e1cabd0f7f188c56647b389ba193c32888031d3240dc6e087f28eb71ecc08f86cd0eb51ece327865123d640da07fc0ff1676229407f8ae1160e2c5c2ce8b3b0f6608ac38a91df16911ece7c8822a8eff1b443df40ff81fe155492f85550cd249c23bcc77916151d6e40683b706363ac432d81d31d0115567c98e1c85531e54718878e81ff03fc580925903b33e4c59b40ff9cea18c490182a903b22b5458d89df14462bec58a87230fbe057c4d789b10b4616844a68d471b7e232c58c8c25161e1bd45078ca919761dac2e4855501fd0766154920303b21b9e1e0877f15c50f067c98adc83b30f042ce82a9240618c419e832103b21b9c7c9888711c226bc49084b90c62047c8fb8e6515f1076619e81d910121f0c7a946e78c620cf408f8e6523a1076631190c303b10f06154920316161de47c98b028553480c32786512416200c318875b0552440421c83c085530ee4401859d0dce37dc2f8907b0f660ee46fb85f11f26200c21c87f30e420aa23d9c019003a006c8f18bd112891b9e2ce83b91006188c3738df70fe617c43908dcf098e2bda3adc8030ca2193c19e8d6d1f261ecc782920f0eb6414a907cc251f26200c21c87f305da11bc23683b7105610641178549143a48363078d5d13e935b640186231aaa1b9c6b687f2a417200c8e384390fe61d4458152038e2a480c92351d18642188c8e88af6a4070cf490191b1901a46c2901c64f0ca247c68f591ed874210dc92851eb887247a28e3c019003a471a8f4c8010e8e1fca732c5f100aa1b44788865b03a2071c73251e38032007400d8978a0f72cbc57984a3097241ec49043c187821fca8e3c01b13091f0e1d28c3b0bea1f0a61dc6d1187541ee63b907a8f270b1c3c951b19c4a047a870c54d0b2934fe2d384c91a7d39d626e8b3b114a13745838ae1162e167459d8a7713ee188c5a790e1129246c47a389571662471c73a51df96a24914391815ea38f47147d74f919aee2d0a73ac59d147629dc49089ad1f222f7c73a8b66a38b1bec10d8bc89ceb3ba473a51b18c462d3c38a8b48868700b41a151ab8b6246aa8d6c7db2359233e467822ca33b0cec8ce5039882a40e22e8c6fb0ba124467aa89109f93) (ReplayFast.packedGroup 6 0x29d2306c7690e9219d43278651081e18343af89a71d591d7e3a486750ebe14c426d8b8d14d20bbc00b877d0dd91d7e33a8bf51dba0bc400b460d8c9e19443b486750e92103c0a587eb0c1a1d7c8ea47698ed237bc2d887690c0e13443f5814b1c2a354c6b287211baf1dec3fc4d65a366475c3d58af516922d3c5708acb0b0e0fcc72c4d538ed210763ff841c91e3201471147698ed2193c32888f11aa619dc26d8d650ca2193c8e64d658eaa15aa6a9c7690ca2193c0a585b11d5a47546a884830791254e5a187eda3661eac4c58c3324551da6327865111e21da487847b38a921f5a3b4c64f0ca223c40a587eb0ed219dc6ec91ab0142254c81347698eaa052c7ef860d8b6244bc241848b0791052e3d9814a881f193c3288a748297052c3f6430d8cee159c00e414b8ca2193c478814b1c5216c433b8ddc8297052c2d891fd029616c41868b970ea62e84305817f11e225f21adc33906b50c360a5860d0b6219dc2b38d5300390bee201830d08cd052e327814b0fd61b6c17d91b50156376479a9225209d0bee328864f11e243c43f586510c9e23c42d882fb014206046b283e192a6173a17dc7eb0b62110c0a586db04921d547788677244a122c3078179081e1e9c6fc83e10dea0bec17e927c881f1c5c2a890cd061e103c041414b8b62052c8fe814b0c9e19447d987692342475433b8c4921a9052e0a587ec8c0319dc30047ed8c1a2e5c3a98d5318750ba60ef8dd682971fac2d8864f0ca20ba439f8e2720ea1fb481385cf0bf20ccc129814a85d30ba41ecc7ff216d0ba6218864f0ca21da48d987eb0b62194432790270b9e17e40aa815301fa0ba470f904f23c641d401285870e42488c80342e9814219dc6a887a705d2183c1ec8466a1e3413c8e650e38c0e14d4305807f1b491ece2d88b930e9219d429c875b0676139c518904f0f653ab632786511d59435e12486ba9c4f389c83a509990023c925ddc73f1775286650c8a80a083111c820505f866a456a809d0131c6141461908adca09f193c328801c89cf16c4327874f0a5e139c308867b21c53f3600c801d00853bf607e85d49d4717bc2d8909898cb17ac6324e2189a21bbc2688b910de512462f7905e821b16c42eb9215021a12447514dd9972202aa6b8cefd07cd1dfe2f5877e9acb16c48ff90268fd7200c3f5864f078d1fae3f58d650f463884401801908721fcc68d8dd88fd7200c2d88d710c9e1fac3f84d659f9a16c46b24fcd90c63f327fcc71701553f362d88d710c9e028c29586069ae3026c7e64c619ae231827e6ce2110063a7c21b83a10fe63b6490c4fa5886e0e846b34f1590060a32710c8030ca2388277cc74d1f99331e3a58cc69d5b136c8ea4dc184960e948894d51a3be122c8ea4c25a1e228525fac74d0de52f0e02480470142181435d86750eb90f5e10583d70ca2413a4d3c2530cee1ada1ebc20b0516200c218904f21ae0f5c00b864f12c123c6011801b09b61d545fa486994c20124403cb8d12f90ece1d989a68ed319e419c801b23521d5490746a78eaa028426a8ed68c1b110c77c46018ea6136435a456b84a61aea105c28b041619d433c86770f4610ac1d091af1b820604217420b85162874105454d814a027c19d842e80ef3cf403b43dd8c06149424242f98ae215d435a420b87ba082c1458ddd0f4a16dc300854d05f202940e983eb193208043ae905085f3006c14e83eb16d60be436284db17e915366ee85b90b6e3544105442f984a0faa174c2ed05d21ada1efc2ef05e61ada1eec20b051649ec6ee825123a50bde10c8aa284170a2c908828b04161afc1ee923105ed0f76145820b0d7e2ef417b874123be1ad430884d921c50bde10582f705161afc21f8b6a84170a2c217820b0cee19e45d080a287ab201c563420b84160f74217828b096e489c3a58bc284170bdc1ee828b06721a9c217842304a215cc36284b70c1a0f7c1ea820b0faa1f5c3dc82cd06fe1c6c08a854d0ed21c842bb84bd16062d1c2b58869112d1da65a387e1135e08f444b43dd85ee0f74217459789b2124a1eed1d30ed21e9c1ee80a2885f485c17b904305ee0a2c217842d16d647242cb8ead0b6e16e404f88f09d5b0a2c36285970c1605fc0c08fa324392ef62db85b90c092dae8ea8a69177a1ada2cbd21705ee0a2c82185968d4f0ce47fc82a30fae0fa40bc89f88b2f1da42cb8ddd0f4a16dc022925b008e1a9c3dc837e8b2f18142db859685ef0bdc1458a1d8d7e1ace406828c8c0b011c02486b88b2f181c305817f23aa122c024456b9682480c596456789b22daa27dc80918790bde145921705ee483485c9226896f15bc2b58d1685ef42e45d0828b0ace1e942db8f1524b61c5c25b86c505ee483c359875d05da28741798ead07c6181420090cd080613ec11783b7050912de85c8f150e2e159c2db8ba10b2e136c25b4f158ace42e45d0828b1ea64884478c5b7051646fc0248a311e2a447a2b3cba10516181c305817f1f4a47242b3919d22b6496a2b3cff52172406c245840311e20f8c8f287170acd3e96305817f21722e841458fa31f4a100c0998047009228c405086b91e2b3c5490e52338152029c2db8dff0c0d48c6128857280ef2c2c57c8acf156e2a7403b8b34a41b2e843a58fa31a3e028a17bc6b90d6a0bdc3ae48f18d8e092435c44b78516467492d84b70f4e)) (q (ReplayFast.packedGroup 6 0x100e2d8804b015a3eac20142a989163bba086c6c904921a9c33c86b681c30aa459e40b989aa124a056c0b90b6202b408684952286038424291b70527199c3d3410d8042007c2d8902701ae034c8208d10815b02e4328804b0b62043424a84af24c2450c05085d31dd627d427b8e49015a1f5c70e91b6821b193c02582930b2a02e43f585b10b9e409c2f69215021a3b6429a848b1fbe2e24221c6d500ae143a149c07f0966376a05cc6510c9e180c328864f088602e419684c508160a741f1829319c113162d8804b1f5612cc8ec84039db231321eec6770cf2028205cc3dd0b62100c05c804b0c9e1944866829d014212bc88c8dda88070f7402584b300fe16c405c8dda87bb110c328864f00961fcc1ee84c50a6a433420144c58102233c93c80a1067606046398c2105de38da1eec5b1095e135433b86bd09260bbc1ee44c18d9209fa201cc49053a028217dc5b10966152473c860e85532ce4562895315b5052e2d88bb080970aa402582fb0b62052c3318f7a85530aa402582fb1f7210c42018f530266139c61d44ab908e2e52154c04b05f6097e3a88dea829716c48fe891e8097193c0a587eb0096387c12f8b4903660aa212fc7eb00962bd42c3814b16760bec70f875b15c22c5c26382d31aee2d3c53b8a3b13ee18c42d885bd095613b412f84951c2a2b2a255c8f711ea334c6198cb30e0a24f45ca85e90e4a2844332425f8642055c2c386290c4e131c27684f304be26844cd89a5047a1c1449f85e90e4a25f212fc96f0e3a20fc37b88e70955055e3378d3e80970bec8c686510c9e097c0258d9d1899012e0a589610f5626446698b7504be262c6198c77131218c417d82d30eb612144d3804b13ae2bcc5688b9515d2286c4eb82fb0eb612143a887eb0ca2193c31885b11c2a1254617815709923cd490f8979017e0cc408188110ba619c42fc83ab06d208343468aec82af2ba465988fb0bd1012e31887eb12c20b4c17d875b090a1d4412f87ab1322334c0a585b10ec638544d387ab1322334c5ba8993127e262c4648c33092a30bc53a89df14462c5431386290b0e25bc5ca866509da13d45be88a303aa1304262804b16ce357c0d881ad151a0f3c08483ab051e055c0f2918294eb390c47dc11518991d8e56a8adf098e161c27684df892a385212fc9610f56264c49f8989196626445d4898b18661944327863105f623ec242825f209e00648f1801b220240dc6aa86270c5224a446d8039004a390c5e28a0b14ea34a212fc2fb05a6258447d84850c621eac4c58c33134e097c5798abb15a21c7437b8aec87c3428c1e8425f8c62258417d88fb090a0b4c0a584390ea20f843d5899119a62dd44d38b7b132624fc4c588c918661254617825f13be288c58a8abf0c4e18a42c3896f0cca13b45be84c516ce06c40d6882c84bf1eac4c88cd316ea2dec4c48cb3175236fc4c58c3317c6131c7218705178a13b408a87990d4208c412f83830ec6498a1f0c6310fd6052c4b082fb11f61eac4c88cd316ea121416989a716f6262c61987510c9e137c32881b517222afc1f0871c97230bec0a5864f09be06d431887eb12c223ec3d5899119a62dd424282d3134e2dec4c48cb3175236fc4c58c330ea219445f184c7178a1e64350825f07c31bd490f83e084bf1c743e786270c522b241fa85871a0e13cc12f8e7c96f71eac4c9893f131232cc4c88ba9131630cc4e98a1715aa2b7c55c8627098e390c3828bc51416401453ac5870e4a1e642d486650f8e06bc7f649a78f56264c49f8989196626445d48cd3147e2bdc58c8b4b1a52131c72190050b0e1c94279897d8cca06bc09a8c8a92c31fac0a586510c9e18c417d85b10fb627ac5358aef16222ce453c858705a61d6c3d5848515b6262c4c8898913262cf461988c91b7e334c659893f0c52189c4b78b950cca259c4b08e15092a13b42618c070e6a06c40d781ad0ed617943e6879d0799258659e8ac512a71c7437b8b2a8c13134425a86ef0a96182247dc6510c9e1dee3ad8c3a87c30f84050460985ce1e421f0c5b107c2409a18bc39906f90bee3f582fb16850a1e18b8227050d0d6e0bf8c3a85f70bec1ad829085f7052c304814b06b616c4303860b05f61dec3bec91f137a375a3bdc431174205e40bf8dff12fa0ce400d8521212d10769048dea85f70d6c2d8860701523864052891f06b633742d88607015238643f58e15083a1eac5a2898b1866182c5d08439014a409c2e78fd502aa054c17d901b12fa0a741f691bc86b70d6c0a587eb0366194432782a90c051d1e3d58bad1b310aa63a3880506260aa23b4c317050e0b343c8429d8672006c14e91a907c5182624a916a86b70d6c328814b0fd61da424a91430ef63874304477b9aba27d47968eea8ed30d6c3f585b11c2a254c1ad84858ffe39ca1adc7eb0296387424284950c120d6c2428b9117fd12161ad87a30fd612142d890270b9e17e4894815506f90d6e1ad84858ca2193c8bf8443235247321adc7eb02963874242849506b618268d9860916850d6e242914302f23ecc62484950fd6052c2d887a706b623ec37a8b431c3a182630487aa890b194432784850c07413c4b044858fd616c40a5864f09be12143d380b9219112162d884930c061494242829316f6020a306cb33159a323c55a414b8ed2052c2d8860d23fa1dec730475f8876) (ReplayFast.packedGroup 6 0x31c32786510036413c00c81ff0e2a00920ffc0c70c9e194470f81ff14f2006c82780190092010c6ce8a612202012c8e386310ec21eac4c48cb30972478c21b87c924a21b541cf85f71c6107fe06381fe84072e345b041ffa09e194432781838032006c43440c783fe031c025828b0306005c3fd91e90cea1d443ad86510c9e094c7ef86b70d8a1ee426d886321d214c41018de0849b00f46d541b38cea1b1c77c418380960a2c33a87510ca2193c17a82f116d62e3437986c51b75031e0ff804b1aee497406386230c6207fc0258d7703061d6c07f80c70b3a0b4c53d8b3d13f628fc57187ab1316262463e8cb3136a3d0425e811501b631345c48295159a2ad41908fad11c21eac2ce8625131232cc4da84cb0ce2188439340c783fe1d6c025818301fe35dc21c82d30c6217ec4ed8a5b143e2bec5808b0915a606cc58287ab131626444c48c3311922ea46598629172a21dc12684cb108e031c2f2879918320aa455e90f5154a2bfc10891448553012c582875b15a62c245c0871c818f045406381bb189a20b455e424d943e276c2f085e90f32306408a86a1171208d455241b3809607fc3ad8d771612060c07f84390ea218c4402831303661e3c3ca86f50af209343d54183809607fc6bb85c3009607fc6bb925d030607fc33a87510c623f7c25e8c9f1369060e0ff867511e2012c6bb84390ea21d6c31889db14b6287c57d8b0516122b4c3d5898b131230cc63e8cb3172a094c7ef84bd0bc217a460c811503062e241c08abd154a0e141078bce852b16743d58989196602fc81180a101d612540da42778bee015c6a141ff809607fc14588031c4507fe5a18b1300960afc0ff41a588d211bc86690cb059e0694210424d9316264c619893f0f9e19941f68f8e83ff012c913824d0c6207fc3d5898919663d0408a83d90ffe10e4328864f232e35e43e8424d80963f0491341ff80962c0a0c1c32b208105f636490d681c32fcc582404b8096463407082910095043617783e281c319443278b610db2012a06dc447049a0cd41c140d78746015473a40ad949e3a6c525404b815a16c406b804b01b634dc0be860a81b702b412f80d781ae193c328804b003e040c1ee80188097035c025810d095e02b42d8865713a9035e06b80db015a16c407082951bd503860c180d7815a193c06d865100321d6c31880bf021a12543f5827701ae07fc3d5898b1322264c6198c7d175224fc0708f5505520cdc43184030cce47e417d8b2f13ce2b0c5998b0f155618a419083890e3a0fcc37e815720190bee3a388bd05f647ec10c86f715910bee55a86f715610aa656f8ae305522b6206bc64f0ca200643a8804b0b6219d45c980d70ba613dc28386b483ff2d245988b4f0dee0d6a06dc2770fd6012c08680db03fe12bc24a80ad0b62198c91f41ff809612cc25780ad0b62398433a874916de46e45b588911235036e1e987eb015a043424a804b095e036c13b82fb0b6207fc33180a087a702b4086804b095e036c32785b10bda0f4c809866300850f4e025810d096620e404187eb015a12bc06d85b10156142436a82cd0592198c1d1804704f90d6e5658ae116622d3c59d8b651b310bee328864f0eb61e2c3e18e1f14f2355401282a98dee1d1a06dc6510c9e19d43a4891b081e28c427c80da853b2ccc5f78b3c852b1d3c00c817d0c221b94431418384be02b2086c10d015a16c45b78fa30c160a548ba91d903060d6c48f8657013d060e052875b03050a56086829d009507fe328864f1c3e35547ec90371dfe39dc1c58374821b0bec056804b0b6204340ff8fab22ea476481392150a6214a46c782a90106194432780ad00961fac221829514c2006c7e683d2852b028414a867d065e164a201c24703f9080e03f807d145a1c7c298923c83ff0bec13b86510c9e012c3f585b10b9e17b41018e1f1aaa3f6481b8eff0f020c840ff4203815a1d4408682fb0b62409c90a82a91b1e14c402585cf0bda1fac13b86510c9e110c10180d701a6111c89642038b62173c2f690271faa376c10180a0821b02b433a8749081e0bec086420380fa2edc90f410d815a1d2433a804b0fd616c42e790271726485406b8531014204341018a4485f71944327877b015909de6bb80ad88060bec13b80ad0b6245d419587a7081237ac2d88b770ea619dc358860b21c60e0c0e591f4881309dc056877c880702b42d891f31bd50bee2d880ad0c0e107402580ad05390bb61da8eb6853b16c485e814a84ef02b413b804b096612bc2d882fb0c0d09de0568277065a16c4303860b02fe0a74040840905da37fc17dcf33172d0bb67fa9092853b16c4305817f0c0e409c3ac852119d6100414e4277815a16c4303804b1742182c0bc8ddb24122e5a0ffc38b228102b63f58b430ca2193c301804b015a194432785b10eaa0bec17684af09663ecc3078d5d01420cbc3d381ff04ee102c14e42ed85f61fac02580ad0fd21d543289175230a078c17687ef0b62409c38992151b1e0aa422183a908dd0bee05682f300961fa417d87ef080631cc3f64403815a012c3f482fb0ca2193c20184af096602843f690cd0539100e056804b0fd20bec3f680ad05e6012c3f785b10b9e409c2f68fd51ae10bee20687d10faa0bec167871a87bb111c87a8f8c81b70f7441440ad8ca2193c30180ad080647648a180db1899)))) (q (q (q (ReplayFast.packedGroup 6 0x1224696822701060ed402a82850482105c11980fb02a63a4c22182870959113e07d89d484830ed412080e708ba0cc42278366830f312c0c3445d846617b42f8859502460ed412080e71cd6077c244842100aa08cc2f8845d041a088c242828506360c3c25689831302251c4a280a31cee3b7a256c4ad0a120072242c123076a09040738e6b03be12242108055008e12b42428a690a13134c2c944858246206a227c24101ce048c1da8e6b089e206a22ec123076a39ac1b6845d1a59090611985ed0be2048c1da8241097a121418d8d25046231342e187ab132226245d48cb323d632dc92f448588ca012c3bc91bb083a1eac4c48cb3136a188c7a8428784e21212120c2330a12054c07d84890bda17c409183b500aa165414382851a5a07e462683610482203c67f450982460ed4735881b0656113c1b3448982460ed408281e11cd5121621a82e8850f165417e831b08ca012c3bc91bb083a1eac2ce925f132203ac6df84950a1e4814311857921861dc2120c3b500aa0a1c04183b500aa0c6c2c88d250a1e12b4023423382460ed402a815d04660424242848904821444232828b00261422288c2410912048c17681df00aa0ed40ae81090d92180c00e8d428a13421c2888e310a960a1c041424182460bb402a83b502ba03ec24481df0482142402444898c9e15a42428055076a048c0ae80fb0212039c119863700960a2c00985c509120c54041858b0a42145424a860723761de42cd80ea8913193c0918055076a0574084828b002603ec11982851a5a07e4023822723a6134c244913d0105193e11980550d92135c289858b0106089c18a8d2c8c6f12140918055076a057408484648b8b0ed402a831b0b1e0a14696851303f2134c0234569890a048c02a83b502ba04242b48f110d921b442cac01308c915a609182ed03be1432120c2230482006a286c6550096196a242c055076a048c0ae80fb021208cc20789d505da077c24284d30a132e2400e448580aa0ed4091815d01f60424119840f13aa105c6f284ad0a221434367858b21c21f5a119c3b5020a053e0f08ea6824708cc0a783b500aa04942848569020a05240918417081e067451a822704f2020c23384ad2216134c75941238a12048c11986d10026045424245698a12048c11986d10026045489884848a130ed408490711f55004e0258012888f1eac5a844398b3e1674586440f84460cbc20b91528467049c0a783b500aa08cc21c84471b3a134c092840e888f0ed402a85088467053c1da805501f604140a48447146a08cc28884d31b3a14261878e64888f008c2074233946a12b48658083062a111a091c14f076a015436486030246367426b84390a2604242b484891901048e36483b500aa37f40a78123039e077c04f8ea709aa041428985110a96432c1688082829f0ed402a85f10bda08cc3648dfd0a12029c0a784170b8a432a284c055076a08cc3648603029a367426b8509219616541b682710d721e8c72945958d922272284c2330d92015428485948c07092418782848b8b0454091809f21e6135489e85b70909053e0a682330d920ed402a8dfd029e0db42218d9d0246073c04f90f308ce135413886b88b2b135c2c9c58b0a1d142611986c9076a01546fe84ad2305139e3d58b4e898b2c8c85d8b14846708cc1da85ed029e131427387ff09f3012c232c4ef08ca2c22273c43708d51316119804b0bda17c408a8417090b12143d584b9960e2c9430d8b4e890b262465984ef163242ec5934233876a05342f685f1022a08cc242836d082e1de48dd87ab131232cc3118a5c890b04542f8814d0bda08cc1069131090908ce0a783b500aa0c6c3678d2d088e432c111820d0bda05342f88115024a011425c84ad0466121225cc14d226108ce02a86cf0b2208cc2874485883a1de48dd859d0f56262c4c48c771966179452e84a9092e3a0459f44658c262c9a223c28506ee119a221c0a9014a0c3c1428a6908cd10e61da80551d4e144c28881e10a9610868659139010508ce1da805504660a141958e33024a091c6ce84d3081d08ce25e8115084211945dc823288430454690823386560c6c1da850323761074836877922fa1174119441d8b8a2c6a207c045081b088c1218282881739341258d3888130e2c1928a0c87bb08343ba86670d190f0e1d68f0a86b70eec83e42cf8f46374a164cae107862b2a154cb0b11d22cd214ac2a9160d097e3868ec10f1d07fe16482cf08d903fe0b68f02818f077c4cf404b81fe031c025828b052a2eec0ff83d704be19d4730835b089214bc6898cc687b31b1c690431782fe182a13bc6db0d6903fe063804b052a0c5c13b8ded01fd09de14a8277086e429a1e9c96f234d09de0ff8317052a012c12f80c706b610dc6ca87f90e421eac4c58c77186626446df8ba924be0f4c01a86230f5626445d48d5516660a7431b90a1097a08c47d18e11226638cc13b43d393b6296c50f8b0915a6471c57f8b050c5206ac8508f9b12de1bdc62e85c90e3a3f2410e435b9cc21d2433a875e862f0a5412f80c70882429c7a98c3a85f705b41e842f58cf22852178c32b024e0c5a169c041007a41b451142bf894603aa154cfa115e9097e063825f052b012c91381ff9b36031e025864f0ca2031c8278a610032006c02481ff100e0a2a0ffc6510c9e031c02591c72436) (ReplayFast.packedGroup 6 0x2e6a0b4c6f501f6039c1138b4f15ee2ccc3d5898b18ee05a2113c6f501f61f3c4d0894d18ce1eac5988af502d3484c7e841678802432c29b83ed02460cf412b8227005603ec25c87ab1316264463b8c33119236fc3e78a7b147e2d2c57b8b33164e170c5718be71fa2167c3c4879b0cd619b410e82ad05620f2c1e8876d0ee6059c0b482e50afa2da2113c3ed0246089c07d859f164a3e1c5934227844e1d347c38b0681f72c1c7c38b08808f0ea420780fb008e027c1978c38808f011c207848d09d20d745c942278e9a1f04075861b0ef5011e20780fb0a96048c25d8675075209243a582730d7a0914023852d044e0d92124c0d30cea0ea42dc86b50d7a1b1c124827505d200640ef843b101e11c23bdce2d16391d365a78b090b8603aa2dcc40f0a96048c06984bb0dbe1d3400c8675075216e41b287a5044e46222dcc0fb04460d7404f822b08c910863a5874d0031103e1d480d31dce10842a4854b081d09ce35a82730d79103e1d48367065a378423240d381a6103c4fc8503820a44c2207d1310b721ffc1d480d30a061fbc2a5810501f6103c3bd809e85d3092413a82e900311dee195824b192e440c05087a7022a108c26c91d30d7a1c843bd8b51162e0124592477b9e2e2c843d58989181a32cc3f1877a8b730ea40698503082e0cac1258c97220644c427481491a7209e423845038f4619dc33c844f0a05034e64b91032262034c4f845b78b7216dc04f48078cea00646a890348fdf1b1c3f6c80917e1152e19580a30a9e1fb41d4854b0046088c33c88531c0e1e9a3f6c1030b6a175a2a5c32b0146153c2a4809f0cee16cc24984d90143442c881409f813e0282051c3a91e16432c2a540a18146028400c47eb8dbe1ad23f4c5f90bb11f260b9860e8ba3066c2e847c384961b0c3ca47c1960e186c59247438e861d0400c47b989ae3bd23d9d1a51e5d1e5633a8fbe8f17012c5864781857a0c723bec4d10c0e04e428690a90a9e331a3bdd0bb16351dde85f8bdd19e51d8e109800b0ffa0d440cb8f628ebf205479d84750b8d1c9648a86f28dcb1f7c17287e28b031b1c01d42ff88920062101c3ad183d060e2e785d30a9e1d6200ec649091a1ae200dc35506a2065c15d8f708033007400c801b03063fcc101910f1b3a2984695903705ae34044a042d7885637ea101c2031aaa012c5aa42039aee2d820c1c0391daa1eac4c48c0d0306443c00e801b00323ad421186e48307367453087c8809333cc3218f80808716943218dae807347b401c91e30036006400e8725004a443c0248a790e46006400d801d0e4a00e48f18049008629e2024c6c51785010e880910f0c7200e48f187df135e25340c191010e4a006c00e80190092010c3cc859d0b4a261449a85eb1c6225146a788888307440431c801b003200746ce8a610fbe26b40c18bd3206e3d1c4708941063e10ac1c141838cd2288201cd1010036006400e8725004a00e453c81830caa443a0c1c01b003200743928025007229e42c3850d2202012c7a5884d124a36fc75f89830ff638243e88721176500e600d8019003a138c01c894315022f0201cc01b003200740248a610072080c88740398306013400d8019003a1c9401289450b0e440449488db007218e44f082ff05ae3e642508d0f136226cc6df893f20521dc480286650602160216bc6390b0e23d466988f9181a24f44ba87e5200a40a47cd87710ed62df416b42ff82b223d481941838036007400c8725004a25142c391011252236c0c1910f0c72278417f809302b2130c49b897111ea160c802901d20523cda17fd1010c720bfa0c1c01d03050bfe00d801d00321d7c392802513c21f7c00d8019003a1c9401289450b0e440449488db007226bc4d889b3047a36fc49f90291f361dac80282ff1cee208c67989310c5d1d7e00d8019003a1c9401289450b0e440449488db007216742518613126a012c887863913c232d43ef89af136226cc47c823d1b7e24fc3108f9905fe12a23adc43707011d5635f8fb48e4f17ac24447259cba367453083a1070210dc6258bd323811c4e03e829b1ff51b9665391008db30cac1d690611036094430146d581be25fa35bc04b1646463459046b194c6012c53f46a78a02257a32ac7231b0a18e43cc8dae8ca33fdc4e1464f96a618d459346379e0e2d4a302cec91631180e50a80d3184917163d085b70b72181412286488b2b18e46538bdd136910e679e804b0b2a10e457d45c395ee128c5994595887226322c9c6bf17a915a65a990c30fbd152e91480828a2317bc2da8efc8a1f1be47f44509909a2ca2280c8f519662132256c2190dee3fda244c80d18d90bfe2c390050cca06bc64581db11022df437d82ff0ee509665e4876d0b920ac412c821c890b1b1c3e0445d8c2e2d2a221c675062b1b1c6e0430f8c262c12120ce450b8d08ce0e8850c833b1eec479859d1e8217846d5800d099d054e1428283062a08b2091c123192e122411985ed0246090420b81530a0e14040ce87770105067620b83b5033a140c6bf833113aa1ecc113419d81f6105c0ce42278f461e94249419d833a09cc61341538482105c24482330bda048c1da805502a60c541878083044e03ec20789d5095a0cac9398271086a0e02143c7ff087611aa113c41702460ed402a85031cd635fc19881df095a27520a9c2412262)) (q (ReplayFast.packedGroup 6 0xe7c0128b490f5604944c48b4d1966012c21b8b23098a1d9408a84bd0eb6392c1be82530f461e9419b8a3d0c2e2d2c3ff8d9b0ea62fac174882b03be0a1a092c639073e00945a487ab13123034659853d022a04946ac85e915021c8425e82768a7b312c29e924a861b049c092830c931b00945a4897f13022d3424b824b1306339c1a48985822a2d243d58d5913121c846598e71059d260e2118cd8930326045a5804b04b526066bb8b4092ff2bcc8b3802516922ce40968a73146e254e3d5898919662134591804b169a125c5e285e90f3216a434c87ab131230348d686e5037636aa012c953004a2c14145871f8c262c8a288c8091ebd11760258b22877304247db40258bde11740c38725004a01fc0838bc6830f17bc38f402588ba254c36b809b169a0ee459c8b2f0cd22bcc2f78511030e0cd419b8025162a24d46c28721185e173a0c3c1870f4d14462cd85b50b662c5404f8cbd08461e1a0c3c45d130238cc1dc8511024a29b46ec818688bb254c2f883b908ba2c8c025828b0b623a8c78f8c1f23460ccc6ee897f13033b1c5a0445d8be20ee460f845c92ff007c092905892fb00448f04961822a33ca4a9c953077220244b085ef12fa1e8454080fd0ba525f62f78a090f8a2d2c30b8b230b62173c3be8ff892f30244049873092c3254c404920492a73d7c09b92048ea710dc3f986ad0ea6448c92849478e922d024a2c43108d5250e0e98b6a9283247c36b47598b62173c2e9914309661d6248fc91f12821b44025820b126a10724a0c3a5041623c448f804b083a1f142f58935968e37dc2dc89af1a8e24d45978655165524d68e78db1166d247e47886c706b6236c2f58059123e34841d8845690631e8c6f98a8088af20c422b91029253092c3248152923f23c448dc35b11f7236c2f580590d8e23ea48cc7430d7508b636383a504590d6e2f7835a9217329c589422d9d8608b441848fb874a092c76188310c9208b6162822c91e3082c913430d861a027a46dc3a520f9228612586ba8417236c145804b0416202461e88a1231d23a61d88b5a91b742e44048e1a919f20244f248918e5640a218ac7a50f420c523a8c74f0ea20062440c9ad11ee161c5f68f9490d3131c80b8bc490730df41bd8ed9003e0952414c019024e10d46b347fd9d3e426c7d287450465159e0e890d88aab046466544eb9636169459444b98b4a2c82072c0e5013d04a65728321159d0116094804485ff200c6be42c785fe1fd2132c0a50aa907de195837d18a207140f14015870a07dc1328aa9058e2a8408f84370c2e2ad46cd80150ff90b1e54f838b15062a9c1328aa921b604542754265953e0e2c54183850096047c5508333085612e4025811f154210ac0fb8265221a05e41638567155d0b1e63a8aae84cb012c08f8aa107da43342038ab504ca0b1c7c3465b8f22117c3c642c7858e14a455742c78dea16c402586070c1e04e432d857507b61bbc55741f7953e0e2c5418385105207dc025811f15420b1c55a8407132e05e40c08aaf13f2159e09980df24450c763d58c8d10d90b1e1c28a9f07162a0c0fb804b156e20a408f8aa106662a9c31c8ab10f5235a455691af1c66436c1bd8019024a0944816922318d2159c3119233154a294417c41f795522a7c0fb83331542047c163861715690b1e41487ff1b361fcc2ba850d03be0b1a0fbcaa9154e2a7c414831d1276185c55a8839023e2a8420381f690731ffc6cd8e3306e715943f941f7955218cc5588997057a07547e9886d01c603543098aa303ee2a9218ec23d1eda42ea15ec33308ce0c7415e83e2863b0ccc8bd831c858f11bc2358829058e0dcc86f88390fe62ada41cc8290076283c5504829886e10ac55b803b15410d2e1a585c68ffb426c39f87450466359a3f7cabf1e5618e40258ace86630cbc198809e8fd70e1c0a2814303ae45c23b4c7f50fe61cee4de85658aea143219dc33b013d136e26d8565194913062b881d100310c4612586c31c9a433c0e78d39220e43cc33c86bb024a0c442b280590ed208b4141431184961b0c35d908100320c4473a84c109fe41ec3c8468787464482324c0230cf219222e8c7c3168d0d6639d873d003104c66cf898b18fa305c078838b0df60d6407581310f3a17421acc0f107161ff4343840906b2066c81d449b902a126c5be4789886a00622a4c6ed0ade1bc2299c6ed0de61524299477b873a312a3a6c43d21211c962f7890a8e3f0ee460f4259a38a1bec12c45b995e62bdc576895515dd167e3918dde8203040404f44ab8c7e12aa2b4cfa31742027a25dc569167912e6092837c83c7348c0f1448d85463282207c72f084a1f821aec2cd04510ba617c91d4855b2a745478049151909ce3d28efa82cf19d43a48725171903ee363816722e609cc07d810f8cea15247bf87ea81f703ec0b3917307521b1c3e286750a960ab42a7810f0f4a0cc404f80b90be9043e040807f22e619d44ec810f01b236da156c16701a60ea41958365059a1c7a139c6c717e2200c0d986750a96082c5de8db70f4e027c40382498a6204e2113cb350c6a2c7207dc04701f6059e3638bf108a2440a07dc0472196152420083ed0a96048c0698ee70dea059c6f080fa82d33ea44f340fb8dea03ec0b48249044e1f3c90a89a10b36246463385c70f560a52124cb4f1666170c3a687ab0f32) (ReplayFast.packedGroup 6 0x64128918309b23b5c0a488050f562d1c4c48cb319e62c84055830c82932e445a181dd0f12112c58991b306560b4c7198385235e00643a1881b06f609448c184d91dae04540a490cb0b1a147c4b08c37168d258637a87ab131232cc6798c131641112e5c88b43086e2d1c2118cd916250b4e0ee8b450f120cac1c291b305a6012c4028437189a0dec0a4841320620ee4277414988d611a40a4831908950b4e5a28b1317222d0c5a387ab131626444c48ba9181a32cc4b08b030b3a11cc5d08b0305a62c4c48b862d175925865898b9116862d1c3d5898919660e140ee878906560ee480f820d08262ec481885b106fe25845904bb1821238742eb8b2d092a22f25d6cb2d174b1c0c53789f5166d2e863268db297231e240ee8385236620342c991c3026e0a2c5c885bb174205349324ba18656267c3d34b91865633e46994789955e0e148d98ac707122d0c4068f25168a07748d98aaf158e0e245a1880d070a402c58185cd8516186c59044b988661e22226c32b23b9112e818836c83bb2a545578387158e0cac1c68b43070a46cc37a880d051a3c943658e1d037a41846218231022a07745c8826508022cdc58984b915e10776040841303ba2e6a0dec433086a00644068f2523860cac5cd8ba11a16112c8a881bd089a16342e6919b0aa12e86114903102562f4a5cdc80d0656104c18c81e319fd12e641c84c708a612e480c4b91955e2a541c68b4320c240c46854b818d82163c3c64b7b900a1cfc6be4b7796ee072400f4b77a49207240104b6f997e143c10d869084bb30343f186e5108e06dc12e4b6b974e1cb48464b659a720dea5b0c4a30f3222f45f3821b04263e7c7ae4b5d8c623e8a5adc72d17ed097e3ca825f12292d56361831b0ac61e42551c68520992a7e3628cc081ef287407b44c58cea1312230c39b14120cac1ad85ef026e408402d84611ad52a0e1cd832b06f62f4c0e78f0094f30e6c195825114f12a06195905f0f4e19dc04f4a7986f62f4c518c1cf02550f061e08a3115a6185c56b85b101ee2b7433a84c50cc629b67d18531180229b253ac4c51f4614c417c8a6d82721432518c5bd0c2628c49234a459f460cc43d3464b8c96315204ec5ef013904fe6bd884c81ef2b6c56c8a4501ee04fc4018f1f15a2012c56b866915aa16943198a619ba21b9e3909052827f03dc522813f15a21a9e2f5926c827f2b6c52280f7027e2b7c04d8a871542012c56b86a715a904fe56c8c5b15a22b540258ad70cd216943198dd10e42426a07bcad515b21b9c38a8ae315b62b9452285bd0cd2274c5298a17101a397409b872707422a84543826515a218e402684c71b0a1a64648872f129221ac47a8cfd208e33ec2aa89af0c522f64653883f108e108c0d8885f035604647f18d67027e0e1c780812b017e03da2aac23d1a8e17842f48cb701961552373c6e715b50f061e08ae2948b0a2c7904a3d90123d22518c33715ad28863908c80903f084c40f8a068abf157c5104a2d8b0e34243b9855714430b64423491d8636201421b8c4d142224740e290fc942310dc92b4a0d84a201124fad20124cd207e3cc879d103d126e2ef868b0d12084c24d49f18cee19e451a49e18ff61fca354c6a904a227660c287a690d319a443449d78b0e2d2a4acd1f91fd909660368258900f008c403473d8c72256236ac04b0da9182639e860893ab012c676430d8b6e0c321e4c5b1079125061988f9c82cf1d240b348e99282004a07dc59301f515360bd854c865f0cbc47448598b6221624e1cd9306751d36199874c93731d246a245b596ba040a19bcf93041506162d9833682070cd40c2409f8206027a0bac175013d05ee0bd809e81f303e404f40fd81fa027a0c0c181013d038e071809e81b3036404f43378b6a027a06ac0d5013d061619b809e817f02fc04f40218042061200fc01f030904ae00f812a934f2a6c55a8c7115ed26367438d0892a72c9c3198b188feb1fd459444bb8c9e12ea4a3cb2316522c7c5758655161924ae560803b15ad218e0128a968feb2c8c58f867315d51d4e4018d810fe21fd43a7843b00711c7e5d28edb013d1a5631a8aa88a7b18d4547428788e20a1c235451996a6430c65144c590c6198c04f417782ee027a239c59d18b10cee19c833a88bb1174564831f082e0d941068b490f361f5c37a8d1d165d117618f832115be42dc3ff8b4d132e058c2158b57080e0c941918b490f3a28dc4f987d716821c3c4fc928302660a840b881751646027c00c863508e6154c40c890519aa24ac0e0c5ff03821462174c63308ba125a0b3c6751372059a13bc2770bda2c144a989891966131408a8c0d13160ba48c9839f0a7a048c564871f169a125c43889b50692092c59c8b410d2a2b7c20389971cde39ac0f083ae8d2b1a547a3471f960a012c38f453d873e09dc2f68b0512a6262465984c5022a3034174898d134e251c625853d065643e43ff8fc10ea5131625484c500962d324a3c9a7189614f43d1832b066e43e44a38f60934f269c4e187ff086e1d6c78c87f29387267c5a6887116820e044fc89dc934f0cd429ec37d086e2d3424b853c933f1e8c1bf820520b12636174850305d209dc2f68b050e3e012c8e590f892a700943d58b4885d309dc2f69204850f0bac8754277931a04965798025169204b45398a37024a2ce48b38952824b))) (q (q (ReplayFast.packedGroup 6 0x492a0a5c1030b62198c0258b4d004a175c90a809f146a14bc925814b0a1a0e9470146458b621314331804b09a212d48fe80811dca3b8c91d4569866608ac2b445cda1862cf22b4c5b11bba198c2b481810e9a183c787801919c637a22c6caaf1f062bc47cc8a948ad70e9418a905f090a08b622b822c83fb07f4610860b0c1e15b400c41fd82fe2e8a092cb15004a2d241cf81fd1646012c5a6812512fe092c4c18381130a209a0fec125004a2d2457985a51c0a2ce41cf824b03fa26045a68983130a0e020fecaf30b4a33544d78e051672092c67381fd084642fc5a645618f4a173a143c417050e0d92158c76b0ee60ac416c8e7c8a8f161c4d189a51b7e24fc3b5877305620b6473e8305200a22b431d8a2c8a3f03d40058c8289ff167c6a48ca889871b246404463989e0f5a225c7290c8e31ea1bbcc710ac243b21b8c11f07ae0f021b7c61b16510c4e30f883e81c7038c68840d98f4e285413980d921de412a01bc03707810c3633a83331bba009c0c28bab054612dc82180192292392a175c9a91bbd0b8e72e8b2d155e0c643598e5d037a1afc70e8727013a28cc53789ef166e2bc45a38a95162618e42638c911292266c3458d5b0f9e08346868ac6837b1afc40683a104ca1ff20adc32b16362cfc1d09061188620e4118825503f2045475d9019006a13aa09ac5a50c8a04642f2411d8d420b8c34e409d823a01cc70e8ed1026a2d0c406815b0626027456381bd15e20bac2f78b13098e0c341e083a11c4a10ac1328d67141e045411890170bd10bae09a8b4323863b420dec13505d62d0a04ec313026a2d0c76883ad013a2bc42f588cc813b3b4409a8b43101a02744928ba917e23b4409a8b4306260c6408e8b13098e0eb40398e1d0dea1b343508231037a418218cc80d026d0276768813516860c4c589815b023a1bd45e283190b4a2a54590809d0bde02ac5ac4319825a04d45a183ad02b63b44406811d0dea38940de832b06fa045442b8b1286272c0c09a8b4300e617320adc15b22be2d1a0adc04b164218cc589413580e6387408e815b15e21eac4c88ba923f2264c49f8989181a262c61987a913de3b4437a8b2d06de04d45a383710fbe18a43f18721174a108c22590a50666199477685790026196c3c6879107c60c64189846314520a9a1b8c11d02b62bc43d58991175226246068b2d026a2d1c1b780731c3a47e44c589ef0c7e18a45d2436f823a01cc70e8b5b02fb04d45a3415d81fa05720adc7ab023a01cc70e898b132226244c98ba9181a24fc8fc8b2d026a2d1c08e88d509c627bc0ad8ed10ec21c0c537817d214a0dba0bec8d502fa18fc1b7c62913e905f63148de30cc904d60258eec823b01cc59b40cb8b4a2d8a039ced10dea1f2c03984e301962c4c08e8b4700f605240be813483bb108c6558cf282fb2874768407b8d8601ec18d80f70cee38f209ac1351685056e3808b2c823b032c84d8ed081ef1b0c45040cb96263b4450e8ed10e7e2d1c3908a4d168501ce76886f515e21b040be8b1303ba01cc3a08b810f72163c3c880cb0f962d0c0a48ed10f5e262460680f7100a2d1a07bcca70846118c7ba40cb9da201cc3a08af10dea20345c0407395e207740be8ed10d8201cc33b84d51dae475439f80cb0b26047c1e08333087e3dba065c7cb1da213543608ed70e7e2d1c5a18b130e4205f40a48ea480e73b4457886c1019601cc3a1856b003101ce0398a95023a2b1c0ad80f716861f2c0be8149155e367c4c58c7d165a289456e40f79da20c3407b415b9da21b0468a843f0a9904761ca87cb1da2164c5a186c11a2a040c0ee8b1302fa05241be842303a611240e58b47185a2c842db860a80e73b443608d15020605f408e844f00e5047676881dd023a040c0ad839f06f9056e0be8ed10d82056c224918e82b71d0c53486ba823b040c08e8dcd06f904763608d15020604741c182530a9a006208ec36f087e2462065c10315e212f41b881dd16261f2c0be8149155e244c0968b430f5e262c4c48c7d181a32cc3b28b2100962d1c31c8ca7171618a42f485e1084600f4065815b037604742d3837d10ca0e6442e8815158e03d42ac4371897a2bc458987cb02fa052455782eb16861ebc4c48993196631bc49f87651e8a2c840258b470c722e2c31485e90bc22cb47aa803d01961e642d387030e02085c03791e111790bae76887272321077617584d509ae12f43e5817d02923b4436086f5097207745a1811516263b441199105168e18e472041dd8972040c40683a103ba28341bd42eb822a2c4c3e5817d02923b443608d1505d6011433b8ed70d721c8439f8371168e18e46e480490f5e2c845a18a0911e10bae76886c11a2a05f43a18ef50d763b5c3d189f104a60dc41bb924905ea10bc563909b0f6505f637a8ed1073a092c84085b50d82393486781cf00321d0c1758e7502fa13fc3c8444b8e0228cc53789ef12c62b72186ceed061a0cf4025811e861b397476842d3823e0f020eec74300320c4c3c741358c721ebc2a18993127e3d544c48c0d19662644669862903ba024c62c8c87098627bc59685a90bd21c0c41f903310ce04d408e41dd8f5e262460687df0dca1f8c768876103ba06ec7218b2d0e0627bc2a341dd965a1c0c5bf4149a3661bd41c281dd0f122e445a1832b05a638cc3a1844b103646bc1bd8b13022a) (ReplayFast.packedGroup 6 0x264c637898919660e2c1084217a04e2ca43b28b1a8423051c3308261163506e65a887ab131631dc345820d01262b3c0b7c41702830cac8b240939c262d3459a8447132624fc4c88dbf131631f46198c7716a61bdc5a88a7f13fe290c0a08af90b0e1d340b78acf0c52024c8a28c8f19fa0ac2049c6f71a0e0b6433487c70c4e32fc4118e7d12ce41a444182190e6a1024049855703b621b20b7cb53169a2cd437b84470282262c30b8b290b6231dc0b784df0d1105be0a08b53166a185c59485b10cce19a459f8b470efa38520a0cb53169a2cd437b8447131630cc30b8b290b6216f44c98c6f131232cc4c88dbf18ee26545a88a7f13fe290c2718789067a2c6c0a087990f3619b4334866b0f9e18a43138fab153a08443488e51092a238c47585d710ee41a403780e7022e0fd442785e5037205ba108c2b7043a32fc1c6821711da045c285907282832c6c27186f70c2e2ca42d885bd14fe27fc52191450d1212548c28a9d0f9e18a431382b70bae32fc41f87f701ce239c1c68211094e306413081410aae197442383010be11e2659a8447131232cc4c8898b16a62d3437b8c33159e18a427185bd18ee2d4453f89ff0f12086455b8b1b13fe29fc37b85bd09c61e2410d82571b7e1f2434487f78c4e20fc15888e70cba261a3e4c6f70e3a2b94334894f167d1e2668e86910f9e19ac314862707f239ea216c42d16be14a449346d98272143430345f18f56300c3b94551899e3e1425344f18cda069e193887c81cb16dc0d387c90a620392275d1af24a60df20c9c193032e051a0adc15b0d8a0a2c3c1846482b70eb43e285f109d60cac0ad906109e2310a275c551075a1f142f884ea8aa31fb4913450988461b62244c28b08c90dbe31a8b22848316dc3d34077968e1e2403b8241159e14242f58489168e2d341b78b3f156e2cd410c86f718ba185c5cc8b2913461c742b483c08a130dbc1458f2887670cec3d3436f80ee1b141b78a3d0e4a384a1b7c07706de1c543938e1286df2a7403b86c5069e2d3455b8241159e0e1c59a807716a629041e0836f0bd62a7c03b436f96160f5c1b7424180ee09041d9839b141213ac5a34241968e3e4c120863689e321143014241851616c43fb415b875a10d40ad8f010481056e19583ad06fe416442281f90bd6342c2288c7e80ef215c03b8acf075a2cd44408b3f0cd2056c47a8bcd1a0a08c45e99061150610d4120c12b1281056e03b8acf156e2be442b8a9d11022cfc19583ad04820f0c59a86691636131c026895f09e613c45a68579092a1c5440686b316a609940ad82e3097210d463a8b9b0106148c2a84241966a2cfc3348af916362c2c21c82a90a120904490488190ba21962c98b470cea3e4c31b85b10f4e36e419885310efa45d46f044eb8cea036203bc857067a01dc2758b468f133e4c5a944eb956e215c54e838715f2013458d8a7f13fe2cd410c8f9316a61e243b084eb12a2227c45d826f04d601e411887551ab62cfc41ec6bf0f291d5616a87010e0620f2275c8df15f22c6c55b8857153a2cd47c987890eaa219478b84eb0bc1219619e85691e5d1d5625e84c70eaa2cfa3c4cb53070e013453f89ff14862d342c38a410c6e0f044328be912be13d42798b3f092a12f433a81b50f11219637b8219070e25444bd88bb21a21a2c7b386b90c521e6c33684a1107e0d54074881890af215c42ecb0b1c260cdc7934509967e0a2c28448578bde42b45a388570cea18dc2d88ea31bba3cba42bc1370e4a203436b47f78fee2d1a3fec1851bb903661cd832b14f203623dec18524ed1ede0e5801e8f670ccc23142eb85d61dc23c8c3e30f1f10fc21e80188e9b34245a641198232045c5b4445990120eb420b846908b211c20bec09f06cd01ce1d0817d00e61d323c4c33b08c51d368598b468b1b0eb48594287813e2852039cb4102fa01cc143872516050a1e2de8287244d01ce1438b450b1a2b1c3a68939186601cc38e87cf07820fb41d08c4b0fa64432039c287168a01cc8e7474d850e489c2c68ac7152a0a1c5a291cf0d261d34557838723662cb410c865107f60fe43c48f3115e11e2653789ef14661ca43958d5f0c7e1f7431c888116fe31dc83b474da39e05f42b5c3b7141201642b5458da39e05f43a6805917e20eb42c68457155d1d360be83ad0f8a0a1c2f592268b1b095c54a8287168a29bc4f78a330e521cac578804d0b1a334c47c89750d7224f48af8d5e8d730c0c37f8d068b1b3e0c578817d239e0eb4390858d09e612f435a8ed70f4619e417a8b2d013e3ac2143c34f02fb0a1c8e786b902fa202409b86c7074242e40fb914e8e7f1694589424198ee305c120868c8d732c0c0be820b0c262c82143cb470e4205f421b89e083ef0cac0fb8287086a078a34ec949173230344d18ca70c4e258a0becb410d72012c5a387290e561a745a286c7155e05f45788a6f13de28cc38b80ab23663e0c8c885b11626173c31c87bd0f6e17bc54a86e10f9e0fb439f893d126e36fc6068d07194e0bf4940473f8cca357c0ea82ab1ac11b864d189a51b7e24fc68383031abd1ae67768b448d4318cc80289328d3b05f45a288e91dd905f63628b45239e05f2323ca8124c9052e2b485b10cc6052c33d8a6c829716c408187a702961b846c892150bd6409c82d84b4829716c4262804b169a052c3228f1f0fee)) (q (ReplayFast.packedGroup 6 0x32fc3cc85af11aa132c4d78d470d49087e411887b160e166c0b185fd02da2c940d5860b1e1e14320facc3307e61c742a1825b01fa2324190885b10c221dc4118eaf055e412459a83d1084e17f40b640c398fa0c841f983571866066438e85430056383410880fd11c2030c1c580e914762cc4834914c81870c844708c330e3a027463e83f306ae06642a181ed005638340c8825b042203f4464833d043e2cc45158b350d2e0e241579049002a1f0c1e88b2b018619c4337881d104221ec43088ab03ea186c07a421f98660fcc0cc871d0a8600ac07e88c906423abc5038823108621ec43088ab0a3e3c0c30d857e83db31f419083f306ae00ac7068191042203f44648c33169228dc38e838b0a86066459782f91046210c65f88611156147c2e080ed0511064610880fd119231f461983f306421c743e38543043e16f40c885fb0c3e07b470683570056208c42188611156147c1c58f1283db06444648c3304b61f1c38e854301fa187c016884311560b742fe888d06420cf44708cef03d9064612d833d19de0f4c17d8c330e3a1bdc3e388c903210f4e61982110e3a1bdc598421f986603f4108868313ee096c58383d3114621dc3168b510c120fcc38e88c918fa0c84680821f06ae1704076857f11c207d41e646838c1230cc12d871d0dee1f1c46482fb0e6a2c2c6808191843e064485a82dd03d2423c453421f805a30cc38e86f707e6150c3e380fd11920c844118843054a21ec44688ab11c2087c16e80cf0d051cd617d802d18661c7437b83f30a861f1c07e88c918fa0c8431683d3108621dc451888d05ba15fc1a98389043e002c341c1e922f115fe619862d0e3a232419085c101da23840b681b70afd0bee61983f304b61c742a186f50f8e03f44648c7d06420cf47068357070a0e241c5802b033200544118843107e21ec43088ab0a3e170407688e10afe108c0fa8a43168e2ca406f81031c9a42ac59f41f5884a109c0fa82fa8aff45a4416857f03e9182661983f30422096c38e85430f8e03f44648c7d064217ec30d861f0f822c2c4ed8a1f1046210c41f8861115634041478e0d06ae0e2c28f428f9866187c38e854301fa2324190828f0c111986817916885bb0fcc19083cd216a0b748174609854a238225ac669161d0a3e2fe85ab03d242d212dc04b1d96012c12d88050096096c619871d013a1ce437a88c9051d096e619871d0dee096a144d06911c108461088c330e3a027412f88c90dea0a24766825a85f33abc37f8b2e854b0ae444581ec851f0a3c3f84289900232bc39c87f30846074c8b482890dde15b48f8428f8fe6108c0e991690a1a0a242b686ee84bf012c108c031166a30cc2238d89169902fe17c894281571fcc7d2874f046500c661983f30e3a150c37a86290c2e097c3b0821101fa31f41908031163a279c406869705720d5c073902701560a32018cc330e3a150c314861704be084407e8eaf017e278c4218823101a22ac430828f041a08640188aa8851f16f44648c7d07e60c8470683570a3e0e1c7128aa8817f30cc38e809d07e61bd412f821118fa0c841de85b101be02fc1ab80e70bae174c05585eb096a134430491fd00fe020436c9155027215d46e582a51c4102fe619871d0dea0fcc06f82110b623abc2a186290c2e03f44648321005a084c4218823115621ec7818663017e05b40488427051e45a212fc21118660fcc12f8d89237a185c0a58b228aff02440b6425f84be1f2c3ed821116562cbc01d8f1f0b72195420e425f98660fcc38e86f50422185c58e91bd0b62037c26242118c4613bc1458c330f960ef438e86f515fe36249138b050cea1cdc40686bf04be1bb207ec62314b603f453b8c7d0afe08445e7820d00623a2c525403180621b341db831b0bde17ac7e2457f986629cc38e850b8dee299a108c80d042229fc712803a8423026c72e8a47070e292a07ecc7d07e60c8428580e706a60e2c523806100ba021c044805f010a3a641ab8213041a0e146748a4b0f52188c52d8a03137e2324619871d0dea027437b868314e6238418d80fd14c617f42d588a71e0503f606f821101fa090c13f450b9866142c2bf861714c518ee37b85f08aff188c52d8c330bf61ac438e809d01be15fc2d88089010e0214030805d00be0e2c52384c5204a301c52b8cb1133915fe3d78993127e157e9428f548a171bd438e41ed8d0607b226fc04b144d11de23b8fce83271a4434584a11fde41a40c982b3197d133e0c083e8888f397403b43f5804e006210ec077156e0e245a8421782fe2e7a108c6c3002506e6195839510b22e4a035c619022e2562029cb510f56262c63b80930d161a2402981b9169a161c57c818b00d612541068b510f56262465989ff1486197430c862516522c2c813888902de17b4567907f163624bc1098261017e25f20dcc06916a22d343d5898b18ee1a2c1068993127e26446df8a7f148617c43b582d9032a19940b78acf04320c1458d88ad0c76157a029cb510f56262c63b86890a7e2d445a687ab131631dc344868b131232cc4c88dbf14fe27fc52181b90432084c10d82b1197e20fc2c3857f11da20dc0298211161612744e28f9f0cba2c6c2f085e50236370c26742118b0e2be44ff8a7f107e239c24a87ab131232cc2de84a708ea085c0738211153a17b44448b290b9e1d940a842118f56) (ReplayFast.packedGroup 6 0x2dd2144c28914fe1ac430986a714b50a265338085010e017c044805d00c202b460381f514f61c54539872310de25c460689751a8e253412b8ca904620a24527803b1ab6294c37a8ebc8513295483041f583ea29cc042808700be022402e8061015a301c1448a7f12aa299a144c7db043f185c35841f5815a30ac5ba8085010e017c044805d00c207d452788f711fe001c4178a53074210ac5078e9904620a220fac80d0f960214043805f0112017403080ad180e0a343658e9914ae19a410f842b086e29fc52f899d03ea131c47a823119662f4c744811514c617a43188452843f0214043805f0112017403080ad180e3a64334880d051a1b2c52b9061046207d652f899d098e331447a4145865a342c83081f904aa02a41778790815b0224043808500c2017402f80ad16fd03f625785ce815b02b453d814501fa07d453b86750f56264c49f8f550c62185c3118a6314b616c452241f5816602d42c6859314e6043c49e8dbf0a161dca087c55f14fd03f60568a7b01660224043808500c2017405a805f021e29cc74c86f70ee602b453d8a4f00be018404280870112017474c8219028a19d405980af12ea25cc44d80fd1d3609a45298385046215cc25c8a0e821f299c0878a4f015a29ec0a2879504620a2444c80fd14a60ccc62089910cea10ac8868c0f14ee118c1d0880d189639b45bb410f821e293c0a286750112021c042806100ba017c74c81f507be28020fac2c1028a1e5448a8145015a29ec1f6879504620a246208991113230cc33a8c0f14ee118c53187cf0c361bd41868a5a821f1cdc52780ad14f6051433a8089010e0214030805d00be3a6410f810f051e07d4144428f913203f4529840516e1087e02f8061010a021c044805d028a3a640568a7b1f6a1e545df848b04620cec1448a53000e2262087c05f00c20214043808900ba051474c8737149e02b453d8675043e08c4144889901fa294c1f48bbf0dda31d40bc810e8513086405980af04d1087e0a28794815b0514056834f14ed02b6056838d0712291c527814d8a06105c1d740ad829a29cc12b80b3016a1eb44c88dbf18821dcc05686f5043b105c3eb414d828a202c0a641f584621e520a6c6750e6e1c24375878d0a8a20ac7f04145828a087453b4145829a05141c2867504ae0e341c48a47149e105c898903906560d944fc8e3300ea07d410b86ab1ff508767c9814c839f296c3098a62829b051402f8061010a021c044805d1d3219d40598a7b029a29dc35f86c514e6295c37b8d0712e625ec49f861714c6188c52d85b10f4e073c52782110666294a0e7c33116ba3d520a6c38d0712291c527832b1c6629ec3d58993127e3d5431886170c46298c52d91e71295051610f8a770d7e29cc02f8061010a021c044805d1d32095c0a280ad113625d40a68f9314f5051610f8a770d7e29cc02f8061010a021c044805d1d3202cc05780b5028a08c4136889b12ea3e4c7b28a7a828b087c53b86c514ae1afc5398675015e02d40a2889f11362fa44ba84f3097a08720a2c21f14ee1b1452b8ecf041a05120a6c0b3016a3d920a2c0af016202d41958d0b20c20e6c5e981cf06d2045410b84bd09e623fc43a8145148e053471b8bf8843f017c0308085010e022402e8e9904ae02cc05787ad1322310466980ad04da3b3c118820d06560a3c5398289043e0daa147c675015e02d439b86c1207a1af2144c0b3016a105c31d8a7a845712bc2ea421f86ca039c05780b10f62264c63781470756291a10ec9ed10dd085e33a86bd22120dfa0fac6750d5a0944129844f003214b437541ed9d8a0c120f4cb231d122c520dbcb271d122c620c8c5d7092a0f72049c00b012505b6334914481ff001c6e240cf86564192061c331014502460038cda81170ea44284077811601dc33d867d03021e8c3748529219a0fa2045c08b085a01dc294852f219a085c00c408b86760ce429886d480ef2eac36a400b80ee002c46d8b35168e3e4c31b8447169a2d4c37b8b3f0cd22c6c42e800b0b62173c24a868912a22fa46de8af900ee3c7c42e400b801621742f5808b10ca2b3a045c00b00ee0edc363885d0bd617bc02c833d1251002e03b8e5d10ba2d1c7c980770bd6002c567832b014618dc2d88569045614a432b87a7013e0f2482d864480172cd442e8b471f262d4c59f85eb15f22d3458d84c700ee095c4ff8a4314fe1bdc31b856915ca084438e88f71342160c4a6854718b90026298833a800f084412d800716a2002463e83f3064208741a980c3156e3eb4674802d032203f46198f4d0e3900263148257018600b407e88c918660fcc19086170e3a0ae42a18823054a21ec470808b0012002c0f483e08117030c4649169105a07a42fe8008800f18a4619871d07e6150c06182b9005a03f446483211046210c43d88ab0076095c15288e1000e07b4004800b03d20f2c1e8842702d900260618c330e3a0ae41f9854301fa00b442188ab104621ec46483211e06033c0b68091036e1982003c0070116002430b80fe83df303474741ed818630cc38e82b90a8600b407e828f062503160228018818731f419083f306ae30cc0cc871d0a8607b40158e0d04b6084407e88c9013a030c2e080c503ea03d41c5838714762d445988ab31d5e1f0c4218b3b1156087c1e690b51e063ddc00781ef051217ec78942898e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x8ea0fbc715073605bc404845904f207da31bc1f901690d361a68609878a0a322fec06f11d514d66a38dbf195240a429a84fc816b0cd405a45d9813e41bc780454d865a0a8c4ec453585aa140221fc09f0ba50d7e33a82e8862f191c53c818485d31d2c379424985d22c52122c245226d02e633b80b883eb1e940fa4245830a094400e41d3848a192208dc28902360aba0aac5ed0bb104e60398b4281cb04e407285b1049104e6072802302fe0294199843f085d03960bf88b502aa0cec2d881d303a2039409c41558b620cec053831703a604e429a807f02fe0fac2a682011d3a16c40bf91430bae07440e9815506be0e020aac5b102fe450c2e785d703a2074c4978155070103960bf83e5201e14a464c80e5010500f61bf837d046200f22f1cb17248a18cc0258b2483fb16c40fe42998532020a2efc0750dd9175615c828c8b8339fc58044b5896a2c4201ec4230079064e157810e807b1f9c8504031806200f40c9406b806201aa2d7c0311e6d16ae01e803116c10976018803d04b9046601e803102310ac601882b08b0700c45b7457f806200f434e457380621d522b3c03d00621b822b0c03d00621a8224dc031007a126a2aac0310aa9157e01e803111ad151e018803d13e9096601882588a8b00f43af4131807a00c4098453380621faa287c0310a1d147e0188762895700f401884aa833b00f4018819c8a1700f4018903a803700c400d424d80620932281c03d183114060188e7c89e700c47cb44e5807a349a26fc031007a258a1fec03107f90d0e0188342891700f44884463806200f448043cf806200f41e74453807a41a2224c031007a13920b5c03d006205aa223c03d0b5510b60188cf0883f00c401e8c9087c300c45ca43df8062107a1eec03d0062357a1e9c03d1e750f4601e8f9e879700c47d74379807a177a1a9c031007a3b4a189c031007a3f2a186c03d0062411217dc031007a3dda17cc03d00623212173c03d19150b7601e8c46802300f400842c1807a205215cc03d10310abe01e8810854b00f40188b66851b00f4018884a851300c401e884684d300f401887ba845700f40188840812f00f40188096842300c441141cf8062210a037c03100dd04fe018883e825700c45be410f806232fa05ac37f14620dea058c1cd0ac902be5e99061089204aa056c6f30ada14ca029cb3f166a19a4029408d900a012c1d58401065a2f6c218808d1cda077c010801f089e0d9a047c2e70f0102362008944811317b48be83310f4a0424115403f841a050201ec03f1476288c3d58989196600f2043ce3300831d0c1bc403f807e28bc0448a1b0d8a01041a78a1f0c4628fa020c03f145e02247988a1a807b00f402085e9217618e4043408994460234521808909c600f402086391471023604484e3144600f4020804b144e169431989fd0bc50226511803f145e00f40208a370e2a28fc0448a430096426451385a50c66178c49083ad16f6284c1088a16811300c4511803f145e28dc38a8a3f011e023401e89b7008218e42f48921047a30cc4d786271a1e28ac2c9862914263abc41d408789be290a01fca23010e289c2d2803f007a010451586692031021e01e80410096290c0438a3b0c7238fa043c04b1486021c31c8089047a26bc6ab86b3146d02260258a430c7200f402085e8810f00fc01e8041145632dc4ae88df010e289c0258a430c7217a2043c0871476022451b86cb1436010401f8a2b196e257446f884c8113010401f8a2b196e2ea44d88669114a1694513804b1fce290a043c6930f52004c51385a5193e398a042c61315f50186195824b22060e5c64b8d3913e20d9a02fc2a3053605ec0b885270105017638a8b228087263c83d86ec80630a2453b80310086298c1458a5f015a292c1348f55127623e478f8b748087010c30b8a7a8087297c02182690d621c5453980af1ea9010e0588a5f010a021c02f808900ba01840188c07051229dc0568a4b008629fc3fd877f14ae04fc146404381620a2453b871514e6297c042808700be022402e80610062301c0568a4b00863c7c52b40b1851229dc018828b039d00c615280ad1496297c0188a4f0162108c8814031851229dc0568a4b14be0a9405a8a7b0fb6043c0588939084600c49058a52816b02b4525828914ee1b1c1579054816302c405a82691926329a157c0ad14960a241d28a76854b29fc1448a77015a3ef4525401d8f420072147c17501050a363198f548513297c134906684db08ec65b42698c6618e435840af927a36fc66980af10dd087e3a080a0815f1c840568a4b015e02d43918a6f14d6092c33a86bd190212f43648ffc812b025408141f590a6088c0c240b3820612bc2b040ad94be02b453b80b3016202d431c8d4d0cc903fe19990c4816702cc53d81f50e2a29ca059c0ad14ee1eac0fa8a7314fe02b453b80b3015e26444c48c41196603fc527821f071a291c626880501320f1c08a823114be18c41348f41041a0ee452d421f81fe293c4c88c4114fe02cc057826d0462026207fc991188207d45398a7f015a29dc05980af071203fc1368a53046211041998383100a159c78241f583ea087c53d41f594fe02b453b80b3016a1ffc3578a4f07121eb44c88dbf0dce1dc2056c1f514f602b419b8a62815b0a2452b8085010e017c044805d00c202b46038a5f0a02) (q (ReplayFast.packedGroup 6 0x86c2eb810f027e039c1578447064a0972004c5b1075e05e480a800903f9041e56487d70dea0fa2009c077020e38d46bb8f930e2a004c10a822714ca36d456042278e2a3e4c71a8d77020e01dc00982150f56262c4c48c7718fa303411389f3152e2ce456f8b23112623541c586190c2a0c8417d90af165d089e71a8d771f2601dc38a810700260854113840b023e016436980310dea144c3eb440b89222b6a10ac05916922bd459d8b250c6a161c39187df136236fc68487710dea0bf43eb841908b61b4c7dd915c802701dc08380591f261c5400983af0fae062c37a821513ee2d2457a8acb16762cc457087230cd234244ba8971129a351c60691c51b322d6c3f084a105f508563d589911b7e102c10a83e91591102e5688adf0ce62b6a10ac7ab131631dc0b48989181a26446df8c7d064208545798a9716722cbc74788d50716103c3a390af051212840874215842a0e2c5448673152508566808ee91d1e3c3414488ad042a1db43b987230b0e2bba10ac21503d9089e5758b1f164a2b045478ad70b0e1c8c6cf838b1a0231ec4c88989182218fc31e8dbf181a109414490290ee222b40f640139c6a01c4415845b08363e4c38a85b1002614a48aa851313aa36944cf40318e2a38d403b8f930f5626446df83e90da6041c02c8d77044e00c428984ed081600c2289c41908be116c7dd44ed95de12463918db488171eac4c48c0d0b0e18d444985f1063a108c1ce8e6887d32aec5328d08844f17ec29e8d69152500c61c587ab131631dc0b4899318de31f41138aef16562ab42c38219009a17c42048030844f17ec6b482271ab61a5203bc10700b20fa47c98d771c6a1c5400980530dea1f5c03b841908be116c7dd8f2e820f35dc7c987150922102c5a88af9167e2c6c3d589911312334c6598dbd109a125459490270b62041c4fc80770bb912464bf8b14881704b42058b2b15da45bc7c98b310e463a84587440b9f26102c59d8aef22da2c443d5831d1312065460681591ab21cac85282e688173e4c2058af5022235a222bc1bb0abd102e3918e351f261c5488b8b1702a21eac6da8991161a36fc68486f50fae462c24f841b08a2116c294915513aa36947ba43e99aee3e4c5a88af916522cfc3d589891966213458d414f820e053a069c41701a61f5a1ecc39d074716d420540118f360c8c192868d00224782123c389048d0d4e3d085d2829f0ed40a7432f8746460c1bf42ff8cf63bca176c307039e22c2142cb19083a185c3c5428390ce0a32135c4d70b1e144a123c219185107be02a83a302ba006412381ef18d6020a0b3c12705d9057602a83a302ce020c53e84af03de090c8c1815c83df0a0c162828482cf12cc2c58514816302bc3d58b24815f05140578b270ff62792057c7cb08ca2c840a28753100607bc59180af15522c7409b8a8f01622b041c38a4107820bfc3a480aa81631d4c401858d1a8202c42f586d7002e10ec0b3850c8163200c5ed8f0501620bfa0f7c1450ec21ada0a2c0af028a0f0408f81ef16460cbc57e826b151e17bc6fa426b80162c740f7805d164e2c8c2c98b1f015e2aa4334814507820cbc57e89e30e4e2bac5868f17009a131c34c841f0afe23d48238cfd0c5233ec17d8555230105160f78b23015e09ac5608593080210ac0a2426b865e2bf40f78b230e4e2bac0578aa9101a04dc547804d163a017459389e304320e1c5908353129a226c45b826b04de01e411885731ab620f458f435380160cbc57e81ef1646203409b8a8f015e2aa41c38b1d04321c9c575804d00ba2c9c4f189a1135e3abc3148627025622bc4b48e551132227c63b8c6f17d22c3478b8ca71a1e40cc3728fe306a61cc20f7c00b015e07bc495800b163a233c5938955163e0cbc57e8f31163a002c4678b2712aa2c7c1978afd15d62c8433a87fd00160cbc57e88cf164e2c842c381ef15822c7437b80af1552278c29c859b0ede2c347418cb506c61cac4d789ad1366253411e8c33127e179475790770c5219941ee81af0b5d07be0058b1d119e2c9c4aa8b1f065e2bf405783ad1432282459081ef0a9a1004196871f0c760fa41e187b683df2bac2c380af00162c744678b2712aa2c7c37b832f15fa2aa44f183c1161a3c5c74186490e520eec2308a8f0ace0f741f0893703de0a221ddc6b91cae0e421d8c729054907de1cd81f720a90cbe00580af065e16f4232432f8f521e0c32240af919e11940578a8f05021b34591835b163e0eec3388b1d065e002c88b8b0c865f02bc5478803092102be58e832f163e19a4057877f15d638945918b0d0d02002c21b8d6316e62c7437a86f70fa22c9a197c0af025a0f6447d40af825a198456083b118ca016405786c708ad02be3308ac1076219c458e8b1f0cd22c3426380af065e458c0c2820d0bae1254346894912a22f346598be9196e13b4118865d1b162f4a057c80d163e1984560812d18ca0ec43388b0d0d2e2c9c58e866906562c8c4a385870dee31840398edb013e090c057469780ba1fec340800a8cc304b419e866111f62c7a330cb0d101a2c8c3308681963a445c3404683802e2c82340cf1f15d519c63d48aeb1c2e396a330c803001519267a189a91dd102ae6c0843701551916322892a8c8f1c5421b87688c8b42e4592463b865a1a0222cc0a9014a14320b3c56d0ae2059a13cc28d0a3a) (ReplayFast.packedGroup 6 0x18a43e787030421070e1c280d7163a0cac48e8b2905e22b5c200842b173a2db40e181e282db035c091832b163a05b4591891d16520bc456b840108560f944918b9c85e302bc59289e30f56262c4c8898918662ea4606862907222c8474787c3163e07be3348b6b0a8d05b60578b2501ae0cac0518537163a138c2de89e302ce2b5c3d586f7131618a463b8c3312de1f3c09f83ed11ce13a41068e5082cf035c1c280af164a21442158eb9163a08340b68b1e81af0e140578b2515820e241c58aa9151e13bc0578ac1164a0bc427185ed029e059c06b8b2302ba1b2458f8b1d06e61bdc3d58747228a262c10d834282bb17b40a7816701ae01540f7815d0f4216cc71883d909c1035e2f686cf01ad059e0ef816685e302bc59282f1015e2c9457587ab131626240038c0d15ae2c3417f8b23074e2ca478b8ca711aa390c3728456874f0ccc2158805189638cc86c42ff961a0ccc21580af164a2bac3d5899119a61a4c3b08dbd128e125459084031ada312c7198019030a460c17f90f6868f1a2c1a387ce85e32c7c4a7809115ad09b61788a8e807f19a40578b2507da09b4560803f228909b633480af164a34740578b250cd2188c64783f907f6278c1a382130f5a262c4c88dbf17521e7c1d387731a0e14ec087813f111e239c253847504d90e9e63b8c8f0a0233f41a1439b8eda2e3c28043738cd22c721b8c19307c50dbe05787af16490ce64c48cb3132236fc66185571c72401a18ac3391dc10c0e37886ed207e15bc68d4101830a173c2e984b30202020a17ac185087d0bae3348cb7023a09e2174c32b17250a061b983c684cb2aa40258ab6848308fc28e813e846f025c45840d782ba035c00c422d88ce1e14235421d86320a2a0e9ceaf021d06de372855e836b180c22641b3a3be172a0bdc6790cee113c17a40fba07231e206fc28b0cea1b1c2e280fb0f4e037c198412787ee0bea083c17b07c903668118452817f1b94152403d807a119401e8107017e03641b840bf87ae0a2c478821d04961b1c221867503663e8c40381d1017e0d2206cc39b065600f4145810716122d4c5a284430cea090458c80d904a20dec5e98423024e165425e821681770de4152403d96322ccc0da8b3d0cd2041c05d803d15362d4c4fd8639036e17ac57b90630d32203472e83a1156a0994026841f10d623d467d8555135e329c2118d67022a17a44928ba9196e08c42999061159906de8e180ba836b287405d413997ca0a2448640bb817600f409c8ab50d8e15aa0a2c05903a60edc363822c8273095c0838f51163202ec01e8b530f5206d409c8675028a1ecc18b8036828b02ec3d4810716a62c647a881b5027219d45a587290e561c8412b803d15362ccc4fd81450ca60e845048af713ae08dc0db90bb097a045468b8c4b030a00dc7c6844d013e14b487f8598846f249411e8dbf1276158437d8cf6846b129c34641b5969600f454d810716a602ec4fd83a114122bdc4eb82350b621f7c4eb8b4b153626bc4d888f91b7e3e6489a8d09092a12f48d981b5098908d60a28ddf0b4a0bac65a89b306060c0449f856081772d2c01e8a9b1666041c5a989fb167a173433480bb028a0a0455a8b190b3e13fc4d78237046a351c8cf89bb02320122140c257020e02ec0a28b3316962cf42e68b5313f60edc12e8af713ae12ec4d789b10c32185429a425d8bd6396a05dc10716a602ec2dc85eb1c56041c12e91990ad22d12086c205021a095212ec215168902ee271825d167900f601e835b167a0a0436680bb04bb041c892403d874e1c940838b53007a118401b83330d5203fa01ec5ef238604dc1d38b33020e2d4c59e85cd04ba468c751832b0212407c3278a151c6e231c01e425d967a17bc8e18b4b074e2ccc0838b5301fe08c458c84ff168a15a459341079e2a041c055c6c50d961b44401825d01561d4a12ec43710061da2113c1f904a9041e4018b33020e19a457b804b015e254c58c85a514c1041e59e88030b5a2d12063cf5b08d5007608386310ea6002c06386310ea63c5c14583d7078200742c991b0803b18c43a9800b1e2e0f5c00e828b1f4600dc10ec3150989007612486310ea63c5c1eb800b075a45bc37b801d082a432c2948b87014e490c22640c7a2de031c3ed8f170b62087433a87a7065645bc063821d123600da10ec3c10fb63c5c318916d006a255424b8bd52361031e3ed8f170c620f5c7dc85b1053608748b68955092e203439380c6843b19d41d9853105d22fd4667401d8096002c8b7824912aa45b41d68631020e19d47d1801d06621b148f783650f4e0444073820d0b3626642518c1b1fa1007614583ad0cea3e8c19883650f4e090411181f902b600720c9c1a116ed03ce07680f3032508567e1828a82373c0451a4107962618e4319800b009602ba063c0e50b623ee429c83590e1a0a6c7d889c30dde133c2b1879280ef10ec06340318f5626443a3879f0a7e129c08d88e28013002401889f9021644c2018c21d0011004e24f832d1c6a27e43878f0b0216028c22a909500ea256a004cf930e2a01dc0098407001200c45a48af516762c9439186350fbe26c46df861d093d00c638a80770026101c3d589911b7e041c4c48cb3181a262c63b80091aee127c1d786f503161fd40b4803115e62ce41b78b2f0c2a2e9c6f887471792054424a84990426))) (q (q (ReplayFast.packedGroup 6 0x2c9401f8b1f03c605b45948b0d00662b043d789890536253c5548c0d164210ac199840707c60a844cb8cb313c61bd44fc8b1d02e2091c647801920461e642a983790dca2e84152429b981a2c84659803f163e00cc49587df194e092c39084231ed236341a4406d80da086c31783550d160364496428f85ba16bc33241e3807e2c7c3188f1702db1ffc7e08c9b058d050e34f86a30cde133207ec4a30cd21eac2c381eb0e8e264410c821b19a613d409883cb106900fe590803f164e35dc38a8b23165202bc5928f171ad100fe0578b2500662b044f1803f01fa2ca40b6898b132226244c98c331752303449f862911aa2c743138eaf0a8e04ac31f90a5121e1f8c0dd86650b12390c58640fd807e1ada058c5ed01f900fe0578b2501ae1eb44c58c33007e02c43e7403f8f9a2c7406b80af164a1eb44c58c77007d04862c2812081631bdc58e403f807e366202ec401065a0dac4e88366806702c4593803300522ca40f181432206108c02e41e381621192019c32b072a02bc59280b1164e278c58f816d131626246198c0d161a0a3c5948f1700ba00cc2778d690dca108c0a18b230c4e2c7426f8ad70abe100414d81ab03c62092147c0b1164e05b44c58c77163e0cac59086b708ca008c0a18edb013e2c74697916281631abc5948b21051e2c8c5868f17016226246068cb320022c7c174859b0bca045463140c181820b0214dc7cb23ce1192147c4171fc109b61ca832b06f5096e08a8e4a804709b421b802280bb035c0578b25102e2c32011c0af164a2c7412d8b1f00ba2c9c06b87ad131630cc63b802304da1fe439c8b230dee366401f87ce84db02bc5928b1d04b62c7c02e8b2701ae1eb44c48c0d131630cc4f18b29240223541368ac10cae05443b78ca706c6137c56b426d815e2c9406b87ad1312303446a89911752262c61989e31d5e001c3148ad70a8e18fc1b1405d9aee01743b7866280bb02c46bb825b1312303402e8b291aae2c7a103c3910a8d008e011813319320734056c1a1003d008e01187210c62096c58f81e515ae02b459182070ea22c341368d77164d09b60578b2513c6035c3d7898b132226246198007175232cc1f08ac11376140c15785e5022e09b2103c575207e1962056c7390ca5008e33e8023015a081c0fd8d1f051e15b437586531aee1bd456b80af164a2c9c06b8ea906ea0fb48b28ac0851f19f401180ad0402081c14f801903a20e0a12dc029015e2c94594825b08460a3c59380d70f5e26246068f170fc50a3e12d8423015e2c94594867d051e1ebc4c48c0d1966008c89b859b02a21dbc2f087e5097a1c8468b428f815e2c940118385066a094489b837f0b3605443b78a5884b719f401183351c96094408a837b070a0a3c593825b15ae347c151829a851f02bc59291370b3605443b78c8884b70e140578b250f5e262c0038395158100a6057828f08b20b3412d8ad7066611046738b7b08ca00a4547839f21b609044e084c10ada09440c291830cee1804528849280530b3459386270c52096c56b8b7b164600a456083330882339c55480af01ae2c944f18b1d05b71ebc4c58c7d18663abc10c810f0812114c8a2425b859a2c9c0578b2501ae1ebc4c5825b00522b0216cd27b046500a619580af059a2c9c06b828f161a18c459284371036339c08a814300522bf2166c4370ffe1a0a140c4370ffe1d6c0e88280851f10dc147429ba2924422147ce61164104060dd81bf1e8103f60c280fd0201098e134826283270ccc3c8819307d509061cf833309d5017e150829b00be00642918f3f051d0896150829b035600642918f3f051e44420b6c0d706dd051e380812a828705b41ca832b1e162aa416c8aeb028e083412090cb0106033c03a82cd044a039c0a1809e848302bc59280d715520b64575804d028e083416d86290f5e26446208f090a6e020416a820d015e2c9406b87af131631dc4f18b1d045207941768ea917920acc12042ed856a1bdc1764147809a02bc59280d70f5e264c6378989181a2644669898b18660e544f188511992454456b80e70a6e31c40a381150cbe313459487e30fbe404426f8b1c85b302bc59280d70f5e262c619839506560b641b28cc922a20fb425987cf05e2027c37a8b1d013a1bdc293914b16450bc658680af164a035c3d7839510a22b5c31491510a6e262409680b503ca035c0578b2513c608c41288b1f163a1c0c6048669021e04fc264850322760ae216cc12d072a0b6406790cb0966175c31b818485b302bc59280d70f5e2624606839506560b640fc809916520dec2118fea85b30d8404f84af030a04b411482c5164219ec0e284d316f107161ca832b0972119c0f181c50899050e0578b25072a035c02690ed1a6208c44c98b2118de19ec0a18115070212e429686f08387332431b8167830a30fc17a40d781ae059c0578b2515520e34277816d815e2c9458e832b151e278c8f3810922fa0ee47c68ad7219607e429b809916523c5c3d5898b1312264c6198c0d127e18a41c88e8f0dca0be20b3c4ef02da2bac06b8257015e2c944f1832b03862c8c3d5898b132230cc6df816715ae028c314896f0a6e073c4588b1d0b0e1bdc7ab8d0705b20c120e1c1c301ae2c740b68aeb015e2c943d5898b18ee0e141958b210f862c7c3348cfd1866095c19e89e3025a407c1c783ed1186) (ReplayFast.packedGroup 6 0xa2465389af135a26cc4a6823d119224fc5058665035a06bc1e785e5205e3e9a09bc03500720f044cd89a5181a24fc3f190050c4e0bea06ec4ef0079031e01a84e30002031c311803d0bea080a063c001018e00d427185f51be9031e000803509c61ea406381130bea3502063c001018e07dc01e40c7858e00d427180e1160a2a2c4ed800100720f0414580c7135e26b44d889b311f230cc6df893f07c2007457d85f50cca30540eb8aa5009a40cc7a18288818f0a2c000803509c600742fa87e3182a1422000c001027a031c27d81e28003031c0058001027a00d42718039078200f43118abd1d0a3ffc2c085c5160619d453a40c7809604f41d080c702da00f2063c4ef000304f448d813d143a000428887a90072492c0898037809604da000c001070a00d409e858702be0cdc7c98809030e307c011803702da002c78b81450cca07540b28423018e029412991af01ba0e020b2c035030e161c7c98385183e0cdc011800b028a1994039880900720f043f289ad136223246df8d090dea2b1c3ec8321070e0fb41e681650559031e063846e828b01cc49b8c0d1bbe2b1c1c38f4e800300e43d481451f2601cc0ec80370bde0004563416d869e10dc0b689e10d5a0a02000c03907820c843d48001066e008c2de803503f22a440f1804d17fe1bd46848975116e3e2c01a8d0912ea23e42c386190c2a17f474841f9866e008c7c9803500720f0410c8b13152a078c5ff86f51a1225d40fc83ef200507e6026858712ea25ec44d88f9127e09bc81983010ac100de01c81f9006e09920fcc21d1f262aba0ecd0ad02bf00e43d48145807a00dc17f413d828a04f472e804b03c504f60a2804b02be0cdc01e800b006a007409e8abf158a1954564413d80960cdc01e800b051600d401c83c10642097c1f9893912e626b468086e50fc63a3c20e814b200a161c32a864b13d62cac14486f710fe189c33284df0562076c4d08651116e04f41ab415f828a0cdc01e804b001600e41e0815f23ee2b1c12f89ac82bf051419b815b803a00f20a2c7a9028a044c40181371f26191a0a2c1370e2a3e4c5638073004618d401c83c11c3a1cfc0af40ab83b200f201ac03501562b9c311803d066e184c01140ab828a0e8405590b2828b00d40a2815b03c506f61d0837d213e360a0adc15b028b06f43688e5d069e05120dec6c5037a056c1958bf100c2092c71b41bd8742415c01e862315f6002c01c83c1157a047c003824b0b6a26b44388826828b00f43118778813718f42554035813617ac8568035026f087401140358bd60e8401c83c104ba28249368bf9023e0cac3e28ea3006a07f422c8839016a07e42288d0a8137026c4048f72813704dc0de800b01360e841ad86c7028a12120dec803086e0b4a04dc137013600e41e0803b062e2aea04dc0390782026c230811e826f06f404d8137001620342dc41bd862a00f401c83c1060a1acc0de82e3023e0c6610a82c6862b3974182c03d0f5216e417fc11305bb012c16342d3802e2bc214fd1c505b9087630b803c8417012c011417b8f4605ea0fec32b142a176482c41e380720b4a086c63d0d31039608a877680730a7c0f18569074208740f18333053e16c43d380390bd628243ac8081085603fc866810c8073078c199829f0b621e9c07281fd0cf219dc0c0820b087a3c3c01c420b866646bc21741fd843a078c199829f0b621e9c072899f03fa108c50782050cfe3c04392831911d107f60f1820b007a012c596801d013a0ccc14f85b10f4e199c0058c53211225241f6868b0d12083424a8d0b0bae44a47ea81fc843b10ac8e883a503c60ccc905878706fa10bc48f821d0fa5078e16381e285e319f418a42ed86c647da166c2011cce0fac8a48405003d0b1e30b8022853f42e41eb846483c742e401e417187822b82089c00b16a1035e0958d3c817f19f408940af8f321a14075403f8a7e129a019c7d707da4502014c3250571008e5908033158205c459380af164a035c01f8b1f00521ebc4c5800715ae26246068c3313c6078c5948629017e0a7c01187cf07f2073c4b68225058e10b423142258c7e25e43ef402382e200cc5608b27015e2c9406b87af131630cc0118eaf1639008e0198ac102e22c9c0578b2501ae00fc58f80290f5e262c0038ad703c62ca433a80bf16461cdc37a86eb1312303423280230dda089414f862913c6073c46c82c70852118a163c033158205c459380af164a035c01f8b1f00521ebc4c5800715ae078c5948989181a3c5c372429f82e2189c59340bf9e2e05c45938033158202bc59280d7007e2c7c3d7898b18661f1c3148b29000e2b5c4c9893f131230344c88c4113c61f7c37280bf214a3f6c332886d129e04fc3b38aa9106e14747c48b1d05b6014205fc0af02e22c9c59280d70f5e00cc560898b18661f1c31489e3017e0a6e313812a83c710c473040bf82e22c9c0578b2501ae1ebc4c48c0d16523c3405f417182e200a601f8b1f0052194a0b8c1e3007e2c7c0578b2500662b040b68b29161a05c41c48aa9007e2c7c4a780af164a0a6c64e4171961a00fc58f816d1652078c0578b2500662b043d78989181a32cc0b8879d0642329c3728ba118b2157a0b8c0af164a00fc58f87af13123034586816d1652078c59086750536101c2158333132e0f8c099805f02e2337c3754171815e)) (q (ReplayFast.packedGroup 6 0xb9a11cc7230f56302c7b58d69132216842ce85a30ab618fc5d4823886d70b1c37541fd82f2008a0acc6210c721eac2c39005063a26444c481fd1b7e32cc0ac8f41035e16bc44882e686b716946ef86e5174240ac6618608869f0cf41c4801486870d0c1c58a9d152648e454b4343820e0e2c54643378f1e0f920d3c1a709c90cd61258348803f008400f844e865f0e1c06f43198972427218bc1f9240e008a18acfb31c3235bc16943118bda31aa184c6790cee0cac1cc9183219e05ea182cb19026e2e2c5844239899a23bc47982c1047209a2180d18d158d0bfe10580ad1aee2b1a179c33d0716079c0038a9a85df19e41288b6483db32ec6a4859e80d307b4184406580d20192001c32300050b8e3cd8aa2852710ac1494037817e00da00fc5fb003d00862fd802085ab17ec32940238c1e008a169c60b004506060c0802282ef05dc01142cd8a56008a0b9c173004505e60bc802282ff05fc01142c98a4a008a163c52f00450af62908022856314c401142ad8a52008a12cc5b7004509562d880228403312c886845b08621dec199838307d608041778255132e005c01e406580ca0962153c519026d000e001851e852b3ea424d4293873e0af2145c62709bd0a1e2fd8464810f1b040434283873e20a213ac9a7026d09be081831084d7183409b40f3805603ca132c103065d046623a8550800b001408c425f805e142a12ec4331c01090625c8240829f17b40a742538d8209aa10ec6c907b108561ca844c84130e5c20642058e821ee2101c67517e9017e151805e83fb245c0ad41e783ce05c200ac01502bd078e3a181e283f71eac18e898b1312264c31486271866303449f87c70dca429417c41f98c0e008a0fbc611004507a63d584c7131232cc3828c950e5a1cbc14141e38d8603dc640848f0f460c420eccb4b1f8e04da0ebc37b072a0e7408f40018002178a0e4c0010fd1014e0008052837b000422e41b980020b220d9c001052906b60008e14834300048dd4193800245720c3c00114e105b60008fdc82cb00042f9415f80022aca0adc00113ed052e00085f6828b00045a4413d8002203a09bc001169d049e0008af4823b00042fc410780022c5a071c001160d03860008aca81bf000454c40dd80022cea06dc0010da503560008b30818f000436d40ad8c2e2b32039c4c900e626ea055c1b30d6901f622c90dc80e70474399404b8002012c7898b4e807b1104199804b007a0294039838301b60bbc12983e307d6038c0d0802080e700f402580a90882064c17980aa807b00f40398d7d1e0a07442b240738666012c220803d00fa0b344e08c570666012c220803d00fa0b344e0838500e608243d380ad03f6045401181c916ee465403f819f218e11e40638b970c6216ec00587ad02a226246598f1a818f1d148d9800b1c3a2abc5968c8f158d02b6220833300960b34413407d885e01f41b8403d8ef60ccc22083830096008c01e82930f4e081421782550cee03545bd91b31f1a002c30b860c807b0004199844106fa0e141c182310096008c0568255040200f41f581cd172e1c845a18e1d0f5a26445d4869f0187185c59e40ad8882392c0c2804b00462d1430d8b02815711645cb407d885e0a9c03e8b7680e7452401ec3e3015a0faa01cc33b020d00de376805f0dd500d685d8b18804b0004273401d80022d3c58c8f51193e1782005cb430003002c011821d0f060002005c0250b620004195801d0f4e002c063802500020eb448f8a18803b0004012800b08c206e2005c025003a008c2d8800a803b007430b80aa80170074063804b066e00f401a84e300162c4459c800100722cac37b89351d061c8432b8073006e13447108eab0db101ce0128001075a02047d880c306620a1a01bc025000245d401c8f7907910076063803509c61a4c06e82570dae00d401b80010fda00f400e858d0d26002c06e8257018e195403989af063247da039c035006e131c00087ed007a00742c6800b01ba095c34980c7047a3c740f4821500e500de00087ed007a00742c6800b01ba00d401b804d018e00e41e08b1513be1c8c2c387df0c9226bc4d889b311f236fc49f857b11720f7201bc0c7000200941d6803510c600dc00580df0caa3d3c3e240df818e00d427180dd04ae1a4c36b40dd8d26000401280dd006e037c7a782030279037e06e80370016031c43186550069037606f80dd01c2012c01185a5154d038601a80dd018e2ac42c389cb01be1e64096800b024e1c8c3ef8699135e26c44d98d471b7e24fc34f81370ee240a401e82d507b9037606f812d0d2603740a2802501ba002c06380350b4a008c48f865502950376025802301c2037206fc12d0002009406f815b100616345538099065610dc13a83c30379056e06f812d0d26051609b813d818e1072093c15b066e3c5a06fc12d00020eb401a84c7006e002c06f8423065641841be8231022a179c11e89af026e00f400e803510d2049a09bc1f70001049e0638444806f00dc070c6af0001037e65e8034818f031c38a803d0002164c4068e2f004a085417140dd8b4a1812063c0230e2a0872012c001004a1c542c98488804b00043c187a9004a13e40894025807a188c57d801d006a138c063802515fe1bdc07089db000200e41e08e8300e61cac39480dd01be2a941dd81370f9e0f8431381271146) (ReplayFast.packedGroup 6 0x3bda053c0a7165a029c064811f15b205464cb8fd502e903260538a911586367c4c48c0d01a2032459540d1873a253c0f940a782a203448a7825b05f60e7406883cd0f5606144c48c0d02e6108c6738335020616d4780811d014e02943ae82cf2342173a12dc0d10f5a2624606825b22be47da12dc15101a21eb44c48c0d02e6108c659898b19ce16d4563811d04b60c52068c15101a20e1400a81f305f70d0c56282c38fde35a20f9c24b0cea0e8c05a87ab023a06144c48b93226e30340b98423066a3c0405280950e4236d421d40d182a21eb44c889891752303465981731e1a034408f8aa1150e0a7c0f9922f058635a214fcf0d02e648b456a86e50abe429409a831d04aa0fc456840d18f5a26246068173084605442de82fb0012138c12b87ad131230344c88ba904f203445499239151903463d68989181a3ba47868e8f05120c344c58c7718fa00ac65989911b7e034463d87ef046e45b4672829e81a3239463b8c7d00561f743918a6516220c84672850f01a211dc01f40d198ee1a241bc879901d24024068444d84aa12bc1588447862e175a222cc0d1dd23c3474782891b6a18d43918a9308862c4217dc39d0746339c19a811d02063c0405280950e420f1c21d40958f4a19d404a42799e1a09e456d8ca91ad20b84161c63f0abd09e62118ce7066a48b40818f010dca06ac2af424f8f5a26246068ee913222ea44c58c77238a19a46088ca916d60bec21382790df217220a8c9971faa248c0ba8151002a3a1c1614151932e3f540ba89230f5a26446df82c30f5a26246598c0d02a22abc6ee8667158e093c64742c38856101c1ce894f08ce473c17e8e97093d05d64cb842b080e04cc0c29277075e175c00484af02e907ae2c3823683072bc458181eb0f320afa0bbc3b504ae101c096825502e61f5c211828f1c9205dc57885ed0b9e060c257833b0585045e4fc849e81a3045c0684443996618642d290bb0a1e13c408b800504c20de2220c79b0262323a02ec32d16da3a54110805c887f08647b3853f1ca110f60f88238805f2b6456f8ab915b61c8c0174323856207da0fec40703fa0ebc191825883fb101c3eb83af03fa0ac416386e306761e3c5ab43eb84aa0faa1bcc3790d1110ee12a85cf07ce174a00aca85002910a621485c6885f128c15f84298b0603b422944118c862e8485f86e50846157c673803a87d30e74125911b19ce097410b84b909820f021a9c0b3043a446c4f88352815f03cc0578354827319a43d78989181a262c46a881f1ed60f4c152412f981a1b946598c170b3a2e8425489b511c21884152855f06520c9c060824d0a8a04e4097866487431c4c1d0841107d100be07e87ab13222ea46548989181a19a431f863d0fc208e417083210abd00b67ac8db4805700bc015802d2116273a212cc4513bd107e33b84da83e707cc56d43a38cea1b241d141c1854a0a24095850f094a3662066c3df054a033448181c084772e842af41f183e208ea20dc49d0ba9105633580f2881b31dc60b88e110262f2a205c7a506ea040a060ccb30b3a282c7a082bf09e203020b1c9f913920f940b1817521f617fa1d0c9f907410c8e0bc848c80530c8c0144095812a0b3a202c4bd04962e32201c21311790fde29680b887e32e4c08183eb856202e20b5c00d08f605aa1f4c17907c9025633180950f4d0f9e268831687c319ec29386ea87bb0ab401183ad875a05fc1ac425b968e2c4c3218ddf19e63a242d286e5165a2bc466184bf140e001454a415184aa06140a88b47217e190c679842304b60bb21ebc255062a0f5c2e9431584aa0c542e943d9980a1a421afc4b706bd0c5612a8317062a173a0e4c11d0392174c2438f3487af0ab418b43cf855a008a0aac4b302a907d60c281f5079b090c05a43cb837e365a1e4c25101690f1e31a8c7a87870c843d6884913120fc4606850f1d1e3ba47868288849f0cf437a849f229d01fe040807f075e27e433a84070311067e41583110f4a1064058839f06fa0dfc22884b904a238d45da858b0ead05ce449825502e620ac3f18ca70c6207e41568b12817312bc05c417780462e141f341738fc6224c12a86310c7207e41698173162609541d7819f078505ce3eb825505a607e458983af0e220b1c15886df02e6067c0bb81830032175c27b8507235a093c35d43c389a2175a1e0c2c703f109fe13e827f0d9e01621ddc3311872027a0bec7a30cfa19ec0be43b7855a1bc21d9c2590b2e06021d8c40106d6009c3c7801902fe21e21d6c17905a2371c0c0439996aa1baa168c2b10cf61baa0c4c36b055a3f9401181f9039a06220e5c1cd02e6072c0fc82d107310e9e312862107fe08444684039804e19d405f86eb058e0ac4156878f0032433401c43a58e560ec21b5c6750e960daa1d0c6eb07330ab40414383939e2b3437b82b284074634005418980320624101434b98ee305c1a58fd086f715f43948d730c950d1e33487231ef906a663b8c33068d03e60bc848d0352096407c83758562008a159c587131a1eac2f8872b131618a43138c330a020acc3e743738b0e2b3409e87ab0be2262c17e8c331c9e11c2147c4230f56264c49f8989181a26446df8587046e21b40ea81950362119c17e85f10ee21bec37c872b051d08de31f863d0fba1dc48148ec5046e01a21b8c2ad03f10dbe7868e8f1dd2)))) (q (q (q (ReplayFast.packedGroup 6 0x105c05c86dd025a004c0b7820d2262039c195818309c6048c03a805d0f562c0c56e8b13131218e42398c0d196635a43728e8f033902e60098b2d00260404006816f041a004c19580fd00ea017456e913101ce0e5420b87ab13de2a545898aaf1316262431c837718ee303466b8af11e1a1b947478423061a0a248d781d706fa110c87582510c06250412c81c5059a02e207ec00d02de088c009913101fa040659b9239162503f68818c970142092c21189f119a228d2009c00d02de105c0a68013152203f45558067071a2cac8b78dd481fb00340a6801302de44c411180211399013e02780b5897213aa009c00d072a05bc89884170026019c3d58989181a46b4211807f01fa241c05a40fd80ea0cac1ae8603133e0c0c1c0407f882e042c1d74067872a0cac02784b9038a46bc875404f8cea01d42a4835f06b9004e00983bd001a44c4073839502de088c01087ab1316262463b8c17181a32cc6668ee91d1e3c3414682a5078a111412c804f04420b4c3188d6916222c042ce80c1136a171c23a902a809f105c004844d0775004e006816f041a0cac20b801300ea01743d58989181a32cc027800d065605bc03a805d150e0e545c9829f15a6184c1e4825880bb10ac5ab401382de0834898841704460084009804f95b600b667a8ede802710ac009805c8043440c64b8435023500360068b2d001a00b4010811f009e04b43d58989181a242c3d58989181a26446df82570846339c2da8af10b0e08dc18e819506dd0086006802d00ce453c010804fa39e1eac4c48c0d009d00861cf8407132e0ccc14990db01fe38cc0f08251230619dc01082591bb9019e006802f15ba00348e7802d0f5636d44c58991131231dc5d48c0d196633340bb8b37112e32a408a8e5e809f457c3ef402f929e2b72006c02d073e003403f8ad9023e00bc4e68aff025a0e8c5878aed0f5632340ac402fa2de2c3c6b48b2b13060212006c02d001a00bc08f804f04ae04b43d5898b1312264c63b8c0d196624fc6668ee91d1e3c3403381010c7245b425a87ef064203f411c41019ad22c440ac819c80cf2af44c48c0d1e1a3ba4747828d078a0a244568991175236fc4c58f59160217043ef8cbb05be11f47a3404f84ae0e7c096867507461eac4c889891326334c6068cb3127e3ba47478f0d051220cc027806701e232e408840f184961f8c3ef84230e420cd435e8115097a3d046d18ae880cf2bec573863910da40141b7402f801a00b403f89d315a6019c56d802f1ad1019e56987ab131230347868993127e32cc0968693245a2b5466b86e502b204040ce400d805a01fc09687ab1312303478681730846019c08f8ee91d1e021400484e30bda053c00680eb87ae029e41583ae801b1eac4c48cb3181a36d431a8723162242ec1ad800d04990216673824b066a1e94081868722120b3c241912880cf00b43d58989181a05cc03f8f0d132624fc659898b18fa0e7c3e589d3157248b456a8d690dca2b6c2af8067214a2e841a78da91fb61e643ce801b1a3101fe1de842b132e0ccc0fe8b571b6a18d416a82a100be1eac390872b0e521c8c66b89891326157c6068cb3127e06ac85281bb00320c7433290bb15d215e458884d70aed019e33a806704aa01fc89b8b930cc620ac158840b03f244ac0e58c010a19019e2d290831d12104439084bd059d00b6053802d15222b0c57f861300ce2b640fe8b2c80cf367c4c48c0d13ce3ba474783211e1a09e2016c0a70f5600b4033811f16062b1c4c58c7d18ee005401587cb07aa2abc1238d3504321e6c70583a680cf00b4033924f158d019e05387ab131230340168085132236fc8e780eb23ee262c63b8ccd01e2019c56340eb873a101c21589971246119c17e88a8810b253c56e8ac7249e019e3d58989181a3a3c7868ee9131631f463b802b16060b8c54a402d814e1eac4c58c7d18ee019c00a811f005603ac203842b132e0ccc0998e9516ae0214150805f022e184c016411782fe05e40c08259003227e4041867b0dd615d41b840eb802a36a47ff8aa1150e2ae42208d4a810b265c07586130c6a021454540eb82f2045a042c42b066626246068f0d0cea32cc3ef87e30dca1c842af83a1026a0212033c0a70f56262412d818f09c6262c63b8c17181a07cc666825713222ea4786806703ce3ba4747828d0a3a03ac0f8838b06422a4c334823883e32b14656823903e232a2075ca8b07162af2033c0a70f5626246068f0d04b6063c271898b18ee305c0f98ccd04ae31f4075863f01e23ba4146851d049e019c190813905c62a4a033ca65158a32b421e806685c70c8413cce8d07de0c4a127ca8b157a2c04672824e81e300bc56940eb8f5626246068f0d131631dc60b81f313222ea463e87df0fc635a45328f5904f20c34549832101e2207c1e980eb05c63daa0c7c7ab131631dc60b8989181a07cc66687ab131631dc60b8989181a07cc17d86390c7e48b43f7916d15f62a340c78ee9071604e217dc7ab131631dc60b8989181a07cc3ef8d6905f629941c58a9285f71eac4c58c77182e262460681f313222ea43ef87e31ad229947ac827915262bbc07883c320b9096e0fe861310e507ce1ce83a3129e032431c87ef245a044457d8a8d01e241744ef838b078503261ce83cd074619d44a7824b0fbe1f8c39084230d7a339c19a8f231e72) (ReplayFast.packedGroup 6 0x26445d4898b18fa31dc4fd8b53167a19a440f8bd7018204e447090af0c7e42941e88fdb0c4a043a002c0b9000a46345bd8033002d001605c87af131630cc63e80d1000a3abc07580af8cda02ba075c00921624972072c7370071001606886930172138c0048b530f5e26246598c0d13163d444bb8b1914ba0c143728a0711c211cc5d0847f000a0672057c66b0c5602ba069c009129e2b8a068c0b90ec2030600487af1316305c212879d0f36264c49f8989014e2d4c7a88b1919ae11cc09740b980121efa058c79d067e0d0460e40a798ee305c619881f11c23abc316832504be0d142e340a590e60d3a04ac64d19ae06ec72140858b4e16a403fc06f021e23ac15784a7080501e63d58991175226246068bd716d6262c6198eaf196631f47b58a0717420c941ef85470bce0bac1268219071201e2038c00905fe0c8401e8ad880d746345a2406782f2019663a83ac8093019403386690f5618b44c58c77199a0124503859d0b562ba2033cb1113d62bbc2ce84a30f5618b415f898b0c5603b4619840d08a6074a032c00912ee2bdc2e18b3d0cd210344c5802480ab1ec44c5881f00931eac4c58c331d5e31dc31685db021e0f447b5832504be0efc45e40339862001c56e402d801231f463b8b3315ee170c40f8009156a47ec2df8f67179643447f78543057603ca00bc0091689003618d86c31139002638a800d001235dc0054009801a002c00681130012005c0b7820d082e03540a2805501ba1c8c08384170c721372004c00d0016003400b8193066603540fe802d018e002433a861301c63b6c122402d801a005c0c981fd080e10ac09983331d2a184c07180b102a1005e38a800d002e00b40894017801a002c019800d028a005c06e872301aa056c12b8009000201243ef89af136225346a38dbf214208c403386f513f21e7c0c5866900ca0e6c344406783fa11340818e351c6e1f5a024c00d0066035400b800909c6051406e87230cd2041c2d2859f09fe07b44d789ad136208c426584c9129a23746df8f9b11c2041c2d28001073a0c7c02480e1082e3c2c1d74049863e16f40ad8321002200a40b8820d120a101c21582f102c61f5a019c00d0016003408380e30b3a051400b80dd0e460354334815b0002184c6e781fd099205c43ef8347135e26c41948327129a351c6df82b90c4242840328625027d002600680dd020e0514093800901c600045e84017801a002c016800d0226253c0838017006601ac04287a504aa108c072911a80670e741d18675129e092c02c83cd0172061489b8b9305d2054c01981151e0201240528721012900ce4a78b89014e1aac04a4017873a0e8c33a800d005a044c4a7817100020354083815b028a038c0d9859d0066305c2e380e7226203841908016806723dc49089ad01e1005e63b8c1711c218843128428801b00343578033001a1ffc00b84370fe626f42b28d9a806735dc0064017801a1ffc21b80170416184c581800d1b361ffc21b87f30aea3f0400c8033002e0bfc1a78233039a080472581c717fe06140ff871b0faa153c1f69051228100ce006802d9b361ffc21b87f3005a35dc39d402d873a366c125828080270eac0f0810502c100360098417001a05bc5a38033005a01561ca832b009e019a019c4170065014e1628549038900ce069802d8fae1bd40294013801a2d1c00680331616004c797861303f9004e0068b4d166a00cc585802d073e2b3c30981fd025201c457c80550746014c37a81fd073e1f443eb8451002619ec33e91830f2d01c63d5898b18ee27fc312807e806700345a3802d001a00cc12a81fd1e5e01ac038800880d702145c984350866108404a4033801a00b43d5898919662c6c16a8765217612f408a803321b63cba019c0a70012053c0cf83ae805b00345a3800d159e2a746cf898b00662c2c3098c7d07162d3459a89ff03fa2b947978ce5073a04c401683a300a500ce0068b47001a2b3c54e838b166a2d340a88f2f025201ac12a80b907e2014c37a87d7006612cc41540b9823a10ea035cacf153a367c4c48cb313222ea44c58c7d18ee0e2c4ff86151636169409a8765217612f408a80a7167e19a48578bdf099201aa053d11b059e0cd421a842080ff16ac7b58621085d01c60a78311014d00b6585898b18ee2cd44ff82a915f216ac185401b84920492009c82b0832117c1db82ad122a1dd413e400d801a004c00d814d1681006e0068013073e06f459789f30f962b240168ab12496047c1a78219080e0a4c3d68249162a07544c58989132631f46068cb3127e1b943f18fdb190e157c00d8ba10f323472016c00d005a2d0202ec6c902b900b60068013073e06f45978249162a09dc0168b390cd23dac8c985a50012053c0fe80ea805b0e7c1d18124804311cc060830c802700345a0800d002605bc0108395037a44c420b8b2f00ce2ce43348f6b00fe464a010c01302de088c20b800d041a44c45978021005a2ce2009c00d0026492c4cb8fd5168207f40ba830e802700345a0800d073a06f454b8ac9165e2c540098b390cd23dac8c9859b001a2ce46cf899117522cbc334919f131631f463b838b215e2624606800902e601744158071096600ca02ec5a90b4a07f456f87d719ca0c3437a829480270e740068a971b3e262c60b8b2f074603445798855160900360098b2d001a)) (q (ReplayFast.packedGroup 6 0x31044c58c7d161e45bc3728307009a140c2d4820f0ab203d472a813b190e3c24245404d996630345d08c591d3100e637a80e50139000e004800f00921a4c00285bd00062d2c4f990f915621eb410c898b132226244c98c7718663104606893f1d5e189c3148fd71682043c0e7813f12ce22c447382251caa0a2431e87df0e4200e437a804d1ca1019617b8e508007047c00780490d2600142de87af131626444c4899318ee30cc63e8c41181a24fc0328eaf00061f3c0cd80ad0056189c08781cf0162259c4588aa7043239547eb8225009b013417c40b18f5e262c61987cf03363abc4c48cb3181a31f463b810f027e18e4505802901621a2c06c835481633a9465382e50426140c5d0842c815b1ebc4c58c330f9e066c7578c7d18ee00ac0568aa7043241dc2fe8e50815b1ebc4c58c330f9e3abc4c48cb3181a31dc05686890f32189c6538ea517420b9421640ad833614fc09f863911ce098401f40038f5e262c6198eaf131230344c88c4118fa31dc34980050b7a1bd404e87010e6e00e45508bfd0c52073c09f88951162239c001406580121ebc4c48cb3181a047c007869316323d443ef86e500ca09ac3cc8ba118b2098a032c0090e420192052c0090f5e262460687df0e422ad4659898b18ee1a4c00285bd014a09ac21f87990cd6238c476902a814b0024032cae30dea00e45a2400f8f5e0194024898b000e003c00680a6813732cc60685a50c86377c62c8ba10dca098a03fc16b06b50196007800916961f0c5a24037801a2d2a007c00f0012009e30b8b32801f0024007861716a5003e30b8009001e012455a91fb04d61eb41ec879b168a262c12380bd0a7e002455a802700121eb44c88c41156a001415583ef016e08bc571823105e21ef2013c009032e27ec0e788d31a020ffa007c0490d261eb44c5898918ee31f4606802b004e187c3818701000e073c46c896d0c6a224c1128c5e800708647eb830704ce08fc00780030cda3c2411a4027801247ec55a87ad131631dc63e802b1322310437a854300ca047c57183c70e422d142798675017e00dc01382b50dd6444413385230a4e08c400c804505ad01960cc90d280932b3c56180490f5a262c4c48c33181a01940048acd139e253c55c8ee901363c3414587e280cb002456689cf1586012430b86f70f5a262c61987cf03360fb43b0813d023e38ec3138333085644341f183fd02fe05e404782ab158e108404183190cea00e4099805f0a9e0eca024cac900ca0036024800c80cb00243d6898b18662b245668e3b066610ac03f87cf0c2e0fb41f2817900ca2b1a03fc009159a1bd404e8737015a00e2016ccb3181a169485f8ddf174242141728262800b0024002807e804b002409b86f71b121f3c0b883ed0182002a002c009000a00b40128b0905ba1de2012c009004a49c2048c4fd02850096311802480ab186c10540258012001405c802d1696009459e898b0cd231dc8e2805512ee189450388e1064a097c05840558c26082c05d402d80121a4c0168abd16120344004802d16122bfc55e8005160a1bdc3d68617131630cc00387cf248e0fb40608b02805b00b40049270805b002405c8055005a0d3c4a78091248d01560048005017200944c5802d069e034c190805512ee2384333821c805b184c10580b9014a00b2068c38901224392060d27704b204cc151835f208502ee00487ad131631dc6668989181a26445d48c7d0b9a2d2c5a98b3d0fc20a743ef91c517ae06fc2ad81c11c8e157a02ac0090f56262c57b85c3169625dc1a582bf081a281c37c86fb082900b600480050f5a262c63b8c7d005626246598c0d182e015457b85c316962d4c01689771632034c2e3840d08e62e8477480ed017502be1c2834f0716087412583a30cf219dc1328a94814b1ebc4c480550149029e4a78ade814b00246598c0d16a625dc58c8473168a19d410e9157066610ac93b841104b2094409982cb05e101fe09b80518c46038a006c39d0019001600280338066038a024c39d00a100ce0048623026d00160048033157a2c243d5898b000e2b4c052803315fe0014573876116064634585800916122af43d5898b18663abc31489db0c4e04ac4b488af027e001c5698993127e26246068991188231f463b8873154a292472a8fd721a2013417c8029044a0d443e68d5a8067029c0198385000a02e41a78049001b003402c824b03c610d43434033801249c405c8033017201fc02ac7af131631f46198eaf015e31dc0158054815f1e6c057407f800a1ebc4c580b9005a1f0c00b40058012001403f8abd16120d3c439809115a501fe03f80a78012188c599407f800a0e1405c834f07161b3c18d807f231a201421b8a110f0e41ac6968a9480ff00141c280b9069e0144311800916a62cf433487ab131626444c48f5112ee2c645d48c0d196611cc66b8f4717ae08ea028c21d0cee09ba002c00515fe138c3b08b03231a2c2c0048b09157a1ebc4c58c330c52189c4ed8eaf025622bc09f851d106e043c0038ad3132624fc4c48c0d13222ea46208c7d10e62a945248fd71caa0c1c02882670812114c03f800f047e23542a3863f09150016004927101720014019c7610066082c8c6861b002d00ce3d7898b186631f40198eaf014e2fec0578054814f1ebc4c5879b0f3a029a019c0090f5e264c49f8989181a) (ReplayFast.packedGroup 6 0xa63818146802300240088b3305ba00445618003165600a45978b3520f200246088b330f5a262460687df037e262c61987c713222ea46df89e711aa3a9431481211d3204fc76282e1078a0242014c011005246340018e1d00e2082c0658b0e8063095401b4029801200445998b35158600148b787af131626245968007181a2b643f18363084600760c2861700da019c86683e506ea0cea008c0090006007410580c3001200a401d8b4b00061eb44c58c77199a26246598669003a0bfc10580050b7a0a1485d8765109a16945f0811509922384503803106421be457180110ef647ea01dc2dd003900a6004801d231a082c30b8b44803b002400180050b7a00740498e0f0f5a262c4c48c77186630346668029167a2ce43138eaf0c521bdc8b682850dca02c40138799010900a60048003003a024c00285bd1c1e00a48618f5118f500a600480930f5a26246068991175219a44c58c77199a30cc9008eaf0c5207bc1428079012a021200ec003003a00ec33487ad131631dc6198ccd005601a4003806b15ca18a43138b1b168e073c4b6813f0f5a262465989911752262c33487610052166c2d28036805323845ef8073005101ae3d6898b000e19a463b8c330056000c6668989181a26445d4800524022dac31481ef0c7e42943f181bb00d501b638583dc80d7264c49f87610cca185c06b82551c862c4c01b8ad480d3007401d87ad131631dc0018ccd132624fc4c48c0d13222ea43b0804d159d0196033910c809b19a45b5920118ee30cc01587ef157e18a40f7804980de429404a90c0807700740018b3f000a16f40018ac513d645b458887af131626246198c0d0c52189c75786e5004e1e743d7898b18fa18a46198eaf0c4e043c281821306a21e6404287cd0161009e6598c0d1742369a00ec00900062b3459e800916a61eb44c88ba9131230345eb8cb313161d8458c8ca7168a00742cd85a50b4e16a40138ae3006f019c017c3cf2221009e00487ad13222ea44c48c0d17ae19a45b5898b18fa31dc4fd8e8f061a0b041098edf0d1a1504013401d8cd22384503832500122d4c4fd8b19003a2e841ef402b8e061f3c15b868a804f00244fd8269051a259401490af0e0d003e3ce832917420f7c13482a51d122424160851b0901000e004800f0006009c105400f8006082c30b8003001e005c3d68989196600241058b19080a1d92007c009001e1eb44c58c7718fa00ac4c48cb300060bfc10580050b7a2ad45a286750e9200bc1358f670f3200244c48cb30ec21a4c58c8765067214fc25e81190d6a138c063402f80120bfc5a291fb04161bd44dc85170012237463b8b190b4a18cc3b28a070bfe1864804850f08a6232c157400f801e0b74001400f8012000c0358b4a8007000c00780090ec2024a007c00300920014026800f0076095c017806513ce1eb44c58991131230cc0038dbf181a1f1c3148ad91e1a02945768587140a00dc68386270a0101960248003001e00ec01782570dee1eb44c58991131231dc61980071b7e30340b480650566253c56840658dee1f3c1fd87c70cea095c3648627039e22c40348a210ed900be3d6898b000e00ba01dc00f009a000c024800500761eb44c589911312264c6198dbf181a24fc3e3807f00ca2aac56c86291e1a029457685871e86189c0368e98806f1bd437e8036814b1eb44c48c0d131630cc1f5833b22de1b943f18363084606041f283ed0f9e189c37a80379d3206ac01b40658092000c00787ad131630cc3e38c77000a16f437b86271f521f3c1fd813f0256239c05280650566263416d83a50c7e07ea052c0050b7a138c056407f80120124001800f0f5a262c61987c718ee1d8400285bd236605a43148627027e239c59687ad13123034786898b186618a43e38993127e26446208c77155e08647eb8e5116fe01b62c3863f1bcd003e0048005009a000c3b080490b7a2ccc00b807f04ae003c57b89d7163200243d68989181a3c344c9893f196626446df898b18fa31dc4fd8639200a21b43728a0b214a025c144828d1162143c014877300da01a2007c0090cea3d440078c7a80ff00240018b330f5a2624606804d131631dc4c9893f132236fc3b08005009216f455a807f15ee275c7a18b1900123c344fd8639200a21b4852822b051224c428788b30c5d01fe0048b190012013459984e3023e012431c80a4809b185c00480030f5a0f1c2258635131626444c487210e56334c6068cb3168a013403f8af7063a186485282e7025a032203fc6750985013600488dd0c6a1d84349811f156a01fc57b89d7063a186485282e7009a0d3203fc0090d26138c58c88930c6a169403f8764809b169432190bf079606da007c7210985000e0048049001e000c5a98b4d009a2be43d5898b132231dc6198007188218a457285d100122d4c59a8eaf13fe2d3455b8b47043241dc0e788b11caa029c8bb404d80062d3427185d10012000c4ff8b35169a2d4c0078049000a16f455b8f2f04321eb44c58c7718663abc3149077027e239c01c8e50806f0dac1fa40038006012401b800d009900de00480370005029e072870b18ea43340f080f8809b1ebc4c58007014d000e002800f0092000c555811f15b200245998b2f007216f43d6898b0c4e18a461987cf07f2279c1088861039e22c408787ad132624fc4c48c0d1322))) (q (q (ReplayFast.packedGroup 6 0xe4409d4003867a000600180b705ba000c05b800d028a035437b802500121a4c1c280e102260004002801d02be061c4a783cd02e2001c01b8973024e002c02c8d091a0e19d439082fd008609f2002c0030002041c08980b7001a051406a86f7004a00241c280e1025a0014093800b06f63a0c33a87210e56004406381930d6a10ac62582411a3e13648c1401182b602dc12b824b07263da425e8030800b000c002802500120e1402e819301fe312c120800b04a206141fb91828013000c05b82dd000600340654003801202c40168011015a0e2c0014011805a00340048091016202ec096801100f21eac4c58989132631f4659893f002a082c21b80730c6642ec4368615200a04540d785af21b601a419a8132802b00240068091002201e43d58993127e262460689911b7e03c409680931e1a281403980d1200a329c43681b105cd004600480b1005a02bc0084009802a002417f802d00060d3c4a7813c802b00b400482ff086e00441a7824b19ce0cd489387a321ce0b646f54009801a024c008801b15921fbc0178015003a00f455d8009158500f601685b519ce108c66b402f80361fbc0068ac9139e00441c28093025a00bc55d831d19ae189c31481d5036216bc37f8128805f1eac00d8abf0fde0034049802d1312185c3118c0d157a343c3f185ed04aa1c84563842306a602cc33a8e3b0e3200bc1ed805e80370044016834f129e04f43d5802d00220d3c4a7838b001a02bc049898b0036001c4e9803c8037003400d403da45a07ec568403b9e1a0a6c15240398c9a109c3f1402d807202c401680ad0716004201cc2dd001a03640068093005a00441c58f90805b00e401682ff069e004201cc3b5001a00b410582ff086e1e1c01c803d0666361c86d8e3323061d4400c87f9000a19ec0c281388073185c042806900e60c842d28f6b0cd201c2016c00d012600b456282c3159100b60068093000a1eac4c58989181a00b400386170236095407486391a1e47dc1768721005e05fc0c0867b056202f424981f90ae21432016c00d012603440904029931230348d689911b7e1f7c12481eb02210076542832f01c100360068203001a007405b81310009003600e8025001a0d3c17f8025003a00341a780b1002a0e1408f8ab9048203fc86d8251230619dc26c800515861eac0c2898b0c2e31dc05382cd00722ebc13d401d803a4634005801d004a10dc402918d007a0c041c2838b069e0c6c50880c101ca2a5418d8805052201dc14b850c803b00740898107000200b406f80e1004a0e1c0af80dd016e001406a8029098e002c01f8007007500fe4908957135a17a465b896b0fc500a606a85bd02b602dc09b86690642001c1f98157135a1f8c5d3830d051623944d0803f129a22dc44385a90582084c347835701de00a2016c12d003a000408380dd022603840ad80b7000a0354334802d024e131c005810d1b0a1cbc01880b7004a0e4c12b811f007704d40b84031917e2304144803b1342266c11e8c0d0bd206ec3f1402d800a02dc09f811f026d00763b0801d159e2b1456180b1139e1eac4c589911312264c5d48c0d127e013200ec025069e0e2c002802d027e2a3454e80ad15262a4431c87ab0cd2335c4c589890352108c0928c0d003a0272016c7ab13162624659802d00fe2cfc57c8b1b000e21345728031168d00b63d5898b071602540168b2d013a38740d4409581a201cc042809500f100b63d5898913161d84003814315b62c44577802d0061050e09a8ad5245a2b4404ac09503d104fe367815c827b049466d413b8c523a3c0f741339f5a01aa025c06703ee0ac4163833b066d0096008804b004900ee75786270c5204aa01bc0b707e6422421185b519cd009600880e101aa00ec0658037001602e40008113004a26844cd8c0d0fc61f7c21187210cea051405b894f0666057c38c84ad011e0fb4234846d221a0e7c491405f84aa19d42158333221a04cc1f1817f00be06041508421027607e2012c0b7028a185c012413b803204e605e8ef2806f051408380010226038405b81710326001c49089ad1d1e3ba43ef864b04960a94146800b0e423da401b89aa8077004408980d5016e001401d8131826204de09b8170807702dc2de80dd007604de00581358c2e00c200ec363003904c6006811e801300241c1412980120dca092c00905e5048600481d8823700247f8404b8012012a01ec009007900d6004803482330024892411780120a1a081c0091dcd040600482848127002404940fd8012052207cc0090b9903d6004827481e7002415340f18012275a076c00912ed03ae0048e1281d3002420e40e580120692071c009248d03660048e0e81af00243bc40d38012489a068c0091ea1032e00481a08193002492e40c3801246ca060c009228d02fe0048a5c817b002461740bb801227ea05cc009027902de00481368163002456640ad80122a6a052c009161102460048b4a810b002459e407f80122d4a03cc00915ed01ce0048b1880e30024599406f80121c5a035c009156901a60048ae28077002433480e1026e056c0b88321000e0fcc4ab89ad16d62f5c747828d012e0a9442f88ab006e00ec3e781b90ca226844cd902f110e190485a818d1a0500ee3148028806f002409b80e102e20fcc0ad862900521f3c0dc8651134203a410d894d0529) (ReplayFast.packedGroup 6 0x1c1c2919100560ab4000870b01020cac719835907c24374054804c805700ac15882c7009b000425c8283042a1a6c8c1402b80020cac719835900561e8407d402b8002432c18b801503f20db41368459044d002612a80088047001c1c28023167e2cd433487ab131631dc61986290056013402b80ea809b000400189ff04ae04b4091838f15f2230467e812a8047001c1c2802f00ae1eac8c8804d00460ac41638001065609741e680c50429008e4c48c0d0002005401187d31035015e000832b03ea028c024811d035a0f9c0e1404980020cac05181f5063612cc2eb805706c209fc1218049013d015e00081f50656028c25985d7077601261648316805f000c12b8007070a04b41c788bf118223143d58885131626244c98c771866303449f8ccd004a038c747862903b6321c31382890256103c1c88b2a804b0004091832b03ea1b741dc80a307da088c3e781ad013a12c400a91831035006e7478c330c522a4c4e38a9111aa081a003c00700360092003c001000e006c3d689891966303403f807303ba42fa003c01b000e00043d6807f1312303400b8053196602fc08a881b084600ba010cc0d00e201fc05d807301a20084653402f81a21f8a013c00108460cac673839504da206c1288115004e285407380f4801f003c1e48184801f00041ca8a19001d006e16e80492322012402d801b005e0fb402b805b0126012404e801b0f5a262c63b816904ae02745a082b315e1016e02480d30036016c024809d1d520fb402bc0010dba015a02ec001043e01ea02dc0070d86012404e87ad131630cc3e783ed0085015e00083950282033c10680e700020cac5788a9506ee2aba024c6170092006c3d6898b1866001c02b86f50f9e0fb402d80c7000219d4195839505de09641ae836d062e1b7c055405b800201243d6898b1866015c37a87cf07da001c1d4854b008e0134000832b220610d41f4405384aa00ea024c01b000e012402987b11312303402b801380021c2c8658c7500b6082c195839502ca458400983c904b20d9c00a81a30459015e00c800680a71f0c003404980021cdc029804918ea042c81c81c88093000433a80490dda0b4403a833122b2042c14c809e80a7000439b86750a960e6200cc001072a0cac00c836b016901160008397074500ee174800080370b7430b801b007601bc000803b0036040c0038675008a1bd41ca821d0f5a262c61987cf07da013c1e4835d04b20db48258317146a0b1c10a404f80020e54195804f06c90116000801b0076001c12a82e900dd006e022801b2321007636480428037011400d8007013a00041958395079206143d3801d106101360008259044609ca024c2550cea02040c44045800e006c30b801980020e54195836b0972085413691af0fa6094400c8259008a0744191403184aa003200dc0010076001c1d5832b016a012400d8007007601248c8401b800e00ec3d7898b182e006c1b580310c362c2c2248ad2809300041d5832b016a135c719812301120ee41f684132062085c017403b800e00ec3d7898b186601060008041006e052c360832b072a0bbc04e87cf07da010c02b82530369010e030800080830004360832b072a0bbc33a8fb5040a010426a8045042900f63118a8a8077001c00086c100760fb48658ea90b221bd404e87370cb500ee00080370d820cac1ca82ef00c220c40a0820504520b140e2403780020cac18480868063186c582402f8f5a30d48de4025805e1ed2003c025000e1eb44c48cb30002313408a820b21760402017c989196600041058c4d022a00d2016c099189a009e0008109118e3e32012c007231a005c16e8006803b0fb4754401b884a276a007cda10001001e0038071010a19a4039807f00d202ec00d80a501da1ec44c58991131231dc4708c0d196613c43348ba9233e0ca45d08d75081e106c007401b800e01c4042866900fe1eb44c58991131231dc46e8ba9181a2dac008c00100e601a403f8c0d007202142078cb306560e5478580710cd202ec068801702421f7c63a8721002216947448f6b09e21324066401180020e54195801b2196028c8a8817d0bbd001e00391870c2e00041ca832b1e16001c12a8b0f15b22cd45958ea50f5e1c84396872f165a41e44c48c75181a18a401c86271d320aac04182ad00fa07e2003c011000e2cfc00e86231601007600e8b1113d61eb44c4844901350076000832b072a1eb44c58b3716222624606803918660e446598c771e1627ac8b68d0f0c52189c65386e5021e301c211803b004e157459c85030bd231d40f2811500360e047ba80a313b9001e00886690f5a262c4c8898918ee30cc5d48cb3199a00ac0038b1b003a10e458584f110fa176c3168329021e097c5ef88fd034e186c28d84c909010076003800106561eb44c58395168e3c2c63b809318ea185c00d90cb0146454404186dd02fa01d4029401b80020954156831703220da2003c7ad131631dc66680070021005621184b90fc618c41e0401182362b6c56a8ae50ec219a43d6898b132226244c98c77186648045d48c0d127e00ac5eb919f15aa274c9168ca70c5201242af4007800e1eb2004c01118ee3334004800d80020cac006401180020cac56e800d8cc63b6c04f8f8c801338745968c3318ee2cdc5a3802b0275001e4c58991131230cc5d48c0d000b)) (q (ReplayFast.packedGroup 5 0xc8f38005001d00260008401008e0ec2002c0010006479c0028117002e0004001840100c900160008003011a479c8c886170002000c200806716da12348b0842304b2335c318804a80070004001820b0012313408a800480130b740014007805a0002002cc9f0069000e0018009000e0014011803d0c460e3455240058002002400280e30126001c1c2812d0f5626246068cb30656003c34980b50aa60054052809101a200840398e8f1dd2067200ac001000e0024002800306560e1400780b502f6185c8c882c70e9634ec7c383ed009d003e04980e901ae18e431181208013000c00380090036008a004c001000a000c00383850012031c084800f02320054042400f800200140018007070a00240638109001e0056000832b05de3e32007c0030f56185c02640098002042404481552195000e0008009000a024c00383850656440c88d8423086a045400780030f5626246068cb307920474780889304b20bd400a88968007000400180050012024c05085532206108c12b8007070a04b41c788c50f56335c4c5898901a248b41248c33181a185c7748025012e00e4064400f8002440c21180a10496011400e86c909ae030c1f686bb0e421f84031801680130004004800f000a0164195809304ae036c3d582090052047407c862301ae059c051401381e60212007c001065600140498007070a1eac4c48c0d001e03a431c91f70242188c06b81f5014612cc1568446801f18d430b8120801300040028123025a024c04a8617005d00160028007004e003c03f80090f56262c619916100020cac1c280b50e8202a418486dd07720fb486589e90f9e185c15e86f301f9003e0078005004e001c0098069014a008c3d580371312008403c4013801e0014013802b0f56262430b8c0d2322004c00c402b9b5a0102013c00106561b0c12591150636028410f80f70086420471b841e801f00140088007001e008c0688037004e335a007c011070a003c000801106560e1478580b51c66042436e83b91f1a0fb403a87ab04a212dc4c5837f186644fc07e87ce8023000412580a121020042011c06b071a02b200dc6170062476c55740118002152c02e4005800a0214038866900fe02ec3b087ab131626244c98c0d127e2354008801b01490046002808500fe1eac4c48c0d11aa262c46e8c770021006e03980d1025e329a004cab7071a2a72002c617004600143d5898b131230344c88ba900124582002c023000e1eac4c58991131231dc6198ba9181a3334015805b01c6006c1c68aad000a2aaa02dc0230f5601364c58989181a26445d480088057008c3d5898b13222ea44c48c0d0012) (ReplayFast.packedGroup 4 0x58001000600ca000c00f00a6001416e80010006032a000c003000a0144000800d003a0f240c2803b0015000600180090036003400c8029004e004400f8e33002640c4003911d00020dfc0898107097a108c08a873c801b000c101800d001f185c002400d8006001400680508017000c005400d801a003c001800d04aa005c012806d00150036002800300a2000c08980dd002a000c12a800d0015005612a801d002a015c00180d5024e19a4013816d020e008410684c7092a308c01f4015803a008c0244005816e000e0028003001f00545c1807500550016001800f005a0054002842b221a1f4c1a482710a0900061368000805b022c000402b82820002014c6dd0001009e1dc8000804b028c000402382460002010c1ad0001007e7c68000803b0e54000401b8212000200cc32b0001005e1968000802b1004000401388260002007c397000100261d58000800b000c0028009001e00041d5840104162f6c218863b00ea023c1b68467020a077c00f400f817200041d58401085611a40478b828013000400191e710e60024309820a8013003c0028071002e000403f800323ce048c03c80910176095c1d58401025a045c14780090025003e000800323ce21cc02a8001000a000c8f39191001e185c004400f8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  intro h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h107 h112 h114 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u32 := (R u96 Z1587 96)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3295,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3938,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1508 96),Z2315⟩,⟨⟨(R u70 Z279 70),Z3470,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4014,Z1000,Z1000⟩,Z1661,Z2547⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,⟨Z1170,Z4117,Z1170,Z1170⟩,Z1833,Z2770⟩,⟨⟨Z625,Z3837,Z625,Z625⟩,(R (R u91 Z1373 91) u123 123),(R u48 Z2022 48),Z2898⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3958,Z872,Z872⟩,Z1532,(R u48 (R u46 Z2340 46) 48)⟩,⟨⟨(R u71 Z309 71),Z3515,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,Z1705,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z500 u27 27),Z3718,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u57 Z1223 57),(R Z4135 u53 53),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2806⟩,⟨⟨(R u70 Z667 70),Z3876,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1408 91) 96),(R u57 Z2072 57),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3976,Z925,Z925⟩,(R u91 Z1573 91),Z2393⟩,⟨⟨(R u1 Z370 1),Z3582,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2679⟩,⟨⟨(R Z550 u44 44),Z3763,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1272,(R Z4158 u53 53),Z1272,Z1272⟩,(R u6 Z1924 6),Z2838⟩,⟨⟨Z709,Z3900,Z709,Z709⟩,Z1431,(R u46 Z2124 46),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z962,(R Z3996 u107 107),Z962,Z962⟩,(R u96 Z1629 96),(R u48 Z2444 48)⟩,⟨⟨(R u65 Z411 65),Z3629,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z4087,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1798 u107 107),Z2732⟩,⟨⟨Z579,Z3811,Z579,Z579⟩,Z1312,Z1979,Z2859⟩,⟨⟨(R u96 Z777 96),(R Z3920 u107 107),(R u96 Z777 96),(R u96 Z777 96)⟩,Z1471,(R (R Z2191 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z3303 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3942,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,(R Z2324 u110 110)⟩,⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4020,Z1004,Z1004⟩,(R u65 Z1676 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,⟨(R Z1189 u32 32),Z4121,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1841,Z2781⟩,⟨⟨(R Z632 u69 69),Z3858,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1390,Z2034,Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3333,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z894 u114 114),Z3962,(R Z894 u114 114),(R Z894 u114 114)⟩,(R (R Z1555 u27 27) u32 32),(R u48 (R u46 Z2345 46) 48)⟩,⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1055 u69 69),Z4039,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1716,Z2624⟩,⟨⟨(R u91 Z512 91),Z3735,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1235 57),Z4139,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,Z2814⟩,⟨⟨(R Z682 u110 110),Z3880,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u96 Z1412 96),(R u57 Z2080 57),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3980,Z931,Z931⟩,(R u91 Z1579 91),Z2398⟩,⟨⟨(R u1 Z382 1),Z3591,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4059,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2683⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,⟨Z1281,Z4162,Z1281,Z1281⟩,(R u70 Z1941 70),Z2843⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1445,Z2147,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z974 u52 52),(R Z4002 u114 114),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1635 96),(R u57 Z2490 57)⟩,⟨⟨Z424,Z3639,Z424,Z424⟩,⟨(R u71 Z1142 71),(R Z4103 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1806,Z2745⟩,⟨⟨Z599,Z3820,Z599,Z599⟩,(R Z1319 u122 122),(R u71 Z1994 71),Z2875⟩,⟨⟨(R u1 Z798 1),(R Z3926 u114 114),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1479 u125 125),(R (R Z2195 u44 44) u59 59),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3946,Z849,Z849⟩,Z1517,(R Z2328 u125 125)⟩,⟨⟨(R u7 Z295 7),Z3500,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4025 u114 114),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1685 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z472,Z3696,Z472,Z472⟩,⟨Z1196,(R Z4126 u107 107),Z1196,Z1196⟩,Z1849,Z2788⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3862,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1398 u27 27) u32 32),Z2049,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3341,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3968,Z898,Z898⟩,(R u96 Z1564 96),Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z4044,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2633⟩,⟨⟨Z529,Z3746,Z529,Z529⟩,⟨(R u121 Z1252 121),(R Z4150 u114 114),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1895,(R Z2829 u53 53)⟩,⟨⟨(R u7 Z694 7),Z3884,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1416,(R u121 Z2096 121),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z163,Z3390,Z163,Z163⟩,⟨(R u91 Z939 91),Z3984,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1617 96),Z2424⟩,⟨⟨Z391,Z3602,Z391,Z391⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,Z1772,Z2693⟩,⟨⟨Z562,Z3782,Z562,Z562⟩,⟨(R Z1291 u58 58),Z4166,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1952 u110 110),Z2847⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),(R Z2165 u110 110),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3436,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z978,(R Z4006 u53 53),Z978,Z978⟩,(R u96 Z1639 96),(R u57 Z2503 57)⟩,⟨⟨Z437,Z3645,Z437,Z437⟩,⟨(R u71 Z1150 71),(R Z4108 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1823 u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨Z609,Z3826,Z609,Z609⟩,(R u91 Z1356 91),(R u71 Z2002 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),(R Z3930 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2269,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3952,Z860,Z860⟩,(R u96 Z1522 96),(R u48 (R u46 Z2333 46) 48)⟩,⟨⟨(R u71 Z301 71),Z3509,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z4029,Z1037,Z1037⟩,Z1696,Z2610⟩,⟨⟨Z481,Z3710,Z481,Z481⟩,⟨(R u96 Z1204 96),(R Z4130 u107 107),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R (R Z1875 u5 5) u53 53),(R Z2801 u114 114)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3868,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u91 Z1404 91),(R Z2063 u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z88,Z3359,Z88,Z88⟩,⟨Z911,Z3972,Z911,Z911⟩,(R u96 Z1569 96),(R u48 Z2388 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4049,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1744 u114 114),(R Z2644 u123 123)⟩,⟨⟨Z535,Z3759,Z535,Z535⟩,⟨(R u121 Z1260 121),Z4154,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u46 (R u6 Z1914 6) 46),Z2834⟩,⟨⟨(R u7 Z701 7),Z3896,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1420 96),(R u121 Z2109 121),Z3096⟩⟩,⟨⟨⟨Z189,Z3410,Z189,Z189⟩,⟨Z952,Z3992,Z952,Z952⟩,(R u96 Z1623 96),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3611,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),(R Z4083 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,(R Z2697 u114 114)⟩,⟨⟨Z575,Z3787,Z575,Z575⟩,(R Z1295 u58 58),(R u7 Z1968 7),Z2854⟩,⟨⟨(R u48 Z752 48),Z3916,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1460,(R (R Z2169 u110 110) u122 122),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3443,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z990,Z4010,Z990,Z990⟩,(R u1 Z1650 1),(R u121 Z2529 121)⟩,⟨⟨Z448,Z3654,Z448,Z448⟩,⟨(R u71 Z1156 71),Z4112,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2765⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,(R u91 Z1369 91),Z2011,Z2890⟩,⟨⟨(R u65 Z821 65),Z3934,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R (R Z2274 u107 107) u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z3297 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3939,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1509 96),Z2317⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,(R u65 Z1670 65),Z2548⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,⟨Z1176,(R Z4118 u53 53),Z1176,Z1176⟩,Z1835,Z2771⟩,⟨⟨(R Z627 u69 69),Z3839,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1374 91) u123 123),Z2023,Z2899⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z3959 u107 107),Z873,Z873⟩,Z1534,(R u48 (R u46 Z2341 46) 48)⟩,⟨⟨(R u71 Z310 71),Z3517,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z4036,Z1048,Z1048⟩,Z1707,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨(R u57 Z1225 57),Z4136,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2811⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1409 91),(R u57 Z2074 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z926 91),Z3977,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1575,Z2394⟩,⟨⟨(R u1 Z373 1),Z3585,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),(R Z4056 u114 114),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2680⟩,⟨⟨(R Z551 u44 44),Z3767,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1274,(R Z4159 u53 53),Z1274,Z1274⟩,(R u46 (R u6 Z1925 6) 46),Z2839⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,Z2126,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3422,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z963,Z3997,Z963,Z963⟩,(R u96 Z1631 96),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u65 Z412 65),Z3632,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1129 7),Z4088,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2736⟩,⟨⟨Z580,Z3816,Z580,Z580⟩,Z1316,(R u71 Z1988 71),Z2862⟩,⟨⟨(R Z787 u112 112),Z3921,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1476 u125 125),(R Z2192 u44 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z3305 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3943,Z840,Z840⟩,Z1513,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u7 Z292 7),Z3491,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1009,Z4021,Z1009,Z1009⟩,(R u65 Z1679 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z466,Z3680,Z466,Z466⟩,⟨Z1190,Z4122,Z1190,Z1190⟩,Z1842,Z2782⟩,⟨⟨Z633,Z3859,Z633,Z633⟩,Z1391,Z2038,Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3335,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z895 u114 114),(R Z3965 u114 114),(R Z895 u114 114),(R Z895 u114 114)⟩,(R u96 (R u91 Z1561 91) 96),(R u46 Z2346 46)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1057,(R Z4041 u114 114),Z1057,Z1057⟩,Z1718,Z2626⟩,⟨⟨(R Z522 u107 107),Z3737,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 (R u91 Z1246 91) 121),(R Z4147 u114 114),(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1889,Z2815⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,(R u96 Z1413 96),(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨(R u91 Z933 91),Z3981,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u96 Z1614 96),Z2399⟩,⟨⟨(R u1 Z383 1),Z3593,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4060,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2690⟩,⟨⟨Z556,Z3776,Z556,Z556⟩,⟨Z1283,Z4163,Z1283,Z1283⟩,(R u70 Z1944 70),Z2844⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),Z2152,Z3158⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3432,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z975 u52 52),Z4003,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1636 96),(R u57 Z2496 57)⟩,⟨⟨Z425,Z3641,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4104,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,(R Z2747 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3823,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3927,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1480 u125 125),Z2263,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3947,Z854,Z854⟩,(R u96 Z1518 96),(R u48 (R u46 Z2330 46) 48)⟩,⟨⟨(R u7 Z296 7),Z3501,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1687,Z2594⟩,⟨⟨Z473,Z3697,Z473,Z473⟩,⟨(R u96 Z1198 96),(R (R Z4127 u53 53) u107 107),(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1850,Z2793⟩,⟨⟨(R u6 Z647 6),Z3863,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1400 u27 27) u32 32),(R Z2059 u112 112),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3351,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z899,(R Z3969 u53 53),Z899,Z899⟩,(R u96 (R u91 Z1565 91) 96),(R u48 Z2383 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z4045,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2639⟩,⟨⟨Z530,Z3749,Z530,Z530⟩,⟨(R u121 (R u91 Z1255 91) 121),(R Z4151 u114 114),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R Z1900 u69 69),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z695 7),Z3885,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,(R u121 Z2098 121),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨Z164,Z3401,Z164,Z164⟩,⟨(R u91 Z942 91),Z3987,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1618 96),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u65 Z396 65),Z3603,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4079,Z1110,Z1110⟩,Z1773,(R Z2694 u114 114)⟩,⟨⟨Z566,Z3783,Z566,Z566⟩,⟨(R Z1292 u58 58),Z4167,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,Z2849⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),(R (R Z2166 u110 110) u122 122),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3437,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4007,Z981,Z981⟩,Z1640,(R Z2511 u53 53)⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4109,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1824 u44 44) u52 52),(R Z2752 u125 125)⟩,⟨⟨Z610,Z3827,Z610,Z610⟩,(R u91 Z1360 91),(R u71 Z2003 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3931,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,(R (R Z2270 u107 107) u112 112),(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3955,Z863,Z863⟩,(R u96 Z1523 96),(R u46 Z2335 46)⟩,⟨⟨(R u71 Z302 71),Z3510,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z4030,Z1039,Z1039⟩,Z1699,Z2613⟩,⟨⟨Z487,Z3712,Z487,Z487⟩,⟨(R u96 Z1207 96),(R Z4131 u107 107),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R (R Z1876 u5 5) u53 53),(R Z2802 u114 114)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3873,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u91 Z1405 91),Z2064,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z3973,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1570 96),(R u48 Z2389 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z4051,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1745 u114 114),(R Z2645 u123 123)⟩,⟨⟨Z538,Z3760,Z538,Z538⟩,⟨(R u121 Z1261 121),Z4155,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1918 6),Z2835⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R Z2112 u107 107),Z3097⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨Z953,Z3993,Z953,Z953⟩,(R u96 Z1626 96),(R (R Z2433 u107 107) u112 112)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4084,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1794 u107 107),(R Z2699 u114 114)⟩,⟨⟨Z576,Z3789,Z576,Z576⟩,Z1301,(R u7 Z1976 7),Z2855⟩,⟨⟨(R Z760 u32 32),Z3917,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,Z2181,Z3211⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3446,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z4011,Z995,Z995⟩,(R u1 Z1653 1),(R u121 Z2531 121)⟩,⟨⟨Z450,Z3656,Z450,Z450⟩,⟨Z1158,(R Z4113 u107 107),Z1158,Z1158⟩,Z1829,Z2766⟩,⟨⟨Z618,Z3831,Z618,Z618⟩,(R (R u91 Z1370 91) u123 123),(R u48 Z2016 48),Z2892⟩,⟨⟨(R u65 Z824 65),Z3935,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2276,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z3299 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),Z3940,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1510 96),Z2320⟩,⟨⟨(R u7 Z285 7),Z3473,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,(R u65 Z1673 65),Z2551⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,⟨(R Z1184 u32 32),Z4119,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1837,(R Z2776 u53 53)⟩,⟨⟨(R Z628 u69 69),Z3840,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u48 Z2025 48),Z2900⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3328,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,(R Z3960 u107 107),Z876,Z876⟩,Z1549,(R u48 (R u46 Z2342 46) 48)⟩,⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z4037,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R Z2620 u59 59)⟩,⟨⟨(R u91 Z503 91),Z3721,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1226 57),Z4137,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2812⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1410 91),(R u57 Z2076 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z3978,Z928,Z928⟩,Z1576,Z2395⟩,⟨⟨(R u1 Z377 1),Z3586,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2681⟩,⟨⟨(R Z552 u44 44),Z3769,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1277,(R Z4160 u53 53),Z1277,Z1277⟩,(R u70 Z1935 70),Z2840⟩,⟨⟨(R u71 Z717 71),Z3902,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,(R u46 Z2135 46),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3424,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z3998,Z972,Z972⟩,(R u96 Z1633 96),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z417,Z3633,Z417,Z417⟩,⟨(R u7 Z1130 7),Z4089,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2738⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,(R Z1317 u122 122),(R u71 Z1991 71),Z2863⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,(R Z1477 u125 125),(R (R Z2193 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z3308 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3944,Z845,Z845⟩,Z1514,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u7 Z293 7),Z3495,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),(R Z4022 u107 107),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,⟨(R u96 Z1191 96),(R Z4123 u107 107),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1847,Z2783⟩,⟨⟨(R u6 Z638 6),Z3860,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1395,Z2040,Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3337,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z896 u114 114),(R Z3966 u114 114),(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1562 96),(R u46 Z2348 46)⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1720,Z2627⟩,⟨⟨Z527,Z3742,Z527,Z527⟩,⟨(R u121 Z1249 121),(R (R Z4148 u53 53) u114 114),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1890,Z2823⟩,⟨⟨(R u7 Z688 7),Z3882,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1414 96),(R u57 Z2083 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨(R u91 Z935 91),Z3982,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1615 96),Z2401⟩,⟨⟨(R u1 Z385 1),Z3595,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1102 70),Z4061,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2691⟩,⟨⟨Z557,Z3778,Z557,Z557⟩,⟨Z1286,Z4164,Z1286,Z1286⟩,(R u70 Z1947 70),Z2845⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),Z2158,(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3433,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z976 u52 52),Z4004,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1637 96),(R u57 Z2497 57)⟩,⟨⟨Z431,Z3642,Z431,Z431⟩,⟨(R u71 Z1146 71),(R Z4106 u114 114),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1820 u44 44) u52 52),(R Z2748 u125 125)⟩,⟨⟨(R Z602 u5 5),Z3824,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3928,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,Z2264,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3948,Z856,Z856⟩,(R u96 Z1519 96),(R u48 (R u46 Z2331 46) 48)⟩,⟨⟨(R u7 Z297 7),Z3505,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,(R Z4027 u53 53),Z1034,Z1034⟩,Z1693,Z2606⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,⟨(R u96 Z1200 96),(R Z4128 u107 107),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1851,Z2794⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3864,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u96 (R u91 Z1402 91) 96),(R Z2061 u112 112),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3352,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,(R Z3970 u53 53),Z902,Z902⟩,(R u96 (R u91 Z1566 91) 96),(R u48 Z2385 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z4046,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1742 u114 114),(R Z2641 u123 123)⟩,⟨⟨Z532,Z3756,Z532,Z532⟩,⟨(R u121 (R u91 Z1257 91) 121),(R Z4152 u114 114),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1901 u69 69),(R Z2832 u53 53)⟩,⟨⟨(R u7 Z697 7),Z3886,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1418 96),(R u121 Z2100 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z187,Z3403,Z187,Z187⟩,⟨Z947,Z3988,Z947,Z947⟩,(R u96 Z1620 96),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u65 Z399 65),Z3606,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),(R Z4080 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,(R Z2695 u114 114)⟩,⟨⟨Z569,Z3784,Z569,Z569⟩,(R Z1293 u58 58),(R u7 Z1965 7),Z2850⟩,⟨⟨Z739,Z3912,Z739,Z739⟩,Z1457,(R Z2167 u122 122),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3439,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z4008,Z984,Z984⟩,(R u1 Z1644 1),(R u121 Z2525 121)⟩,⟨⟨Z443,Z3652,Z443,Z443⟩,⟨(R u71 Z1153 71),Z4110,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1825 u44 44) u52 52),Z2753⟩,⟨⟨Z612,Z3828,Z612,Z612⟩,(R u91 Z1362 91),(R u71 Z2004 71),Z2886⟩,⟨⟨(R u1 Z811 1),Z3932,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R (R Z2271 u107 107) u112 112),(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3323,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3956,Z866,Z866⟩,Z1525,(R u46 Z2337 46)⟩,⟨⟨(R u71 Z303 71),Z3512,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,Z1701,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z495 u27 27),Z3713,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1212,(R Z4133 u114 114),Z1212,Z1212⟩,(R (R Z1877 u5 5) u53 53),(R Z2804 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3874,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 (R u91 Z1406 91) 96),(R u57 Z2067 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z922 u27 27),Z3974,(R Z922 u27 27),(R Z922 u27 27)⟩,(R u91 Z1571 91),(R u48 Z2390 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z4052,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,(R Z2646 u123 123)⟩,⟨⟨Z539,Z3761,Z539,Z539⟩,⟨Z1269,Z4156,Z1269,Z1269⟩,(R u46 (R u6 Z1920 6) 46),Z2836⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,Z2117,Z3098⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z956,Z3994,Z956,Z956⟩,(R u96 Z1627 96),(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u65 Z408 65),Z3620,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),(R Z4085 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1796 u107 107),Z2727⟩,⟨⟨Z577,Z3791,Z577,Z577⟩,Z1303,(R u7 Z1977 7),Z2856⟩,⟨⟨(R u96 Z768 96),Z3918,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1466,Z2185,Z3231⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3467,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4012,Z998,Z998⟩,(R u1 Z1655 1),(R u121 Z2532 121)⟩,⟨⟨Z451,Z3658,Z451,Z451⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,Z1830,Z2767⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,(R (R u91 Z1371 91) u123 123),Z2017,Z2896⟩,⟨⟨(R u65 Z826 65),Z3936,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1502 u32 32),(R u46 Z2283 46),Z3292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3301,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z835 65),Z3941,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1511 96),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u7 Z286 7),Z3486,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,(R u65 Z1675 65),Z2560⟩,⟨⟨Z460,Z3666,Z460,Z460⟩,⟨(R Z1187 u32 32),Z4120,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1839,(R Z2777 u53 53)⟩,⟨⟨(R Z630 u69 69),Z3854,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1389,(R u48 Z2028 48),Z2902⟩⟩,⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨Z882,Z3961,Z882,Z882⟩,Z1550,(R u48 (R u46 Z2343 46) 48)⟩,⟨⟨(R u71 Z312 71),Z3521,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),(R Z4038 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2621⟩,⟨⟨(R u91 Z506 91),Z3722,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1234 57),Z4138,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,Z2813⟩,⟨⟨(R u70 Z676 70),Z3879,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1411 91),(R u57 Z2078 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z929 91),Z3979,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1578 91),Z2396⟩,⟨⟨(R u1 Z379 1),Z3589,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),(R Z4058 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2682⟩,⟨⟨(R Z553 u44 44),Z3773,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1280,(R Z4161 u53 53),Z1280,Z1280⟩,(R u70 Z1938 70),Z2841⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,(R (R Z2141 u44 44) u58 58),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3425,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z973 u52 52),(R Z4001 u114 114),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1634 96),Z2488⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,⟨(R u71 Z1139 71),Z4102,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1803,Z2742⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,(R Z1318 u122 122),(R u71 Z1993 71),Z2869⟩,⟨⟨(R u1 Z795 1),(R Z3925 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1478 u125 125),(R (R Z2194 u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3311 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3945,Z847,Z847⟩,Z1516,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u7 Z294 7),Z3498,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4023,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1682 65),(R Z2566 u58 58)⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,⟨(R u96 Z1194 96),(R (R Z4125 u107 107) u114 114),(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1848,Z2787⟩,⟨⟨(R u6 Z641 6),Z3861,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1396 u27 27) u32 32),Z2043,Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3339,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z897 u114 114),Z3967,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u96 Z1563 96),(R u46 Z2354 46)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),(R Z4043 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,Z2630⟩,⟨⟨Z528,Z3743,Z528,Z528⟩,⟨(R u121 Z1251 121),(R Z4149 u114 114),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1892,Z2824⟩,⟨⟨(R u7 Z691 7),Z3883,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1415,Z2086,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3388,Z162,Z162⟩,⟨Z937,Z3983,Z937,Z937⟩,(R u96 Z1616 96),Z2422⟩,⟨⟨(R u1 Z386 1),Z3596,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4062,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2692⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,⟨Z1290,Z4165,Z1290,Z1290⟩,(R u70 Z1950 70),Z2846⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1452 u61 61),(R (R Z2164 u110 110) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3434,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z977 u52 52),(R Z4005 u53 53),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1638 96),(R u57 Z2502 57)⟩,⟨⟨Z433,Z3644,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4107,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1821 u44 44),(R Z2750 u125 125)⟩,⟨⟨(R Z604 u5 5),Z3825,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u91 Z1353 91),(R u71 Z2000 71),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z3929 u53 53),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,Z2265,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3951,Z858,Z858⟩,(R u96 Z1520 96),(R u48 (R u46 Z2332 46) 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3508,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z4028,Z1035,Z1035⟩,Z1694,Z2607⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,⟨Z1202,(R Z4129 u107 107),Z1202,Z1202⟩,Z1852,(R Z2800 u114 114)⟩,⟨⟨(R u6 Z650 6),Z3866,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1403 91),(R Z2062 u112 112),Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3353,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z3971,Z905,Z905⟩,(R u96 (R u91 Z1567 91) 96),(R u48 Z2387 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z4047,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1743 u114 114),(R Z2642 u123 123)⟩,⟨⟨Z533,Z3758,Z533,Z533⟩,⟨(R u121 (R u91 Z1258 91) 121),(R Z4153 u53 53),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1905,Z2833⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1419 96),(R u121 Z2107 121),Z3095⟩⟩,⟨⟨⟨Z188,Z3408,Z188,Z188⟩,⟨Z951,Z3991,Z951,Z951⟩,(R u96 Z1622 96),(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u65 Z402 65),Z3610,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4081,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,(R Z2696 u114 114)⟩,⟨⟨Z574,Z3786,Z574,Z574⟩,(R Z1294 u58 58),(R u7 Z1967 7),Z2853⟩,⟨⟨(R u48 Z746 48),Z3915,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1459,(R (R Z2168 u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3441,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4009,Z986,Z986⟩,(R u1 Z1649 1),(R u121 Z2528 121)⟩,⟨⟨Z446,Z3653,Z446,Z446⟩,⟨(R u71 Z1155 71),Z4111,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1827,Z2764⟩,⟨⟨Z613,Z3829,Z613,Z613⟩,(R u91 Z1365 91),Z2005,Z2889⟩,⟨⟨Z814,Z3933,Z814,Z814⟩,Z1491,(R (R Z2272 u107 107) u112 112),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3324,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3957,Z868,Z868⟩,Z1526,(R u46 Z2339 46)⟩,⟨⟨(R u71 Z308 71),Z3514,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z4032,Z1043,Z1043⟩,Z1704,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z498 u27 27),Z3716,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1216,Z4134,Z1216,Z1216⟩,Z1879,(R Z2805 u114 114)⟩,⟨⟨(R u70 Z664 70),Z3875,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 (R u91 Z1407 91) 96),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z924 u27 27),Z3975,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1572 91),(R u48 Z2392 48)⟩,⟨⟨Z368,Z3581,Z368,Z368⟩,⟨(R u70 Z1089 70),(R Z4053 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2678⟩,⟨⟨(R Z549 u44 44),Z3762,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1271,Z4157,Z1271,Z1271⟩,(R u46 (R u6 Z1923 6) 46),Z2837⟩,⟨⟨(R u7 Z706 7),Z3899,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1429,(R u46 Z2122 46),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z957,(R Z3995 u107 107),Z957,Z957⟩,(R u96 Z1628 96),(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u65 Z409 65),Z3627,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1797 u107 107),Z2729⟩,⟨⟨Z578,Z3810,Z578,Z578⟩,Z1307,(R u7 Z1978 7),Z2857⟩,⟨⟨(R u96 Z771 96),(R Z3919 u107 107),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1468,Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3469,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4013,Z999,Z999⟩,(R u1 Z1656 1),(R Z2537 u114 114)⟩,⟨⟨Z453,Z3660,Z453,Z453⟩,⟨Z1167,(R Z4116 u114 114),Z1167,Z1167⟩,Z1832,Z2768⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,(R (R u91 Z1372 91) u123 123),(R u48 Z2019 48),Z2897⟩,⟨⟨(R u65 Z828 65),Z3937,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1505 u32 32),(R Z2302 u61 61),(R u96 Z3294 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
