import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (lf 548883) (lf 68723570860085) (lf 59930565173291) (lf 3424633)) (node (lf 6241624093) (lf 1638597) (lf 1974385) (lf 139653010145376)) (node (lf 1892519) (lf 13893198023) (lf 17249050865) (lf 1892519)) (node (lf 16174686383) (lf 1135030266232406172) (lf 3178809) (lf 16174686383))) (node (node (lf 385055) (lf 16980091037) (lf 68726792478765) (lf 3408255)) (node (lf 6375596059) (lf 1477224663142154308) (lf 24831082546) (lf 138554572243056)) (node (lf 102816082665643) (lf 123709085573321) (lf 3416479) (lf 102816082665643)) (node (lf 101167217803412) (lf 1144037465621381278) (lf 3227973) (lf 101167217803412))) (node (node (lf 29139004497941) (lf 12819325087) (lf 69826572574827) (lf 126455112319016)) (node (lf 123705863954589) (lf 15772262603) (lf 68726792364093) (lf 123705863954589)) (node (lf 12684992683) (lf 22951804950) (lf 3260687) (lf 12684992683)) (node (lf 12416622745) (lf 7181459523) (lf 3490135) (lf 12416622745))) (node (node (lf 10330428900450345582600) (lf 855787295642878112) (lf 132507192058031) (lf 131953878499386)) (node (lf 11611218085) (lf 15906480331) (lf 140754603065534) (lf 11611218085)) (node (lf 11879702699) (lf 1810525) (lf 3227941) (lf 11879702699)) (node (lf 136901614182553) (lf 132506789404873) (lf 3391851) (lf 136901614182553)))) (node (node (node (lf 110512261243017) (lf 68723570810909) (lf 13355938164705535279146) (lf 3539321)) (node (lf 10805813397) (lf 4899528771) (lf 141303419363561) (lf 2031736)) (node (lf 10920724719606218145828) (lf 16040845519) (lf 17249018081) (lf 10920724719606218145828)) (node (lf 1080961229026328744) (lf 6510338079) (lf 3440955) (lf 1080961229026328744))) (node (node (lf 1695903) (lf 69823216705567) (lf 139104396091627) (lf 3539327)) (node (lf 10805829783) (lf 110514274869385) (lf 25233924152) (lf 139654889193596)) (node (lf 12550791339) (lf 132506252353741) (lf 3547567) (lf 12550791339)) (node (lf 12752191638) (lf 1585320401457348640) (lf 3162443) (lf 12752191638))) (node (node (lf 99516339658901) (lf 17114325167) (lf 69826438324327) (lf 138549740404776)) (node (lf 10805813401) (lf 5167996997) (lf 139104127525053) (lf 10805813401)) (node (lf 12684992677) (lf 123709622395033) (lf 3277079) (lf 12684992677)) (node (lf 2039993) (lf 1612349146651181126) (lf 3408225) (lf 2039993))) (node (node (lf 1270046982769180699) (lf 1153025970560958624) (lf 131407411994831) (lf 1638472)) (node (lf 98967590600869) (lf 15906611405) (lf 141304359002361) (lf 98967590600869)) (node (lf 11745452199) (lf 68725987057741) (lf 3162411) (lf 11745452199)) (node (lf 11584834534455804051482) (lf 128108608430249) (lf 3285391) (lf 11584834534455804051482)))) (node (node (node (lf 368669) (lf 12685107357) (lf 130857723322538) (lf 3391869)) (node (lf 14832607389) (lf 6912860231) (lf 141303419314385) (lf 131956831289446)) (node (lf 128104984289445) (lf 53331750395977) (lf 3187075) (lf 128104984289445)) (node (lf 11363464596172608782372) (lf 8523603999) (lf 3211583) (lf 11363464596172608782372))) (node (node (lf 1812111379) (lf 12819325087) (lf 139104127639725) (lf 1245208)) (node (lf 12819095703) (lf 128106595131529) (lf 141303956185273) (lf 12819095703)) (node (lf 1417261) (lf 22817767492) (lf 3195149) (lf 1417261)) (node (lf 1515577) (lf 9445746397716005191888) (lf 3375445) (lf 1515577))) (node (node (lf 1677910035) (lf 17248542909) (lf 69826438291535) (lf 128654940913716)) (node (lf 1008894837821505688) (lf 6241787981) (lf 139104060407996) (lf 1008894837821505688)) (node (lf 1433647) (lf 123159866572952) (lf 3162395) (lf 1433647)) (node (lf 12416622761) (lf 131407277777063) (lf 3162467) (lf 12416622761))) (node (node (lf 1286173) (lf 6644342851) (lf 140203773452495) (lf 138551887888456)) (node (lf 161635054764071) (lf 7449747535) (lf 17249067257) (lf 161635054764071)) (node (lf 16040583343) (lf 12839492374438441746460) (lf 3178801) (lf 16040583343)) (node (lf 104466222637226) (lf 136904835670185) (lf 3482023) (lf 104466222637226)))) (node (node (node (lf 1417373) (lf 12685058221) (lf 68727060930667) (lf 3506557)) (node (lf 4228128799) (lf 15436726471) (lf 8892402629997261095088) (lf 131957099724906)) (node (lf 8560118009301034107016) (lf 12396644407632502292552) (lf 3252619) (lf 8560118009301034107016)) (node (lf 11363464596172608667668) (lf 140202833862863) (lf 3547567) (lf 11363464596172608667668))) (node (node (lf 10109040946669330530323) (lf 2089151) (lf 1135039063399415980) (lf 139648178307096)) (node (lf 53328528793625) (lf 8560262142083443753096) (lf 136904768684216) (lf 53328528793625)) (node (lf 7315234853) (lf 6375923735) (lf 3326221) (lf 7315234853)) (node (lf 66524279021593) (lf 9445746397715736690848) (lf 3359063) (lf 66524279021593))) (node (node (lf 10604445847) (lf 12685090977) (lf 132507192090831) (lf 109963645616186)) (node (lf 11409866916) (lf 7315628109) (lf 210015244632126) (lf 11409866916)) (node (lf 7449468971) (lf 14832722075) (lf 3211553) (lf 7449468971)) (node (lf 136901614280873) (lf 127558852591782) (lf 3408231) (lf 136901614280873))) (node (node (lf 4093911069) (lf 4899512387) (lf 8855513644349823500462) (lf 128657893703776)) (node (lf 127005338443943) (lf 7449862223) (lf 141304224751857) (lf 127005338443943)) (node (lf 62125695672361) (lf 16980353229) (lf 3424565) (lf 62125695672361)) (node (lf 104466155389082) (lf 1117020816129196200) (lf 3506547) (lf 104466155389082))))) (node (node (node (node (lf 17314627602) (lf 68723570860077) (lf 61030076801067) (lf 3449251)) (node (lf 10537361557) (lf 1671365) (lf 1657386792662171728) (lf 1884262)) (node (lf 15503581351) (lf 16040714443) (lf 17249050849) (lf 15503581351)) (node (lf 11879686313) (lf 1826911) (lf 3309881) (lf 11879686313))) (node (node (lf 647215) (lf 9298010295745849426076) (lf 68727060930637) (lf 3441023)) (node (lf 4228112407) (lf 1477224663142154248) (lf 2039929) (lf 139654083887216)) (node (lf 12550774955) (lf 132505178595529) (lf 3449251) (lf 12550774955)) (node (lf 103366241058964) (lf 1843297) (lf 3342661) (lf 103366241058964))) (node (node (lf 1946361877) (lf 17114325179) (lf 69826572574823) (lf 128654135607336)) (node (lf 10805829785) (lf 15772278987) (lf 208915598770268) (lf 10805829785)) (node (lf 15906218155) (lf 188022797156374) (lf 3293455) (lf 15906218155)) (node (lf 16711622837) (lf 1594332549051342914) (lf 3195229) (lf 16711622837))) (node (node (lf 7969822190145161576584) (lf 1153025970829459632) (lf 140203907735759) (lf 136351925076026)) (node (lf 12148088997) (lf 14027432133) (lf 140754602934462) (lf 12148088997)) (node (lf 11879702695) (lf 6510321741) (lf 3309861) (lf 11879702695)) (node (lf 1531963) (lf 132506789404841) (lf 3457387) (lf 1531963)))) (node (node (node (lf 11275534473) (lf 11658617006051033448476) (lf 13355938164155175485482) (lf 3187075)) (node (lf 12684894365) (lf 5302198343) (lf 132507192074417) (lf 2064508)) (node (lf 10920724719606218145800) (lf 8781650092566125297862) (lf 17248952545) (lf 10920724719606218145800)) (node (lf 3959857203) (lf 69825498701903) (lf 3522875) (lf 3959857203))) (node (node (lf 1695919) (lf 1432179320012783646) (lf 132507057873101) (lf 92369177608216)) (node (lf 14966595743) (lf 114912455614601) (lf 25233924152) (lf 14966595743)) (node (lf 15772016811) (lf 132506252353737) (lf 3383707) (lf 15772016811)) (node (lf 12349390998) (lf 1585320401457250336) (lf 3342667) (lf 12349390998))) (node (node (lf 10470228117) (lf 17114325151) (lf 61030076833839) (lf 139649252048936)) (node (lf 123705863938201) (lf 6241755211) (lf 140754468831452) (lf 123705863938201)) (node (lf 15906218149) (lf 136904298930329) (lf 3424537) (lf 15906218149)) (node (lf 12416524441) (lf 1612349146651181094) (lf 3440993) (lf 12416524441))) (node (node (lf 12550643867) (lf 1153024871049330848) (lf 131407411994799) (lf 128656283091016)) (node (lf 1368103) (lf 8707854109071898132676) (lf 17249067261) (lf 1368103)) (node (lf 16040452267) (lf 68725987057693) (lf 3195179) (lf 16040452267)) (node (lf 11584825526706189451290) (lf 136905372803273) (lf 3408241) (lf 11584825526706189451290)))) (node (node (node (lf 630813) (lf 16980091067) (lf 129758144315562) (lf 3416479)) (node (lf 1302559) (lf 12027736546106405347394) (lf 132506789224625) (lf 136354877866086)) (node (lf 6789194545579406164104) (lf 62127843418185) (lf 3195139) (lf 6789194545579406164104)) (node (lf 11363464596172608782356) (lf 15101321423) (lf 3277119) (lf 11363464596172608782356))) (node (node (lf 3422724115) (lf 17114325179) (lf 139104396091597) (lf 131951596797976)) (node (lf 14966579351) (lf 128107668971721) (lf 140754200363224) (lf 14966579351)) (node (lf 3020251173) (lf 22817767444) (lf 3244301) (lf 3020251173)) (node (lf 31339638497305) (lf 8302034753247350751392) (lf 3391829) (lf 31339638497305))) (node (node (lf 2080579607) (lf 12819308721) (lf 69826438291503) (lf 131953475846196)) (node (lf 1368229) (lf 7315529805) (lf 2089087) (lf 1368229)) (node (lf 4228259887) (lf 136354006106264) (lf 3195163) (lf 4228259887)) (node (lf 12416622745) (lf 131407143297191) (lf 3195235) (lf 12416622745))) (node (node (lf 2214830107) (lf 6644359235) (lf 140203773452463) (lf 139651399532616)) (node (lf 11745435815) (lf 6375989323) (lf 141304358904033) (lf 11745435815)) (node (lf 8781505959783715651750) (lf 15101305037) (lf 3211569) (lf 8781505959783715651750)) (node (lf 104466222637210) (lf 1117024664621465800) (lf 3359091) (lf 104466222637210)))) (node (node (node (lf 1679517) (lf 12685058205) (lf 62129722712141) (lf 3539325)) (node (lf 6375612447) (lf 1646665) (lf 9445818464107209818288) (lf 136355146301546)) (node (lf 1400875) (lf 12396716465226540220488) (lf 3260675) (lf 1400875)) (node (lf 103916265447589) (lf 140202833862815) (lf 3490115) (lf 103916265447589))) (node (node (lf 1220629) (lf 17114325167) (lf 1135039063399170220) (lf 109962437656616)) (node (lf 53328528777241) (lf 1486230763086635074) (lf 1153058409375531192) (lf 53328528777241)) (node (lf 7315365933) (lf 22952001606) (lf 3162383) (lf 7315365933)) (node (lf 1405154423310975000) (lf 9445746396616225063072) (lf 3408215) (lf 1405154423310975000))) (node (node (lf 1253401) (lf 17248526521) (lf 132507192090799) (lf 1523770)) (node (lf 1351717) (lf 14027432139) (lf 210015244501054) (lf 1351717)) (node (lf 4228243495) (lf 1826971) (lf 3277089) (lf 4228243495)) (node (lf 12416524441) (lf 1071984270166769830) (lf 3424615) (lf 12416524441))) (node (node (lf 6241394717) (lf 5167947843) (lf 9372026984762365821102) (lf 131956428636256)) (node (lf 15503532199) (lf 14027448519) (lf 141304224751841) (lf 15503532199)) (node (lf 1369155862660497452) (lf 16980353181) (lf 3473717) (lf 1369155862660497452)) (node (lf 1548349) (lf 1117024664621220008) (lf 3252619) (lf 1548349))))) (node (node (node (node (lf 40134926082057) (lf 68723570860061) (lf 13355938164705535475786) (lf 3473785)) (node (lf 12684861595) (lf 13691846853) (lf 1657386792662171696) (lf 1917034)) (node (lf 1384489) (lf 14966972615) (lf 141303956250849) (lf 1384489)) (node (lf 16174686381) (lf 6510338127) (lf 3359035) (lf 16174686381))) (node (node (lf 148439304618014) (lf 1564735) (lf 68727060930605) (lf 3473791)) (node (lf 6375858207) (lf 1477224663142137864) (lf 3080313) (lf 138555109113976)) (node (lf 15772000427) (lf 132506252353743) (lf 3482023) (lf 15772000427)) (node (lf 12416508055) (lf 53332690051153) (lf 3227975) (lf 12416508055))) (node (node (lf 3556974613) (lf 140200551866543) (lf 69826572574799) (lf 131952670539816)) (node (lf 123705863954585) (lf 128656686547147) (lf 208915598770236) (lf 123705863954585)) (node (lf 12685025453) (lf 188022797156374) (lf 3326223) (lf 12685025453)) (node (lf 1515689) (lf 1892455) (lf 3318163) (lf 1515689))) (node (node (lf 7969822190145161560200) (lf 1153025970829459616) (lf 140203907735727) (lf 138550948364346)) (node (lf 12148121765) (lf 15906513101) (lf 1153061708313116862) (lf 12148121765)) (node (lf 12819243183) (lf 8389402717) (lf 3227943) (lf 12819243183)) (node (lf 34638710399019) (lf 136904835915977) (lf 3309933) (lf 34638710399019)))) (node (node (node (lf 13423018121) (lf 12685107381) (lf 130307900137643) (lf 3219847)) (node (lf 14832378013) (lf 6912811079) (lf 141303419347177) (lf 2080894)) (node (lf 10920724719606218129416) (lf 1712209) (lf 9482770506747171700960) (lf 10920724719606218129416)) (node (lf 3557187603) (lf 69825498701855) (lf 3277117) (lf 3557187603))) (node (node (lf 13825851550) (lf 1564859) (lf 132507057873069) (lf 98966247473176)) (node (lf 10671579287) (lf 128107132035269) (lf 25233924152) (lf 10671579287)) (node (lf 129205167055019) (lf 1080987069898670280) (lf 3178761) (lf 129205167055019)) (node (lf 104465954029718) (lf 123710025179297) (lf 3211601) (lf 104465954029718))) (node (node (lf 12080873621) (lf 12819341497) (lf 69826438324303) (lf 1474612)) (node (lf 15100813469) (lf 7315497035) (lf 140754468831420) (lf 15100813469)) (node (lf 15906349229) (lf 136903761928345) (lf 3473689) (lf 15906349229)) (node (lf 16711622825) (lf 1612345298024710182) (lf 3490145) (lf 16711622825))) (node (node (lf 12550660251) (lf 4765294659) (lf 140203773485263) (lf 131954818023496)) (node (lf 56628003282983) (lf 5436465223) (lf 141304358969585) (lf 56628003282983)) (node (lf 12819226791) (lf 8389369933) (lf 3309867) (lf 12819226791)) (node (lf 11584834533905444192282) (lf 136905372803241) (lf 3441009) (lf 11584834533905444192282)))) (node (node (node (lf 630829) (lf 139100906021037) (lf 130857655943338) (lf 3441021)) (node (lf 2214846491) (lf 127007486189767) (lf 9445818464107210014928) (lf 138553901154406)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 3219847) (lf 8560118005452542083208)) (node (lf 11363446580124630417428) (lf 17114603743) (lf 3309887) (lf 11363446580124630417428))) (node (node (lf 1812127763) (lf 1564847) (lf 139104396091565) (lf 136349643374616)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 140754200363192) (lf 14966841503)) (node (lf 7315234859) (lf 22817570836) (lf 3260685) (lf 7315234859)) (node (lf 66524279119913) (lf 9445746397716005191840) (lf 3424597) (lf 66524279119913))) (node (node (lf 1252017190694215698) (lf 17248542897) (lf 132507192090855) (lf 136351522422836)) (node (lf 1400997) (lf 6241755205) (lf 69826438225983) (lf 1400997)) (node (lf 7449485359) (lf 14967087259) (lf 3277083) (lf 7449485359)) (node (lf 16711622837) (lf 130857454854342) (lf 3228003) (lf 16711622837))) (node (node (lf 6241361947) (lf 11880144576919061954627) (lf 9372026984762366017742) (lf 1835104)) (node (lf 1384615) (lf 6375989319) (lf 17249067249) (lf 1384615)) (node (lf 1450033) (lf 16980386013) (lf 3375413) (lf 1450033)) (node (lf 855787295844155546) (lf 1117024664621465768) (lf 3391859) (lf 855787295844155546)))) (node (node (node (lf 1679533) (lf 16980091061) (lf 62129722712109) (lf 3359103)) (node (lf 2080595991) (lf 44535120453701) (lf 9445818463007429755056) (lf 138554169589866)) (node (lf 58827831877675) (lf 123709085573325) (lf 3293443) (lf 58827831877675)) (node (lf 103366442524836) (lf 17114587343) (lf 3178821) (lf 103366442524836))) (node (node (lf 1677893651) (lf 17114325151) (lf 1957999) (lf 123156577386536)) (node (lf 1297054836638056472) (lf 1486246156383649867) (lf 1153058409375531192) (lf 1297054836638056472)) (node (lf 90673421238059478307651620) (lf 188022797156374) (lf 3211535) (lf 90673421238059478307651620)) (node (lf 1515701) (lf 7181492323) (lf 3424599) (lf 1515701))) (node (node (lf 18143619768341) (lf 17248526497) (lf 140203907735783) (lf 126456320278586)) (node (lf 29140078370853) (lf 13758980293) (lf 141304358887647) (lf 29140078370853)) (node (lf 7449468967) (lf 1663131) (lf 3293473) (lf 7449468967)) (node (lf 16711622825) (lf 130857387475110) (lf 3457383) (lf 16711622825))) (node (node (lf 4093878293) (lf 5167980613) (lf 9372026984762097385646) (lf 136354475212896)) (node (lf 1433767) (lf 14966989007) (lf 17249050873) (lf 1433767)) (node (lf 11879702697) (lf 139103322218701) (lf 3506485) (lf 11879702697)) (node (lf 33539064504365) (lf 1925227) (lf 3375481) (lf 33539064504365))))) (node (node (node (node (lf 145140366901257) (lf 68723570810925) (lf 13355938164705535475754) (lf 3506553)) (node (lf 14832345243) (lf 1630279) (lf 1657386792661942320) (lf 1966192)) (node (lf 31339370061861) (lf 16040714439) (lf 17249018097) (lf 31339370061861)) (node (lf 16174686377) (lf 8523620447) (lf 3391803) (lf 16174686377))) (node (node (lf 1433759) (lf 69823216705583) (lf 13429734148749316948012) (lf 3506559)) (node (lf 10805829787) (lf 128106595147973) (lf 25233924152) (lf 139654620758136)) (node (lf 129205167038635) (lf 123709085556937) (lf 3514795) (lf 129205167038635)) (node (lf 12752191654) (lf 1585320401457348688) (lf 3457353) (lf 12752191654))) (node (node (lf 3557007381) (lf 140200551866527) (lf 69826572574767) (lf 136350717116456)) (node (lf 15100813471) (lf 1679437) (lf 208915598639164) (lf 15100813471)) (node (lf 15906250925) (lf 136904298930377) (lf 3522835) (lf 15906250925)) (node (lf 1515673) (lf 61029808365639) (lf 3375457) (lf 1515673))) (node (node (lf 1270031589472165906) (lf 1153025970829394080) (lf 140203773485287) (lf 123158724870216)) (node (lf 99517413531813) (lf 14832738501) (lf 140203706269886) (lf 99517413531813)) (node (lf 16040468655) (lf 6510321693) (lf 3457321) (lf 16040468655)) (node (lf 11584834534455804051498) (lf 136904835915945) (lf 3342701) (lf 11584834534455804051498)))) (node (node (node (lf 13423149193) (lf 12685107373) (lf 130857723322570) (lf 3375485)) (node (lf 12684861589) (lf 6912794691) (lf 132507057856721) (lf 128658296356966)) (node (lf 128104984289447) (lf 62128917192783) (lf 3162371) (lf 128104984289447)) (node (lf 1482805) (lf 8523604047) (lf 3162431) (lf 1482805))) (node (node (lf 1543675923) (lf 12819325103) (lf 139104127639757) (lf 109961363914776)) (node (lf 12819095707) (lf 128107668906181) (lf 141303956185305) (lf 12819095707)) (node (lf 15772115115) (lf 6241689621) (lf 3178765) (lf 15772115115)) (node (lf 12752044182) (lf 123710025113761) (lf 3342673) (lf 12752044182))) (node (node (lf 1237015) (lf 12819341489) (lf 69826438324271) (lf 126455917625396)) (node (lf 15100813465) (lf 5436448837) (lf 140754468700348) (lf 15100813465)) (node (lf 8707709976289488486564) (lf 136354476007624) (lf 3490073) (lf 8707709976289488486564)) (node (lf 16711622809) (lf 1612349146650951718) (lf 3514795) (lf 16711622809))) (node (node (lf 102265185861787) (lf 5033730115) (lf 140203773485231) (lf 136352864600136)) (node (lf 161631296618535) (lf 6376005711) (lf 141304358969569) (lf 161631296618535)) (node (lf 16040452263) (lf 8389369885) (lf 3522861) (lf 16040452263)) (node (lf 103916399583387) (lf 132506789159081) (lf 3457393) (lf 103916399583387)))) (node (node (node (lf 147339658756124) (lf 139100906021021) (lf 1941613) (lf 3473789)) (node (lf 2214846487) (lf 13826064583) (lf 9445818464107210014896) (lf 139653412798566)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 3227907) (lf 8560118009301034123400)) (node (lf 11363464594523139899412) (lf 15101321375) (lf 3350935) (lf 11363464594523139899412))) (node (node (lf 3422740499) (lf 1564831) (lf 1135039063399416012) (lf 138548666662936)) (node (lf 1318945) (lf 8560262142083443769480) (lf 140754200232120) (lf 1318945)) (node (lf 7315267629) (lf 186923151294484) (lf 3293453) (lf 7315267629)) (node (lf 66524279119897) (lf 9445746397716005126304) (lf 3490133) (lf 66524279119897))) (node (node (lf 10671562903) (lf 17248542881) (lf 140203907735787) (lf 139650057355316)) (node (lf 1400999) (lf 7315497029) (lf 210015244632158) (lf 1400999)) (node (lf 4228243499) (lf 1810587) (lf 3178785) (lf 4228243499)) (node (lf 101716973658265) (lf 130857454854310) (lf 3309923) (lf 101716973658265))) (node (node (lf 2214830101) (lf 1613893) (lf 9372026984762366017710) (lf 126458870415456)) (node (lf 11745435815) (lf 7449731143) (lf 17249067233) (lf 11745435815)) (node (lf 62125695688745) (lf 15101304989) (lf 3391797) (lf 62125695688745)) (node (lf 103366643761306) (lf 1080992019110232232) (lf 3424627) (lf 103366643761306)))) (node (node (node (lf 13691617436) (lf 16980091053) (lf 68726792478797) (lf 3383707)) (node (lf 4228112411) (lf 44535120453641) (lf 811059) (lf 136355548954736)) (node (lf 1342130966160048171) (lf 132505178595533) (lf 3350935) (lf 1342130966160048171)) (node (lf 103366442524820) (lf 17114587295) (lf 3195205) (lf 103366442524820))) (node (node (lf 3556941843) (lf 12819325103) (lf 62129856929895) (lf 1376296)) (node (lf 1297089471455674396) (lf 13893214411) (lf 2072701) (lf 1297089471455674396)) (node (lf 11879686315) (lf 22952001558) (lf 3244303) (lf 11879686315)) (node (lf 12416622761) (lf 6913024067) (lf 3473751) (lf 12416622761))) (node (node (lf 10330428896601853558792) (lf 17248493729) (lf 132507192058063) (lf 128655343566906)) (node (lf 160531650773029) (lf 14832738507) (lf 140754603065566) (lf 160531650773029)) (node (lf 7449600047) (lf 122060556288154) (lf 3195173) (lf 7449600047)) (node (lf 16711622809) (lf 136905372803303) (lf 3506535) (lf 16711622809))) (node (node (lf 6241361941) (lf 1459208065542299714) (lf 9372022478413690945710) (lf 138553498501216)) (node (lf 15503581351) (lf 16040730831) (lf 141304224686305) (lf 15503581351)) (node (lf 132503030849705) (lf 139103322218653) (lf 3522869) (lf 132503030849705)) (node (lf 33539064504349) (lf 61030211084331) (lf 3408249) (lf 33539064504349))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x103a2eac3e107a910fe1de8766880b10fc20245c38b861a1a2e9c30908fa009c1d045d18912123420745cf816601622e2c6c50cf1170e20c86848b2f08b438140178b2e005a012c5c50049000e2e280028abb17142ae45358bd214d228ec5e90a39146e2f4851a8a8317ec2a045178bf6145a2b0c5fb0ac10f0e30683c28b8318342e1456b8c1a15aa2afc60d0abd150e30585428b1f182c2c745698c1615a22b7c6030add166630985f48b0f184c2c345478c3e151a09ec599027900e62cc80388b1716642c542758b9e09d22cdc5cf0b8112862fc84a08adf17dc25045478be612821e1c5d30785150e2e883c28a8317541e145398bae0f0a13ac59b04e904f62b7813c8073151c01c40258a86009229ac5410049005e29c80168a6714cc00b451d8a6a005a001c51d0005146e28d80028a2f145c00144338a0210ca3ddc1e10f751ede0f087b68f3f071c3cf47bd89fa1ef2162c2dd05891f5e00480628fab084c3b747d3876e0ec406783528fa3125c17f849c8be30b0c234840e8bc717c42f146118c2212a23e7c00900c915e630185788bc3184c2f046118c2217fa3e6c329076d1f2e215842d003d1f2621784cc8a7714ec01247c786d6082426347c5871a136a3e1c07f032514de00b85c50a6d1f0620c84c48f7f1bec2dd472f8e5e1e1a289c513000516862fd85a08b3f18342cf47bd842613323ddc3f1069a12ea3dcc0d703e11ede004834d00c51846309861109891ed61a684b88f67119c27347b18892135a3d7c12f03e11eb61f684b48b7b180c2de833e8d730e1c19f4439809e06b2042c1f903e2021435c4437886e007421c47ab81f6069a3d4c101035d1e9e14684a50ef20d0a03cc6150b960dac03c84c686fb0df41bf801e8f4b096c12881a68f470c5c21f841909051e860d0819d011e012a3cfc23700ae06a22fac5f509411e76162835e8a77182c29d475189421d4419d479788ba1e5a3cdc02500aa15042f485488f33062c0c84753808a1d4a2dac6030b691d5e3ab83308a97180c2a5407980f20ea23cbc4f509bd1e5621e84108f270cec1e485bf8bba16fa2e3c5c709ad1e4631284870bdf17c42f7478f894a1cce39983308f1b110c14686db09ad14fe29f80248f170a341a0478989d61d022e6c5cf0b991e1e20c84c28f0b080426347838e5e131a3c0c6ad094d1dfe221877d8e6e135a3bdc7370eed1b5636a8024832b01140ca45db862e0e9a2e3c6230b73180c2ed452b851a0c5c19d85b90a56171c1d347518b76184c2fa47158ea212a2300c7150c011de639585fc8eef110426b4775887a135a291c5230b6a0cca355c4a10d5612aa3b9c10107b91dc608083d88edf0dd4267476d88920f223b5c4410ed30e1c26b476788920f2a2b2c1bd04d514f61b284c28a27183428945198a7a0092077c0250a7e14642b280ee8ecb01040c94763808a0cd23b0c23909c11d7e07583ca8a5f14bc00b475d8e16131a356c6ad0c011d6e02283328a2306dc254450f8a22143a3acc28d06751d5e35685b48eab129402287518ea2181a3a9c6190ea3149c199470b8e1618523a7c0450325148629086108b53182c2d4474d85ba0a0a0d2c0d3034a06822dbc2210b6d1d2e23080ff07ad10d6173828288671d1c21a84330d76007c3a4c221099d1d1e26584cd043e1aea3a2c1b30e87001403046bb86f61aea3a0c23909c51cfe1a483b88e7b12740b384948b670cd42d985218a421cee2ff84a48e73136c39bc6230e1a12922d3c5f10b4d1cd607d81aa8e671bd42ff4731839e12da397c61d0c1d1b2622b86c88db71b6c19d472d8c0616f2395c61f0b71164e012822b0a8217a42c9431d863a0baa394c3bd05e30a341e442ef85de0bc2393c17d04c11516106819c8a3f009428f85448e4b08040f44723862e0eaa390c21d099d1c7e22884d68e1f10cc387471d845a06a238dc0fb07ad1c661c384da8e2f05b401647158a46172a389c38b07560bc617884d68e23075425b45778c2615da371c6e309ad1c3e21a801e8a9f173c2a7470d8a4618022a8c60b0aa11c2e2918601094d0be626d82f909b1154e30685528ddb12a437684da8e130cec17b84d68e0f061c1344567838606a2292c5250acd1c1625085750c3e17ca381c21303e51c061f386ff83ba12d237ec5ff0df7184c308457f837a06a2294c5290afd1be62ff84a88b6f087c00f45278a4e16da37bc1950b6e173c2be46f58c2616ca379c4430de312b4377c4d90ddb17f430ec61f0c391b8e371861c8dd717ec2b246e989fa1b9e0e484b48dcb079c2c2c52b0b091b8e29585fd09551b8627584ca8dbf072425b46dd85220cec17c83c88db716f430186228db3075436bc50709691b5629f85a58bf61692369c4ab0d871b0c2bb46d1838606aa170c2df05c11b3e13782c9057609fc2d4860b0b391b2e18386ca8d9b04bc20a46cb82e200b2364c4ed09bd1b1e09481f88d8b10fc33b42e185c2132a090c12103e91b0e30985fe8d83129c33e45dd8be21772358c6b100051afe01d83328d7b0a3433345158a2a00fc28980028d770de400f46b9882210540a682e1003d14f629e8531802e145429846b7887e0f2a287c50f00051ad600180170a1e182c29744318bfa1292217c431085e007a359c20d03e51ac601285130c1a14f2357c53d00491ab626185230c291aae2f9861f0bf9) (q (ReplayFast.packedGroup 6 0x1b0633e8229044e0e1c03b83328cf319f43238801101518f6039870b0c7a06d436086790f8708a411388048e17202403946f786ca1c2a039c0730d8b1cdc344460387520e9c04b80bd062a180a324c7db0d49169618b85db00f60eaa20dc3130836120a149c229044e14fc2d2833b050e09cc1ea829305360fea306c0bd0a6a156a2fbc0fd034d15661e386d48a730f54341450183161832039c0730ce907b641781ed05a214c21b3c22704521bd413d407383160254039838709b6135c11482270a72192432383670a02191422286af0aa61fbc2fb81b70a221b0c2ac45f789ae136c1138229088a14d42ad80bd094a135c22184db045217fc2fe86070b321cac2fb455983fa062c2548799101e17fc099858703d514e62ac836706c61a2402284db044e08a426b818b0a221b4c2ff86f50d8a14dc38f844d0a7118360ff87c28ab30d9c2ac86888bef173419d83ab04e60c5c36a455989b6089c11486d30ab107b626a882f09060b6429840b9823e07b2039c18b012a01cc1c384db0452089c05c86490c8e06dc28880450a0217fc30386450aee17342058193074e07f42fb40b989b6089c11484d7031620cc35285010d3e111441780b901ba1bda05cc05b0172172c2da860c9067144436286070b9a1ff23b2c18b03fe1d92362c1b30a221b4c2ff86f50d8901ce04a88330c920e1c26d84d70452089c21e85010c8a1ddc22280730c8520ce04a838709ae10f426d8227045220cc35285010d3e1ddc222869b00e714ec2ab80730b6a1cb414e88378bf20cfa039c18b0b12172c1d480bd00e207fc039842f106b07ac08d84109067136c11382290da620cc2acc7db0c0e17342ac4833836a12a4361840a8da706d43694095812a1932418c203098a04d40f347df888e1f7a417c229044e1aba416c4db044e08a426384c3074e1ff410182d30a3120ae1f586e68bf70bdc2fc409d80ba0ea203bc7fd075214ec03b85fa806b027401a80668e171c2c3c2481f82a6042a40dc09f10391b962978551103e206c033436983161b92188c369062120a6017833e904f03740cb482587161ff417783690c160eaa411c401023d20863f486b4903f00d419f481d83161fa40c9851d0062155403346d38da61fb204ac0950d19206e04e833e90331e7c01648178a6e15b408f44038316185430785790ade16140f481e70806047c00880dd00ce00fc0cb48158316080440982f90c4618842bc86fb0b0e102c3f4878503d20db440785510a5d204e0c582010a6a14ec2aa88130f0a13141b6836f0a5e1b963f481350dca15d2409c18b0c2a183c2bc8585101e07a233cc63d0316080433e81b50d8217fc2fe86fb0b0e187426281e709b2105c1ff811b087a104433c480b86ca1e14307861d09b60e2c1c684d90402062c2c281e702b2202c0f44811808e065a407c18b0816064c01f8066901b0d943c2880b8c2a16d43578553053a1fdc033429d807e0cca04ac095053a19d225dc3eb09751c261c787088db70e3c36d871e853b0d943c2860f0c32173430a872d0b6a062c1c383a706760a742a3480986ca14843c24807836a129c402c1b5031608042ff85fd0df615dc2c38785098a1fb4205819305b200fc29785330a2e151c2a885690782019c401c11f03d520061b287850c321734307861d0c2a15e42da82270452062c100840b0fd2064c01f827b0ffb0e2c3fe427b8a7609ec3574095812a1932362c53b0d5e1fbc38a8043007a09ee297827b0a25025604a867485ab0ccc16a8334812b0254345460d8fde1d6a2fcc2290c190256346863f012a1b140da86888ab3156405e85f882ab05540ae81088a73166419a82710a711ffe01f871484f709ec19845598aae156429d87ef0ffb0bbc1d347e18ff6047a362c0950c7e1b141c381b30e8e135c31285ef082e1b7c21986310d0e0d3424183170cd1025636280948e9303ac0d346c58e8e0884219842f099b1a1c2208684812b0e1c04a422186f61d2204ac63f09ae188c2bc87e9044208a426b80210c4615e43f4840b0316189c2e686210b0e133426781fb032607a40f3803f012a0ea41b1852f0fc215ba266c18b09ae0d8436242218c7e135c266821f0442188c2bc840b0c4a17bc3fe86bb0995133631f84d70c4615e420584cf099a0dec31285ef0ffb105c3878687090a120c0bb85f68ff70f042b747f986ce1fde02383328817062c0ff804703250b3620382cd08151fd62a9856b023e07ac0188066854b001415247038c260de41bd87028fe707a43f8c58b0c511fbe1b383630a611fb60da87e983161fa22a6c5a70a991bde0d980450dee1d6a3f5c0ed0d610c4618883a68fd307f406e819081e303c408546c58c46189c2da872d0d8a15ba3c9c28d0f251f9e0ef84bc8fcb188426b47e3860e0a5a3f0c5690a1e0f0408f47df82ee121a3eec229044e14623edc1b5094d1f661ef84b48ecf013c0d446d5844e135c17b86d505251c0e21785b709991b162e6833b074e0a761398333066200fc14e82cf0b39187e0c585988c27132c2678221085d167613f850f0b391836113879a8c1702f4301c51d0ab517ee2ab80bc8bf30ea438983630a310bf617e8305056d02ee0978084817319f434f863507520e9c05d80b90bef0c541878518821b06e4002810c8beb05ac0b780d88be703fc1ee45e9825e1f2c20845d78f96) (ReplayFast.packedGroup 6 0x14042118644862708040c581b5094e17fc2fe86fb0aee161c30e8785098a20cc1b385010846106418981e70fde1362189c5010bb50476100818b0d3e06d43ed86d30bfe17f437d85770b0e18743c284c50a020b6429b85e5084e1f0c083c1e707fe136202ac0b90402062c40b8055023a041c152c4db0c46188439686fb0b0e1e14262883303d2108c03a86e4820f041c15281b30c6a0d24337828b84e2188c310872d0df60cec145837e84e3025426b877708861114138837f007e18542fc85bc854b0a941894107836a129c15285fd0c3a136c08384d684e7089c1148806820f11143f48201094e17fc37d8785098a140421187dc80ab205c05c811d0402062c1b881b5036618d4067805509b6188c310872d0df6161c3c284c51066079c0f484170846106408d80750a5e1a6c2a88569006a10441a28413060615bc1398543023e0f140a8847c80ab0254113822906e206d40d98635036208040c583c30c461884312872d0df6161c2f78785098a20cc1bf836f06da1064222851d0a6e15542a4856d00aa041c0cb4055807e0152083c18b020e047c24381eb05da00d41a243c38316135c3bb8443088a09c401d803f00ca17e4007829b06fe1854396856f068a09cc400437f8f0a20cc1be4271905e062c31e837d0f0a18542da856f066e09c41e1437d86de0db43ee43718402062c15287e90626136c31186210e5a1bec2c3878503d20dbc1b686e48627089c3f482010626188437d85870f0a13141b7836d0832176a189c4d7088a1ddc11382290fd2062c1008193105e0c4c2dd840b0c821fd43c2858b0c350c4e0c5820103261bec2c387850a021fd2152c201031615d429485850c3a186c30484db09ae1ddc3c284c51066129c21e84450d36105c21187dd00ea20d208ec69f036a08040c587db0bfe17f42bb872b0c3a064c3a7833f10520cec26d85fb09ad02e631f80b9102e04741b886a1054a0a720bbc6af105e05da152c3a306960d1c31b8671052601141c8838f0c460d9c35785350ab60a942be85270a9e1d6c3a2807b017d0a9602281b3081619e405f831304fa1d142a682a486e31a1c14e8347069614241c8838f07460df4220837f0af615d42be85ef0c3a149c2a783670c6219a435780450eb6106c2e0874500f60dc21bfc37f0c4618c4149866886ff11041b386310cd21abc33c82930bda106a1bec13d0d090a4e00280450366062c2da854b0af215bc19a805f0eca1fa413e827100a21ad208ec0b9102e1a1c345818b03da0a4c1be86230c4a18a42bc85ef053a0d2c3428441023a19a4318841b03661d9429987fb0e5a0cfc028851686fb1ddc342429d8a121b7a149c50902790a2626b877708861a3a0f6c509068e1b7a05cc0b90c7d04f6309837f052502e605c829d0d0e0a2409e81ed0d110d9e11382d5888e13620f6c1b5094e17fc2bb87ed0bfa187430285ef05aa11040f684d885ab1c0c34242a1819e071c132413d8d120fec0da84a70bfa187426b8443087a1cac19d82870a7102e609e868701721a22149c6130f92087c1be40b9836a129c2ff85770fda17f430e86050bde07b405c81798882136205cc38f072206d425385ff0aee1fb42fe861d0c0a17bc2c386f503da136422380b8827b0a4c1508688823b07f406e8179023a107409e41ff831607fc40842a18536062c0da84a70bfe17f4395861d09ae110c26d82290b320cec13986d485271a7c0da86ed052606d437c4293853608a40c587db0bfa1cac30e84d706761664139855885131a9432485ff0c0a17f42f785a70c3a0a4c0da85770fd21a84338818b07220e3c0f684d90de6110422386af08161664298831304fa0a8414483c2852719242fe861d0e5617fc350818b09b6135c21e8443088a1a541498598853b1e4440b40b98d5e15ac2a987ed036a102c29882d5031600fc03380b883db0e3c2bb86f5081607b414e83668f23140c3454177888e05dc3c8483986d620de10284c69067080c413c4250989027631186270b6a1cb42e68333013a0cfa40dc53b0a7e15c4375881b01e1209609c84c4903705ec09b820309891e463c884d880ab015419f48178c9a01cc34648138142100a405c0a11025200e1998331008e09f43ee470b86da0dbc40287dc8d8308043c284c506da0dbc2128645871e1f72039c0730ce919060c582010e9e0db41b787dd0c7a00fc41b463b85160cea2edc5370ada08040c58802812b08042ba85290c3a186c26b8785098a11141b6836f084a1f7203bc227045220bc3ee841b0fe901ce03980950e1601dc1b287850c2a183c30c872d0c3a17342838645070e135c2ed843d088618ec360864080ef1c2c03b880a8807062c307858503ce056401285350ada1554201474f83661d3a03bc387102e203c30c85cd0c1e187430a8579044e08a440d863d06ca01da40dc80f0c321734307861d0c2a16d41b287f7044e08a4412860d0751205e100818b0366203c30a85790e9d203e1b287849007206c401480d8ade1852404c107090d20160bc84250909200626d82290daa17e41a247ef888e205a385c073012a13f434546c187ca0f54143833a89730d341f281cf097119e60d987650fd214c231ec18b03fa209a039c0730c7a191c33c81b30cfa0d943c286190b9a183c30e85850c2a16d4100818b0d82136c26c81e903ce0be41c681591019))) (q (q (ReplayFast.packedGroup 6 0x11c4273830507b9082e09d820a8dcb0b5c29946dd87c2117c14a83da8dab0e74369c39f00591b0e02481d3033d1b0625286070b9a17f430e85ff0df60e1c1b287690f8e0ea43aa87fd09b602640af860c8c7706ac1ec863b07ad1ade05985668d5b13f438146798bbe166c1c387588a930774283854888e711cc273466f815a01ba03ec07d0a61192622486508773033c1dc464588c6137a320c3ef09390e0611e823b0059006600c838085530aa415582ea8c7b035c0fc463b81621b2a23bc16f005902e60c780b8804b0414012407789a601da039c18f00e511d623a802b08ed109e10484268173041405c402589a6009203bc18f00ed01ce26980728c6f0ef43b6462f88ce0f72314c1351045189639984ac8c371ae435446138426133a2fdc5fd0c3a1daa2fcc4fd0995090e12181a6856f0adc2fe45ed87161c7a0ebc1d7034117ae10084c48bcf03d40d345e581a61e822edc21309a117063c184d88b7b16f431144298852132a2dfc4db01460cfa2d3c36f098d09f61b6827d0661163e0e287aa83471cac30e87088097012c0d1458d8c3a1dd22c5c3650d59161620c87568afb0d943c3457b8f460d942f586fb0f0d15e63958402856f1cac3ac429985320ada2bac22d0aea020c3594575837a067a2b5c187092d15661f686fe8aaf04bc209455383420674047814d003d0b560a982d48a9b130c2638423040a14ba048c2e90122007a213c201040e08ac2c7852e854311cc15043638656142c1dd4315802e179c21342bd862a0d8c15e40898112099a15ec387074d09d636e828f057a09d209ec5030279152e0e2822d0f5515261f684bc825b11ac096454788ce13822a2c0ad00b1150e1f1871a8a830e3c38f453982de138229ac16304d114a60d381ab046e016228ac44909b1144e192849489770d94198411587ce0452257c3bf0a2d026e236839d09cd026604c809b09b51226273848909c511360e38058884b03ac0d7441d831a166220dc4f50ec100e601f803888170bd41e44403871e18ea1ffc50709750f16226853a85df0bbc18c43c3840e209a1bfc4a906fb1de41a0437186da130a137c26f0575082e28e858d04150da62a38430868b059c0c4433784521f1202ac1b700a90b46281876e859f0b3c16883308627020403e833285ef11141c584d685730e54271412d825a1042151c5090e2107860f084b6816f0a3400280450af615d42be85a70e56149c2a782a30eb20ccc3a2830d07060d8405b83b7095e0eca152c3e5052d0a8612484e085270d042df83cc85170fac15c4273851e0a44358414183e605040fc4191893e0642138c1c3034d07fe298815882ef074c2a2415985ea0294357411581f6073408a4133877a1ada05cc0b904e61a2208fc45507ad03c60bd80f0812b0dd404a40b9817201da08ec2a10c6102e6219868a8143061424d409589fe133a03bc0250c7d015602285110d86064a01ac133023d009605c881700aa01dc0128095053a0d2c1a38201014206cc01a862e8143062c100838f078a183c2c2861d03d2204c26c4095804a01dc26a838f06fe185430b860f0b6a17bc2c2861d0e16201404a8333084607fa04ac4d509060bbc11482270a7e062c10084d50e1620bc2da80a1059e025419b87fb007e145a050c70b100a0f0a04ac01506e1009603b8095053a0d2c31981b30402062c08e86150c1e15e42c2861d03261fa40f381e909b20be401f80a102b214fc01285170ada1f8208ec2010f0a13141b6836f06d214dc2f284270316041c2bc87fb032600fc41041078b12188c083409580ee08040c583a30452089c14e834b068e18cc336874f008a0e3c149857d0a7618542a785570f0a1d141b780be80ef08040c5829d06960d1c04a82a500ee06cc145862e80ef062c10080770c2a183c2bc861d0e9e09c204ac201031618cc33681b30e9e0a4c002857b0aea151c30a86230a4a1cac26d84d7067608a411383c705ee206a03bc2010f0a1314419841900ee108c113837d012a11142ed87f109ad01de11382290316140403a85750b0a18740f584d7088a047c012856c80ab02e4100881700aa0474189817700ee0d140d98635069219bc01ac391071e100c100818b0f0a1314419836f06da106428e85330a62155435783670c461884396856f0b0e07a4033803500020d041468540868b0c4c03b834506260f1403bc4d500ee06cc31a83490cde0e3c1bf86150c2e16d42f788050e16200a0ffc0470fb901de26a820103161b0430a86170c1e15e42f7858503261fa43a7840b0c6a0d24337838f00ed05de0ff83ff023a0c4c1c1820107220e3c0bb84038c1e187420184d882ef06cc31a80cf04021e14262883306c2108c1d9830d06de14c40bb43ff83fe04741ff8345868a183a1ffc11d078b08043c284c508460dbc1a28575072208040c58815103a1fcc1b343458402062c2c2861d03d20d9c17c880a83ff04741a286c10c2a15e408e8313036618d4360860f0b0a185c2f78615019e13541c18201071e1c2c1e28483084610943ee880903fd0f1641785b5044e08a40c5830d07660ddc1b9801f02620f0c1678371066e1fec28a43c38fee1f721b8c18b00260b3c3fa8336868b04741a285290c361b021a2c201068a183c2c2818b03261fa41138229081600fc1c7882f0a8e1fd41e08512868b1fa41008785098a) (ReplayFast.packedGroup 6 0x2b40d4417380b206a20b4c1f30f720d6c3c18176822313c427184e1073a17d423c40f387ca0a02041c0730bb601cc0418283003a012c14083ef01d20abc3a6828504ee115c1a2850b090613a2041c08305020abc153874d050a01cc128827707ea05a42ab847508ae0d14185802d0ace04a4079811102e505a613b82b908ad020e03985db05060074025828107d203a41f082af054e1d34142807304a209dc0b485570336020c22b839306160ecc1d883d104be069a0b4c04b0506007414083e901d20a9c3a6807304a205a40f742b78a161f4a0f7c2b703de1ee4376817683df07bc0fc80d906b60f4427345c5825e07e22b3c02d01e605da15bc06d073e0ada0cdc029004e01b423d81f901ae0f72025c07304a20a0c00d819b009513a601681770bea058c24d419b81a603540f8819b034d0d16036839706bd0ae61ca85c483df07bc09482b70d461b4a0bbc7c50059020e16e85f50059012e1068177009501ce0398083086a17e2144c0770c99034608181a681070344039828107e2020c3c8807305020abc14e408380e60a041f283eb086a034412882b903aa1d342b38271015a03ac0698083033a0e0c2e981fb081e1a2c2e382e30c1e1874144868c857301cc14082af0545099e1a582a281a3034403984e9086a132a068c25100e60ae414182810036007415783eb07e213c438884e309c21d841cf834504c6099c0ef80d089df1a841b2867a89bb174434a42b989de0ae2241c393076101be037835e88fb106424240ad816602b41af40a7872e0d7c05383b688cf051411142c581fa00b215bc4e7058a0d7a09bc487026e120a12dc2b7094903f607e81ae8113023c044412b808a16ca039c073086a132c2818073086a0a0c00d8281055e132c2688467043a096c12e812b009a1f3c385446780e610d437042dd8be600b2095c4d1043a1e42039c07304a20b7421a828305020a143a6801b055e103c20984dd01ae04ac23383970d89119e014846708fa0e7c2e745d186ca19da233c46707d21e440d285cf8b9e0d7a095c06f02560c241af44dd881e05ac20940e181c20362245c6610f0a194a0b4c7b30be2151c1cf84dd0c5e10440b4802c85bb01cc1288277086a0a0c14082850e9a0a9c00d801d055e17441f482dd0d8a0e0c1ca848a8d8b0d7c1d980a700dd17461fa85d108ae0e5c1c9802d0be603fc2fa81a501d117461af806f014e0ecc22bc4570c9d122e34686990d8a135a16ec2dd08af1dd434542c586060b12039c07304a210d4140874d07de103c20985d108ae122c22c80d502561fa41cb82ac8fd31e440de826901861e8236ac20103d519be09584108b9f02b406b81ae80e7094413b86d5086a0a0c14082850e9a0abc1f083ef00e506960d781a70382173a039c01b0cde1a3403983970726069401681c701fa01640d741a5834e03f4016407387061e4403981a9034e069401d87e38b661a22337c35f00de19bc05383b30afe1e423f0c1810059192608181ae80e701cc33181bd102d01ce03981b1094e17f430e84d7037a1922156c2af055a0ec236ac25109121b5423284f509c11f6e0c0849a8f9310d41d846998d32110c220868e8d331a442248698833f07540cf430b87260c2a32bc1270825192e33187850ca918e632586570e9e18e23c3c377003d19463c286530f0e194232fc7870cbd0b76344873b0f8e0b72128c43504a1193e3c7868885bb1bec261868a810716c40de82dd0342020c1af46498c92193a2c2c5850d490b8e2e184c4850b0ab41718284854f0a9c14047c78b861a2a3e2c12901b115861228247005908fe11f802c84a309443a680af0ac11f0e285849a815f02d4057835e80e701cc32d4791902e196a041c08300dd1c960c587248b8b13dc1d845b18432118e0de819c84a308b4014822504ee0a0c3a6828100360abc03786a304a20fac1af838307260c2420786df09fa1a2c2e185b10f86136c31086fb0eea130a128c22d00521d34141801b00de1a8c14082a7044a09dc231835f07260c2420787730b8a134412884ca8d470e741af44638e9a089413b846306be0e0c1c984330f221a8a3d1c6850d0619a414686368f231ce4344476d8d0a112434146a38d4e1aa43c8868088c70e74231876c8d3b1aa41c3867e8b8f1a8c34885c70d3119b6348828d0cd917ee34283bd0d0516162c2869e8b8b171435086a90d4a1a7433f85fb094917163d18585094a17fc2fe86f50c3a1f0c26c87190b891f0e25d86808b0b1a6c2c2867c8f471a7c33d879186ca1e3a3c1c55708ea0c2a3bcc3870ce91dd61b286748b6316c430e84db0d1916161b285848edb0a0c14082e3054e0c2a3b2c01f0582175a3b0c01b003a088a1dcc50b0771112e076844b07950b9e17182e7077505f60be8757846a09a22cbc18707c6045a10fc6bb043e0dec1ba8597045a01b41318267038e034238dc01f04321c6a39fc32b0e7d06b602b81ac8eab08b40f9458f8c76163a399c2370ac308d4016444f8ac214ca0dfc1bf0f5502360818249034d021e17484fd010e099c046801f028607c2043c2e9028e007c04381f2878b113c1e2437d86fa129238dc049033d086610d8219003d1c2e07a852888e7092423945c78892171c21f470981c6067237cc3d70fc60f62095c12b0059124624883b484230844107801e842f085c10a801e8ddb)) (q (ReplayFast.packedGroup 6 0x46e18484df09121194071c24b0059032e06683b680c7091405d4015847a0e7c27240018d1a00041fa83f3002a1a2403186830d0e110c082813d0d0a038c31881130c9a06dc25386e30c0a17f42ee861d0c6e04cc28a82f5014a032a089c21d05a1043e1d2875a81cf187c3f240e383b60dd428180cf05620e4c1cb817d005903860a481450225037621784d0802b1a340008689002a018e34380398d06110c3bc877c802b000434486870d06110c3be800107ea0fcc344868b0d061a1c22183a30536005432680630c6206dc25385ff0df60f0c2fe861d0c0a17bc37a838f007206643ad82d506da121c29885ad05dd018e34584430e6e12940ed83490012033c032864d0bfe1bec1e186050bde0e3c1c1804d00720ddc16a83b3061a121a00ac00107ea0fcc34486830d0e110c00a81d10e1500560e880cf069200240328063094a00ec02786050bfa16cc1be85ef0c3a09dc14384d9056a00541128327021e0864130401586920052065c4d902b603ba00ac1d1019e002403282b500920c341938487003e05d400a40c1825e0362000c0010d1900f6247803d0e1d01f61078211050a1f3200ac1d101ce044a000c4330d12005400083ef0d06096c33440158d12005400083ef006f1a0c3b686690d0a129430285dd0e5100561c1800107de005420b848d091e10b43e5868b006e12942c58674806f0a141d883b701960d4a00ac0370cb61a2c00083ef0cd21a0c08284a5002a19340c5838f023613541e8401580fa0e0c000877900960054142801f07de038c06e80c101c205da06ec17b01ba00b2070c3530092075a06ec45b0cdd01f6000812501c101a60ed80cf04d500de1c180370f9601ac25285ff0df61a2c20b84c3098a0d840fd831e807b022c1db4037809612943bc85fd0c3a005401e801f00d600da01ec1270822104c21e835d09b208940fc4037825e17141538410802b0ca400a400180021a22003c211007900063418433000e00041fc829b09021a2c01b86750eea12942ff85fd0c0e1c3403c86fb0c3a173429e84c709ae1c7c1d3813b08a60b4c18d40378862187439584d709b601a42298037078e0cea034c1b10a160cac03e84d709b610f411280dd00d203341cb83930fc209a2084c36f106d03763e5825e807b07cc0f8806b007902160aa84d902a6056c084407d8856012c00a40698656142c034842d014101a600f80cd057100f6093801e802b10ac160801386e60baa003c00107f21a0c31f80070ef20dd427f8428800f12942fe861d0d16001c2ff86f50df6004c01e80150cea1dd41c5838d0a7a131c19883330d5e04ec16b807c802b00f41df83910a82005201ec15108a6136411282270cb60834359857500da1f2c0bd802c802b0cac1c1829b0a7e00e42d08517002a09fc2d9803d00d1004e009877880d318c41a483b880270a6c00984d908a60be419585ff070600e409882850a160ae415680cd0f96007c16082ea80731bec37a849b06da193c019c2d70985004e30285dd0bfe1bd426a80a507960f2407681590b3e09cc147859900660ccc24885b2800f1a2c32681b5094a17fc37a86fb00260efc0cc80070cea1dd429e87ff098e0cc428b82070dc9001e25285ff0df606641df849f0c0a177429286f50c1206d41c1829b010a135405c80a50a820cbc076815306ae0f3c08480dd067200e4296852f000e0db43ad40398aa2143c0348038833308242d3408589b2046c21e865b0a1608b40428127057203343b24013894a17f439586050bba17fc2bb86fb0c0e06d41fe848309b20be422983910d5614fc28f818d0b56004c28b8015040e037413a8199098d004e1c886fb0dea126c009836d04f5120e26a83c9051e120a18dc0170a6216bc357831b01320eaa01bc33f0d56028c01b827306750006000868489370e44357853108930dbc18984c680031a0c219863f07f2112414d8001037218c425285fd0c3a135c1c187790a16124e067873e800311242fd84a70dc617fc30285fd0dea177430e8637089614540ac80a50b3e1664139868b000200cc19987e309230db413f4483836a129c30285dd07920f2c2fe861d0bfe1b8c26c82f5014a10743f5432f814a02e42c94199865e066223ac50b037a0ca4249832504321ccc13144578e6606a221ac36f06da14ba206c04f0f15079e1df83c8823717fc37d870d040217ac20b85890c46079c26c811b0f290f4614686050bba1bbc1e78227045203ba1afc2010316079a1adc1b5037218b21abc0ed103d0b36101820503ca0b343ee431f86be10340fb4309873a1912120c31f093508fe120823e85730a1415842b3845a07c2039c20f0f7201ca158c3b705660ed2157c1d30e350a9e112843d0ddd0a161b9878682f70b0c22c840e803b14ec2b8817a8033007400c425f8142007a025c435009509761ab814084a313dc3a04215842207d20f7c4fd0e8d048610a8120833708340ea81f102c2098a0bbc491076505ce334868d0f4619e433a40f58d32135a070c0f501c105a623284f50fb5044603681f8815b0c1418483dc810705dc07f802c80e7048c06c404b80e61d342ab808305020abc36f808305020fac08880f300960a0c00e83f101d2006c02682b1055e0a9c3a6828500e6094425880ad02d2097403281728223020c14083f107d60a0c00e80f3009609440748110815b) (ReplayFast.packedGroup 6 0x1c74003804f058e1a341b283870d7216ec39686fb0b96188c03c853d098e0ea43b48719041602640af842681eb0e1c07a411b86ca0e1c08d84da82b305640ef401589e208cc00a84e303eb13841ce84770392090a0f3c5bd0f61077e18481c381ce00b20bdc0b500c600b42b080b682e70d640fa413b851e079a073c39f048e138a05bc06d0b8902d6161846d0d99029e367823c8033006417a408983aa142414e8733034e0eb429a802c80df1a24341806f014e0bbc345806f0c9a022405b80b50cb502de03780a70c9a022401485070dce1b7c2fd83eb06a2086c3cf817b0741029e341864d0cb6070c04480a700520e0c05a867f0d520c3426b86230e5a16e430d804f0ebe1b4205ac0b70d19029e28380890052029c1d086e70dbe0fac1a8821b02f605ca053c029016a1ada044c029073a0e7c278823904e214e4016406f8d120136170806f01ce196c1ca8393072e0e0c34182ef093e1a3404481df031e0134006868b0cd218c410087590b7615dc3a780a70c7d0226284818f068e022409d807683bf1a1c3c6866881cf1a0c170806f07260e5c073802d03da196414681c9046a09ea073c2e100de0e0c0c580e706ea13ec26584cf0b6e0b940ef84a10b361d6433441df868e0eec12c84b682770fc425940e783160b84037838301ce12842cd875903da19c2044c04d07d60222073c39707260e541c1850902760a640ef80e70f760ba20efc1df07e2039a14cc509070604640ef81dd097a0d1c073c18b0ea20a3433680e70ce5077e100818b031e01dc38286388277063c0c5804d0942166c3ac813b07d619a209dc0890942166c09d4089868e0cac2a4800b053101362848119019e077c1a5833907da003c032802d009a060411a8088814f0fb40ee80a6813b14141f5832b0e7901be170806f05de196c04e818f102e0e0c19782fd06350cbe0c78817063f0774385431b8d161dd409d82010f7e131a04ec39d073e0272177c6ad0bf50276278802d0476138423785fa80df0b841c1806f0cee19740c5809d0d2e187c2b784a10b92188430a85270ff20bbc26e882d0d290bbe35684330d1e1dac348409d865e1972037c2e10cb60d0418f8383031e062c037809d0d5a15bc2cc86230b761d641c1881701ea0bf4339406f831e01bc27e833105dd02761c1818f102e0bf418d406f813a01bc33d80e70d010276186809c8683196c197c39f073a0e0c0c584f10702138423b85990b760cfc0e48438863f0c7c32d431b83160c6c19786708673077c1a683fe863f063c19c8507063d0ce61ce839f005a056611d84ed02b10bf61a6800907e20bf41d080b301561eda198c1cd06620d4425b433187e21bfa197c28d0ea10c7e2ac88168637062c03786bd0ea10b860148688818b0d2406283b481cf110c073429190661532043c0870f79086e10d86c28173134c05c422f85221b6a03ec50b00f9021e2648086804b063c012419b845e066a164c3bd0895018e23780628563062c36a417d89ea05f2137c2c904dd02460a6809080df062c1b2880d0f0900a603784fd00521b9a01ec375007a132a151c7530f0901be037802902ef142437341198a120d2c3f340a7830e045c069811880df0b44053806f0ce9029e0ea81dd0f2101be341806f0d150276354869d01cd01be03780290d1a05dc3da836505f218c43bc809d0ed102560a4801e80df072436b8029854600a201ec76f06ea08842db82e105ca029c0374029800200a401e81cd012a000401e83f100521a0c3568172807b00f4158848105df196c32682e980ee1a3201ec001007a0fb4343409589f60bba01ec001007a0fac343403d805200041fb84f905d202541ba803d09950ba63c882b18002070c01440af815e01ba0e1c1c303de13f439082e90aa6052c35d402980521a0a0ecc1a900ae00b2014c2a303b200041f880290562073428482ee83b300a41fb800103da0762186c6a108861aa217cc68708861a3217ac2e908750ac634581770d1907660ec879085470b4400041d980020a8c158850903b20bbe15c870a85470004158802907ee0d1c15142b18d160ac4000868d05a313c43a042b18052000405b865a82ef19a434386750eea1de429541258d0e1a1433a87750e5e1daa05bc1d5055a016c34386750eea1de422187690c461884313872d0df6173435c88331072180a014c683000200a4364868d0d1600041f5812507da19a432d863f056219340c58201016e05dc31840b7816e1d3a15cc34b0e610ac6282871103860d2c156c2ad0f4105de0e483eb07da003c067834b00ca05dc1bb804c855b034c294412580020fac334865b0cea1dd43bc81250b761cb437d85cb0c4601e4416402980521a0a08dc5230c4500a6000811b00520fac0b942a78bf61a3413a87790f2500a600083eb00521a0c33481c9051a17ec13dc7670e920a4a014c7330d06046c014800107d617ec34686690cb61e8c14685d90bbe187c2cd864d068216c402780d30da109d63b6868c805300a400d8373057e01ba08dc00109da046a00ac25b0029097e275870284b700a40138478849706f40d3423d877a10120c1c6510cbe122a0aac18304c100060aa83f5000208e40fcc1c50bcd075e11c84e682fb119411d84e482f71f2c0bd415988ca13820aac001028b13d43a0839d073e00b4232841a827719a4092c7590d05)))) (q (q (ReplayFast.packedGroup 6 0x5bc1ef802882df13e4373416382de058c24b41a9819e142c13541a58202069a0c4c4a50c021c8a09fc261031204fc0f8418983be06220cdc32507260eda0c1c1810ead05fe1cc839b005902ce18280b3005905f60e581ac82f7116422d802c82db1044181841282d704bc0fb416788a6089c26c40cb8a16032a0afc1d10e11053606783490251047e07d83e3023d0516230845f005904ce1db83b506560d4a096c2950ba9048609f8188822f135c0af84da81fb076c38340f9838a045a079c02f0d19038e08086f881af0f7c36c40b787ce02da053c4a50d49026e1be8688805f00bc1ca825080df107c210853280c7108c1b8402f80c600bc1684063805e029c06b806300de08e43d94063814e018c11c809a817720cc21a829080c702ec06b80a700c600bc071823909ce10f425285ff0df618142ee86830bfa1cac37a813b0cb619d43458365097620e43c284c70986080c16b80170b46193413f840d0afd038e07187b281af05ec053c063005e02ec079867d0d4a0d94053806f0cc6075c238802d02421954151879f0c69029e07980bb0466035c34981450d4a1a6c33e869f0b0a03f42be80230c2e178c05340d7805e08cc03184e709c611c406b40f3817600bc07c82390e82139c27a843d04b603cc07581a7089a06ba079c5fb094a17fc30286fb0bba0f2c07940f980c600bc3a081d708e2035c0968675005a03e4090c239024103e61b2879701f1035e06b802c825b02ec34540d781ae04043d2412380ce07aa090c1bd011a0ab2053c57b0832029a06bc06d048e07ca046c0570245018e031808d0051018e0a8802f0176023406b869300de018c122817d01fb1a9434d867d0d3e04cc2c2857d08320e141c486170a3e178c2d5826f0479035e017817d005e02ec09680d681e719dc34886950afa1a3a06bc6750d0a1a1c25285ff0df615f434540bb805e1e22046c473005f0e7c1ce802d01ae00bc01480bb0a8e11bc08183d70962023205dc029073e0e740b680bb054a18ba017c38301ae00bc031806f094a17f4395833f009e03f202ec3650bfe17f4303870d0dea1cac2e6807906660cec19f83a707520bb40b3402f81ae097c11d846f00c605441c180f3024219f434f86a506ca040c2f98287029a185430c85b50e5a1734199833d074e0ea4017809700ba0c3c3cd414d834a192a090c0d708de0e0c0b584a481af035c01484f10541035e11d838301ae05fc349806f02420514099c69b0d4a19f434f857d0df604ca045c26304d2084410c814d0116088a0bfc383094a17f4395833f009e08ec1cf839d05890486275823b0426048426740d781ae1a220b5c5fd0e560cec14385f282cf025c02e860c81af0e0c25285fd0e56035a099c5bb0bb20cfc099804f0849035e19f804f01ad039e1f480e682431aec1aa8120829f0c8c24c40fd849203f2096c46f03ad04a60ed87d6824707040d4411184ca119c13440f98a42060a079c4f50541039e07c83da81af092432440b781f607342c74015802a00660148087003101ce3a5802c804f0a5c2f940198052006401380e702fe01cc0798437045a070c0948211024501ce284802903c212d425980d301ae0d1c140843700e60934129814f03ee0a1405b407383c2034c0f38073050a0442094c2bf0639048e0f881f3024602de035835d063a007a013c0190052009c1ef850509660d1c14b87708107049c2168410804f006401480b70a121c0409483e5052e009c0168083033603d40964027804e08c423d8216825304a42598347052d04b606980d507ba02540f84125899a1a3205bc029047e02da00cc22d0031039e16184690d9902ee0f687170d960f5a04ac17108f5006600c8029010f0f7c28386e6803300a404380950032039c0924019810e049404a8029010e006409640958052025405d821f024b1a34092868a822307843dc821105d60bfc17d83d481ff0c0c1808772812b087c0148111086e02541f2812901fe0f4c23d81670bea05ac36381f106ba0834108820f055203a40ee8116812b087c0888437065a0a5c04a4111805202de05b8110843f13f430940e78be2039c00c40bb88d202ea096c0b7025a00b2094c3d907aa05bc23d409580520a0410b847b0d8e04a42fa806b06ba07c41758094822302ec235802c81ff0f5c07f80d7022200b210bc3dd05ba035c08840e786f2085c35d837b085e049c07341f58d1a1de419d41ed87b211dc1ea41e786060c041ea41e187ae0c1c1ec4029800e07b401441df82c207c2014c007094600a411681df000e14140e482b90e3a069c2a2863c81130e4c026c397005900a6026802907260e5c044864c83bf001c28481df07ee1b9a0efc007063e142408c834b03c20fda0e1c25d050905fe27d87d482e701140cb415983ba141c3d6408789fa021c309414982fe03dc08b41478eea131a07ac14901d1039e0b98656802b13c411984e301ce07d2003c0150a0e128c03781590d060054003814701ea0a9c33341478a0e20aa07ac4a300de08b40e481a9009e069c0758015000e17ec28386e707d60a4c146866b0ce60e1c0f340b58d1a0be43b44015894601bc0038015000e02d43e386750d160d94261860f0c3a03d434640b5894601bc27e81ef0c261aec0a3821e800f128c037800709e202d403181c2800f1ab434584a300de19d40f1822d0392) (q (ReplayFast.packedGroup 6 0x17ec34680410bfa18740a5863f002218c428584a3082e010c0258059009a1b8a02cc4a3082e029426c804d887a000424a404b808201cc05082c90d09007600584bf000e129c30285dd0bf61a3402085fd0c3a052c292863f002218c42e1850b094601cc20b829b000a0fe400e8175030a0604086810b01da012c24a843d05e1012e09c8329064a007c01680710126146200ec0110c62129c30285dd001617ec34680410bfa18740a586070a9e170c2858073082e127424b80d3065210f40a881710dc6136405280a1003a19340de817e807b0cac32040138026031c2e180110a1600f41958325001a00b400584a30b8600040c3841702c603e2020c00b0d0500f62e181870a16128c005841700021272009c5c3030e142c0098037838a09a2009c5c3030e1a3400984a7044a170c346850b0946002c20b85fd0c3a136421e80010ad5004e11280110c62170c2858417036206dc135864d03f61ccc19281b3007a0eda008c0110706170c28584a30016105c0178001072e0e4c346802d0302129424b858d0bf900462e1850b092600bc34680370017170c25f804d005e1a342a18007010e1a24253800b0bfa187439581a68017004c25f85c3001601342a18007005e1a3403984a70bfa1cac008864d080603d4050401d841201043ae807b0e8900462e1800b009a150c31f84bf005e1a3400384a70c0e153c30285250bfa004c0398481037a068c0508011009618c403080db003a0432025c1bd082e170c005804d0a8612fc017868d000e129c2ff86f500de142c3cf80cf00f2060c23a802d0726033c2e1850b076e0d84189875c802712fc20b85c3001601342a180070c7e00bc3468151010e1a2403e84a700de18142fe86070a4a18742a78117010a0e0c06d80f50c9a06f403086310f3e00b403c8059064a0c04025801280c300140ce81a103f600ec3ae807b00c1021e04385c280fb008c03985c3094e01bc30285fd0a16149430e81170706021409c852f0d0a0f1426c82250fba054c0ad865b02160014318811d019e01f2039c41f0d0901362e1804d07be002c14d80e2809b170c22e868d028a117c21e800b011a1a22005c5c30cd2002c22f812c801719a405886690016071c039845680170a1c33484bf0152001c005804d0d1212b42fe872b005e07d2026c6750b86035c051864c801702a400585c3082e0cac059804d0d1202741a38505005a0a2c05582e7050501361c185c3065601cc25f80a9000e0f8420b80e7092a13cc256868d0bfa187426d8225035e040c02640b38b860cac054800b07c2105c059868901ce142c24a40e780e612fc05480070b8610f422e83d30d1a06bc11286f081670cac1a3850501f901ce25f80a9000e170c1f0841701620a1c14a80730016039c34480d70c9a03c404e83470656141405980fd8f920a2a078c6750147028c00a865a81cf013c1bf407380ae01ca058c5c307c21dc2054c4170b86071407d86dd07c21eac39a80b1005a05140b2814901ce0aac24c408d897e0a6c04684a9000e03ec054823702f902a625f8007036203c42e1408d8946170c2ff85fd0df6187426c84d7044a0e0c3bc838f0152023428580c70c7e03f40e280fb01e300342cb40a980da050414287a9068a1e7402b80a905b60d4c1d9408d844a1a1420f84210946170c32d850b018e1f7410280b9098e19341b0808d0265034e24b87d108fd028e051818f074600bc40b40a382b2170a04cc02901ae0054013879080f3142c0a28513028a00b40c0849680df1de433a84a90bfa181c386861d0b9a01e418880990ffa01ba04cc77909520b642fe836b034601be25485fd0c3a045c26d86070b9a1cac30285250b86120405083370132028c1d583430f4e0a7c34286830cb6108403785310a961bac2b980f10c7d028634284210a310166285832506160e4c05082bf00b1004e28580130142016600f82850195001e0d881ad034a105c3e380d3035a016434580070d121e7c0a28733029e06cc0b782390d1a08940d884a50bfa187426d83830236033c3bc41b38432093c120411b8aca046c0c28325050a1f4a0a7c68b000e08e434681ad0e6608943e380590f3e05140d884170a16095c12a811b07c2053a08dc00f069e019401d811b0ce906b6017868b000e1a242fd80d3031e016434684a50bfe18142fe86f50bc2177430e81a3035a1304189878f05ae1a14341827504160b3428a41ad8df61f1c263814706c2033c3d181ab86920d8a0d3c3910b7d001e06980590f8e141c06b82b9000d034e31f81b10f8e19340da86890a0e1f6431f864d036a00a434440598c7e18c40dc8689036606c432681a7046e1e8406980590da1069e2f2827082ff142c10c826504c603340c2801e82df0f84191849482d305a40bf414b8e3e114420541438c76069a07ac4a50dfa066206cc0cf0a1603f2057c1d504ce0ab2056c0cf038e09a2021c36f00861c52019c4a90bfe1bec1b680330c49025625180b880331ab400c405d8bfa017430e8116807b10f41b085c0804f02dc014401980321aec01481ef0286052c08080d88033009c01e81cf02de00a40178019020206ac0d38057012a03fc05684fd044202ba04ac297012a0b7201ec4b90051009e014802f003213f438084cf0e4203d437483e5004e0d4436f4027807a02241c985f5004d04de223813682df) (ReplayFast.packedGroup 6 0x18c433480450ec6069c13c8004809b08fc01680c704c90096219802501450126063823704d1009601780248063074c064804900c90096346868700be00c4012805500a60874361842f01ba0354072841305be0aba01cc0390e66013202ac059004900e606a806e804b017c01280318d0a1de43bd4025804a071c02f807f0cb6205c01c867500b600c433484a50c02025a012c05f0cea18c432685110bfe18142fe86f50bde1874012865b00fe0494342877702f20bdc1c6859305aa043c24340258a2217f430e85ff0aee06dc0128367066e062c17b86af00aa06542af81fd01bd01fe03f82130172037203fc37b06f210bc00f8127018501de1ad863e80bf1a34089813d0e6e19341ba8503024a1364112861303f201da002c005015e017c05f805100fd01de03b865a80fb0b3c03e403187d200c2036c0b100d9025626c81a7012901b603e848680d701ac036817a80df03fc03740d1820214a2035c06b0bd102ee285837301761d82061c16d024e195c11f8359042901d622380748177066c11f40b980d605aa04bc2bd070e129418b85a5031218142fe85ef0e5615e419f80970c1604dc30640b7836a18fa059c101028502c624282d3090d01761c3805c806f071401b40af83721d0a046c733011901ee1f4807a815b05142a14015802a04ca04dc015013502ae00a82b6815300541a740a7802a1432051c0150d11028600a83fa8033029c00ac01500321a2a04fc0e90181027620e82728133045c0d381a30b2502560ad8592812710841018610811b071c026408b834e0f1435784d709b2055c038c40708120f0416582f300e20aea043c3670a7602ea02bc0c300ad02160c381a880ff146c2ad4069895217f40d180330a3100a606781c1041a08b4132850b027d009e0de8329064a1ccc0bf401d830e01a200ac01d015e005400e802907be05da00ac02f0d1a009c00a401d805e0072039c21b0bad011e039827e803b0264014868d008e02dc00ac0150039011e33a8365008e188c31085b50df6131c0fd86bf033d011e01480470d1a136c112810104e101f618c80170b5d011e3bc80f2807f00fc02386b480f70714018405780ae04a203cc1cb0f9d01d622286ae80e7005c2d140718b5214ba037c469082900ae01581c50e661c9a033c0070985002e005878080c305840904035819e06aa018c0fb0b1d008611281be801b074c0d440038e760006017868d0042003400080030b0e1bec10085eb098e04e416c8031006a0d7c18a84010c3d00d600186fb0bd6080426382d900020034018806f017201ca018c06f00421a7c2c38577040212fc0c5818f03c601c41b580750a0219f40f481b10a16033c1128110801b00042c386fb0402062c263800d00c20dac03a803503d218fc1128187006219d2030c03500cd003637d85eb0402131c16c8003004a06640394001804201bc100818b00021a7c02a863280031bec100814700de08040c58079000218d42bb874e800301bc03c8061000212fc0c781e30c8e142c0e2800c80f3018400085770df6080425f81e3098e00d403c850100cd01e6285818f0362003431f406780ce000a01ac0030df617ac09c8201098e0b640108577036a140401a831480c3000c01085770df608040c580790bd6131c16c813900c202540da8501094e0c54386810680c301bc03d80610c5501ee100818b00a901e60378688800301e403786fb0bd6105c00085f1000d01e6192850b0df617ac20b849508b2001a006c1870e6609a403c80c7002600b40068148806b1bec2f5806f0b0e062c2cc80b908020d7a018c50b0159000e0c585990df617ac00383fd0aee08040cb84c700fe0b6401a8799004200bc03785870d121a3418a81b5026a20c431f811f03d61a0c01883bf0a36000c2aa856d00f500d634380218df601bc01a802f090202ec2b4855103321a9c10085eb0b0e15dc0c5802500ce065c01f80210b3201ec0f440678df617ac10084c705b201ca01ac07d0df617ac10084c705b20f0c3e085870aee062c0cc80bb0a6e15442b48563006a00840c981b501bd008637d81990bd6161c0c5803f0b32019c04f802080fb1bec100802f098e17ac16c83c30b0e15dc0c58799032e06c40da807f0c7e147429b85330aaa15b401f85990042089403d87ab095e1a5a03dc227045218a4091402186be1c940108628806b08040c581e90562055c01a407984c61d8404540738272113c06f406f805e1a3437d806f101e19d2037c0290aee07240c7806f07be0f9c144406f8a1208040c58119097a18c41a381730e9e003406d81150c7d0086010806680c30f8c0004059837a0ab2029c21d08c5013606881d88097014c02886b080871c742a2875480831ccc068802c807b081c4128190806f1ccc016815501ee038200ec2890cb500461e6815d0791001e0038689001600a2003c4a5005e1a340038675008201cc2ff86050bfa1bec2ee861d0bda1a1421087b1087e145431b838d02b607fc41c8592800f170c20b8011003a0cac0b484170b86002c285801d065612fc0098007094e17f430e80110706128c346804d09ad00762e18669005e00740c38011070619a425285fd005e187434684db044a135c21e801d0b86142c20b87c3075e00da008c02f0021004e2858187007900462e18013003a19a4195800b097e001c25386050bba))) (q (q (ReplayFast.packedGroup 5 0x10da001c0250cc9000605180110006000433a8683094a00bc2fe861d0169000e01280010d16193400180250d161dd433a84a90dee196c012868b0bfe1bec26381fb000a019a001c0b70a96000c32d40058f5e04bc037823e800300bc01280110c9a0014004868b0cd21a1c3468683094a0be43bf80f50bfe18142fe86fb0002177430e83c300c6136429b80a50b2a08ac26c815b051a0f3a004c0250022001432683a30536002425385ff0c0a17f434586870d1a1a0c37d85ef0c3a00040cc83c300c60be4379853109ae02942c8822b00460b5403640098c9a02dc0db86310692033c02b814d001201e4027803b013616cc1438277056a0c84193802d006e007c047802a800b0094326868b094a17fc000865b000a152c05b400587461a3400b864d004a1a2c00880f50d0e12942ff86fb0786018c29880010cb617f4395861d0c0a17bc0d3804900ea0b5423e84850a961a1420b85f1011a001200bc64d0022005c34680250d0e1a2c14d83a3095217fc37d800103320f0c32d854b0c7e007625486050bde17fc37a85fd034601f43ef8048802f01ec05b40118146004432680f3004a19d4360868a80230044051401380d61d52008c02f008a193434680130cd2129430285dd0d061e8c1fe80250d1608bc25285ff002e18c4000865b0a16033c00880d9003a02ec1084011804a1a2c11784a50bfe18142ee828d002e18c4067850b0bfa1cac30e81a700221bd413e80010cb615dc37d80f5090202dc01e831500921e043088151038e01540fd804c8023004402c4017894a17fc37a827d0bfa1cac3c5828d0c0a17742bb86fb01ea06dc095805104f2143c025852f007a0042009c68d008a1934012829b0d161a0c25280f50bfe1bd437d8577006a0efc0238631002600cc01e8017007e168c13f8334808f12942ff85770df603d40db812b006600f40234035804a1a2c25285fd0e5618740d386050bba17fc0008683045e00d402c8453012a0f2a02cc369031a12942ff809d0f360df201ac0250d160da40c684a50bfa1cac30e81a70bfe000432d86050bba03d4341822f036e04ac019859d04da04ec00883cd0eda146407580ef0262041404f4013836202dc04280350122004a022c045014501561b0819a808b00bc0224049895217f4395861d034e01a2022c0530c9a011402a8455023e12ac2ff80010cb6020c02440558c9a011402980070c9a1a143468033095218442ff85fd040e082437d85e10c3a1cac0d185310a5e022c0334045808a02da029c0250d1501260748101018101162858187038a01240564005804a01dc34584a50c0e153c2fe872b0c3a17fc37a80f50c7e) (ReplayFast.packedGroup 4 0x17340018337107202f4389853b02ce1a0a003c36500cd0016029802f0016001c00284a70bfa1874346801500320004266802109b1002e0028007002a002c1b08775000206f401380ab072e0e4c0204007800e001400a800f0033028400e400f8002129c2ff86fb006e105c26281fb02bd001e0028015000e00dc00087cb001e06f400d80a900620342003c11f002900160178007006a0064002401d803e000200cc001000e005420b81bd094e17fc37d84c503f6034400081bd00720672003c015006a00dc25485ff0df617f430e86f50536001c03382e300f6196c101801907461a1c3468203010212a42fe861d0bfe178400e84410eee05e40f28070803b0074321403b8eea019a01bc015000217c4399802d8202092a00cc68d00320d9c0164035802a00041f0801f837a02ca00ac02f0029006e000850b037a006c066837702fe066c399401580a600040de86830d1a196c254805d0bfe17f433a822f0df6187408481670056012404381310406024c3438285098a1a140138417002a05fc00f87330726032a00ac50b050a0b0420782eb02f60a041cb80c7018a0052019c18f000100b6224804880570e4411484da804b142c0cd873304d1000e02e80028047009434e4019804a13ba00bc0250031004601280a6801300943544005804a)) (q (ReplayFast.packedGroup 3 0x14c0008003041a074c04284a50bfe1bec01d8001000608340094003805e000c32d8053094a17fc2fe868d0c3a1bec0d1802b010e1a1a001c003000a06c40688005036200343468003000e1de439c400780020894016400380a6001400381b10006002c006c001004e142c067818301120edc1b98285043206140064007800600140d8870b0002061c0678085004a0dcc10c400380060014003800b8c6206e431f40078cea129400281b1000e002c16187330bee2062005c0010f3e05ec03940038cea1a3400281b100061c2a003c5ff0df6001a001c033020a001402d81bb0b02160c252855d0bfe17f430386fb0c3a) (ReplayFast.packedGroup 2 0x146000c0038005008606f40004007841a0002002c0010006001c0148003000a001c01780110002074c106822d04c60184159400780060004106815e800b000400181e3000a00bc00380090052008c00b87390bfa18743958098800f00040018005041a00a425285ff0df61d54035803a800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h45 h50 h52 h58 h59 h61 h64 h91 h96 h105 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u109 := (R (R (R Z4133 u45 45) u50 50) u114 114)
  have u106 := (R u121 (R u109 (R u105 Z2096 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2102 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2107 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2109 105) 109) 121)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1488,Z2707,Z3860⟩,⟨(R u6 Z653 6),(R (R (R (R Z1743 u66 66) u97 97) u106 106) u114 114),Z2859,Z4146⟩,⟨(R u91 (R u81 Z939 81) 91),(R u71 Z1997 71),(R u96 Z3305 96),(R u91 (R u81 Z939 81) 91)⟩,⟨(R u96 Z1198 96),(R Z2381 u106 106),Z3581,(R u96 Z1198 96)⟩⟩,⟨⟨(R u7 Z295 7),(R u96 Z1523 96),Z2762,Z3882⟩,⟨(R u7 Z701 7),(R (R Z1820 u44 44) u52 52),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4163⟩,⟨Z1032,Z2042,Z3331,Z1032⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z2433 u107 107),Z3635,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z433,(R u91 Z1572 91),Z2808,Z4042⟩,⟨Z769,(R u109 Z1886 109),Z3178,Z769⟩,⟨(R u70 Z1091 70),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3386,(R u70 Z1091 70)⟩,⟨(R u91 Z1404 91),(R u57 Z2505 57),Z3722,(R u91 Z1404 91)⟩⟩,⟨⟨(R Z553 u44 44),(R u96 Z1634 96),Z2839,Z4086⟩,⟨(R u81 Z872 81),(R u70 Z1941 70),(R (R Z3259 u123 123) u125 125),(R u81 Z872 81)⟩,⟨(R u71 Z1139 71),Z2329,Z3491,(R u71 Z1139 71)⟩,⟨Z1421,Z2679,Z3803,Z1421⟩⟩⟩,⟨⟨⟨Z187,Z1500,(R Z2724 u61 61),Z3864⟩,⟨(R u70 Z670 70),(R u43 Z1748 43),Z2890,(R (R Z4150 u50 50) u114 114)⟩,⟨(R Z973 u52 52),(R u71 Z2004 71),(R u96 Z3309 96),(R Z973 u52 52)⟩,⟨(R Z1212 u72 72),(R u43 Z2389 43),Z3593,(R Z1212 u72 72)⟩⟩,⟨⟨(R u71 Z312 71),Z1550,Z2781,Z3886⟩,⟨(R u71 Z717 71),Z1829,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4167⟩,⟨(R u81 Z1041 81),Z2051,Z3339,(R u81 Z1041 81)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2458 u44 44) u64 64),Z3661,(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩⟩,⟨⟨Z459,(R u91 Z1578 91),Z2817,Z4046⟩,⟨(R u96 Z777 96),(R u6 Z1912 6),Z3204,(R u96 Z777 96)⟩,⟨(R u70 Z1100 70),Z2267,Z3427,(R u70 Z1100 70)⟩,⟨(R u96 (R u91 Z1408 91) 96),(R (R Z2615 u52 52) u59 59),Z3759,(R u96 (R u91 Z1408 91) 96)⟩⟩,⟨⟨(R (R Z604 u5 5) u45 45),(R u96 Z1638 96),Z2844,(R (R Z4106 u50 50) u114 114)⟩,⟨(R (R Z897 u66 66) u114 114),(R u70 Z1951 70),Z3291,(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1148 71),Z2343,Z3517,(R u71 Z1148 71)⟩,⟨(R Z1451 u61 61),Z2683,Z3823,(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z1510 96),(R (R Z2748 u113 113) u125 125),Z3874⟩,⟨(R u70 Z679 70),(R u43 Z1763 43),Z2902,Z4154⟩,⟨Z990,Z2022,Z3318,Z990⟩,⟨(R Z1291 u58 58),(R u43 Z2401 43),Z3608,(R Z1291 u58 58)⟩⟩,⟨⟨(R u1 Z373 1),(R u96 Z1563 96),Z2788,(R (R Z4025 u50 50) u114 114)⟩,⟨(R u71 Z729 71),Z1841,Z3096,(R u71 Z729 71)⟩,⟨Z1057,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3373,Z1057⟩,⟨Z1375,Z2482,Z3707,Z1375⟩⟩,⟨⟨(R u43 Z478 43),(R u96 Z1617 96),Z2823,Z4058⟩,⟨(R Z787 u72 72),(R u6 Z1920 6),(R (R Z3209 u122 122) u125 125),(R Z787 u72 72)⟩,⟨Z1110,(R (R Z2271 u106 106) u107 107),Z3441,Z1110⟩,⟨(R u96 Z1412 96),Z2627,Z3765,(R u96 Z1412 96)⟩⟩,⟨⟨Z633,(R u1 Z1650 1),Z2849,Z4111⟩,⟨(R (R (R Z924 u3 3) u17 17) u27 27),(R u7 Z1968 7),(R u96 Z3297 96),(R (R (R Z924 u3 3) u17 17) u27 27)⟩,⟨(R u71 Z1156 71),(R Z2353 u45 45),Z3545,(R u71 Z1156 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2693,Z3830,(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z1518 96),Z2755,Z3878⟩,⟨(R u7 Z694 7),(R (R (R Z1798 u67 67) u97 97) u107 107),Z2908,Z4158⟩,⟨Z1003,(R Z2033 u8 8),Z3322,Z1003⟩,⟨(R Z1295 u58 58),Z2416,Z3620,(R Z1295 u58 58)⟩⟩,⟨⟨(R Z391 u41 41),(R u96 (R u91 Z1567 91) 96),(R Z2801 u114 114),Z4031⟩,⟨Z746,Z1851,(R (R Z3102 u122 122) u123 123),Z746⟩,⟨(R u6 Z1076 6),(R u43 Z2188 43),Z3380,(R u6 Z1076 6)⟩,⟨Z1395,Z2486,Z3716,Z1395⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),(R u96 Z1625 96),Z2835,Z4078⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),(R u6 Z1925 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R u81 Z840 81) u89 89) u113 113)⟩,⟨(R u7 Z1126 7),(R u109 Z2311 109),Z3470,(R u7 Z1126 7)⟩,⟨Z1416,(R (R Z2644 u113 113) u123 123),Z3786,Z1416⟩⟩,⟨⟨(R u6 Z647 6),(R u42 Z1695 42),Z2855,Z4142⟩,⟨Z931,(R u7 Z1978 7),Z3301,Z931⟩,⟨Z1176,(R u109 Z2363 109),Z3566,Z1176⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z2697 u114 114),Z3840,(R (R Z1480 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z1490,Z2713,Z3861⟩,⟨(R u70 Z664 70),(R (R (R (R Z1744 u66 66) u97 97) u106 106) u114 114),(R (R Z2880 u52 52) u64 64),(R (R Z4147 u50 50) u114 114)⟩,⟨(R u91 Z942 91),(R u71 Z2000 71),(R u96 Z3306 96),(R u91 Z942 91)⟩,⟨(R u96 Z1200 96),Z2382,Z3586,(R u96 Z1200 96)⟩⟩,⟨⟨(R u7 Z297 7),Z1532,Z2767,Z3883⟩,⟨(R u7 Z703 7),(R (R Z1824 u44 44) u52 52),Z3052,Z4164⟩,⟨(R u81 Z1035 81),Z2043,Z3333,(R u81 Z1035 81)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2435,Z3641,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u42 Z434 42),(R u91 Z1573 91),Z2811,Z4043⟩,⟨(R u96 Z771 96),(R u109 Z1892 109),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u96 Z771 96)⟩,⟨(R u70 Z1093 70),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3388,(R u70 Z1093 70)⟩,⟨(R u91 Z1405 91),(R (R Z2511 u17 17) u50 50),Z3743,(R u91 Z1405 91)⟩⟩,⟨⟨Z578,(R u96 Z1635 96),Z2840,Z4087⟩,⟨(R u81 Z873 81),(R u70 Z1944 70),(R (R Z3260 u123 123) u125 125),(R u81 Z873 81)⟩,⟨(R u71 Z1142 71),(R u42 Z2340 42),Z3495,(R u71 Z1142 71)⟩,⟨Z1428,Z2680,Z3806,Z1428⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1502 u32 32),(R Z2726 u61 61),Z3866⟩,⟨(R u70 Z673 70),(R u43 Z1751 43),Z2892,(R (R Z4151 u50 50) u114 114)⟩,⟨(R Z976 u52 52),Z2005,(R u96 Z3310 96),(R Z976 u52 52)⟩,⟨(R u57 Z1223 57),Z2390,Z3596,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1555 u27 27) u32 32),Z2782,Z4015⟩,⟨(R u71 Z721 71),Z1832,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 Z721 71)⟩,⟨(R u81 Z1043 81),Z2054,Z3341,(R u81 Z1043 81)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2460 u44 44) u64 64),Z3670,(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩⟩,⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),(R u91 Z1579 91),Z2819,Z4047⟩,⟨Z778,(R u6 Z1914 6),(R (R Z3205 u122 122) u125 125),Z778⟩,⟨(R u70 Z1102 70),Z2268,Z3434,(R u70 Z1102 70)⟩,⟨(R u91 Z1409 91),(R (R Z2616 u52 52) u59 59),Z3760,(R u91 Z1409 91)⟩⟩,⟨⟨(R u109 Z616 109),(R u96 Z1639 96),Z2845,Z4108⟩,⟨Z898,Z1952,(R u96 Z3294 96),Z898⟩,⟨(R u71 Z1152 71),Z2345,Z3519,(R u71 Z1152 71)⟩,⟨(R Z1453 u61 61),Z2690,Z3827,(R Z1453 u61 61)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u96 Z1511 96),(R (R Z2751 u113 113) u125 125),Z3875⟩,⟨Z686,(R Z1769 u3 3),Z2904,Z4155⟩,⟨Z998,Z2023,Z3319,Z998⟩,⟨(R Z1292 u58 58),(R u109 Z2410 109),Z3610,(R Z1292 u58 58)⟩⟩,⟨⟨(R u1 Z376 1),(R u96 Z1564 96),Z2793,Z4028⟩,⟨(R u71 Z730 71),Z1842,(R (R Z3099 u122 122) u123 123),(R u71 Z730 71)⟩,⟨(R u6 Z1063 6),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3375,(R u6 Z1063 6)⟩,⟨Z1389,Z2483,Z3708,Z1389⟩⟩,⟨⟨(R u43 Z481 43),(R u96 Z1618 96),Z2824,Z4059⟩,⟨(R u81 (R u65 Z821 65) 81),(R u6 Z1921 6),Z3211,(R u81 (R u65 Z821 65) 81)⟩,⟨(R u7 Z1118 7),(R (R Z2273 u106 106) u107 107),Z3443,(R u7 Z1118 7)⟩,⟨(R u96 Z1413 96),Z2639,Z3767,(R u96 Z1413 96)⟩⟩,⟨⟨(R u6 Z635 6),(R u1 Z1656 1),Z2850,Z4112⟩,⟨(R u81 Z925 81),(R u7 Z1973 7),Z3298,(R u81 Z925 81)⟩,⟨Z1158,(R u109 Z2357 109),Z3546,Z1158⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z2694 u114 114),Z3833,(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u96 Z1519 96),Z2756,Z3879⟩,⟨(R u7 Z695 7),Z1799,Z2909,Z4159⟩,⟨Z1004,(R Z2034 u8 8),Z3323,Z1004⟩,⟨Z1306,Z2418,Z3629,Z1306⟩⟩,⟨⟨Z421,(R u96 Z1569 96),(R Z2805 u114 114),Z4036⟩,⟨Z752,(R (R Z1874 u5 5) u45 45),(R Z3103 u123 123),Z752⟩,⟨(R u6 Z1077 6),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3382,(R u6 Z1077 6)⟩,⟨(R (R Z1396 u27 27) u32 32),Z2487,Z3718,(R (R Z1396 u27 27) u32 32)⟩⟩,⟨⟨Z527,(R u96 Z1626 96),Z2836,(R (R Z4083 u50 50) u114 114)⟩,⟨Z845,(R u70 Z1935 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z845⟩,⟨(R u7 Z1127 7),(R u109 (R u105 Z2315 105) 109),Z3472,(R u7 Z1127 7)⟩,⟨(R u96 Z1418 96),(R Z2645 u123 123),Z3787,(R u96 Z1418 96)⟩⟩,⟨⟨(R u6 Z648 6),(R u42 Z1698 42),Z2856,Z4143⟩,⟨(R u91 Z933 91),(R u71 Z1991 71),Z3302,(R u91 Z933 91)⟩,⟨(R (R Z1187 u8 8) u32 32),(R u109 Z2365 109),Z3568,(R (R Z1187 u8 8) u32 32)⟩,⟨Z1481,(R Z2699 u114 114),Z3854,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z1491,(R Z2721 u61 61),Z3862⟩,⟨(R u70 Z667 70),(R (R (R Z1745 u66 66) u106 106) u114 114),(R (R Z2881 u52 52) u64 64),(R (R Z4148 u50 50) u114 114)⟩,⟨Z951,(R u71 Z2002 71),Z3307,Z951⟩,⟨(R u96 Z1204 96),(R u43 Z2387 43),Z3589,(R u96 Z1204 96)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1534,Z2768,Z3884⟩,⟨(R u7 Z706 7),(R (R Z1825 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4165⟩,⟨(R u81 Z1037 81),Z2045,Z3335,(R u81 Z1037 81)⟩,⟨(R u91 Z1356 91),Z2437,Z3645,(R u91 Z1356 91)⟩⟩,⟨⟨(R u42 Z437 42),Z1575,Z2814,Z4044⟩,⟨Z772,(R (R Z1901 u69 69) u97 97),(R (R (R Z3180 u58 58) u61 61) u64 64),Z772⟩,⟨(R u70 Z1097 70),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3390,(R u70 Z1097 70)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z2594,Z3756,(R u96 (R u91 Z1406 91) 96)⟩⟩,⟨⟨Z579,(R u96 Z1636 96),Z2841,Z4088⟩,⟨(R u81 Z876 81),(R u70 Z1947 70),(R Z3261 u125 125),(R u81 Z876 81)⟩,⟨(R u71 Z1144 71),(R u42 Z2341 42),Z3501,(R u71 Z1144 71)⟩,⟨Z1430,Z2681,Z3816,Z1430⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u96 Z1508 96),Z2736,Z3868⟩,⟨(R u70 Z674 70),(R u43 Z1754 43),Z2896,(R (R Z4152 u50 50) u114 114)⟩,⟨(R Z977 u52 52),Z2011,Z3311,(R Z977 u52 52)⟩,⟨(R u57 Z1226 57),Z2392,Z3602,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u96 (R u91 Z1561 91) 96),Z2783,Z4016⟩,⟨(R u71 Z723 71),Z1837,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 Z723 71)⟩,⟨Z1045,(R Z2062 u72 72),Z3351,Z1045⟩,⟨(R (R u91 Z1373 91) u123 123),Z2468,Z3690,(R (R u91 Z1373 91) u123 123)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),(R u96 Z1614 96),Z2820,(R (R Z4056 u50 50) u114 114)⟩,⟨(R u96 Z781 96),(R u6 Z1915 6),(R (R Z3206 u122 122) u125 125),(R u96 Z781 96)⟩,⟨(R u70 Z1103 70),Z2269,Z3436,(R u70 Z1103 70)⟩,⟨(R u91 Z1410 91),(R (R Z2618 u52 52) u59 59),Z3762,(R u91 Z1410 91)⟩⟩,⟨⟨(R u109 Z622 109),(R u1 Z1644 1),Z2846,Z4109⟩,⟨Z905,(R u7 Z1965 7),Z3295,Z905⟩,⟨(R u71 Z1153 71),(R u42 Z2346 42),Z3524,(R u71 Z1153 71)⟩,⟨(R Z1454 u61 61),Z2691,Z3828,(R Z1454 u61 61)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1516,(R (R Z2752 u113 113) u125 125),Z3876⟩,⟨(R u7 Z688 7),Z1778,Z2906,Z4156⟩,⟨Z1001,Z2025,Z3320,Z1001⟩,⟨(R Z1293 u58 58),(R u109 Z2411 109),Z3611,(R Z1293 u58 58)⟩⟩,⟨⟨(R u1 Z379 1),(R u96 (R u91 Z1565 91) 96),Z2794,Z4029⟩,⟨(R u71 Z732 71),Z1847,(R (R Z3100 u122 122) u123 123),(R u71 Z732 71)⟩,⟨(R u6 Z1067 6),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3376,(R u6 Z1067 6)⟩,⟨Z1390,Z2484,Z3710,Z1390⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u96 Z1622 96),Z2833,Z4060⟩,⟨(R u81 (R u65 Z824 65) 81),(R u6 Z1923 6),Z3231,(R u81 (R u65 Z824 65) 81)⟩,⟨(R u7 Z1120 7),(R u109 Z2306 109),Z3446,(R u7 Z1120 7)⟩,⟨(R u96 Z1414 96),(R (R Z2641 u113 113) u123 123),Z3769,(R u96 Z1414 96)⟩⟩,⟨⟨(R u6 Z642 6),(R Z1661 u41 41),Z2853,(R (R Z4140 u50 50) u114 114)⟩,⟨(R u91 (R u81 Z926 81) 91),(R u7 Z1976 7),(R u96 Z3299 96),(R u91 (R u81 Z926 81) 91)⟩,⟨Z1163,(R u109 Z2358 109),Z3563,Z1163⟩,⟨(R Z1478 u125 125),(R Z2695 u114 114),Z3835,(R Z1478 u125 125)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z1520 96),Z2757,Z3880⟩,⟨(R u7 Z697 7),Z1800,Z2911,Z4160⟩,⟨Z1013,Z2039,Z3325,Z1013⟩,⟨(R (R Z1317 u89 89) u122 122),(R u109 Z2422 109),Z3632,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u42 Z425 42),(R u96 Z1570 96),Z2806,Z4040⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z1876 u5 5) u45 45),(R Z3104 u122 122),(R (R Z760 u8 8) u32 32)⟩,⟨Z1079,(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3384,Z1079⟩,⟨(R u96 (R u91 Z1402 91) 96),(R u57 Z2499 57),Z3719,(R u96 (R u91 Z1402 91) 96)⟩⟩,⟨⟨Z528,(R u96 Z1629 96),Z2837,Z4084⟩,⟨Z856,(R u70 Z1938 70),Z3245,Z856⟩,⟨(R u7 Z1129 7),(R u109 (R u105 Z2320 105) 109),Z3473,(R u7 Z1129 7)⟩,⟨(R u96 Z1419 96),(R (R Z2646 u113 113) u123 123),Z3789,(R u96 Z1419 96)⟩⟩,⟨⟨(R u6 Z650 6),(R u42 Z1704 42),Z2857,Z4144⟩,⟨(R u91 (R u81 Z935 81) 91),(R u71 Z1993 71),(R u96 Z3303 96),(R u91 (R u81 Z935 81) 91)⟩,⟨(R u96 Z1194 96),Z2369,Z3569,(R u96 Z1194 96)⟩,⟨Z1486,Z2700,Z3858,Z1486⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1499,(R Z2722 u61 61),Z3863⟩,⟨(R u70 Z668 70),Z1746,(R (R Z2884 u52 52) u64 64),(R (R Z4149 u50 50) u114 114)⟩,⟨Z962,(R u71 Z2003 71),(R u96 Z3308 96),Z962⟩,⟨(R u96 Z1207 96),(R u43 Z2388 43),Z3591,(R u96 Z1207 96)⟩⟩,⟨⟨(R u71 Z311 71),Z1549,(R Z2776 u50 50),Z3885⟩,⟨(R u71 Z714 71),Z1828,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4166⟩,⟨Z1039,Z2048,Z3337,Z1039⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3656,(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u42 Z440 42),Z1576,Z2815,Z4045⟩,⟨(R u96 Z775 96),Z1905,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u96 Z775 96)⟩,⟨(R u70 Z1099 70),Z2266,Z3410,(R u70 Z1099 70)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z2606,Z3758,(R u96 (R u91 Z1407 91) 96)⟩⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R u96 Z1637 96),Z2843,Z4105⟩,⟨Z882,(R u70 Z1949 70),(R (R Z3263 u123 123) u125 125),Z882⟩,⟨(R u71 Z1146 71),(R u42 Z2342 42),Z3512,(R u71 Z1146 71)⟩,⟨(R Z1450 u61 61),Z2682,Z3817,(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u96 Z1509 96),(R (R Z2747 u113 113) u125 125),Z3873⟩,⟨(R u70 Z676 70),(R u43 Z1760 43),Z2897,Z4153⟩,⟨Z984,Z2019,Z3317,Z984⟩,⟨Z1269,(R u43 Z2399 43),Z3606,Z1269⟩⟩,⟨⟨(R u1 Z370 1),(R u96 Z1562 96),Z2787,Z4020⟩,⟨(R u71 Z726 71),Z1839,Z3095,(R u71 Z726 71)⟩,⟨(R u81 Z1048 81),(R u42 Z2135 42),Z3372,(R u81 Z1048 81)⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2470,Z3696,(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩⟩,⟨⟨Z474,(R u96 Z1615 96),Z2821,Z4057⟩,⟨(R u96 Z784 96),(R u6 Z1918 6),(R (R Z3207 u122 122) u125 125),(R u96 Z784 96)⟩,⟨Z1105,(R (R Z2270 u106 106) u107 107),Z3437,Z1105⟩,⟨(R u91 Z1411 91),(R (R Z2619 u52 52) u59 59),Z3763,(R u91 Z1411 91)⟩⟩,⟨⟨(R (R Z627 u69 69) u73 73),(R u1 Z1647 1),Z2847,Z4110⟩,⟨(R (R (R Z919 u3 3) u17 17) u27 27),(R u7 Z1967 7),Z3296,(R (R (R Z919 u3 3) u17 17) u27 27)⟩,⟨(R u71 Z1155 71),(R u42 Z2348 42),Z3534,(R u71 Z1155 71)⟩,⟨Z1462,Z2692,Z3829,Z1462⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1517,Z2753,Z3877⟩,⟨(R u7 Z691 7),(R (R (R Z1794 u67 67) u97 97) u107 107),Z2907,Z4157⟩,⟨Z1002,Z2028,Z3321,Z1002⟩,⟨(R Z1294 u58 58),(R u109 Z2412 109),Z3613,(R Z1294 u58 58)⟩⟩,⟨⟨(R u1 Z382 1),(R u96 (R u91 Z1566 91) 96),(R Z2800 u114 114),Z4030⟩,⟨Z739,Z1850,(R (R Z3101 u122 122) u123 123),Z739⟩,⟨(R u6 Z1073 6),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3378,(R u6 Z1073 6)⟩,⟨Z1391,Z2485,Z3713,Z1391⟩⟩,⟨⟨(R u91 Z506 91),(R u96 Z1623 96),Z2834,Z4062⟩,⟨(R u81 (R u65 Z830 65) 81),(R u6 Z1924 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u81 (R u65 Z830 65) 81)⟩,⟨(R u7 Z1124 7),(R u109 (R u105 Z2309 105) 109),Z3469,(R u7 Z1124 7)⟩,⟨Z1415,(R (R Z2642 u113 113) u123 123),Z3773,Z1415⟩⟩,⟨⟨(R u6 Z644 6),Z1693,Z2854,Z4141⟩,⟨(R u91 Z929 91),(R u7 Z1977 7),(R u96 Z3300 96),(R u91 Z929 91)⟩,⟨Z1170,(R u109 Z2359 109),Z3564,Z1170⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z2696 u114 114),Z3837,(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u96 Z1522 96),Z2761,Z3881⟩,⟨(R u7 Z700 7),Z1806,(R u57 Z2927 57),Z4162⟩,⟨(R (R Z1027 u5 5) u17 17),Z2040,Z3328,(R (R Z1027 u5 5) u17 17)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u109 Z2424 109),Z3633,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u42 Z431 42),(R u91 Z1571 91),Z2807,(R (R Z4041 u50 50) u114 114)⟩,⟨(R (R Z763 u8 8) u32 32),(R u109 Z1880 109),Z3158,(R (R Z763 u8 8) u32 32)⟩,⟨(R u70 Z1086 70),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3385,(R u70 Z1086 70)⟩,⟨(R u91 Z1403 91),(R u57 Z2502 57),Z3721,(R u91 Z1403 91)⟩⟩,⟨⟨(R Z551 u44 44),(R u96 Z1632 96),Z2838,Z4085⟩,⟨(R (R (R Z868 u2 2) u17 17) u50 50),(R u70 Z1940 70),(R (R Z3258 u123 123) u125 125),(R (R (R Z868 u2 2) u17 17) u50 50)⟩,⟨(R u7 Z1130 7),(R (R u109 Z2326 109) u125 125),Z3489,(R u7 Z1130 7)⟩,⟨(R u96 Z1420 96),Z2678,Z3791,(R u96 Z1420 96)⟩⟩,⟨⟨(R u6 Z651 6),(R (R Z1716 u2 2) u50 50),Z2858,Z4145⟩,⟨(R u81 Z937 81),(R u71 Z1994 71),Z3304,(R u81 Z937 81)⟩,⟨Z1196,Z2371,Z3570,Z1196⟩,⟨Z1487,Z2704,Z3859,Z1487⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
