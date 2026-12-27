import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2469306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826572574799) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 17046741118) (lf 29140078338083) (lf 29140078338083)) (lf 279256166205571098) (lf 1744981)) (node (node (lf 1302673) (lf 2040025) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 6241820749)) (node (node (lf 2080563219) (lf 3293453) (lf 2080563219) (lf 2080563219)) (node (lf 7449485359) (lf 136352864600136) (lf 7449485359) (lf 7449485359)) (lf 5302181955) (lf 59930162274341)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (lf 103366442524820) (lf 7315529805) (lf 58830516477995))) (node (node (node (lf 873787397950718084) (lf 132507192058063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 14228185172) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 118761551593620)) (node (node (lf 1319057) (lf 16980484317) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 1135028616763637916)) (node (node (lf 18143619768329) (lf 3195163) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 138553095848026) (lf 16040452263) (lf 16040452263)) (lf 43985364631620) (lf 56631493189671)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 279253416822489110) (lf 5436465227) (lf 62129722712165))) (node (node (node (lf 1237127) (lf 62129856946225) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 17046757502) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021021) (lf 136354006204568)) (node (node (lf 10403111059) (lf 17114718399) (lf 10403111059) (lf 10403111059)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 69825364451359)) (node (node (lf 7969714099905612644488) (lf 3309863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16174686381) (lf 139653681234026) (lf 16174686381) (lf 16174686381)) (lf 128107668906121) (lf 132506789404901)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 66524279119913) (lf 16040714443) (lf 110016382146554406048989228))) (node (node (node (lf 1286289) (lf 16175145169) (lf 1286289) (lf 1286289)) (node (lf 8486322021408760414342) (lf 15301640209) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11732412989545260630046) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315234853) (lf 109963645616186) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 6308888608)) (node (node (lf 120407060603027) (lf 3309885) (lf 120407060603027) (lf 120407060603027)) (lf 33538661834773) (lf 120410282221763) (lf 136905372803273)) (node (node (lf 2617548835) (lf 14228168788) (lf 2617548835) (lf 2617548835)) (lf 101716973658265) (lf 132505178595533) (lf 139104396091565)))) (node (node (node (node (lf 548883) (lf 61030076833839) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 10201653272) (lf 55528357437477) (lf 55528357437477)) (lf 103916399583387) (lf 51132995510293)) (node (node (lf 1433735) (lf 16711884985) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 1564861) (lf 8389369885)) (node (node (lf 87421443301523) (lf 3244303) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 59380406452260)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (lf 1499191) (lf 14027432139) (lf 486447590205374506))) (node (node (node (lf 303109) (lf 140203773485287) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 15301927012) (lf 125906229502117) (lf 125906229502117)) (lf 11658900734477227950124) (lf 6376022039)) (node (node (lf 1543675923) (lf 69826438225983) (lf 1543675923) (lf 1543675923)) (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 6376087631)) (node (node (lf 252219172996694024) (lf 3211553) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 62125695688745) (lf 131956697071716) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614661) (lf 56631426072614)) (node (node (lf 2080595991) (lf 3244399) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 5302214727) (lf 68726792478821))) (node (node (node (lf 40134926082057) (lf 62129789829168) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 12080021521) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980091053) (lf 51133398278219)) (node (node (lf 46730922074131) (lf 2089213) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064430763) (lf 139650057355316) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 7969822190145161560200) (lf 3309867) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 136905372803303)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 11511308765289750265880) (lf 8781650092566125297862) (lf 139104396091627))) (node (node (node (lf 1417349) (lf 811059) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 12819325111) (lf 120960977551514)) (node (node (lf 117108525703317) (lf 3293443) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3277119) (lf 120409073901723) (lf 120409073901723)) (lf 33538661720085) (lf 129206509461699) (lf 9150666052579048063176)) (node (node (lf 2886000675) (lf 15301910628) (lf 2886000675) (lf 2886000675)) (lf 16711622825) (lf 1080978823360118928) (lf 9298240007368016167084)))) (node (node (node (node (lf 1335429) (lf 69826438291503) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 12080701492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 855787295844155546) (lf 50583239688212)) (node (node (lf 1695919) (lf 2072701) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 131951596797976) (lf 101716168319113) (lf 101716168319113)) (lf 1548473) (lf 121510733455565)) (node (node (lf 6715326495144419672198) (lf 3178773) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (lf 927851487757353094) (lf 130307497435301)) (node (node (lf 10805813397) (lf 3178845) (lf 10805813397) (lf 10805813397)) (lf 34638307680295) (lf 14027432133) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 140203773485231) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 15704580202) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12685107381) (lf 6308904982)) (node (node (lf 1812127763) (lf 69826371108926) (lf 1812127763) (lf 1812127763)) (node (lf 10994736881380318609451) (lf 139649252048936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6644392003) (lf 1040479)) (node (node (lf 119307280507029) (lf 3326241) (lf 119307280507029) (lf 119307280507029)) (node (lf 11216124826914660876304) (lf 128658296356966) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 114912455614601) (lf 15638257863)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 1515577) (lf 7449731143) (lf 68726792478765))) (node (node (node (lf 110512261243017) (lf 16175194349) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 12482723857) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 3468402267056396386330)) (node (node (lf 46731190542357) (lf 16980582641) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 119858981978166) (lf 3288703019) (lf 3288703019)) (lf 97926090784102505085681668) (lf 139652943691934)) (node (node (lf 50031738740763) (lf 3326257) (lf 50031738740763) (lf 50031738740763)) (lf 3691405347) (lf 58829979623499) (lf 136904835915945)) (node (node (lf 2214846489) (lf 12080685108) (lf 2214846489) (lf 2214846489)) (lf 136901614297269) (lf 62127843434569) (lf 130307900350669))) (node (node (node (lf 1679533) (lf 2040039) (lf 1679533) (lf 1679533)) (node (lf 31338833158153) (lf 16643981329) (lf 31338833158153) (lf 31338833158153)) (lf 12819292335) (lf 6241869901)) (node (node (lf 7822122132367603810436) (lf 3178761) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 138550948364346) (lf 12684992677) (lf 12684992677)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 981886983818403986) (lf 3195205) (lf 981886983818403986) (lf 981886983818403986)) (lf 270245118056103956) (lf 1053955576194228418) (lf 9150666052578913616040)) (node (node (lf 3615787041520735256611) (lf 15704563818) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1531963) (lf 6107603027) (lf 1957999)))) (node (node (node (node (lf 1597575) (lf 132507192090855) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 12483354682) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 121510330671253)) (node (node (lf 270353) (lf 8389361724) (lf 270353) (lf 270353)) (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1515697) (lf 139103053766813)) (node (node (lf 819742003734659206) (lf 3162391) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11745452199) (lf 126458467762266) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 129757741613220)) (node (node (lf 14832345237) (lf 3309923) (lf 14832345237) (lf 14832345237)) (lf 279253966913945638) (lf 15906480325) (lf 1071986469458493610))) (node (node (node (lf 188423) (lf 9372026984762097385646) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 16644104312) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 119311307448473)) (node (node (lf 5570256915) (lf 17114718431) (lf 5570256915) (lf 5570256915)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 6376087631)) (node (node (lf 101715094446217) (lf 3309861) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030849705) (lf 139653412798566) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 16040911015)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 31339772715033) (lf 14966989007) (lf 68727060930637))) (node (node (node (lf 368669) (lf 16175177961) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 14227767313) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705583) (lf 423388398255423514)) (node (node (lf 83418980732527781374738436) (lf 139654890193136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 131953610063926) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 6241787937)) (node (node (lf 87421711769747) (lf 3309881) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 12175328519692063703115) (lf 132506789388457)) (node (node (lf 10805829785) (lf 12483338298) (lf 10805829785) (lf 10805829785)) (lf 136901614297257) (lf 7583965261) (lf 139104396091621))) (node (node (node (lf 385055) (lf 1892535) (lf 385055) (lf 385055)) (node (lf 252227970163572744) (lf 17046683665) (lf 252227970163572744) (lf 252227970163572744)) (lf 17114325151) (lf 68725718605909)) (node (node (lf 1677910035) (lf 3178765) (lf 1677910035) (lf 1677910035)) (node (lf 1433647) (lf 125357748158536) (lf 1433647) (lf 1433647)) (lf 56629748359235) (lf 1876069)) (node (node (lf 4093878299) (lf 3162439) (lf 4093878299) (lf 4093878299)) (lf 101716973625493) (lf 6241755211) (lf 61030211084331)) (node (node (lf 93469629776035) (lf 16644087928) (lf 93469629776035) (lf 93469629776035)) (lf 33539064487979) (lf 680003) (lf 62129856929839))))) (node (node (node (node (node (lf 286725) (lf 69826572574767) (lf 286725) (lf 286725)) (node (lf 55528357404707) (lf 1187847) (lf 55528357404707) (lf 55528357404707)) (lf 270248416591036442) (lf 51132995625029)) (node (node (lf 1433745) (lf 2039993) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 8389369941)) (node (node (lf 3691175955) (lf 3326221) (lf 3691175955) (lf 3691175955)) (node (lf 3154468903) (lf 138551887888456) (lf 3154468903) (lf 3154468903)) (lf 6912794691) (lf 59380406698052)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (lf 101167217803412) (lf 6241755205) (lf 495455339820105802))) (node (node (node (lf 1089541) (lf 132507192058031) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 120960574849172)) (node (node (lf 1450129) (lf 16980353213) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 1135028616360984732)) (node (node (lf 18143619751945) (lf 3244315) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 40136872591368) (lf 61029808136231)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 12819308727) (lf 5436465223) (lf 68727060930667))) (node (node (node (lf 1368199) (lf 62129856716849) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 10201735192) (lf 56628540137507) (lf 56628540137507)) (lf 12685058221) (lf 136354006106264)) (node (node (lf 84672462880915) (lf 17114587327) (lf 84672462880915) (lf 84672462880915)) (node (lf 129205167022243) (lf 131953475846196) (lf 129205167022243) (lf 129205167022243)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 7969822190145161576596) (lf 3162411) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16174686377) (lf 136355548954736) (lf 16174686377) (lf 16174686377)) (lf 8560262142083443769540) (lf 136904835916005)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 66524279119897) (lf 14966972615) (lf 110016824881924623630434348))) (node (node (node (lf 1417361) (lf 16175145137) (lf 1417361) (lf 1417361)) (node (lf 8486322024707362447494) (lf 15302008932) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11732696719070832541726) (lf 122060556427466)) (node (node (lf 117108525670547) (lf 3227907) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 6174670880)) (node (node (lf 120409073885339) (lf 3162431) (lf 120409073885339) (lf 120409073885339)) (lf 29140480991253) (lf 129206375243971) (lf 136905372803241)) (node (node (lf 2885984291) (lf 14630469637) (lf 2885984291) (lf 2885984291)) (lf 136901614280873) (lf 132505178595529) (lf 139104127590605)))) (node (node (node (node (lf 548899) (lf 69826438324303) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 11274616839) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 50583239802948)) (node (node (lf 1695879) (lf 16712016089) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 125354526933016) (lf 128104447402121) (lf 128104447402121)) (lf 1564857) (lf 68725718556749)) (node (node (lf 100615582834835) (lf 3260687) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 130307766132933)) (node (node (lf 10537361557) (lf 3178833) (lf 10537361557) (lf 10537361557)) (lf 31339772796951) (lf 13758980293) (lf 495454789460115498))) (node (node (node (lf 565253) (lf 131407411994831) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 15435874311) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11658900734477227950108) (lf 5570617367)) (node (node (lf 1812111379) (lf 8523726942) (lf 1812111379) (lf 1812111379)) (node (lf 58827831861283) (lf 131952670539816) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 8523604059)) (node (node (lf 252219172996677640) (lf 3244321) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 62125695672361) (lf 136354743648356) (lf 62125695672361) (lf 62125695672361)) (lf 119310502125765) (lf 60480052314150)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (lf 12819292327) (lf 6375989323) (lf 59930565189709))) (node (node (node (lf 79790579942186610048679940) (lf 508967238280806448) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 12080783412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16980091037) (lf 51133398278171)) (node (node (lf 46731190509587) (lf 17114800369) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053944578930204834) (lf 102266795671606) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530505183301) (lf 139652943790286)) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 139654620758136) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 132506789404873)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416639157) (lf 1712209) (lf 132507057873101))) (node (node (node (lf 1679493) (lf 679987) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 15704662122) (lf 22542605918217) (lf 22542605918217)) (lf 12819325103) (lf 122060489179290)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 7822338331541218279556) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3309887) (lf 120409073868947) (lf 120409073868947)) (lf 270246767524986916) (lf 129207314800843) (lf 9150666052579048063144)) (node (node (lf 3422871587) (lf 15435874309) (lf 3422871587) (lf 3422871587)) (lf 16711622809) (lf 1080978823360086160) (lf 8855504637150434525356)))) (node (node (node (node (lf 1597573) (lf 110620845065368920025317422) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 12214255623) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103366643761306) (lf 121510599237829)) (node (node (lf 927837191354318982) (lf 68726792364093) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 136349643374616) (lf 128105521160357) (lf 128105521160357)) (lf 12685025441) (lf 139103053766869)) (node (node (lf 711652314142883974) (lf 3195157) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 1035937878814244998) (lf 129757943210180)) (node (node (lf 12684894365) (lf 3342685) (lf 12684894365) (lf 12684894365)) (lf 34638307680279) (lf 14832771277) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 9372026984762366017742) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 16107044871) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685107373) (lf 5503500310)) (node (node (lf 3422740499) (lf 2089199) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 100067638165556) (lf 102816082665643) (lf 102816082665643)) (lf 3615931174303144902723) (lf 778271)) (node (node (lf 119307280507017) (lf 3178789) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526761) (lf 131956831289446) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 15638257831)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 31339772813353) (lf 7449862223) (lf 68727060930661))) (node (node (node (lf 6198790635083801870468) (lf 16175194345) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059377319) (lf 12483436602) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 423388948615282714)) (node (node (lf 46732801155093) (lf 2072825) (lf 46732801155093) (lf 46732801155093)) (node (lf 3020251173) (lf 125356540198966) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 6376104017)) (node (node (lf 50031738707987) (lf 3178809) (lf 50031738707987) (lf 50031738707987)) (lf 3691405331) (lf 58829979607107) (lf 128108608430249)) (node (node (lf 2214830105) (lf 12214255621) (lf 2214830105) (lf 2214830105)) (lf 12416639145) (lf 7583965263) (lf 130307900350637))) (node (node (node (lf 918828892453732484) (lf 2039991) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 252227970163589156) (lf 16644186232) (lf 252227970163589156) (lf 252227970163589156)) (lf 12819292319) (lf 8389369947)) (node (node (lf 7822230220957683957892) (lf 3211529) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 8412670172896167501956) (lf 7181459523)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 270246767524872212) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 11208532131) (lf 16107044869) (lf 11208532131) (lf 11208532131)) (lf 34638710399027) (lf 5704933443) (lf 62129856929895)))) (node (node (node (node (lf 1335443) (lf 140203907735787) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 13422362631) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 120960776315076)) (node (node (lf 401425) (lf 68726725247036) (lf 401425) (lf 401425)) (node (lf 8560118009301034123428) (lf 100066832859176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1515681) (lf 139103053717709)) (node (node (lf 1253401) (lf 3227927) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 128657491050586) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 14832607389) (lf 3178861) (lf 14832607389) (lf 14832607389)) (lf 279253966913945622) (lf 15906611405) (lf 129758144315562))) (node (node (node (lf 319495) (lf 9372022478413690945710) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 16912449543) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665309) (lf 136903762026649)) (node (node (lf 3025491222364862709779) (lf 17114718399) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167038635) (lf 119858847760436) (lf 129205167038635) (lf 129205167038635)) (lf 111063963566275) (lf 8523604059)) (node (node (lf 119307280490633) (lf 3162407) (lf 119307280490633) (lf 119307280490633)) (node (lf 16174686383) (lf 131957099724906) (lf 16174686383) (lf 16174686383)) (lf 119310502109321) (lf 131407143297191)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 66524279136297) (lf 16040730831) (lf 68727060930605))) (node (node (node (lf 630813) (lf 16175177937) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 14228267092) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705567) (lf 122610379350219)) (node (node (lf 86321931657363) (lf 3162371) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094042157) (lf 136351656640566) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 6308986960)) (node (node (lf 102815008792731) (lf 3178813) (lf 102815008792731) (lf 102815008792731)) (lf 31339638579237) (lf 113813212455107) (lf 136904835899593)) (node (node (lf 10805813401) (lf 13422362629) (lf 10805813401) (lf 10805813401)) (lf 12416622761) (lf 7583965257) (lf 132507057823949))) (node (node (node (lf 647199) (lf 139654621610166) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 17046839422) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 51133398294557)) (node (node (lf 30238650343447) (lf 3195149) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 126457259802696) (lf 3288719403) (lf 3288719403)) (lf 5302198343) (lf 59930162520133)) (node (node (lf 6241361947) (lf 3211591) (lf 6241361947) (lf 6241361947)) (lf 103915996881045) (lf 7315497035) (lf 59930565173323)) (node (node (lf 1351717) (lf 16912449541) (lf 1351717) (lf 1351717)) (lf 33539064487963) (lf 679955) (lf 69826572574823))))) (node (node (node (node (node (lf 286727) (lf 69826438324327) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 1105937) (lf 55528894275619) (lf 55528894275619)) (lf 279255615845777434) (lf 51132995624981)) (node (node (lf 1695889) (lf 16712016089) (lf 1695889) (lf 1695889)) (node (lf 128104984289447) (lf 109961363914776) (lf 128104984289447) (lf 128104984289447)) (lf 9371806279240076607646) (lf 6241820701)) (node (node (lf 3691241495) (lf 3162383) (lf 3691241495) (lf 3691241495)) (node (lf 4228243499) (lf 139651399532616) (lf 4228243499) (lf 4228243499)) (lf 6912860231) (lf 59380406698020)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (lf 103366241058964) (lf 7315497029) (lf 495455339820105770))) (node (node (node (lf 73733) (lf 140203907735759) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 990910679573102740)) (node (node (lf 1712273) (lf 139104060407996) (lf 1712273) (lf 1712273)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 1826911)) (node (node (lf 252219172996694036) (lf 3277083) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 43985364631560) (lf 60480052543558)) (node (node (lf 4228128799) (lf 3162479) (lf 4228128799) (lf 4228128799)) (lf 12416639143) (lf 6376005711) (lf 62129722712141))) (node (node (node (lf 1630343) (lf 62129722499121) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 11274616849) (lf 56628540203047) (lf 56628540203047)) (lf 12685058205) (lf 1794139)) (node (node (lf 1220629) (lf 140203773386943) (lf 1220629) (lf 1220629)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505150531) (lf 8523603999)) (node (node (lf 7969822186296669536392) (lf 3195179) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 138554572243056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 128108608659657)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 66524279021593) (lf 16040714439) (lf 110016824868412175078228012))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11732696719070832476190) (lf 122060556427418)) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 119859250413626) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 6913040483)) (node (node (lf 102815008776339) (lf 3211583) (lf 102815008776339) (lf 102815008776339)) (lf 33538930286629) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 3422855203) (lf 14630821978) (lf 3422855203) (lf 3422855203)) (lf 136901614280857) (lf 132505178579145) (lf 139104127590573)))) (node (node (node (node (lf 9518817198302440767492) (lf 69826438324271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 11275395112) (lf 55528894341157) (lf 55528894341157)) (lf 104466222637226) (lf 50583239802900)) (node (node (lf 1433759) (lf 16712016057) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 126454038577176) (lf 97318121808009) (lf 97318121808009)) (lf 1564849) (lf 68725718556701)) (node (node (lf 100615985504407) (lf 3293455) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 130307766132901)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (lf 34638441930791) (lf 14832738507) (lf 131407546245323))) (node (node (node (lf 1122437) (lf 131407411994799) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 15436144742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11658900734477227884572) (lf 6375923735)) (node (node (lf 3422724115) (lf 8523726910) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 136350717116456) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 6376087583)) (node (node (lf 88520954929301) (lf 3277089) (lf 88520954929301) (lf 88520954929301)) (node (lf 11215841098488869093392) (lf 138553766936676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 128106595147973) (lf 16040927463)) (node (node (lf 6375596059) (lf 3309935) (lf 6375596059) (lf 6375596059)) (lf 12282290327) (lf 7449731147) (lf 59930565189677))) (node (node (node (lf 79791760533807327459983364) (lf 62129789599792) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 12214255633) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 52232909905995)) (node (node (lf 46732801122323) (lf 2089209) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064422562) (lf 109963377180726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042054213) (lf 122610177917086)) (node (node (lf 32437673631771) (lf 3211569) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187603) (lf 139654889193596) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 132506789404841)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 101717107974313) (lf 5436465229) (lf 132507057873069))) (node (node (node (lf 1417373) (lf 6577340466) (lf 1417373) (lf 1417373)) (node (lf 26940786663433) (lf 16107044881) (lf 26940786663433) (lf 26940786663433)) (lf 12819325087) (lf 1810525)) (node (node (lf 117110136348821) (lf 3326211) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (lf 270246767524986900) (lf 129207314768067) (lf 9150634525732254580904)) (node (node (lf 6644097059) (lf 15436128358) (lf 6644097059) (lf 6644097059)) (lf 136901614182553) (lf 1080978823225868432) (lf 9298240007368015970476)))) (node (node (node (node (lf 1204359) (lf 110621361578709332567638062) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044227608580) (lf 12214919222) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 104466155389082) (lf 121510599237781)) (node (node (lf 1187857) (lf 8389492828) (lf 1187857) (lf 1187857)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (lf 1548465) (lf 121510733455517)) (node (node (lf 819738705199775878) (lf 3227925) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 1035941177416278150) (lf 129757943210148)) (node (node (lf 14832378013) (lf 3318163) (lf 14832378013) (lf 14832378013)) (lf 30239992635415) (lf 15906513101) (lf 130857723322570))) (node (node (node (lf 1105927) (lf 9372026984762366017710) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 16107233392) (lf 1368103) (lf 1368103)) (lf 12685107357) (lf 6308806678)) (node (node (lf 5570224147) (lf 2089183) (lf 5570224147) (lf 5570224147)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 8523604047)) (node (node (lf 119309428007063) (lf 3195173) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (lf 119311039013061) (lf 128108608413863)) (node (node (lf 3468267126628559306774) (lf 3219847) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 31339772813337) (lf 14027448523) (lf 62129722662989))) (node (node (node (lf 7379382255801213173892) (lf 132507192074417) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 13422362641) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 423388948615217178)) (node (node (lf 46732801187861) (lf 2072817) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009387) (lf 126456051843126) (lf 4094009387) (lf 4094009387)) (lf 97926681115943859833552900) (lf 6376103969)) (node (node (lf 10404224882845128286226) (lf 3211577) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3959840803) (lf 12175256455500821782594) (lf 136905372803301)) (node (node (lf 10625473221738958618640) (lf 12214902838) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12416639129) (lf 5436448841) (lf 139104127639757))) (node (node (node (lf 647185) (lf 2089191) (lf 647185) (lf 647185)) (node (lf 252224121671548936) (lf 16912449553) (lf 252224121671548936) (lf 252224121671548936)) (lf 17114325175) (lf 6241869853)) (node (node (lf 1237015) (lf 3227913) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 7181459491)) (node (node (lf 2214830107) (lf 3293509) (lf 2214830107) (lf 2214830107)) (lf 103916265447589) (lf 1679437) (lf 61030211084387)) (node (node (lf 11476967587) (lf 16107217008) (lf 11476967587) (lf 11476967587)) (lf 34638710399019) (lf 5704933395) (lf 69826572574827)))) (node (node (node (node (lf 1597587) (lf 132507192090831) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 13422878792) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 990910679573102740)) (node (node (lf 663569) (lf 68726725247036) (lf 663569) (lf 663569)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1450145) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 3277079) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 131956025983066) (lf 16040452267) (lf 16040452267)) (lf 44535120453641) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 252231819058266134) (lf 8707854109071898132676) (lf 130857655943338))) (node (node (node (lf 581639) (lf 1974385) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 16912539772) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 136903761928345)) (node (node (lf 10134659219) (lf 17114587327) (lf 10134659219) (lf 10134659219)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 6376087583)) (node (node (lf 119309428007061) (lf 3211559) (lf 119309428007061) (lf 119309428007061)) (node (lf 11879686313) (lf 136355146301546) (lf 11879686313) (lf 11879686313)) (lf 128106595131529) (lf 15503777959)) (node (node (lf 14966595743) (lf 1106053) (lf 14966595743) (lf 14966595743)) (lf 66524279136281) (lf 13893198023) (lf 68726792429645))) (node (node (node (lf 630829) (lf 16175177905) (lf 630829) (lf 630829)) (node (lf 6715398561535624495238) (lf 14630469649) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672815) (lf 122610379350171)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315267629) (lf 138550679928886) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 6308986912)) (node (node (lf 120407194837147) (lf 3244349) (lf 120407194837147) (lf 120407194837147)) (lf 31339638579221) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 725166411895472272) (lf 13422862408) (lf 725166411895472272) (lf 725166411895472272)) (lf 12416622745) (lf 101553901283135817486237712) (lf 132507057823917))) (node (node (node (lf 647215) (lf 2039929) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 68725718605901)) (node (node (lf 2080579607) (lf 3244301) (lf 2080579607) (lf 2080579607)) (node (lf 3288719399) (lf 128656283091016) (lf 3288719399) (lf 3288719399)) (lf 56630151028807) (lf 59930162520101)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (lf 846777897163456660) (lf 5436448837) (lf 59930565173291)) (node (node (lf 29139809902627) (lf 16912523388) (lf 29139809902627) (lf 29139809902627)) (lf 279256166205636650) (lf 6107586627) (lf 62129856897103))))) (node (node (node (node (node (lf 286739) (lf 61030076833871) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 1187975) (lf 29140078370853) (lf 29140078370853)) (lf 105016045559963) (lf 46734814781461)) (node (node (lf 1302663) (lf 16712016057) (lf 1302663) (lf 1302663)) (node (lf 101716168335497) (lf 116558433779736) (lf 101716168335497) (lf 101716168335497)) (lf 12819341497) (lf 8389369933)) (node (node (lf 84022336846697872777953286) (lf 3211535) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468971) (lf 119860995244116) (lf 7449468971) (lf 7449468971)) (lf 98531217785703672605851654) (lf 55531914428452)) (node (node (lf 6241624093) (lf 3293515) (lf 6241624093) (lf 6241624093)) (lf 846777897163456660) (lf 7315628109) (lf 495455339819909162))) (node (node (node (lf 172037) (lf 140203907735727) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 15301640199) (lf 125906229469349) (lf 125906229469349)) (lf 11658617006051033448476) (lf 6376022087)) (node (node (lf 1204243) (lf 2089087) (lf 1204243) (lf 1204243)) (node (lf 58827831877675) (lf 126455112319016) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 778331)) (node (node (lf 252215324504653832) (lf 3178785) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 43985364615176) (lf 60480052543526)) (node (node (lf 6375612447) (lf 3211631) (lf 6375612447) (lf 6375612447)) (lf 12416639127) (lf 7449747535) (lf 62129722712109))) (node (node (node (lf 1122313) (lf 62129789829200) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 11275477032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 16980091061) (lf 52233044189267)) (node (node (lf 29138736029715) (lf 17114833137) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 7969822190145161576584) (lf 3244331) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691421747) (lf 139654083887216) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 128108608659625)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 11511025036863824265240) (lf 16040845519) (lf 132507057873125))) (node (node (node (lf 1286277) (lf 811091) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 11732696719070564040734) (lf 999920078253801626)) (node (node (lf 99516339658901) (lf 3260675) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3244351) (lf 120407194820755) (lf 120407194820755)) (lf 33538930286613) (lf 120410416439491) (lf 136904835670185)) (node (node (lf 6644080675) (lf 15301640197) (lf 6644080675) (lf 6644080675)) (lf 12416524441) (lf 941365585509941392) (lf 9298240007368016167116)))) (node (node (node (node (lf 1204357) (lf 69826438291535) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 12080021511) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 104466222637210) (lf 46734747664404)) (node (node (lf 1695903) (lf 16711884985) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 128653061865496) (lf 128104984289445) (lf 128104984289445)) (lf 1564833) (lf 105181121517887267174711324)) (node (node (lf 100615985488019) (lf 3326223) (lf 100615985488019) (lf 100615985488019)) (node (lf 4058562945784431853606) (lf 131955623329876) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 127007486173379) (lf 128108474179749)) (node (node (lf 14832345243) (lf 3342673) (lf 14832345243) (lf 14832345243)) (lf 34638441930775) (lf 15906480331) (lf 131407546245291))) (node (node (node (lf 1220741) (lf 140203773485263) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 15704342535) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11658900734476825231388) (lf 6308905030)) (node (node (lf 5570207763) (lf 8523595838) (lf 5570207763) (lf 5570207763)) (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 778319)) (node (node (lf 84122774184073) (lf 3293473) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124826914795126800) (lf 139653278580836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119311039013063) (lf 131407277777063)) (node (node (lf 4228112407) (lf 3342703) (lf 4228112407) (lf 4228112407)) (lf 855785096552431766) (lf 6375989319) (lf 68726792478797))) (node (node (node (lf 79791760605864921497911300) (lf 62129655382064) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100616656707747) (lf 12215001142) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971869) (lf 423388948615282762)) (node (node (lf 29139004497941) (lf 2089201) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 139652943790238)) (node (node (lf 50031738724379) (lf 3309873) (lf 50031738724379) (lf 50031738724379)) (lf 3959873587) (lf 1663051) (lf 136904835915977)) (node (node (lf 2214846493) (lf 12080021509) (lf 2214846493) (lf 2214846493)) (lf 101717107974297) (lf 5436465225) (lf 139104127639781))) (node (node (node (lf 1679517) (lf 2089209) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 16107315312) (lf 26940786647049) (lf 26940786647049)) (lf 17114325179) (lf 6241869909)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906250925) (lf 136351925076026) (lf 15906250925) (lf 15906250925)) (lf 8412670170696942895236) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (lf 252230719546621972) (lf 981897982156300482) (lf 9150666052579047833768)) (node (node (lf 6644129827) (lf 15704342533) (lf 6644129827) (lf 6644129827)) (lf 9150418326558640242840) (lf 696403) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335431) (lf 110621361574202983892762670) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 12482723847) (lf 95119098552483) (lf 95119098552483)) (lf 1548349) (lf 119311307415701)) (node (node (lf 139273) (lf 8389492796) (lf 139273) (lf 139273)) (node (lf 128104984289417) (lf 139648178307096) (lf 128104984289417) (lf 128104984289417)) (lf 1548449) (lf 139103053766861)) (node (node (lf 819742003801809030) (lf 3277077) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16040468655) (lf 125358956118106) (lf 16040468655) (lf 16040468655)) (lf 1035941177349128326) (lf 127558718357668)) (node (node (lf 12684861589) (lf 3228003) (lf 12684861589) (lf 12684861589)) (lf 34638307581975) (lf 14832738501) (lf 130857723322538))) (node (node (node (lf 73735) (lf 9372026984762365821102) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 16643981319) (lf 30239321546787) (lf 30239321546787)) (lf 16980091067) (lf 136903762026697)) (node (node (lf 3422773267) (lf 2089151) (lf 3422773267) (lf 3422773267)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 8523603999)) (node (node (lf 119307817394325) (lf 3227941) (lf 119307817394325) (lf 119307817394325)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 128107132035269) (lf 16040911047)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 66524279136309) (lf 14027448519) (lf 62129722662957))) (node (node (node (lf 7379454313395251101828) (lf 16175194321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 13422960712) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 414381199000682522)) (node (node (lf 83417800140907063963435012) (lf 2040049) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234859) (lf 128655075131446) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 6376005665)) (node (node (lf 10404368998033204142098) (lf 3277113) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840787) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 10805829789) (lf 12482723845) (lf 10805829789) (lf 10805829789)) (lf 101717107875993) (lf 62127843418185) (lf 139104127639725))) (node (node (node (lf 647175) (lf 2089143) (lf 647175) (lf 647175)) (node (lf 252227970163589128) (lf 16912621692) (lf 252227970163589128) (lf 252227970163589128)) (lf 17114325167) (lf 51133398294605)) (node (node (lf 30238247673875) (lf 3326217) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4899528771) (lf 106993846205060452603936802)) (node (node (lf 1946378261) (lf 3342661) (lf 1946378261) (lf 1946378261)) (lf 103916265447573) (lf 5167996997) (lf 61030211084363)) (node (node (lf 11476983971) (lf 16643981317) (lf 11476983971) (lf 11476983971)) (lf 34638710399003) (lf 745555) (lf 62129856929871)))) (node (node (node (node (lf 1597603) (lf 132507192090799) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 14227767303) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 120960776315028)) (node (node (lf 1187977) (lf 68726725247036) (lf 1187977) (lf 1187977)) (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 855787295642878112) (lf 995415378645057692)) (node (node (lf 13745439023113) (lf 3162395) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 61029808365639)) (node (node (lf 1302559) (lf 3244397) (lf 1302559) (lf 1302559)) (lf 279253966913847318) (lf 1695823) (lf 1941613))) (node (node (node (lf 1122439) (lf 62129856946257) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 17046683655) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 136354006204616)) (node (node (lf 10403094675) (lf 17114718431) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 69825364451407)) (node (node (lf 6789122479188201341064) (lf 3227943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 138554169589866) (lf 132503030833321) (lf 132503030833321)) (lf 128107668971721) (lf 1071984270166769830)) (node (node (lf 10671579287) (lf 139269) (lf 10671579287) (lf 10671579287)) (lf 31339638497305) (lf 14966972619) (lf 68726792429613))) (node (node (node (lf 9887797121271134814212) (lf 132507057660081) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486285992611741450374) (lf 14630920282) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 121510733373595)) (node (node (lf 117108257235091) (lf 3195139) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009381) (lf 139650191573046) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 51683221176352)) (node (node (lf 102814874558611) (lf 3277117) (lf 102814874558611) (lf 102814874558611)) (lf 33538661834789) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 1335331) (lf 14227767301) (lf 1335331) (lf 1335331)) (lf 16711622837) (lf 114912858317001) (lf 139104396091597))) (node (node (node (lf 9961593105864873607174) (lf 2040041) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 98966247473176) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866551) (lf 68725718605853)) (node (node (lf 3691192343) (lf 3260685) (lf 3691192343) (lf 3691192343)) (node (lf 4228259887) (lf 131954818023496) (lf 4228259887) (lf 4228259887)) (lf 6912811079) (lf 55531981545509)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (lf 103366442524836) (lf 6241787981) (lf 61030076801099)) (node (node (lf 55528088969251) (lf 17046683653) (lf 55528088969251) (lf 55528088969251)) (lf 279256166205636634) (lf 6107586579) (lf 62129856897071))))))
set_option maxRecDepth 524288 in
private def p2469306 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x329453786e70e061ea4653c8d514ed32963738ca18f421c0a5c7c0cb14ce07ec051809f171e293c12b83d30531237e4da88de992301fc48288dd12960cb25c7c87d14ce07ec051809f171e08d414e82990ea60f9c3214b8f8e0221f40fd80a30142027c64880f501fe290c5c783b1076e0a8c09f8a4b0ea603ac31f4b8f83f61c0464880ff148603d443e8ca107320f9c65248e191c2131c5c74b85970a01fa652c4510146028404f82a3027e1d4c062863f01d6292c1b68ca3882e127a650c1fb069e0d1c5298a4b07c2312a648cc910c62327e3588c9d90ea29ea648c0a3014221ac1ce83a107620edc2288a4b093e105c223889714ed23ae07f863291cb03fc1ce40cb94d61b9c4728a6f0f421fcc13381fb14062704051809f012a1c0c3938725108e212411a81e1094615f428d85a305b20a6406583b11496083c1f083cd126624d449c8a43149e237447088eb1922236c4798975001a013c26880c9024d32662ed88468197099c50189c10146027c04a87270e4a211c4248235094615f428d82990762326447088df11f625c4006805f09a20d3406585f506da061c3064c9985fa02544a6832c927f0d1c1cd48e583f629ac3738c991496081410688cf14f620141338a031382028c04f80950e4e1c9411a829d0eca295c27c84fd115622b418481b300fe241c48488e111ca237c4a28983127e0034123834d08ae21b415685ff19371e2c3c2857b0aa9326653583db0dce028c04f8299046a1c9c4028c97919e29ea64ac0cf06d92fde0698bf6992718541c24c919406270404a80f701f62d8a647c40d14a532363528664991723e402f4c89814602841d883b7093e11a45274c87919e29bc642c7a31129320e1508257149d32062f78c7f81a6183263ec4cd0e0531ee456845108192df646e8b7c98f313fc3174c7781a60db263ac07f102624344ca89ac930326cc4c04c73896e162c2784c7187a6095c1504be588962f92637c5950b221c4a636c59709d531ae2cb84f098d30efc633c04902552e3634c8b8c98cb111c1c04c638f3e1c4a630c74d10c9317e35386dc9893115c6044c4793de1ea44f34c2d805600945e44c2986320992613cc4713d526fe0e68146936f309c4fb80ff13a626dc1e283c31396273c1d8887913d630b420b8c48936f30a44e780ff01fa274c43c89eb10ee27fc5ea89bf136e1ac460488ab1876204462ec07f08c2316e48589ab12d130a661380ff13a60f2c43c89eb10ee27fc07a8bdf13ce316c4f988d51851316e07a87fb17c622ac228862d075e08d43954c2990f227ac43b89ff11b21ac460488ab08a2201461489ef13961f1c62cc2270eb21c5262bc451181131563768c5389fe1c92628c029004e30e2609c5a51825313e19b849e989b00ac0128be097e300ac0138bf0989710c41bf4c4986fe089c623cbdf13cd243e1ed8343093d23be03f88ef121d311620e83fe9887176c3704c418bee1a9c3294c3f82d619aa61ec86b0c1d30ee40788aa98730d1c1b74c378bb61a943704c3582d61052619c7db00e530c63e38864985b0ec46164c2f888e0dfa616c9c100462fec4ef8bdf13ce089c1bf8443088a01cc22384e913f61c64615c79f112d30a6014802507960ebc11a82748fc3139c38947df8fbe1f82613c0ff10e6274a612c7fb18471b943924c2189fe307e3728728983b2fec4ef4c1b8dca1fec3934c1988fe103a60bc31f0125305635a86e11827169c45547e18fc201ca608c4e30c35247e4d9891e981f22bc2d988ac924326d44904c0d886e103a605c7b3177d302635888ae980f1384602c55b0975300e31785b11155300640088aa97ff10f42074bfd86f61c625fdc02b004e2fda5fcc4e900e52fde2f7860e97eb137430d4bf38fca01ca5f8c6830c212f16015802717892fbe35288ae97db11bc5b54beb8d5622ba5f4c22706fd2f9e2b6866a97cb11240394be38ff622b25efc6e517bd2f862ed852697bf00ac014870697bb19cc44c4bdb89fa1c925ecc6e50e0d2f5e4d8893e97ab0d245e9c029004e0dba5e8c4e70a992f3e282862f0b661c925e6c909179726c44be4bc989fe148a5e3c5f70d7214143174bc58be2183a5e1c349083a0daa5e0c4cd0e0d2efe3728704977b13a430b8385088a2eee221807285f70bec1564bb9930226cc4b74bb78e2e1c542cc87dd00e52ed638b87150b3213aa5d5c5c517552ece161879c97631b9c3d08784975f20643ce4bad8dce1ea43c14bab8646024a5d4c16302d605a45d48021056e0af4039855d01252ea60b181690ac2159c03982b301252e9e373878a974b163c1758072974704140818b62974303143064b9f83f61c625cec0c506dd2e6e20781c90cc92e660b58664972f131c3814b9581fe0e6a5c9c4cd0c152e4611f8398971f237c0064b75801a08345ba4b8d8d2e01ca5c5c44116e12e263cb879d05ea163c0394b8782c62dc25c2c9071707017c5c0c8e111f52dfe3f9872696fb236c0064b7b8ada1e6a5bcc0d516ef00345bac05f11b626cc47c4b73920a26cc4c54b718fae1f540394b6f8ad62db6363866296d710c42074b6988ae22b25b3c50916cb159c25d4b63848609145b0c00d16bf01fc46f89b5120d2d76483807e96b712dc3ca4b5987ae051a5abc0e50c412d5610c838296a703ac3104b51844e1c5a5a7c02f017e062c0b6808100e5) (ReplayFast.packedGroup 6 0x222c5318a03012a270433686e51b0a190408d8d8b0c16131c3068725179e1ca4319862f06162e8c05486b3123b01fc083890b135624726c5c4f512121a4c445866d1b0a18fc320871d14b617bc05280a1013e232453d86b10c1618c425e80f50a8e1834062813f07ce23543b54d8986920daa6c2ca6314b6361453d86e50bde280c04a89c10c1612f42638d37179e1ca43198ba31b0f21dc5274d858bde1ac430584bd1a6e18ba6c1c4cd0a41222e469888a9aff0d1c5ca488b911632b26bcc7a9112935763cf8894911721c45338d7b111533d611a8728911721c4533888b14ae13fc3368a7719ea1c946ae887f1af1222e4388a6714ee33d44458d5f14c61b943d98d7f1a6e360625e87029aff21c46118a669a6f029404f84f509fe34da6bec6e51a61357644a87b31aba298a445c87114ce33d431b8a5709fe184c53b866d111635e43928d7b8ff633426bcc6e5112a318c5314c31814a028c40c8c309abf18dc6af4d7790d6183269ac4511a6935d60bf86dc9ae71bb44028cf8826b21f446c411188a2293c05180a108ae294c21b849f026a04426b8c227053135be06986109ad713343084d6987ce127a088c081140e0444697c0c1081d3446697836e921319b452f8d691ad629bc6a086ab1a221c742fb86ab19ee280c04a88ab1006200436e88af034a01fc48489b112fa18bc32784ab0a0d35b6052809f140e02142a5854d09b2145a6b5c8d51ad3018403286a09acf05045214d65814a028c3cf87a910ca20645354d0587b634126b1c0490a4535863f888ac9abf1d6c5e8c0a5013e2f426aec4bd09ce295c6adc4ff1ab3176c2904d578d4e33da6aac08500ca007c0fa856f0f35354e1138d518e8e1c5a6a7c7a1199535363a387129a970e5c3954d49921201fa6a3c4ff0c6535163a087129a8703d409f4b5f801a08ec5af4d41919229ea69fc759148d34f603f890b135624b40ea4c83878a320c5234d3388de34ca664c01d02d6332269bc54514ad34ce4678d330cda029404f80850106281c0318a6f116621d4206840f14ce34dc69e8a6b058e1fcc376801f03ea145c6428a7711421a4c52d85ef18aa182c52b84bd0e32151453180cb0f421c1269ecd33081e22cc2068d370cbe1e544508a771a771e7c69cc66d112934de042808301020194031806102de006c00e82c70ade1e5445086a09a6b03d41cd4d33914629dc20b866d113134c63d987029a5f082c5234d2d8bee338a691c79f0e2933ae68f866d19d629dc6918a6f010a0204366865b112a1e7c3d18a6b1a5722e43ca4d29883a2262693cd21093d349607a86309a47233c68f4d21882e2262675cceb010a020434986cc9a3f021404086d09a3b1ecc44a4d1b8dca32c268ccb6b14a5345e41c87949a2b22642288ca29a2703ac0a44d1199fe299a687c7f30dda1c92686c14b0ca5336e27a8cda9a1303146844d0b81ca0e12684c4bd0c41341e1058bbe9a0b089c1514d038fe222aa680c79f0e052f365e6807e99ff1fec4554cfd81a60dba67dc6e519f308fc3934cf78bb61b6a67ac06500c21a8a679c17d0db933c609e8135018533be2f78c7899db051c5214ceb810a020403280610da223243514ce984160dca673c4f50a89339606280d30702292a671c0ff0c61338625e8c871129337e3f8886499bb17bc3054cdb8fe21c9266cc7f51155335e22888ae99ab105c4524cd38bde1832668c8cd14f5333e0e886e0999b017c2aa898111f1320e051809f07620ef46414ccb8dce1c12664c5710cd5331e4028724998b1fd465cc6b1115532b646b8a6e995703fc5214be1899a2f825c7c5db109d227627f8728911f028c04f825705310f4621b8a5286ef201439340cb94d61b9c0658a470416292c1e88b8f111e105c1bb844714ee1ea43818cb91139321e3368622911f032c5238b8f0416292c44783dd1485223e0658a470416292c0fd83850196291c5c7820b149629ac062888f01fe32b246ec4cb0e05236e2fc8b7c91371a94331488f8762049c092826b0796293c1ce886b0c621ac436a8a7b1192321c53b43d194d6032c523820903fe082c52583d114b623443738a5b0bde07ec320888f0c16183438080c507060e146558417113629da447c6e70bde280c4e080950d061a1453b805f11f2237446d8cab111e0dfc263843d001a294c661c35710d932ae09e83cf070a32ac5274cc18f5232fe3418894997b19b44524cbb91aa29ba65cc66d196f12f43114cb58f3e2292659c7a9112d32c611f8728995b0f2c5274b8f8196291c1058a4b03f629ac6568a770f522e3a657c5f30bea2dda656c0cb148e082c52581fb185d234637387ab099e1c0a1e8ca6b0dce0f4438187a90f4229dc4688a6e911f17bc30780c507050f460658a470416292c0ff820903f629ac3738a031382025403089c5111e295c31b863d14b6290c26784c70bde32b4306868500be23e446e88db001a029c078838307a2293c1a9886c995b280c4e08095019203445bb488f8196291c2668a5b0c76290c02484c109961c041058a4b03fe08240fd8a6b0dce223c4398a4f07be2e3c1bf8a77195710f45298ca9869e21b25c7c897082e0dfa447c63b1486280c4e080950bf6003446d88dd11f2017c0e98a43111e21cc527488f877203fc09440cb83f6028c04f80cb14ce2e3c5398751111e0a8a5c7cb8f14d6)) (q (ReplayFast.packedGroup 6 0x2ea70ac6731909384e11a8e13162a21ec3a98df09c27296450f88a7119e21d45878e1316152e06196805f17022532704c05f09a223f44b9c9b112e536de17f8d2385fa0e62615c9b512e130a66df8acf07e227846158e19162230a424e8495081e36dc3af8ded15720d1c1db8de31b862a1c07f839b073a08d46918b151c1221ea6f8c7f1115237c2691c75f06862c3c1938a59143e229c43a864116163854709828d1a4621226f1c0bf031603ca6dbcc29092a0d0c587849d064e36fc5678e19162230ac1f88b091b6e0e0455c8347076e370c54380ff07360e7411a8de3162a21ec3a98e09997237f635887f11be318d427a873e9bd707d41184de394b2287c45388c910ea2c4c58587b31c2621226e1c051027d36de6148495081a103c1a18b0f067a0cdc6df8e191442296c4f080bf031603cc0398c4b043207ec1638df109ae158c25d850b161621ec5df88c91c1130a66df8acf1c322c446158a5b13c230a4584875f1bda2ae41a383b71b862a1c07f839d046a0a846f58db71b8b073424f4dc38ebe014415182a103f6086c112836f06d6031420b813f081a076c18c82c700e61f446e04c299b7e2b3c70c8b1118522a1c07f83bd1b862c5443d87531bfa2c3c3208cb90fe237126e1cc2914b6233c4648b0f162637cc65ec7b31b9d30a66df8e1914b627840288c29162a21ec358875305460a840f9873904aa32f45878dc3039a125c0ed86e1081a172c17382c710ca1f2c0394cbd962a296c4f0883d19b223645868437093e07340ed86dd16e232f2614cdbf1442296c4f088cf119221d44598b0f16262c2c3d98bbf1bc607ec3f98299161a36f41618c289c3321c443788d71c2f2c2c58a8dd5161d3856709884d1b8e172c27a854a9c27380c39181b30c69383e0fb840c9be337c40104e0d80a218f40a34e0b8ce622526f7c0ff150d36de0238051150e03fc1de8128985736fc5108db71bde36fc3af8a2114b627847098b131a5e105c21a843300e6139461587129b6f36fc5108def1612383c58a8e0d161621c458a8a211b7e36dc7058a211b7e3814709c4371a5f127c69781b902313846173840c9c1f2c246db80f51b7e2b3c46688cf11922c445878b1310ea1ecc5858bbf03f60a6c625823515720d1c1db839c9c1b2c246db8dbf14423754705cb0f19721fc46e181b9092e34bc08c4db79b7e28846db8def892a34bc6f781189c131ecc5894db78ece2c443a98b0b0dca1d9458780f51b7e2b3c1f882671442296450f8e09162a232458987b30e0a07ec6258ab9068e0edc1ce839b046a091414c8051022e067c7018db69c131d9458787531bad381e12186f10e4d37f652d8dfd1c0b20f446c4e038ffa1ffc62dc07f18b61192700c6ab1bff20144554b738bba2dcc03f4dfd886e37ca6fdc2bb082137e635588aa9bef0b0c2064df58d4a22aa6f9c40f1bb2127a6f8c0bf081d37be0df840e9bd7105c24a8dea9bdb089c6254deb86d607ec14d4de9897a1c1a6f3c83d1bcb224446c4de38dca1c14424872703f60c9c6f0c235053137660db818903b936fe1e98dd9075e08d443b8b1510f22c2c6df8af509fe1ca44338ddd8d6218ba6dfcddd16120f4c43b8b1510f22c2c52d89e10ebe32e43f887fb100a2c3c58683430d621f1c6de88650576172c6df8ddf839a1b826eec3d31bb20ebc11a887916161b946ee889d15e9377643c8b0b0dca0f4c6ec83af046a21dc58a8a5b13c2306c3938b0f0fe220141a18765161a36f435882bb1b7e073437085cb10ca125c3e5840f031201ca6ecc3ad01ea0f4c43b8b1510f22c2c52d8dd9161e0d0c35888ab1b5e1fc457a87650542370c02881b9092e07746edc189081d371e6e387249bb321dc58a88791baf2c2c6eac7fb1971374e25e8dd18b9615126e7c417112d37363d988969b9715a425d4dc98bee2c1a6e3c8670c653716358863509ea370c0e681290dc2011c2e5854a9b87296c4f0849f11aa105c21a84331626225c039879f0bca21926e0c4e50e2536fe52d89e1093e235420b8435162601cc3e588990f2a19cc2b28b069b7b1054206818d171136ee218849e9b730b845c14c338c5a0e723f4c7dd18651f9e3f380710fd136de3d9884710922efc2e982d9192125e64d989789b6b1c1438486e909a136ce1a7845707fd36c6037806d0fd536be27f863491f323fc4d5892d11f226cc48288af11560c3422f807f182a16c40ea8dad81fe18d26bac6891aea22626d5c45f1b531b144574da78a2216dc2e28864975711f45d54da5863a0b1a6d1c69d0d3601ca6d0c6af0dc2367e2d1862e9b3b176c3f987a3108d366e1c1837f032e03c25dacbb500661c5a6ccc4cd15ed365e10d8714982f010c60b4d95805e00cc3104d938be22e4a6c8c349068e2b2a6c7c6e50dce2cc26c6c9b31209362e25b85709b0b00bc0198622993f25f453b8a630cda327c53787b3112a29da64fcc9f192d35963a58d64993f25f453b8a63012a270433686b11132225436d86dd197230240bf82e30f661ea43de8c13061a017c40988f9134b26cc4d2497d94c6361444589090d26296c2f780a5013e19b4305897d097a13343208a570a8a13d431786b11a8125f653389090d26296c2f7866d0c161334263860d193e046c50180950c5e18c436d86dd0b46068c0be850712fa26c449581d49b0b24243498a5b0bde) (ReplayFast.packedGroup 6 0x82043c0870041011602280208087010c010403f807e008201ac035004125b64dc80208117022c01040418082008202fc96d00bd00364b6800c92a325b44a8493192da24c247bc96d11ed01fe4ca807e91d326544744983932a261a497c995125d23fe4d588fe91db26ac47648e79356239a37bc9b10ded238e4d888e2926f26c449b491b9362246a48ac9b1122923d64d888f492c726d44ce4945936a260a4a1c9b5128924d64da8934922726d4489493b9366258a48cc9b3128524364d9893a921726cc48c46f7932e1bda481c9990ded01fe486807e91ff242c03f405f9206017a47ec8fd00bd23b647f805e801b23b400648e991d20032473c8e70019238e471800c977b00cc5de4e038ff6380a5d1c03917452d8e01d8b629b4f01146d34e538fe631525d5c045175538361f68e0c98a30edc628432f81360cba198c09b0661075604c81d481b3009c06c432d81360cb2109c0290425083e014820e842b00a410a421180520842083c039020d092601d8248848f00ec123424b8076092a283c03d0a0d134e01584d289a300ac26844d580561352026c0250099012e012804a8bbb02742ee404f804a013a06bc02701ad37ae1738dea9bdb0f7c6254c6d87b637b2618c741186131ae0198c6c8bdb00cc63545eb814a17aa28bc0450a2d144602285108a2701142894515808a1452277c03309dd015e01f80568bd302942f645e7814a179a1a2c0a50bd103be01780ee81e300bc07840f3805e03ca17dc0a30689014e01f805280ab00fc02a42d185a20bea0eec0a103b9044e0208112822f010408b411580820452131c04304c50976021825c8233010408c44eb806613aa119c03104650986021826084cb010c132425f8086097a278c03309e113b601984ec89e700cc2794231806208c2116c031045908be018822e845700c41154dd9814237626f1c02f1bc5362e2c58d8a98e700cc6394e518432088c1634e4f80a2051a414c82908de315c58a4e4d8ad61e6a725c56b0f2939262b586629c8f15ac41587949c8b15ac2e44e4388ba22b2720c051029138fe11282a298b71e443344907844a1c5247dce31101601fc48389b511f6316c3d887af00bd38f626d84ba9c771f443ca858b0e2538e60e1840e9c6f1f2c3e680729c671e7c4244e19857610326dfc185113136366c6807e9753157c3ca490585d60b1a47cc5cb0dc120a66df8acf1c322c445d48af514b2277c50f8829161e0d0c46788d5162a2c4c71c83b107ce0f6c5438ab91c62241462d86b111f1241671883471b56099c52c89df143e241445688ab08ba1ad403f8907136a23ec49a8e331c6e2264211805f0b02161437185270242048c1ce836f03c20842482c3471b562c3c4828e3b0d6a169c2d886db0a4a224c091836c9c770d1c5c387f10f3e38c45878a5913be287c03f8907121a26d44ca88fb135a38cc71b8b0911321d64211886500be172c2c287af0db6148440988a90e460e6271ccdbf159e38645888829161e23545898ba915ea233c58a834314b2277c50f8cb90d6235d447c8e3915720d1c1db890518b6073471b8d269c7320a458788cf162a36fc56788d516262ea457a8c0908ba296450f86b11aea23e465c8dab13be10c44878ded039a2c2460a86e11c6601fc2ea8897121a017c4ca82df135a2efc38286e7102538de343889300be25c6170836a920b38c41a383b7170e1fc46d5826714b2277c50f8c1500fe241c48289b5136623ec4b888f118b61e7c7198b090eb221942e586e10dc622a434388931c6a0e6c1b6811f009538d6292852709461352719c7bd0f7e017a718c6891c5f109444c4c5b912e225421284230d0e017a5c3c30d06160e62414cdbf159e38645d48af510520f9c2488a8718b6229c41e8a5b13c2236465c86b10fea33dc6718b0d0cda17dc58388a5170e103a62dcba915ea20a41f38a871b7e2b3c1ed8ab9068e0ec41f88a59143e176c07f839b073a0c2471786b30d5e316a717c6e10c6a074427d8c5a9c5b0c9c6e24e2b830a0db26f3cce310d60e72414c829162a38645d48af5107a38ac46c4d2f83ea1032414cd2f1b7e2b3c5d48af51442296c4f088c91626176c4148875161613fc6ce85250a422c3402384bd1b7a0b04161826505420c9c5c7879f0f661c4c5844d2f9a5e2c546f38b1317522bd4715c5db086e1ac467b86e10cda073424f8327196a213a6f3cd2f1c32379a480c05f132a2402714c6bb1c4f17dc3174e2590ce1c0a697ce19162220f46df8acf17522bd45108a5b13c2232458985db0c7e20a443a8b0b0ed213fc6ce8ded0a4214945868ab9097a011c6de8347076e0b0416182651a5e0c9c1478b8f1be71e7c38c4d2f853207ec1b5836f082e031469781451be520a62ed8a5913be287c3f888470f462c344148b0b09fe1cac3928dc710ce1bbc31786af1745388e3d188969c4319cc5834e1f868e03fc1da839c9c3b03d41ce4e138d0e2252614c6e51611237e46f800c92eb26544ba4ba99b7e2b3c61483db15720d1c1f483e7150e0ec41f880ff073a0e6c5d48b151c2632e25d4cc29076236fc56783e907b62ae41a383e7150e03fc1cd839d09220fc45108a5913be287c52d89e11c2621d445a840f081a2c2c0a58dc70a06141470e85fb0bee189c5b18b07034a2ea436e866d0cc5387607f83470c621acc5b18e1b818e))) (q (q (ReplayFast.packedGroup 6 0x3e3e15c87969f1b17bc3184f8b8692106c06a836c9f13006400a80429f0f012413b4f818f0a15ec3c549fd8fe229dc4fe81fb06de03147c08b3f144a1e743cb85650fa61c4403986950c453e163e38f789f072c4c25e84e7160617547b68527009207527c0c8051eff21e459b4f7d8fa61c627bdc0490a4d3de63a087149eef1ed42ec88469e8f082c3728d0710223d1a786c6e7101a3c327bac20b1b113dce3cf8f71897a1c227b7c20b0e113db64fd8a750dba1b842bf899380be264c3474f6b8b7e362a7b4c7450e2d3d9e33b8ee09ecb1fd45b44f638d0a1a045c14f6187823c9e1a48f269ebf0dbc303c8670c0e1c1a7aec8670e093d6e3fd8b689eb307f41038cae9eaf19bc2f88c7e9eab1d0c38b4f538be617d45be4f518d023cc27a7c6eb11c53d3679e886d1e9717fc4714f4984161b946838c3b1e8f1c1c5ae858517053d161b780c50c3e342433688670ca53d0e2ed87f5108d3d065328a2b17093cfe1058d088a37146c36d4d098e0e34241b74f3d8de63cee2fe886c9e7307543714f37847a08e45b04f359b1a25ba799c6711e63175436d4f2f83f61c52796c4bd1e571c5c38982f304553ca663785e69e4f1064103836a9e4b09e413b81e104953c8e4bc896e9e432cec2ed8afc9e3f2c3466c8b0e9e3b19bc3064f1b88ae0e6a78cc6ed10d93c5e6718ad89e2b1fd46fc4eff89ce2c123bfc4af0b621dfc77f81a90cb13c4e3768b39095e17dc53c8a3f13fe1d043a28b47160a13ec67b85db0cea19c437081a31dfe211c42687a706522e1277fc6f50efe1fe477f4f1189c212ea77fc6591a92054c47146f787822f54457845908b622ac433862f0c623bec01e84af0e3e16c47808d4903fa3bfc37b4f0f8652213277fc8e30efe3bfa786c70516ba1eac5c14f0b88b611645c24f0981b2239c48b4f0782a62dda76cc3bf01f23b646c44f05922a23f2780c1af1df600f422c88ab0b6223fc6c68917125a3c1432986dd029e3c02782c3490cea19c4645841906e2362405483bf01b13c0e2ed85249e030fdc0ea83bf1b113bfe05886589dfb00f422c88ab0b622f342834efb813a02643704ef994be006400a8017132d3bde269800d12ed3bbe25785a30c1a182c066851b0afa3bba77ac34910d93b5676a81549de7068c058817502a93bc637286eb1dcd3bbe269896f12f22df437885069ddb246c6a44eeb83aa3ba6476892c9dcf00f42d48507001a25fa772c34910da0dbc6c486e90dd60354066841916fa322c771c6811dc3133c3054edf8dca21b276ec6a715753b6e3538b069db310645bb4ed7924e075276ac92116b93b4e2fb86309da31b7460a868117093b3e76783bb07822aca767ca99076e2a6a766c6b10d4e2c8a765c34f07313b2615a87989d8f19cc58f4ec58b72170c2a54ec3858636f2760c9f7146e29c45a18a930dba1b6c0e981d11d7f17642e98b848a6b14d429c88649d7b03b475dc44507013ae675c8a9b078a2a0275cc3bd077629f275bcad70f522b4a75ac3c5009209e2759c67316453ac60de81dc9d5f1fa403984e90e313ab618e832103f13aae56d8aef1d0a2d2a754ce370f293a9e30f862309b2190a752c0910b7e1e7451482c49d47170c2df84ba9d432a445468d9d15093a7e0e3811686ef1bb41bb4e9d8ce62c6a747ce8f1d372d043d48b2e9d333a1456c8e9799b22b5a74acb41168e2ce4749c7f30f053a460e1816c9d1f2d047438b2e9d1b363c745c7a90e053a2650289ab1d0f1b9c3814e779cee2cec3d48b289d0b115c4574e83952e2ac458285db0092149268dcb2f15622ce468d8ade9d03171c41c8e7f811a1b42367c031005e0e0a365c6cf011e1b2a73ec08b010e1b4273dc85310b21e5273cc1c70225015e04f80569cef1e8c3d98b269ceb05b43344e7389c215b43118795145219a43e88b4e9ce319cc58b4e6f80360c641628063002939b65698c0d156539ae54480ff15a1287650e8e6b112933ae31081990c3529066758691148139ae44b841d0ce62aea734c2fb05de0b943cb4e6781d6050a732c673132d398e25b84dd1cad28f600d8a3c9cc334a444a87b31579187601780330c39397e037816c9cbb1b9411f8e5b90da1ca472cc62b0739395e3ca8a290fdd39563cb8deb8e3228960fa8a24981b082c5e14a418cb61a545148072947b039451cc38307020bc41164a358346363250eca1d112928c62708a2d8ada12ea514c79505d61e72512c2e7045528865ad84e90ade1e5250ec67315c928661048bbe804327d40104a1593c22852508c9d5142128364fe8a0c941327e45044a079402281a502c9f1140926e64ee89b8936b27444da49b3939226ca4d8c9ed136126ae4f489aa933b27344ce499993b226624cbc9e5132d27162348c0c812727140494995938a26524c3c9c3130d00fe016803e806b26ec01a496d804625b24dec0311bd5015e016805680a700b40294055805a0152026c0970099012e04b804a809f025c027404d806e0132025c0370095013e01b804e812726f404940198032024a00bc0170125005600a8092804328d40104a1594420082508ca150041283651e8020941328e40104a0794820082502ca31004126e650e8020936b284401049b3941200824d8ca2d004126ae5148020933b28340104999943200824cbca25004126565038020930f281401040898112) (ReplayFast.packedGroup 6 0x2c4c52d89e113be296450f8b111ec223545878f1f100232545ae8b830aea161c2c18be512063dbc58449038f9e229203bc3bf115e116422d88ab0d0a1a0403b8b4913ee28dc53888d5168620047e0407781a60efc457845908b622ac1a48f6117aa0dbc77d820b03fa415448080771876202c7ac89029da322bc22c845b11560d247688b1313be296450f8b1107822354587880111fe24b47b0904b209b106c715504b83aa3afc3704ed191563a143428ed11692413c56d4ed1915e116422d88ab1d0a0f047b08bd51df63b4451d8a1311aa28cc43c87fb14553f065ae8f271ec53b061f88fc10d623a147558a9b159e2934760904a9f830d2482686b1115e116c22c8ec1155e29144e58a0b155a2a841e180d311aa2aac7c5836d0db6106475f4ec1915e116422d83bf1d822c4c4ef8a59143e2c447b088d5161e32547e04ec1877e22bc22c845b20b22d2446a8f2702363b0282dc1fd06dd41668248f9920a9415e3e78718992b0d2420d8c94a0ab034c1df83491ec22f541b781fd098600e401b8126a09b413455786b11156414e46a8aab0ff6414643c8aa6a09b1ac445788ab08b611643f890511626296c4f08a59143e23545878f1f10023634493904ca0a33bec455904b1692413e46a8b430ff621e459a504d86921b740ea8173083605d45b88403054a1e5a825c8af08b2116c1e08f61208e2f5476886dd0db628ec0ea88d5125228cc2ec8b82a093027404c86e29e73363479c504787823e2a822c8d513e93ce64938f38a0872a5446a8a90a083235457f503f883e225c16b83fca07b200c787503b88b611645ae50398dba1b6c0ea85811dd140de60985b10a4928663df8a189e370d3c78d503581c60672819c8af08b2116c44c88950db63e6420f8581170940c631c8fe69a87350c55f502f8b12179a816ca4b002a006400b89b4a0573e646c68fff124e160479c4e218d063882814cec71a513b5e77d8f990dba36340be8ed69fdf297451189e31fdd409e58587fb161d40967e18b07204719cc6945021835202c40ab501f9a5210741a4836d018a3c9c58a8f75165e38c453c89ff0cda1a1c31188fd09ce24541ff8b051fb202ac0d481a101b20124094501d8b9e13ec292501b835e0694094501983661abc5ae5017883a34a471888970cda1a1c20e8b151eea2cbc1a48a79147e27fc6c48f2706da07f447e8901018a24544a48623097a139c582901701b23f940248523095e12b44365017815602bc201886d060a3fe280ac01713390c1e1a48d8907fa22b41708306a027005c504501198a2274a782cf0501b1403e52c89df0c8a2c441e0900d869210746948e3107fe22bc34386b71fb13cc63438f30a0171ac420e8d29112e1a1c455879f1c6229f43588a0b139a272c5238a450fe223ec5548fd317060b3c3dd87bf15562a943ca87970aca2894039871503b603a43a08757154e015c54f8d439a8636ba804c5b1020f18d431780b5020d401e50589cb148a116422d8349083a401c6948e31112e36241b6868705c2031c3588b8311da322c48088ab16ba249448c89a111f620040ab87c10806081415750079416272c522841d1a5238c444b8d890d0e0b847ff5005815217ec3184fff97063ffc5ae5003900a2cd2800c92916ba07547ebc5cf0dc139ce22b8adb15261ac45388a3714e627dc22c845b08a219141a4841d07e235d47e98d29112e22ac7eb866d0d0e1e7c3f888fb17062cf416b87bf08062cac0a581571ce6199433480a70f2e16fc50481f7057e0ebc08680169fff1ad47cc8c131ffb1a1c77586e09ff724b40ea4ff98efa0aba7fbc027004a26dc0934ff590e62b3a7f8c4e70e350016694866d1fe200127f9c61f16213fc61a4841d14b23dd45308097013a0db40628623097a139c7f4c52714a900161a48bd31fd234a4343841d112e38c422c845b0c8a0d247f88039000a00dc7938fd90252240420186d5129222ac3bc82ae9fe319147f7cd290d0e38c422c845b069210746c48f271fb207f45c1890108062d744a486b5055e23ec4554fe986921ac47f68bd31fd13fb601e8feb807218d27f4cd290d0e38c47f04fe789ce186a7f2cd891e4e3f8e0fe8b769fc31ac422c845b1fa63f7e7938b829fbb17ec05886309fb7138430d4fd986923c9c1b688ed015624940ab4fd392523f4c5ae4fd7924a247c47f89271fab1ad47e9cc1303aa1b827e8c1a50db93f3e233896b125e01fc7e6c1d51b413f2e2648b0498071b0c6014fc98b6218ba7e3c6c318753f163df87bd16ed3f0e3418d289f331ad47cc4fc19d7e1b6a7dfc6e715813ef656187fb157d3eee56087f51585130e6c68b5d1ec6130c7da860c898703440648c8b0986237a470cfb910da1c1c1aa88e09f731bac37488de9f6f1ac47c64fb58be617d446f4fb383ee0b127d8c6d30a413ebe4778d4912fe246c08380cd0a0e3e6e266860e9da33e6c0ea8ed09f5b025c04d82789f571334305886717813ea6180830b04e50c1e1838b84920721b430784a912053e9e254886c9f4b36345ae8c8b1ec6133c3084fa39b1a35245ae8c8b1ec6130c7d088e29dcb0d241058f5f1dc93e862fa80cd0c19130e2f984c30c153e7e3058f9d897a1c627cdc927125236347b18f9998261b6a7cbc4cd0e113e564f487cf0fb227c43fa89f49f272ca43fa8b269f23212442383291d7d)) (q (ReplayFast.packedGroup 6 0x69480d86e1009220fc6da508f861a01ec2d88dad08cd3fe653c89ff0ce223f45e5866d147e240c5a08f3d1ff2422c324886d0dea1dec4718f91018e42360d780baa1171964433878a9ff329e451f830d0fe61fdc5ae81af2036012428386349e0319b420d841707823d845a6860114f228fc4ff83491dae264c2c1857f14be1b84423884f1ef62cbc0e8830d160a240c2738b410c461fdc0628f0116b907be0f78ff8a11305b433250878f72211a7facff51811421638a87190eb613aa841c3bf18ed3fd622b8d290d063fd2840c879161541fe2738620a0fb17e431740058d62001283dc32b0f76212283cc09b109941b68118b1c800b41b40025077813a3afa836ce851156235c83687fb20e541d677d8d3d0dc141ce438887315a941c64338706a0df10746948e31112e1a1c3df8c8aa0db3a14835c87315b141a62f7862ea0cb176c3fd8846a0c712bc28350618bb61b8478181d4a053176c4264fdf877e32547ef50258cda33da807c5b70689403627a84baa00f105c793ccb5109139ce793834917a63c7c76b8f9093cb412c332407793ca198a002c077000a401c00280771ce640a2805c7571fdf1f1c3894e73800a01dc5568fef077e0ec43588e73115d3fbe7f790079f862c427f7caad20c640a2183c8df2075001603b800507820c1c7e18aa0860f00141e080771fde0f0435883c3076222bc22c845b2015001603b8005060e3fbe8118aa2860f282c4e58a450c8a401c4578c0f0d6e38c420e8d29112e1a1c183400580ee3f0c7f780052046403c5834005a04a3f0c0024fef80ee418435590631fde278c52e900ca0c718040028c08a0c31804457800520463fba82ec719144a1e6a829ca250e29413e34280d519a5410e7b18f48937f14642ed80570c7e26fc37050099eb2180c2ec86da9fc3184430786811eb13e0e2ed8f7a93fb19d44fe4f6d967a1b9c5954f498dba1b6c0d181d50bb23ba2781c5db19ee06043704ed78b0e264a760c6e10bb2264a753c5d70f4a211a52fc3c11eea3dbc20b8cb493fb053c329490b8ca615e432c407787e21ac445580771692413c75546f78aae196203bc6b100ee180437b8a3b14ea27ec55789fd1e060f0453a8a3b115e116422d88ab1d0a3d8476b8f6d03aa249c48590091b1927f637b8aaf078223644fd8a7514761ac403b86011ec232544fe8b2114be22ac45780491e66410a4fecaaf078232543008f610c8a3a1456e89fb14ea28ec457845908b622ac1a48879166e30ec4028f49207623fc59f8b2d170624b43e38f8313fa1c6237bc6b111563a1437b9053153527960e186688def01dc35886f713ca3b0403b86b10dee27947534f03878222bc22c845b1dae3f8433886dd1f3234f2753c8af1e060f0422c845b1d0a2f5476b8efb1fc23a9c47f892d03aa4106370857f0db93a9e45585b1182a0754493890b020d27964f28f031d4e1b2a81bc049206d3f4e2c186da9d4f1a4c1e088af11560d2475385b11016305431a811d06da0dbc20b820b11aa2cec4818b289d4f1a4c77d83c1192a2f547b0811b20762e0c75390410c86175430d84bd1ef53a9e81d8693078232545ea8f610236116422d834920c2139c31180c520960db41b78669082e0fd40fe854f114a240c753879f11aa18c459d88670f1127961e08bd51ec222ac4578e8519b220043fd86cb1fda3bec64a845908b640ec75f8b830db6161c4278efb192a40ec1a48f01018a2792780c36f03fa09bc0938ea781f2237c2fc886d095e18ba4f2cefb20762e0c2ba86931b0a046c3118ea720c91bde1e086b1115e01dc30083491fa627947608efd0bee21b437b8bd50c5e18c41058f009d830f047f68bd51ec23bec76049e5878222bc22c88ab1ec22f5464a8efb13ca3bf48319041009240dc799905ca0c7180428c8a5e9dfb235458e4a5f9df622bc22d88ab069217dc436862f0dee1ba438f8efc93cb0f0464a8bd51ec222ac4578cd910023fb477d845908b63afc81d86db170619b433885830aea161c4f28a5f16363dbc5f28903162d3f4e1e088ab115e3a141a483f10d26361433186651fa6046c7b08bd5192a3f048258623096e162c8318cd910021fec7f69065897a3bec22c845b1d7e40ec36d8b830b0e3dec83284e71ede2b4c833c879164941962768a5715fa2f9448150639e0622bc08d904b0c46162c25b8efb078232545ea8f6108b2116c45583490c86139c830859f0b6230542b88635023a0db41b78417041622943e48b28a0c301fc4d688d51652082c7a38f0d1025412e0c580bf01dd410e81b8f0a9fa73bec1e08fed1fa62f547b08ec191562004457845908b63b027e9c3c1115e116422d88ab06920fc48218fed1ec22f547e0863920823b5c7f08fd32096175449386db1b1a160c2d885209daf22bc22c845b0692106c78f8ed706d9412e5c181d50baa1b82760cec111fe3c7c496904aa0bf176c423884d05ba0cb2781c8d5146500de01e80371e06286a82ecb83129a40ec197803b04ed416646a8ad8a09b115c11f8eca9f831a4c6c2861b0c3e199433180c5031602fc0b684b70b160db40478081082e15c45b888a49e3f0d248264ed18cda240a760c8af08b2116c455880111fe24b41a4904b1dae106c1b640779d821ac403b8aaf11aa2aac45587fb154e3a1443c8a9a80ef22bc22c845b115619b476883bf00ee) (q (ReplayFast.packedGroup 6 0x1e02619cb5b09d5297e2f8860a93cb1bcc43649bf8d02181447e886d0de6238a3c0cb4715622d2c58a8781152e1be48238f61078229ec53c8a3f13fe28041a48f8d01ea3d24821866d0d0224a447e89e516821f3c481841717ca12441b589bf03f62c14272871893cb25cc7c685ef069221b437986f511c60334080860f20c2134a3c0c6f9208e3d841e08a79147e27fc1a480d321060dbc20b8fe111aa2d1c8048c7f0cda1a0448188fd168225cc452886d0f3e1bcc26985db18d2211c0e887f70ff241520a8c005169a23540a8415389ee41f20a8c005169a2ac45a5878102a2054c5978a5f13c9054e0028b4b15622d1c0a98a9718663b320a9c005168e054c52fc6931d99054e0028ab11dae046c35286232096199476641518f0200145a58ab107822d1c5a68601147e27fc1a48151152e297c597820b1eea0dbc20d80c5196e2c8c4f2866d19ee2c1431c8f451a12054c37486eb1e113b668028f0894bf001455883c1168e297c33688a119ee2c142738a970c720d2431080c51d832e7c1b74a5f800a2ac45a38a9718660f047b0800516462ac45a38a79147e27fc1a485f713fa21b4318862f095e3d2433888fd14be240c20b836d200a3f9252fc4af147e27fc5a086f50dda238c59c810314bd30ce1e08a7b14020d246198693082e2f941b684e9036930ce3498a7b1402240c4528b410f3e1f8c3f2807301d242443118639097a2c142ed85271ca6213c1368b391d96297e43c8ade82a300145588b4b07822d1c7b08b4d147e27fc1a48c9502a22cbc105836f13ca19b436e86db03a2048c83b832904f127961e0834904160dbc0628a5e82a300145a58ab107822d1c5a683491dae054420b88a30eff0db40dac0c50c4505460028ab1168e2d2c1e08a7b0236014c64a87811ec22d341a489e50efe05440e880fd03691dfe4ff8a790c02325437c8ec1160a3b5c1a4877f0cda1b6c2e985d900be262436d85cb0bee18bc43686310c9e13d425785471e26155a3bfc9ff14f23b5c51f834912062d0479e85f70c5e30cc436863103f61bd476c877f0f4a3e42760c5db1e66012447e89731c6930ce2fb862f10da18c4789871693cb2ac45a58ed702362d3430083c114f227fc59186930c36188c48188a5018a2d043cf836f03f61c5c4f281d11d821b724f2cab114f228fc4ff8f910fe62ce43a286428f0300145a58ab107822d1c5a68a79147e0d243c081b313ca3dd41b5836d165e07ec0628f01097a139c58285db0a4e1484137826b0b5e2134186807f12d630cc2334f018c46228438c4ed7897a139c7c18b0493cb00145a58b470f022ac41e08f61169a0d241f884170836279476b8ecd152e06cc3528a79147e27fc3498fc1114a18e43cf8b051f221abc2ed830d1e713b5e0028b4b15620f041a48ed7165e082c1b780c51d9a32de3498a5f996e297a76bc00502363b5c7664b9d83f62e7276bc6a515622d2c1e0834907e21a4c7e086652096188c739c4e70c85279620d800515623d843008a7913fe27947398b2f1dfe3fe2739c66d082e2ac41e08f61169a240c5a08eff152e1b4c1fa841b03661a943008b4d14f228fc4ff834907e22c8c76b89931ce63f0442785830af20c3431c8789160a219c29385211f9e09b461949e5800a2ac41e08f610c0229e451f89ff06922794597820b1ff20dbc3388647018e23f443686e91e9d279600286a515623d844f28eff8c8a3b324f2c11b0cda2c8c4f28efe8f03001455883c1147e27fc1a48f011eea0db459780c50f0233dc58284e71fbe2a5c31c86209fbf3d841e08c950dba1b6c0e8812320ee0c24741c2ff04ed1e060028ab107820d24780836b03fa3dd4597836d1ec2180453c89ff1e3e3a0c7ef867111fa240448a894901b217fc055886d080619641828781055d3f7e3008b4d14f629e44ff8a011dae264c2ba857f17ca3f7c4234e8395620f0478f834906da03141b581fb1ec22d3453c8a3f13fe046c0638eff0ce23f942fe8f3d10da2d0437784af0f9e1c5459c87451d053bfe336860114f227fc4c985830afe188c7bd8efe9e03001455883c1169a0d241fb8f01152e422c67b8b050c723d14597908f1646424e2fb86529e8b082c1b780c521223d1459150918d26187a847c6931fcd422e0028f010836105c55883c11ec218045a68a79147e27fc336908f21162d0448188a5165e1e7c1058f7714be211c38288fd0bb61ba44b984d0a1170fd41fb841b06924244338908b1e7a23f432488f517ae21b437a86ed0ef6238c7c8884700f211540d785db049602ec026836904e9424676b89930af21e1a847c0051e020fdc20d841715620f047b0860114f227fc1a48fdf165e082c1b78ff90ce223f402f89151312036400485ff10da196437385ad0aad3fe676b89930b063dba7efc30d0cda2d3453c8a3f13fe240c5a087f71fbe19c45c18b5d035e3b4a7efc66d152e11445a6860114f629e451f89ff14023b5c4c985750afe229442787e5064e01cc0ed849f07aa41d422a8ade9e03106c55883c11ec229e451f89ff1e021b7467b86db03a22c1483b830d06120bfc7c882730f3e07ec1058b2f09ce1c62780c3f507ee106c20b8ab107823d845a6860114f227fc1a4866d1e0219c447e88ed1fbe25cc4b48ff9165e082c84788a50f3e211c2ed8db4a11f18045588a79147e27fc186908f16ba) (ReplayFast.packedGroup 6 0x122c24683990736276411a841d1a52415414c83ff0d0e19cc4ce81a91fb146263418d1ca30f23b44af8426a30b00bc018838309220e128c1c6c90cc546060cf80130022003c3418fc318fe266481c86c902d2199281cc0110026003c4cb86a7207145fe3318996a2fb270c0118e0722fa272431c89dd212a13fc35786330e4a1cac3778ba2a2fb0044009800f14120edc1a389c31376008c08d80ff19c6190c870839d0c661abc28c823f2216363406388f1009e049a81cc00f002600444e180231cca35d444c889505c640e28bdc9c31376008c870839b11fe36344b4908308c945e627f89dca2ef11bc8bac437081945ce017803122e3111c1c2516f87620edc36789d0a2db10c4206516b8ea626e26d4c45b1b5145a640086c31161459e2be857f19b945960c3818319a5458e3618c00a2c3095419b8324a2bf0c9c2e5884ea2bb107444b5119a23219928adc25308e20eba8acc8470da633628abc791082145565c1915396ba454622e8b871159453e7cc88ab115e44e64e189bb004622a41868d7522721b728a6c2c10f2d452e0098011001e19b434191499b0a28528a3c6930c4545168a08894a28718241b7514190da1bec305513f86de44f63808610a277074c3715139834a2e1289bc02d006244ba89ac20b0e0944ce0e481c3082144c60e6813ea25f0d0c151512d8dd21bac5be512b90ce183a894c74f13d9403e019802d00d61524807854ca24f08fc4ce51258e5203f479b51238f660082890c0d5223f133c2638b76a23b17bc671511b839a1b7288cc5bf0cd1445e1068ccaa22b1f4c3e88072a22708fc377839d2223040c471510f81d60e02886c4170709442e281850516c14426226844f00e5441e0b18668a20b12d428b51038d5e36b2880c18f082543fe20782e9082943f60d78e02a1f70c0c0f482aca1f3103c209831b120943de1138714a1eb21a41b550f38aee1342878c2270fa61f441bf8383032e01ca5bac20516e943be21190ed8f7e225a875c6eb069621b2874c03d17064392873c3dd189543962d790e383662d72870c39b06120e7227bc5f909ee18ca1ecc25707b20a7a86fc0c7069a0db25fcc61f0c42066c5fc4bbb9d7a2eea5bfc6ed16fd437600b80190081436e35f8c3aa1b312f430d50d789d235127f4c09d012e3fa286ac6bf1155434e1978f24a1a317c432950cf817a03ba866c32f04e5432e0f182d3055d43262838632a18f079c10850c58f66211a861c67d0cfe3c2a860c5ef154142fe29684b509d942f68538b5c91c303dc47050bb897216f428850b98dea238a85bc20b1a9d42d64558cd90ff62cc2859c4bd216303143075079813a41e2857c459215b200c4564bf38fc62fca7d6cfad04162982855c7cf215300c40198718a14f3ee443650a5807a00e431950a39b1a4286478804ca13f09e484ec27505fa0cba84dc05f131d426626787b51edd425e60985af0a49425627f908b8e4a219c3174fdf82a22b243588fdea1073fe482a8c8b20c31a1c3dc8894a0ab1a24829c42111313f7e0a88d431fbe2b22823c4d5208725cc47e501f8656213a80bc6891e1540266ba8f3119153fe620f8fe18f76225a7efc8af08ae21cc5594d439ec222440a88ac911b21ac445786b108ae2acc22c845b107a29245078a4b139e274454c8fe10a32015c6ba903311563cc434187f115723f7c53f8fff07aa0b3c20f88970f3e1ec43df8ac1157a1e5c51287151d5e1d0407481db1a853f7e4e78a49141e35d481986831e6222ac024903720763f7c7858c2b083e13fc44b862f0a461efc2fc84d49fc33f844554fdf9aea40cc3438fde9fc32adc5248a0f139e35d481986870d062ae47f0880f1e16107c44b879f0f7e2af47f2c7570fc13f8622b8f4f15653f7e22c845b11de3c2c4d7841f10263f3e3d888969ec305447b08ac69f971bc411c87269f831f3c3a28fb1a0a61e5a7c1c61b1eeb12dc7b4c58b09d93d860a888d515862b243588ac91d0a22ac55987fb1e9f21e455f4f458cca3c0682586229daf1d143f04151800a2ac40a88f0116963b5c1d98f3990e62b7a76bcab11dae30345974f1390fe1c5276bced71f862c5276bcab11e022d2c46b8b471e022d2c20e834906da0314694866d1e1218ec3118ed7152d3c26336861e9e0334a41e08fc30ce6405c80f4151800a2d3446981509dcb13fc290478191ea23f20a8c005156229e451f89ff16960f040a88b150f023b9459749bf8db6069c3714781800a2d3446a8005169a05443c08ab116962c548238f61069226fc33688a11f422d1c53c8a3f13fe3c4c37c8a7913fe2d042f7886d0c1612a425e8719144a1e5c3f88cb711fa24044b989a109a61f1464c4cb78bb2161442349bf969a2ac48238f61078229e451f89ff069232dc7808b411e1203344df8f138bde21b430586f50de61bb425e88e316721c4c47e87451f953c2666a836c9e030f0453d8a79147e27fc50083491206105c5f2836b06da15d40fd80cd1eb23f9438c886d095e12f4272860b1f622c1265bcb47156229e451f89ff06921e7c3e78b41196e034c06689bf0bde21b437a86f311be238c49488fd0bb23a5637181a703a926fe30289bf1a131bd44364cb796822d1c53c8a3f13fe0dbc0fd8fe1097a32dc30688671eb213242bb8b051ed23a5265bc6d31ec6211c2d987f90d662d723c0c00511aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec6a88329109135460338389138626ec4568c13115606cc62e49e18066004c008800f006235444d891a10042467c3af89dd13c2394c50290ab0e3228343cf8d391b0927868cf875f10fa278431f8011001e004c6a889b12342008403383d3005e00b48ce89c9028a03d48af85ef22f218ca8cec0130022003c8d0802100ce0f4c8ce89b51aa226c48af89dd1902394c50290ab229628328d0c06707a61d6489b519f806600c438b515f806600b4018875f0e360a8c2a6879f22bd4676033802f0062466e1e683829aa300cc0188d50a3330d4c8cbc5f510d9465637185a50bb945fe266912b18f945f63418898a2f710f41c251498cf2226289cc5f10cf21832894c481081942a649b8210a08b0c643cb500f8582120420a4fe3858e104a7ecc2071fc53f1636184fb0c5d3e563fa88ac9eab1ba44714e1f8372046270dc8df21c927463538ce280cf004c008800f00ce27e48bd8011001e004c8be806713f23f6450089d1142a3614008800f002600c46f689b51b2a1ac431b89dd0cda3cc47cc8899181232e4211913893ab08fc70f49d18022003c00989d1136627547ec8a0113e31ac488e49d193a227a403389f91fb228044f8863d13ba17bc3588033006231e47aa89ec93e3019c4fc83eb001e00bc01681450292076408c49d18022003c009803122fa019c4fc8ded136a3f6450089d513a227241f589f113ba133470d89cd0c9a00843d9870310ce1a0c5c94e1b899a0d1c4e189bb00460ecc1058bc100d63dbc37586e901aa03347e249f180260044007863d11ae00848078dd5225127464ea8011001e004c018917d00ce27e46f689b51fb228044e8887113d927466ea89f50afe27341f4864d8ec644da2bfc0d3076a0d1c035c20b06dd019e8be802f0062019c4e884310709019e8be89d51fb228040098011001e019c4ce806b13d219342bf8a0c8ba3202c6c6457f876e0d1c4e189bb0066004c0088023001e00c48c9857f13da1c5c3a287410e322774010879f1fc2225444b866d084a17444008b8716ba2e0c34591488aff0edc1a389c30066004c0088023001e00c411f839906ee117450287190f3e1f1c44a88970042109421187fb108e22ac395857f21d119361a380130022003c4ce806b1c3627a4326879f215119364f490a910da27a40098011001e1f3c7ca88a113e21e0c455854f0c9a1a948bf4e1b93d200cc0098011001e00c443387190e2e1e7c3ec87cf1f2a00844f88f19108e27b43a285db13b901ae1f8806b1c3626444ad892704160edc1a3836f06d6060c216805d05b60b8c13c91351ede1ba48c990451d6a133428f81d50dc61b84355868ea08b25bc478804d01a6134270dc00f0022004c506820b076e0d1c4e189bb00460dbc1b591931c3644d443386eb0dd22df405580cd01522854870918b1b1a265c35588ab0b5a196270dc183001e00440098a0d1386008c171842d12c224043da904480d7082c1db834707e2270c01190ef06de0dac21291911706322c47e894d123e25cc8c9806b01a6031c0aa8e1b10ce44d438387b3094e134475a8db7065d464e22f839b036222ba8c8c7bd1ede40ae2c1889480d7082c035902aa28302ac0aa502b876e43bc011834706d610944e188950f7a23f448a836f1376450406c80a921c240aa8a0c607228101ae1db820b068e0dac212836f21de270c4dd8023112644d47b786eb0dd2160c5be80a921c23ffa033c067229601aa70dc3471376008c43690eb0dd22df407b8e1a9fc3108c7f0518d88be455607d839a8ba3270c4dd8023115622b442381b308ba17442eb8b849be70e7411a8df080d7019c7ec8a0113aa37cc1db8347138626ec0118899112a38c46d58f9908461e7c03589e90f7a45526f9c033002600440078031004234744f480939be62252035c03300621d6438d406784ce27548be8fd91402004c008800f141a019c4d99045001e00440098a0d086e0fc4019802f00d62854049918b132e321c8c0518b806600bc8a351818d5622bc32984510296103a049c0130022003c6c286930bee265a035c3b7068e270c01180d318ee0dbc16f806b01261a143408068812736ac16f8f99012623c44ad830f03a610b2187c6e30256176c0274093938626ec0118f531b1a07840f1845d1b6e2e1c187406b81a6270c0118c7f0c1e061c2c18069885a23b44af406787ce27541db8347005e00b48c0813f039a076424e80130022003c46a802122fa10dc4ea806900ce00b4035803105320a8c11a839908a2103c206816f06320b1c04982650ad61d4c415873513ba17a461b85c8a30345f421b89d5076e0d1c00780f50736114420781bf023145f64ea8fd913b23124500517b91a628328b7c68b1129121e1c184870709449e2d69039894a15527ecc8b313aa00440078013230a26d41a388a7138626ec017802d119223344678a0d141200848b78fd92316266443a89b122963214502918d058240e46ca917b01ea041407f89c90c72277467b85db0c521b8c8be81cd1c0604fc1cc83e7224d45ee4e189bb07363f448bd8e030a0a371a7e8c6b31fa140e6007801100262834033806b13c21a8c2f78c7f2302024c5b7899720721a9c8c7c1050c6146362068797082e1e7c44f518b802600440078fc31a5228543368d849fb3004c008800f119228341a389c3005a008c018845108de) (ReplayFast.packedGroup 6 0x118449d8c8aa3c33cc436d86dd0b9e05fc5c251df949e005c00a8019142147763a687eea3b700ac0148708a3b346641a888e2a3af017c4d187c0a3ab1bf487a51d381ca03b40b751d19486005c00c80151365473e1a38edea39b17643409042a3971fcc56051c98a7231aa5ddc4a320f9003e0078bbaa213003c88450dd801e43725f9c00f17e544560079114a1e3003c8784bf9801e2fe27c4c00f1f113abe0078eae9d87003c7614089801e022273ec00f1cf93aa60078ea89483003c5204087801e021a020c00f0081022e007808a8087003c0214045801e01126d1c00f1b451fa600787e89b7b003c6de4e37801e38da6cdc00f1b351f7e00787de97cb003c5f24b8d801e2e325d2c00f17492ede0078bb680e7003c0394b89801e2e225b8c00f16e12e2e0078b8aa38f23cc02751c58336063c20851c390da225471884a70d0e1a0c70451c18b3213b28dfc0e90c8546f62c78570a3771b9c43651b98c7203ba8dacf77191546c631c8140a35b162c2b751a9831a05b28b9c2cd05ed0b4600780430082232450391ad2352003c4648a0711aa00840438089142245cc4cc848505a246c48d991b51eca28128dbc1990d3e186430a8544a36b281c3cb87f116d146ce17382c4a363111c8d6837e85a346b4223837f001e46b44648a0711aa111c044899522d60bcc1c082d11356089c5f982fb0322127a8b9d1ad1192281c46a8021088e312c1c0800f010e26548b988a50332315c0078bff081a05bc1738b8ca2e745ac8b987f5140946b600788c9140e111c04483dd0796122c5088c49133246b420688a522d624128d6c00f17fe021c4ca91ad031e05bc2068b8d235f0b9c1c251ad801e021c0cc80f10d26265c0b786ab17fe3a144cc51ab832a0772871c3b7068e0daa6b8c3db1ae13d362d290e285a3008450287f50f3e00d44c3896d0dce336445681b3108e304c38287030f062ec442481e30afa129418288ef00fe2d746a489891292237c2aa82d106ae3d328b5c00f132a2dc43e787d70f3e2324503800f008601048b58a11079646a662b83aea2d745ac8d3cc49133145ae227916b07b608b41c2818b2317122c5ff516b801e113c4d58043007e0e046258ebd031607ec1168a1517fe1c245df848d099a26c48b582a0a2e7003c044890518f5453e202914b83d20922821c6b10db52dd626784c716e92dde40c873e940318cc2d7863093eb08f47d4872693db03f431881a7024927a610481ff16ed27861a389dd90ee28424e1c20506960dba4ddc47511f30f4c1d7406781fe0492017c82d229900b60df8112801f019c007887913d9008e27f80138bee1a9c317401191f21512007c9e113d2004c008800f005a019c37283cb136a0f4c4ce9135004628044f089e90026004400788c9141a233c891402393c227a40098011001e00b403383cb136a0f544d989c31376008c8a588af11560c3401789970bee1874875862f01fa03e4885402f93c227a40098011001e00b403383cb136a0f544d983d3133a082c372802f226a3f1c8a58bd90b0a270c01189dd13ea03f44fc8daf0c6a3e34092850309a2033c821514b80260044007802d00ce0f2c01783d307aa26cc36186bb0d8a265c4eec9e113d2004c008800f0dca26d44ce91350416019c1c489c313761b3c4fa89dd0e4e22b489bc23d18b927763fd89dc93eb27844f480130022003c17190ef06e62834069918a93bb270c4dd881116ba258c40289e113d2082c5ec858500463d1c3e18425019e0dca367c8a71fbd00b6009800f0022019c43c89b113c227a436789b510ee28044ee89f511aa00b4506914b133a1ac48779191229d2776009800f0022019c43c89b110ee45ca018cecd115500b64f089e9005a00c489b834313ba0a6427f89c8a26f1d9489b51a59baa0082822d04504bd462e8c58a14a08b0c8482251798cf2182a6e8c49f10c623626cacc87113118762fb861c9b0b23545064cf5900a22b24e6c4c10dd21c1a4e4c235183d19362e585468c3b1aec31843d991e2012a1bec86b18fd00ce2fb86a70c6100be0098011001e0df450a83d914120ec436789b5078627241e089cd13c227a401680311b0a26c4372864d053208d4394802f0c7245e2017c9e113d2004c008800f06fa28541ec8a091b0a26c41d886cf136a0f044e686e5005a00c41e189c90c9a0a6411a872909ea00cc01781490c3a073433684ff0dc637444dc464d805e00b41a1849d029227844f486e50e3a00b4018863913ba1da427f8cf5053d0f661d880130022003c36789b51b2a26cc1df89cd07b219344d88021119a45ce6ea8a009b2b18ec6ca49d98d0633721ecc067005a00c43a883d886fb27641d88011001e004c018802f06fa26d44f089e900ce270c4dd802310f246944d8886910d60d341a5835b06ba2efc383860d0b0e131c341868511c6283447e88d50f6e00824ecc0130022003c8b989b5233e283421b89d9069246964f089e90026003c008806710f226c48d1c6e5234317bc4365173882e004c008800f22e645f4506519f882e45f28cec5ef0c65461637786f111c5457e33190ab8b8e1e524fcc1a5034e22ba4f0c9e113f221cc03349e193c227b46c2c87900cd35461a6886c93c327844fa803300621c6442c871693c300440078013230a27844ce8067006600c443b871914021e7c3fd88471fbe)) (q (ReplayFast.packedGroup 6 0x20c040808506a20f7482d902c9a2333b407a80a1013e020c040808514c61ac4457923910d634dc1c780ff1486051c0a083dd07ce0314688902c9a6f34dc5275239969e299c53186b112f6295c67688af11560c340d78a03012a3f145ae9235214f280c4e08fdb82060e4c8534d37969e32ae43c8a66986725ec52b8b4f14ce33b40428c3314c6327c3588cab14b622ac3f88d370a2212d430d4d3781ea028404f808300ca1cfc43c861b149e13b407f801f148609741f38146995703d4050809f0bde133491c4c3392f6295c5a78a6719da280c04a8083138234dc53b923f0d6222bc4558451035e1fc41868c330f3e225c44a8417030e32ac52d85ef0d163f143178b5d09ea2e0c39f8423083e21e45258a531c1e31b412e4cab9fb61ac404285110e7e21e430f8a4f01fe3a145218a5301be383c4ca4c338d620294051808510ca29bc66c8a6b18661c4c38a84e10a221cfc0f98879132a187c52780df195530ce0328c330e2548fe69b8a7712f6295c05280a30cda22543cf86b111561fc4432923b14dd359e25e87129a6f34dc3e787d914d633145374d37969e299c67680f51a6e020c04080850e261c5425e81fb248240b46b38a5b247e031430c8cd506e5359e050809f0bde183c06280d31acd490638a8713097a03d4050809f0442490452d85ef2473183c06281412472290a920c4e1132a039491fc61f2122242269bc0a1013e34da676cced1f6e296a91ec149028e02f408c5227897a318c44a4ced99da2d3c53386b10c6218d445588af244e37c411a8e592469489e050809f01020ec46419227148600740a3922590f20462676c97b14ae2d3c5338ced0e8229bc9128fb714b648ec30d5225a44a1ac4318523b8cda48de3588cf6a44b1ac45a78a6719da17bc52d84e10e161d04537874712f6295c4558cd90fe229ac3cb9225204a187a912ca47018a4894521922d878a01240935225914e03ac06f8fdf132a0b0c5294ced92f6295c5a78a6700ca298c64f86b111561fc427b86350c623e3443385fb14b622bc1868ced148e1d3453787f514d6186c25e84ed1a022d6a676cb4f14ce327c30d8a5709f6298c5018095138212f438381ff11be2d746d5923492f72d3c5338a03014a027c4e08519244a298c358922d0ea61d2c5238a6f19da18d431888ab09ea219c2fd85f91002151428384bd12f61c1c0ff88de99db2d3c5339225245a1d4c52380a1013e03d491b83b1078a33b291bc0f514ce1d2c5378753148e1ac45318a03014a028404f8095010602044e080852476290c0a080c510f2293c0828103246e12f45dd854509ea18bc2f788ab14b6200c40080eb16ba40b44e188dea46f03140418081010a48dc3078a5b01d640b4105921ea477299c91cc0ff246948de50180951382219c2fc88ab0e0e200c40081ff16c148b65a792250d62298c53380a5013e01942a5854d09ea12d427892270c5e18d443580f5245a290c6d6923590f2293a916c0a1013e020c04080850282051c06280eb205a0dbc10583e7148d489e05180a1013e020c04080850762320c5218147029202f408c80eb132a096c81682a10782291a912cb4f14ce029404f874517a2152c52d84f51adb17bc6ee4d378762051c6418a42969f029404f86b1169e34fc52b8d3714b617bc31784f50a961d5c67f8a6e9a7f280c05280a3012a270427f8c790c6a422c43385fb0bf21fc43fd8805101e22bc3948a6f14d606bc3e38f371a7e21925a7ca63169e19b44be922714ed34de38e8d6d0eae139c5378d371bc31fec8454b4f8d62298c453808501021b445a78a43245a1b9486c8707244a07ec372871d0146027c102820b148e48d427f8a571ada1d945378c1b07ce378291aca03012a270431786350e52422c2fd85f90616203c60488e3245f06bc6a44b4f94c6229c04080850da248b430f90d902361b945018095010602044e080850e061c1c3cf82e1245e3be45a78a77197237546ba87bd1f8e3024408805f1706263c5ae81af13f248ce6d792318bba1b825a7c06300ca22943328b4f087a412a917c6e5140602544e085f717d618746fc886d0c5e0c3407e80f903ca442a916c0830102021452d85ef0c5e34dc25e8c730c1619bc915c6631df148a6186910aa44f1ac45018095138235d444a8cb91f8e30243df87bd10223f445c252259496488e075861ea443094414e521f8e0e21a41b7521d8a9644142a6521b80fe25041235219983e13fc52b8c1b0eca29ba6ddc0a3014236ea90bc7d109be1e542e284baa42b11a4909818b16d5484e1e58380a3bb1d1c8ee521188962dc2907c43d081948363d087829cb321ac72c4f6996b63da2905cacb15e635cc575520985861e6a900c38306fe065c900520786fe481621c843b00e5480e1c1837f0e2a1c5c0cb859924030bd403951ff861a1ac47db85ef035e18bc2d88c74a3fb23bc4d751fb8d6222ac31785b10a0d47e633986ab0ca947de160840d06461e5a856c2ff215947d644a88990f72108464551f3881e10540cd82e900e54496845862f0c6a203c43385f90bf644928f8c43502c606728f7c323090a023c41b51ed8f4231f28f5c59b033601ca7a5c5fd1e9547a60c4816ea3cf1aac6fc860b099e133486888af1f321b6c0d5830d16e53b5632c864f035605ec76a51e58c461c441c248dd8f7a23728f1c41d0846) (q (ReplayFast.packedGroup 6 0x114481d83d1093d339604280830102032c8168095138243bc8044ca3810a020c04080cb205a2384358863914ae054c69386010236339468c8ca3149d349e3588a03012a2704435834d069630244558c030c62238c186922e99471ac404280830102032c81688a70df2028c0508ed91a4e291c0a8820b14a60dac2348ca29db302140418081205a280c03189c103f608c41b5836f03be060c76c4d278146027c44782a30532299c11a92189a33339404280830102032c81692a314e6028c050809f068e34540fd820b148e0a6411a8399073a114407a849f027e105c9454d15868e028c050809f21c60dbc20b80c5093e34d409f4ce591c21ac49518a730c72295c0a98601023602140418081019640b4501809513820f9c1ea8a47149e082c1a390e306de060c80280d91222244c5be82370732117422f900091c34a8c4bd8a728197238453b8a03012a270468a86870d12032c52783cb24fe294c43c8a671f8e30247858c8f883e43b2065cc8f11c229dc53587a90dce339452d8d150cda1c1438180cb21b1323e95188e1114e236464787f124c222b45b48a4708a2294c1ed8dba991f0204041808511c229dc68a86731df219b44538d19191e347c3314c8f91c229dc3cf8897082e1e44604845108ae323a68cc7950f2e47e495088af1d0a114468c4d1591c229dc44a88991af21e7c3d987bd0f7e105c5358a6f1f3234541d8848b07b60f2c5238a4f1a4e4a745294d279b56280c04a89c120aa2da41a78c8b170e363268ac0a301424aca672c8e114ee1a0c68e8a6f00ca018430086a3014233942188d15149e349c4878a47112a35e43cf8a6b253b10345b591f90f2a49863f8881919f6299a8fcc14b01060204042854f23f24a7477c4d27810602040428451115a22bc3f886a50d563be4332840b112a35e43cf879714d534561e5927e99cb019403088e10c021a8c53b8683014602845298ce5149e0f2c69387f11a2a22b2693cd1d14de280c05280a3012a270444a8d7920aa1e7c535903310ca1e5c9508e7a99cb294c6d48683114e028c050808301020e245b48e85090a1ad467283b11a4d339622b834f0d06280c04a89c1112a415481f8b870f7a2e12470c6f912fa111c45292af14b6028422380a319ca127c1e58a4f07b6291c46a8a6f256a290c501809500c227044709261041207fc1c280f1017e103c5298b691b5242bc40084c2a4c3111c46a8a6f0f3e2efc533870911c24ad45218385018a4982470c79f255e296c05084470146339424f83b111aa29bc1e58a4f07b64ad452186f91406025403189c103f608b438281f510ce21a42068dab14a62da422b90af10020e6c4708b5c99cb4ad452192af14b6111c955879f11aa122c537837f19ca07ec38288670dca183c9308a66a557111c95552b783f61c1295ac447014602841ee92b398ae127a957c447255e4ac61ee910ea55f290c22392a90df225f446a8a6f255e18049588a67097a06d493052b18dca1fec5df8c250e4e21244238f7709460bf416c8269065a176c268897592ea253a930d2a314e6280c04a89c110f2293c35880ff17760ef467192391b5a22ac09288670bf6396440081d124c21c12957ca43088e4aa438188670dca299c43c8a4f0d62338a956c6e50e054aae37c897d11494aa637c897d19694a9e00e80eea54721c49518a669c4b389430552a591a629da951cdd519594a860418081010a1a943558ef9253a199294fc5870b021b8a7ebc6b51fad4a762b69290a5371b9439352998f521b9c6598705082e07ec1bf52978f6e322a442c8850c354a56051809f054607cc150529385460a840f98230a5230204030929100360b0c0b652918106018c4ca816b05894a3e401884ca51b099414c528b818a0db40758a4aa5130294051879f0f5221943a08a62a50f17dc35d8c788cfb19fc33e8b829cc713847314dc789fe371a942ca03012a3172941c8af250306bc318527f88d236ea93ec68d113149ee34592798992182a93bc0a1013e018493ac149028e02f40794d259a4a051a939c7130e320a4c3b75271818a04fa937c8031c8549b607e86c50c613f262d98fc8a4d708841c25269902222b2631c4bd18c5497e4558cd90fe229ac3cb856d24bd499e67f8a7aa4cb03c41c245a58b4a16cc42352638ada198a853c80316b93ebe2f7862f0c62280c04a89c10dca12bc45588af100620040d78b5d1f72429c07c8faea4c32d740f088dea4bf0b0c4ca525d919229da61ec3c318ee034c61e525b83a21b7292cc0dd027d495e3498908a4ab029404f84e70a8d494e66e8a5aa4a305ac209524f8f521c126b8c0a30142027c04183b1027e042c527826507760edc5238d71149549363de8894a49719f444a52479382025447e8a03248e492611c88e29b7f10946df8372a48f280c04a89c111fa322c471891906960ac40f85245997e296a3bbc64f0eee22aa921c0df0c8549060be909ba136177291fc98d0bb948d6341860aa0b71a0c6424d3782d619a2688ce0f04b933b6336860c9867028404f808124792f46051809f04ae0f5c1504b4f8e8a2f424bdcb4f12f648d45334c018696416a4bdcb4f14ce30cc688874114de1d1c5238ced01ea25ec52b8a030142027c04a89c101fe04140818a43028e05040628d370d62054c600923916c134de1dd8d36a473117440188b09a6f) (ReplayFast.packedGroup 6 0x19cc5cc8ef8969f327403e8a630e8e02540418081138202146af8b4f09ce495453986390e2e354c27a8a4303f640b46418dbf10ea29ec35888951972302444b86351b5a1a1c18681af23c532765238a03012a27046568a73193a299c6bd8a4f047e0eec7d78729112e225443486f11db21a1c344900ba22623f27d7cd7b149e0eec11f8dfc9db30b7c16d82729bfb13d403e8a631406029404f80951382396427f8a5709ce151431c8a4319c603fc359839d073e21a41a8835324521c9a6bdc07d14c621dc53d86b11a7e32e452b87fb100a139c537900b14d5327643c8c9d195a22444538895112e236420b86890d0e29cc5238a4f077636ac03e8a63140602544e08741186229ac65c880d101635ec5ae8a4317060b7c16d827301fe08d46fe4d7b80fa298c50180a5014602544e087f1101a23ec4328a4b01d63b641ee8711070d32b64388a67195a01f45318d5f14ae176c6bd88469a4f1b9463e412583ea08b2065c43d114901f603e8a7b1192032c521807d14f6020c040808514ee04943d98d27205a3ebc1f38a471a0e21d45334faf824a29dc3d9807d14f6028c0508faf08de373c24f50018c7215127d7c08501060204693902d024a29dc3d9915d14a5349e0928a770f66032c52183dd1a4d3dce2378dba9eab18e430f4f47899a07ec30880c5070d3b66336868314b63afe07586229a6734cc3114d6585861e5a693c0cb1486225c44a84170d06443c52d4ce587c218e40758e40997736344bec5052205032e065812592fa29ba065ccbb14ee347403e8a7b119a29cc0658a670dca32ec53b87b30e0612f4336868314b6188c0628125077a361a092c877149e03fc09286d50db2338c31a88470e4639624a8c4d112ee25441964cbb80fa3502655c01b03e6366a64fc3470739325e07d812892fb01f464b481792960cb21e8d2910cc90c3e37581e10e0905468fe88168197327403ec08501060204065902d254629cc04a89c107a2290c1e1807d148e082c0a8886710d644d4383836b06de33f41718585094e105c067805f12024aa44bb894f14ee13443d98049213a3ad20a8c30f14ce02140418081019640b403e8a470416280c04a89c102a229dc71890ef232243ac47e897d10d20d3489a88e30f6627345378d6514ad25f64e08095254629cc04280830102032c81683d114860f0c0a88a7721de38c403e8a47232223f4875820b14060dbc43680c71ea9054637c830f193e4a8c539808501060204065902d114e01f40a88a53148e082c1e88a43078610dc4be836f19fa031452d88a51ee6188a4bec08501060204065902d114e01f40a88a53086e291c43492a922690c3e04280830102032c81688a700fa05445298a470df2341c3cf830f14ee25f4447c43711490c3e187808501060204065902d00fa291c683820b17b2161437283d11486280c04a89c11c6243bc6ea90eb10da322c02f834d16fa263c25189cd0e4a203c7a385dd03a21adc370430f810a020c04080cb205a01f45238d0704164a8c5398bd90b0a0f4452183c30dca27d4453815110d6129c1b5836f082e0b8c06780c7248e4aa43d48a7680fb02140418081019640b45018095138201f46d4830f111e32ac53b906f1c0a3632655c6b111561fec65d488fa54629cc03e830f07a2290c04280830102032c81683c3192a36a41a4826714060254533888f149e115c7428b6907363b2c3558b8716ba35244908bd72042453a447d2a314e601f41878da9010a020c04080cb205a0d241e88a4307861be450180a3013e025403189c107a631c444787530e9a07ec1188a5714de0dbc4e681df215e031c5b0430f8146027c35a8c3b1d0a22ac5338a4f100231c43a68a6e80fb02140418081019640b41e88a43012a2704529830f14ee38c48778cab00f601f435a8c0f1f3222ac34385b1120225ac6d6846099574a8c539808501060204065902d07a2290c1e1830f14ee43bc7188267140602544e08cab1a4e1ef402f89011706263c4a08ce5149e238443c841714ce47547028b5d03a21adc37088af0bba406c28f851d0e0e1ca410282469c0b20444568309253533961e18a03012a3392693ce310786280c04a89c1112e225420b868711c22e0c5278ce5868e46348a94caba546229c702430f84ce02140418081019640b49518a7307a2290c1e186f912fa10dc4708a4f068e463446a8a6f061e031406980c714b64aa46518ce5109232ac68cc20d05b60daa672c08501060204065902d068e4a8c53983d114860f0c8c68a03012a27045c38b5d0c463ee46c0430f810a020c04080cb205a0d1c9518a7307a2290c1e1918d140602544e0836f06da08349548ca3195621244278b871d7e35240bf818711ea0c3a655ca03012a36dc6484ca38ba6200442348e1814602841e98469093d0f461e88a5b010a020c04080cb205a1ac42f78f8d181222ac60188e1072606bc1868349250923862f786b1010a020c04080cb205a280c04a8c09115621b437286e71f5e47fa1e8c08501060204065902d254629cc37c80a3013e018c470863914ae1ac465183b1076e0f045278a4719560f440ef86eb0462223c14c8a67046a2272655c5fb18f232aa1e8d2a314e602140418081019640b465183c107622384358863914ae054c08d8a0313822df446f88f1009640746728a771812280c05180a1012a)))) (q (q (ReplayFast.packedGroup 6 0x37f4527823f18660f745218ce301fe1acc319839d1a92140c38f91d8986701f4531806114ae020c0318f73058a088448487190a7230ca6bdccd100fa298c0308a571e221d14533875f148e280c04a89c11f9635ec52d8dfd149e08fc67c872b10d2444c282839d073206bc07f8d491486114c1ee8f7314a537f605180a1079611d4464849f233e29da6bdccd100fa298c0308a570e8a299c3af8a471bfa35ec5274dfd847e37f43954f1180fa298c0308a570e8a1d5c5338a6f1baa29ea668ca7300c2295c03e8a63216629ec4bd91d509ce136c52d8f110c8217bc4ca83dd044233428eac6b100fa298c38990fd213a29bc66c8a6aa1672324853cc3114ed3c465398a5b0142027c4bd864107ba03746b8813e9bc3115c7654d3f882e347e062838098632d3c3cf806114ae01f453187131862139c52d4cd180fa298c38b90b3070530c603e8a63169e1a0c3cf8d6719b9242600d82211b35222e062861087a3258c5ae40a5882e438a030c06300ca018405290fd213a234c3f640a580c2235c0308a6f014a29ac95287a3169d029648480611e220294032851909d602140418c311072222c03e8a63010a1e5c5108d1f07a130c64388060814b0294030879f21fa42745378a6b0bb621c46f08a66814b242478880610106021446b88d314de29dc5a787a314d62d6c438883880c3242425e8061014a475453740a5919e018653d80a514de235453d80a514de29cc48480830102021453b8c3114d6362c0308d3f19a222aa7b0d0551e1534fe5a787f1100a4a24533406180c20194351861312f530c653d807d14c602945378c311a7e299a7a1c8990dba0b8c656c9f923c1292e35586730db502960528a4b0bb6329c6568a77169e1ee43dd86b1214d32b603e8a63088e240c8ff4ca78cda410a052c359014a329c5378a77119229ec7a189090a32020c031806523fe48643f887fb0f2e2d6c53384eb24ae229421b8a53058a32b47b0521994ee232465c8a7aa3ff33145354f438f3e43f484e8a6f1e8629aa052c0a51e233c4448484bd23ab176c290887509fe299a8a9c0c706dd02965a78a03012a270453d8e31014a29bc2ed87b90f76458c8538c8b0d6e3634856928e814b29ec8768a7b169e1e7c03e8a63014a028c432874123aa299a876c7f119713afe6c586629213242403e8a6300c60194389879f21fa42748768a6e9bc329bc6aac7f3108d334635286ab245526a6512840c921301f4531890914e61d543a18a6f14ce334427f86b11bc1242628c807d14c6020c0408063010a21f448487470e8229bc8a9870d135229ac43a8a7b0d6225ec31f864324763afc816822b000a006c529920924be35524d4c9a90f4629dc6a0ccc51a8126a65a789a914ed454e484807d14c61d04537806300ca1c643cf909d21db29ac3f689a99e863502484c07d14c6299c4d48a6f1212394c5358719213b01f4531879f0f9e43b2484c9a910fa14643b78a6700fa298c1138909213a34fc53d509d810a020c040902d076e361a484ca6709fe26a453785db00fa298c43e85190ede089c2928e5314d60a4c38681fb23aa29ec6c3808501060204816887d014602848718347082e0dbc4848a771786294c237849e921301f453189030cda242434986e3213a048c52149a994ce13fc03e8a63107a1d6487e8a4722a6293c1dd91d50e3207ec11f8a0313821ca4395886710d21bb43788fc91f52205488989a8a2a714648a951f990ee29ea8eac07d14c634fe3588d3ea2a7299c43e887714f625ec6bd863ea29f006c07750fd80fa298c3cf87d921db2d3c53b50a7a2c6280c04a89c11aea1b844558b8313f2429a86cc01d02d9427603e8a630e261c643af82930c7e49da788c8cf14dd35c607a8fb69abf01f453180a3013e1d1c6384d15916a198a5a7cb4f2489338620e836c993b034c1da836c969f01f45318ce114e63274041875d169e028c04f83e905424a54439826499c3020c0408061010a3c448168ce11a72382c77c8d1501de412c44b915d082e294c5cc840f0d4a114423788af14f53456670807d14c634e431184e710fa190c30f4ce1993a0f9c03e8a631abe3274670821b132a2d3c06f8d7103f6021404180811e2240b4050809f027e042c68a8a4e99c3021404180811e2240b46af8b4f14ce327403e8a631406028c04f809519c2031406f899507ce0a8c14c87590ebe08d41278a6f14ae293c2ed8347076e211c1b6839d0732107487e4ce1993a0f9c5a78a67193a01f453180a30142027c0a482a30c721d6452b8a6f09fe176c6708520a0df03ac7d7c3e107053c4603e8a63193a089c44b841717a1357e03e8a6309c221f464e8d390c36188c6af822701d61c5c3af86429abf01f453184e11a72188c062861b003a2d3c5338c9d010602040308085205a03bc31c813d14ae145427f8f110a9e357c3ac8a6f1ca629ac5188ef90ce617dc353864e9abf2d3c5338c9d00fa298c051809f0e2e0a840fd82350e5221a444b915d06de105c6448a52969f21d45a74cad80fa298c3a380a3013e086c9104b4f969e294c64e807d14c6225c8ae84171496320e1138bd187b60dfa5a7ca7b169e327403e8a630e8e028c050809f010602040428c8310e229cc4bd864317a2293c08c83e7054604fc0fd8227018a40b41db8c389907020404286d1112a020c04080850cda) (ReplayFast.packedGroup 6 0x17c43fd91e69d4b06fc75251d98f462b028eac1c92365472e2288beea3670704332519f82c6104a8adc805158134f63b28d3ca2830ef455951178ba6211a885c23f0486083a87ec5d7099614820d6c6570c9e06b48a050f38bde32a2872c1c501850fb61f68e40a1bb16d481750d78212021a859cfdf1569429e128829ea13b0bc4206500b991624641564fb3900a308a7d8c8af1156193c18685ad18e93a2e3738e8a9f1312d42f64f7389fe308a7accab5069e2aca7a6c58d0ae13d2635386da9e832bb45738a9d19122ba279bcae704162a72736ce6d15353c463358663031e05b2778c4b90a2d3bbe03686a29dcf2bb43d98ae69d4b03040b64d59899a3562746c061002a437270ecac323962afa5bcc5f3040a2de26fecd870cd6198c0c78dbb8b261a8a6c3c5b50b120d126bfcc730cd6198c0c785970d4535ee0308017003200545064d6f8a2e357e2a4854b0b2213c26a1c1fb1815350602882a29a7b01441504d358642019603080649a67388444a4cc790ce3bba644c7b31a0d31de1ac8a6e8d9f099c3674c31878631da002c3590009305e3b98e8c96eb0ed46bf4b4f8f5a445a41ac061031601ca419c833012220d253dcefb1e9129de43491d894e710948f14a6f84ce3f7a4f4c02913d129ae0148b7494cf00f48854a6380523d62002c8a70009296e01d8f368ab7156c90b4099813234f252bc9eb1e81293e373920c948f1f6c86b4a4389563b9a258c4b11de1280e2e38ea493831bb466349958dce47b24bdc09d1e99238601e90e483df0f4c8ad4111894a43ca051c2d703dd028618c8fb2813f07d48d940958a9216dc2a6408580c2005c00a8019136100b6060802c81072ab412b8b348103037c061407d80c2305a032c0171f11018e5898fb7169901860308c3114e501860308a5700fa298c031806512f6291c3af808114b635046a1408180fa298c0308a5712f6291c3af8085010602044ca902d0146027c4708a7711aa29bc04a83b1076e23241508a4f14f6095c6ea8a66812b01f4531806114ae25ec523875f11c229dc46a8085010602044ca902d0146027c04a89c1140619b433786810d0a3be45a780a103f60a8c38a871707ce427425e8d8b148630f416f8901119225843318a7b085a1a9474c40a1810a020c0408995205a293c1a3807d14c6018452b88d514de1804050836f06d633f406284171486240c1f39277119229ac6e18a7b0fea04444564b4f91c229dc0408083010a280c336807d14c6018452b875f11aa29bc4ca902d0146027c6af83d314ce232415182a114f607ec11a87fb06ee1c9c53590f5082e240a501c07d14c6018452b875f11c229dc46a8a6f010a020c0408995205a280c051809f13822d3c5278d5f07a6299c46482a3054229ec0fd82350ff60ddc393872b14d6219c87a8eef213a105c65388a4969f01f4531806114ae1d7c04280830102265481680a3013e2d3c0fd82a30e2e0f9c25e8d6f14852d3e042808301022654816834700c2295c05180a11af60dbc1b58a43018a105c1f38dc31a6a127a470c07d14c6018452b875f010a020c0408995205a028c050809f169e1a0c3cf8c8911c2293c1a38d3314860f9c15182a103f608d41b780c51c3a370a699c085010602044ca902d00fa298c0698cfd0c2207ec529c4bd0e3523860428083010226548168d2914a634844704c898d0602140418081132a40b46948a531a4232224bdc97b1a66429a6bdc085010602044ca902d06fb0df467e4d4380c2295c03e87e114c534ce13388d514de34cc52988c9132a21f46a14d33919229ec21b83f112f634cc8ff807d14c6018452b909d12061c4c76b866d097a494a699c83d14f625ec133899500fa298c041808514ce20e46998a6b213a3ec2699c7fb0dda3364456837719f2458c35b823d250925ee042808304ce018452b807d14c61d5c3a28d3314f620e403e8a6300c2295c3ab8a6f132a33144bd8a6b0a72427472a4d33a4ba01f4531806114ae1d5c5378085010602044ca902d07821d145338877149e0d1c11f839d073206bc501809513822d3c3dd8d330f72380c7e58cf91c62402a699c085010602044ca902d0692018452b807d14c610746948fc306da19b452d80c51867139c311499580fa298c4ca82211e22361a4cacdfd186229cc6198d7b148e0eec527806114ae01f4531899509b636ec8fc807d14c6018452b875714de1d145338d3319fd3c4603e8a6300c2295c3a28a670eae29bc6188a73186635ec52383bb149e34cc43b92669b7701f45318dbb0e2537f66188a73186635ec52383c514860eec52783b10142027c08592589b77018c0328d41a1fa42745378a6b1a821fb26c3cc33076201f4531806300ca0dfc38a844721fa42743f64d7b98660ec40308a5700fa298c051809f044e1d7c1514d33986229cc619806114ae01f453186b114f6232453b8b4f0f3e35ec3af8d329af730c45398c3300fa298c87b8d33948e0eec6c34c3180fa298c0308c3114ad30ce03e8a6300c2295c6198c3191a629dc3ad8c3099a30d3c1ce4c3399a201f4531806114ae1d5c5378f110e8a299c04180631af61fc43f98a6b213a1e5c61984e70e320884162846f1b760de46994c339af61fc4668807d14c6018452b875714de3c443a28a670fe629ac84e87970ffe1ff43af8a47140602544e08a5b0bde)) (q (ReplayFast.packedGroup 6 0x198c2ae937189da1d2c9b1536f8f5244d29b6cb3d19ea2cd29b5ce8f1699400e8018b3ca6d32c9c4028b24a48f491c5645361a6c22cda9afd35f16994d9e3838b2ca6cb1c1c59752479562491c597536388d221ea1d5c1f9075621ea9b0ca2b1616497455f535f95622cbc74d913515914d761f190c2a6932c0c9aa8b449f674d245a38b3316762ca49a08fb28e5f21fc397535b8d622d329accab1165e2ce46448ac8a6af1ac45a35355967e394c59b5353960a2c543418cf6a68b2d1c599837716753a867508a8ea6832ccc27f8afe99432d1459f8ca11659363e6c78b270dda2c9239ac1f90756098a397d3410e1e1cbc88c84e709d2102c203816303f201cc39982f7067a1dba397d3410e1e11bc39785bf268a1cd433453458cd21ccc20581f88e5f4d04387846f0e5e1d149a25351a6a22d145a68cc5167d4d46604934793b22c529a2c6650e6b21ec20583ab03f11cbe387846f003e13ac39a858b2412199c419840b0e5e07e29a0c46f2232102c2039347003e1574276816300e615ac45284bd26821dac10b934aa67b1ac499e53418ea64d149a08b45167e2cb456390b7155d4d06228934126654d3e59d8aab16522b0c9a6c6e722694d2e19e82f6a68f446420388a508de12f49048663268e4cda9a4d0b51d1d4d1e352845126654d1610e9338a6872cfc6a78b2ca6831ac4747533f86fe0e141f080f0a67b22bc5a3533b8dce1c1a99cc73303f14cde5a28b3f194a2cb299acb09161a32945875333915e3a3a998d0b715414cbe6398662a65b2b3456c8ad71b3a2b52995cac715862b0482d8ab8a6530d1c5c847358e1e007c275858b0b22199c2e4840b0a261cd40fc532795862b046528abca647164427548e580de006400a818f265223948f9899891cb239433680150032019474693291a520ebc1e589b491cb06640cd866d002a00648ef9327264626641a78d29136a0e041ee83db23a226745ca845725ce21d4042823f11c94ca60cd81990cda005400c932907460e048168d2908d22662994c199033619b49938019002a477c9918451133212141a78d2910ea26d4042838117220f6c80a5327831e01bc8f9932708de4b9a993c06d0336063c20982c700de47cc228866d0032225445688af0f3e1fc435287950ade01bc0b1866518ae47ca992cb6307314c8e1d883b7070226d2990c7bd05c62e1298fc59b0f294c7603985651d514c6e3cb87cb1c6e467e902919e818306fc0608118a633114c22a8b5ca62f089c98ac3db070d4c4e0e886dd036204a2988c23d10121c9a866c23921994b9e00b92e6a61f1ecc382530d86861d341504b7997823e843088b790c154c2e88c8d8b0cd14c2626b85470b1212ea983c073259e4b4a982c219214d4c0e423930198c6148297fc223070d3c1e0be8098829f053c78352fd98e6151a97dce311fc23e4297cc91f02a94bde1ea83aea5eb107471152f3840a2df2978c62119d603ba977c6230262186a976c33705314bae08683aea5d311a420752e7802a006450352e5819227a2971c93711f94b862b6922ea5bf363496ec8f1009d4b6e2cd80729b37366c078806d04594b661e2804904e94b5e17682faa5ab08841c15081a1022b3a189c31305f5174640685d0a5a7039c1c046578cf2195a968c86310b20bda967c445088601ca966c5f11e394b2e332866302c6159403952c9887e3862963c21b0e2d430e10c837e8cfb42bc33e90c321ab200486a50c388b63fe48618d8d23e919f68578ff9115e303c3608d8d16ba19f48fa52c580a61512961c2bf002d4b0612d824f0edd4afe20981c102dd4af621a92bb886601ca95cc441087e01ca63ac8ad181e31d295ac2b708194abe40e881f0029484606f8f5480c3018490851eb80c247aa8f9c06123e5481e0309206a4070184901400f80c2003a884c06122112fce0308bf2a22b018488a50f180c243c25fcc06117f13abe0308eae9d8701847614ea980c23aa200bc061002d005603080148033018400c4da380c2368a3f4c0610fd12eae0308baa9b7b01846de4e3780c238da3efc0610fbd2f960308be4971b01845c64bbd80c22ef25d2c06117492ede0308bb680a70184029405580c20152039c06100e52e260308b8896e301845b84b8b80c22e2a955c2e3230d4aa62f985f516c54a961068bbf05c60daa951c74b1042143439f52a196422fac5a6529d80c2019400a8019002e011439f529580c21a543488072a52303ac0ca861ea4ff0f3c93f524f8dce493a947c2f104614a2e1798384a027018400c9012a51301846d187eca403018411390f70e2e16649005285996221a41ce520580c2481293fc061001e443a93bc0e724cf0f741c052618bde183436e900502fa04740ea80d7122624a292fcfb70d6217bc3418cb9112a182c30686dd1aea22bc44c8585023a0c341718ffea4bb1ac42f78683197238c436e8c7f1f3222bc4fc830d013149660308b710f2d405603080192029495e0c78ea49c73072471c525589fa173c29252538dca491e1058706a48b007400d84f100e208c291dc6910cd148be3cd8795063a0b12915c061002e005400c8998a4530c6c162522183320e0290cc8d7119a2b0c5648871242f375455f520d80c2139c7f387130e2e33ac2cd82f300e547fe00f8569058d47e60ae8664a3db086c75651e7803a044a8f1cdf90cde) (q (ReplayFast.packedGroup 6 0x1c3c12d84510eb21d04a12848501124fd435293b528634b3c68553f5a8024fd42425425916e397c3ac83a309d21c3c22894310d4a5094007c3cb001e0dfaa18c25b08e20b3472f83a309d21c3c331930b27f605840398341285f122417b5423967a2c049bc8b349ac72c145588b391ac62a5aa0fcafd15522cc46b18a8ea7ff1de41fe43a3916e397c38783a328461d543a1875d0eb64ffca0084850122362c1ef8489283d50b659f8add166e35cc557542b91321a0c5868e23161d50a65a08b4d160a2d1c6ce8b38a79f2ad45598ac115724f3c55f5423916e50041d184850122362c72f870f08a2198c33486a527a6121ca115415915e2bcca0a8b4ca847508ca13c8af26a34d445a654259fbe22bc57954238d4a1d643a093b5a76a3f7c6c88ab4a83f0e1c9e98668a6a32d0458a905b168d04ce0998298a4172ba49058a9c874722dca008e5f0e1e114425e83a3283e508c3ab9350a8475074334814b27a60e0c35288af15e62d349cf8ac8a83f198ca0e8757283d50862f485c8a6a311449a8541f88a212f49a84fbb9f762b22a0ec58b096e13aaa0dcb4d166e2f8c5a2541995d21fec5765417915a2bcca0acb41168e4bd45645413a59e0e12a08c2f700e5503e6778b38a81b36745a1540b81c2030a6b1c4ff1ac550267fb89c6a80f2bac3d18aeca80b2d043d18b46a8074e146718a82a803023c6c5872ea7ff4e9c9fe93ff000a2bac5708ae91b3a2bb29ffcac3157e2adc6ce8ac0a7fb3f7c5794bd597aa275a72fc25b08a2397c985816b080e22949fd866308de4f4635293d0a7f7362c25b808a9cbf4dcc72f53f99e6e2ad29fbcc0926d5456e8ad8abea7732b7c1db8ac8a65f0f2c51c4e5fa772397c22884bd27864cba9fac0911d7d4fce1ed838127e3105c9e553ef896a14429f6cfdf15d62b9c5788a9d156a4fae3d4934ca7d32cfc9f3c805166d4ee645e93b8a7cb0f841c053b99cbe4cbe98581c127a6198c2c584b7274213b272fce5f18e64ee499753e3965e2d043739246a7b70054010532f84b64f6c9f18451097a4f0c99753e398e61cbc25e8b6d003200546bd8e89940a26ac3d48e88a7b711ac72fcc73097a4f6c9f18e5f0cc64f5635288d527a939d65758ae7194a2bb272fcc730e5e2db472f8e74a7c731cc3978451097a4f8c9e18662a7c731cc5b693e18cd2397e00c80151cbe13c29efcfdf15c54f768d488a4a7b702346398663117a4f6604886d0a7af07ec14c53d588a222bc9e453d3817e4e8a9e8c4bd0e694f3e1a793cd8bde3c629e5ce77112d4ef66ea8b42a76f14dc2c884f28757087417b425b8756096c8ea93bc8757096c8ea801707561c3c9db539d96662aac56c89d5152131169ce8aed188a2b0a1d5d3bb07554f265978b41194a2d1a1d5c08d0756006c9e485390c3e4e8c98553c9811a007c00d84ed00de05b498553c19cee4f0459653bf912e2b9c20e8abc8757096c00f83ab277e1c3c9e293c9002e05a40e486671b16159416184eb0f2e1d143ab8838a7930c7c9e3c2bd03f14f162408483002d4efe1d5825b18e64efc33153c38d4a1cd29e0cb3f0f422d129dfc1c9277b11ac00b53b9914a101c33443ab84b60eac38793b91b164eec00b81c9277646cc00b53bb86460c6c3cb53b98cc607249dbc01700fa0c6c0fc53b5915e4ece5588b4b15920f045588b3917222b7a1d5c01f09e231cc03783aaa7634db45a54e75917a199a1d5c3ab0e5f07240e086668757006c73a425b8e5e096c1d58539011e006c88c93a30c3d4ebe0028af1153a2b9c9b78aeaa75b4e2c076821d00e54e8e0c5816c8757023c3978091116e121412d801b27461c3c274938b10f24eb42df85c70f2a4eac88c83ab02da01b416453ab8eaa1d749d553ad9c92023c048848510f2006c88c816d10e601b416483aaa7573f7c9d4cae115d22bac7298aeca71f4e3c56153a79fbe2bc29d2cfdf15dd4e8e047872f003e006c276806f02da446244ecb39113a2c129d0c5390c3d4e7e1a48c44a73b4e3c6228ae115d2394c575538f957e2b047298ab6a7032ccc5e48afea11307e443b826284b71cbc048808f003e114425e93810e1e096c2ae856b0b7e13ac3a2875f0eae42249c7539b828a051c0c880f2a7331bb4393508988ea098c84453978bde2c3a9cac86d246a4e4e58686ed1615422600d81f9059201b48445391968a2cfc5578add166e4e1e3f992c18dda33e212dd3810e1e1cbc048808f003e006c5b6848504b64b04842806f00e205b433386a50b8e1e5416481f9046a234c3ad8755269211449a288af26a54dfe586837716154b063979381011e02445b684850e1e114425e937f270e171c3ca92c109ca4e3e9a8938d97ca22929c5d2cf27130f2c1bf53858bde2b8a960c01f09d64b049c25387811e006c333816d031a229446c425b8e1e024400f8e470e8a096c275938583f201c4164537f811e1cbc9c0801f00361d5c9bf84eaa7071a0c58453818e5e023c639801b003e13c49bfc06f1ce94dce24488a48e6b22bc9b5472f81221cbc88c840b26e61c3c3ac87410e694dce88c8407114a1cbc00f8451097a4dcc3b0874909da162c9048b6d0cc61a94457937d96822d3460b8b2ea6f72c9c5928af926f313fc4e053778e0e305c560820b15514dce88c8407114a4dcc2df9209097a11bc9bad1cb26d54dce397846f003e) (ReplayFast.packedGroup 6 0x51ac8e494550e861d743ad908500ae18644398485038a06ec24381411fbe2b2c54e8ab515d22754541546b803e231450181c9003151a632d87950b8e20e28e4c6132391515645b83a30e1e096c22894550c321a4c24394690eb22362a34cfdf18122bcaa2ac70f0b2e12f463587450ebe21ec336938b282d514e5778d291589512e1748384a8670eec5c848c5803a15b44624e4d95ea33dc58748bd917a0e8c72684e109b6007ca2581c904b61c3c2cb84bd28d250cc5c686d101220b345f2848d05ed50ce2289433003a11443ac946b28aa514aa35c1c928d5515633693f528a951b64578b0519ee2d1aa35d44f0da151a645e944b03921b4443c944e917b22f4a255407a8ca501c44a54678bde2c4aa22c0892889512e12d944b1c99517e586945f162951966949463958632145605461870a0dfc1e780f0a8ab515407883cf06fe3484397545f99ea2c2aa2ac3851a422cfc59b8cf516994fd60cc819b070939361d1825b1c9a22dca2a84e708a24fd4a19544f811e513a9fac6930c321c3c2288747090e3f7c5758af115da4fd45795455916e096c726861907461c3c22887590e82121ca29cfdf15d62ba467a8af2a83703fc5414f69a59e4c5a726c3a30e1e096c2cb866d097a31ac3a2875f0eae39347b48be5091650661bf94179fbe4f3e571932fa70a182a7b4c5971ed246ce0cc86a29ed319b422884872836505c70e88951a525064a024e4d9192393272fc3cf070522ee45d85c89c9b165c33684bd0d4606640cd8475272222641c28cdd279e107457148c38b8e00621d1c3a304b6230c32d8e5f03923da494a81c91c9a22f450186d09ed317b400f8a030031230e1d1825b0b2e42fc7b485372366186434984d928be4cbca2a92951186514a203cb2b166a1b94203545590e62362461c08f011a51544618f8e9c9b0ae47268016a65f4a543b0874b0eca21eca30881f103a11cc9158017265e3f7aa30ce451f1e5154238848b245612241c08fdea8bf096c1d18f692366136494a86930a6e165c85f866d119e11e423b945ca8b3005ca2c545da8be20bc00b945ca8bf39147c7945d9af600544d5945b9a3a0082a2ac1c528a951666bd8015010a515e0108d7d135551560e080c3010d514e9dd8484a8a34b3c1c04f698b2e3dd47b484ec8747096c1d188b70d2612f49fbc45127ed513e0488484a89b35ec744c019002e0054744544b803a12dc462542f90ea363a9eac08f0382362c335440796562d246988b428747096c25e8c730bda00741d184070cd622f49ea440784b617b46398451097a101c9e1942ea893230499b54479b1e50fe4608ca0a85f096c8d9cc730bda3da600e88c5874619aa460d3c111291cbe66e8b12880f00741d188bd0cd50e8e0c781c102d9096e228825b07463da4397870f2776231427091d51182101ca1a808b2891101e46093bb17324b2c332808b0576101c3cb82f710aa230e39688389183230c96582bb11821e5a462c3a30e5e4eec7b4825b08a223148d981c9286a50bc26d8beea85f46cc0e48f6907464eec462825b08a25074a2185c7003251228d9c8c507461cbc9dd8f6904b611449318b990cc646cc0458a07283a1d143ab942f0109358690283848e5f231439791d51ed23584a1f94350746096c228944709b22fbaa23cf750cd2102c3cd5229a6b22d1a6b0cf690746096c9318b9925960aec4628797140e11446b048c588de3da2397cf690746096c2288c730e5e34dc3319229288623142e3801917dd510e3cc840b0cd148a61918b5b01113da67b4944309c2096c8ea83a327761c3c274922914061144a239449802a2fbaa23d44323aa0e8c7b4825b0e1e138427488bd245106a60d48b84a4534eec22886650cc639240a5816d0ad62664036818d245222943cb8a0d11761214007939f2059510e1d18f692776096c25e94430392280c00c940109ca511c9c68d7aa88f0724a22c0150032276450a544387463da49dd825b097a498ca0084e5236639249c694269c93392400a5427942a27645065401a83a50042754f69a87e096c1d1942723aa5104a2180152232171c9e993a11ed1510e12d83a3284e4754a21944509b239f2a22cf750cd205b4036922ea887096c1d1942723aa22f4a204f699ed21e52a20c6630cca3dd49e993a0a87f4eec1d1543d95e62b241a4836ca8772d2c9de8b34a8732b4c1de8a8aa84f31cc3978e5f27c2280c33153e198e64f82a00c071245d397e191879487470e8c72f88a5080e4c2a72fc25b1cbe0e8c228940109c24c2c9b9816b11862fbe5f78a06a82328445028021133a4e1c4d8540184b6397c38783a328225004228846f26e61a94a1a93fb2872137c334840b080e058c03982f70682509aa1cc8af140d5046048831b062a362c69b86690112101c0b184df282150d600a85bf1a6d50be5f18020a76b4d1c5a6537397324fec33143a3a6e6500472f870f04b622dc1d184e109ce13a49da942f090a0224a188743275550be3a1800f27554ed672f83a309d2138445b94010e1e096c22893b5286a12140449431285e1a94a0a543795de2cf45a48b4325ea2b12a17ce5f0e1e0e8c274825b09c222dca0093b5286a121404480911b160c5418d866702c250bc039543589ce114443c9433981250965a08b05168e394c59c53f58fea505a9dace5f074613a427088b72802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29d45a28b3715ba2b1c54a92ad21c2081464a87b514ce322c8818d8ca95752a47308d1d15cd52a65768d2915854fce41882b50f2d4d9e9f99367165a1b9459b53f3a7e62b9c7308b28a7e71c1c38486e527e5529e3d9915ca927230c8d793e11cf21da429c8d7f09c6187c4599492a7e71ecc59953e18ea6391c9df8f7509da51343ca923b00de20b40e18fe2a35f230c73c84bd0ed64efc9f08619252a21d43b593f30e5a1e5c17491aea7c3230c73c87710ed614e49df84e3097a4f8443a93f30c3e0394076872d1cfa3e3c03953f3a74e3f7c57393f91dce1c229f0c8c31cf21dc43b58539277e138c30f872d29254efe72385ed09e231cc038879b00ee4b0c9174ca1a782328291ad3c1266e1c0c9df51c9a78212f499a933727061c0c7438867246a2c32461ce79097a4724a5593e1097a529c46194a90d4a14e430b876910f24fcc9b5547b84460dfaa0acdd515b14fce99b93f328f650529f0c4bd27c252ae336859709da1d4ca2353e1a94e4f8429c88750ed1529e9e084bd09de1d4c6c78ca1a87e32843819382a39339e425e91c90ed64dac43c94a6a953230c98593af0c3d529e3589484a39339e48e453e191864c2c30f86c927a539e625e88cf27c2165c27694550e9639e45ec549185ce1e5a73cce7910a6165c2f692950c321e5c1739412a7c3233c73c84bd27c201dc2b28c731eea515429c874b292221543c98bd90c3e03b407292cf00e60eac04354919cf24f8403b8f750e9614e42b2945518e6233c25e861f17b203b4072949097b33f7c5ec53e19cf24f84a2a876500de01c42c5944d294b19a4748801b245d527e20e8402a7c3233c73c949f0fe2207c40e92e727c237d4a20549f9cf252543a58539119e527c27187970c3e525c2b594a129320ad4173801525ce0214915899d14123f7c9c5922314223ae482654a388ae2e42a50d2c30f2d527e6398794a93b0ae43cd549b82ba059ca48d49100e5526603982c501c60222a4bc663275e19a2a4acf750eda20643ca4bd995ce4fe45ec8ae8a9271994a208835017e52467c78086a91f4f4c1c2548b966e31e45814f5996fa40226c8cd911eb14f9e22b8acea75f070c9e94e7991aa39e2905cc1727ce22aa73cd20b0d4a233c0a084bd29161d2c3b2947d0d4a523c2719491275e39e493f93eca75f363c9d794929cf34fb451e8e7d1cf20ebc0f983830c3203b4748930aa92722ac1e5915aa92312f49b5548f8bda13c4639866900de3a4475281c300361b44048825f075e52361e593eca9171a9425e84ed26d615d4a45874d2911522ea4388790ed951f69b5947d28f622baa44cd8f1fd222bc45593690e0e1c0c01482e127d2305c5178aeb16623f1c6ba8f0aa90f4daca42c73528f6520e578845715b951eea3c845728f5482e467944d0e961d94a26853d0a7212f46bf9483118618649b593ed24160f7470fc149147a387c0a2520ba762363c9055483a89a35fc27193ed259e0f2c4618619070152065958e8b1679482e75c920b285a51e4a3fc34f1d0a3c6c314886ca8fb2bc459b8b3f15ba20145b4547ba8f62b9aa3cd47915a551ee7458aeaa8f32b5c75b8e86a8db198c4618c72a89b3dd427693f78b2e198a9d8caef15b6115c9d853d584162b1a9b6c6930bd9421636386c928993f8e00a816c9187198ca20808f1b1522ee584938319b920968be8b0c88f7082c99d4315862a1fec3fa8b30862b2ccc4028b3a828321fc0a0425b8e062c9c5948e93164905060a0825b0b2e19b42289085096e12d446193d526da1c3c26d847b171a10fc18a8019104a17a445d848d05ee102c33586a528d922ee9fb88ba904b235423dd08526da138426d814111864f5425b825b0b2e11ec412431586360c5417b48258cda114435181630cd61a949fb946c88f74db43a0825b0b2e050484284b7096a230c9ea84e1104a1d64387801f08a21a8c03681630332066c3358d610d4a11ec45793b288f711ec7f148258902209400c85b928ef19ac0c786a2a6db050484288c304b619b425e936d28ee1a4ca2448c3896e1e6c9dd8b5b081619ac0e488c2a8ef096c9b6866d097a4cd666e9334a8eb006439685c8a8e7337458453f789021b1c00c536da10a12dc0a0825b26da4a54a3793f6a8e32b4c1db8abca7ef096c9b68693097a050484284b7096a4fdc4308824a8df0aec3cd536d91aa4db46bf546b99ba2c529bac5c900314db60a09085096e12d49db8825097a07249ba93bb16b6207400c48258902120c00c86c7104a1722842c25b0b2e421434988b726da2364a2ac7590eca13b29b6c25b210a1a4c45b81410cda11449b6846b08da5154273876f28d6391ca3792e6a8d751aca37c6b128d951ae5a08b47190a2d329eac1c927a9515612d8141210a4a54336869326da12f43b5944926e30aec3968796a6db096c8428693116e4a5416786190282165c336845126e21c3c3a08d6108d210cc1a082f705764ecc9b68ecf285a22b44578c0f112a22648ad842528d61adca2a546b96622aa49948ad6a8ab33d43d7880d14ad4ece56f8ac9068e4eca9b8c25b116e05042cb9370a6c72cf45a18c8516913916363882f1c89472643a876aa10b096c0a085ed18d61d1445b936293ab4eec15d87970f3615ac41c48bda70e2b6a243cad70f462b621d1ccdd1429050612d859707461c3c45e93bb116e) (ReplayFast.packedGroup 6 0x3f448f053b1a82603143088b1516162c3c7ad8acea72b233c45fc1330a7a22fc27386190b2e12f43b7866d1ed23bb4a548899272a1074a5e4eed966e2d146ad8b02917f165c38784bd0d4619b49e7872f1a524fd445f41338a7a04cc77688a528024ec43a08747271a111c2c593fd2a0253fc33195178d4a33629d8c133280214f477688a5276213a45f2551195d62b849bc8ae8a7634ec4a0e88d5284a0c54a7ec89b11555006a008eed271a162c3968794a80314f40998eed114a4ec4a7e8759280213a49c654fd914a4ec446a876ea983296c39453b189ca2f92776c1330a7a3bb4a6087570e821d64a8894fb276253f4a8b951b900a32e2a8cc0ff1e35545e5758aa929462b5aa8acb3d155a2cd46b98adaaa2304cc29e94c10e821d643ab8eed0e1e5444274938b2a273f7c5758ae115d24de45795511826614f4a6087410eae3bb425e941d276a226ca87c8ab2a1a201459b89d91615543659f89d9161920964128805166e45f45854825904a2cfaa85c0651d1a0ebaa84c7a31091541e9678bd0aa0b1a94957ce99255e2baa752cea50cc9540e5a38b4116722ac49c38adeaa032bb40028ac2a9ff2bac0028ac0a3b3476456154fd8d624f82a7dcb3915622b7c11f94f996822ce4376889ca9ef2bc43418ae2a9eb0c541428b69275153be0e394eea9e71ac45a554ef837e199aa75c5ef162952b6a5688aaa55f33645764eed9dda14f409994c10e8221ea776c53d29d6457c274813329821d643878eed27164abc3cb94a129de1b4433252af903e4abc915901529e331dc81654efa99a3abc15a8fe29ddb0e2429e94eb09d204cca6087410eb21d5c387819f27163f7c4eb8a1714a22b8454e8ae915e61ac427f88ab224a20444078eed020d53b6429949aa9d714f4a608757283a39ea8afc56b22bd53a615a94e7866a0bdaa51c34f0776528aa72c041008623e2855c56b2155538e1e6837ea98304cc46c5401a83a13aca0087950f360c74037801b2982023c41c54e18e3e22aaa6fce810cc504ce4648132a9bb3c6459d4ee595fa3c8477254db8cca19a43638d8aa9b3100ca69c3fd299f06ac0ab54bd95c2356c5745395956e356c55f538199c62a328c1cce3151d3afe42682dd108d0abe20183ff060a0aba164c15d00e504ce09986c90592460c332858b1cdf22cca4d48bf93b22ae2164c6c9011e3afa14bc01502c24fcc0394285959a2b6456a8e5315ad04ce29e939509ce13a4387828516de0b2443a876f052e005441893f3297a0cdc3cb80730c3e39bc0b08132852f050429e939509ce0a14164887710ea1dbc5b784bd02320a5c33288bf294233c601089b91ab626c214bd3d302da187c0c68189052e190a099c64319e204cc0614bd397a6273a996cacd0bb6534a164d395050a2dbc29e870f059222d433242c990361e5ca5094cd299e3aba142c53d272a139c27486010e1e4c2c9e9861f119e21d443b876f0c86046c7d78d91286e4e3c9a4932d076e31441f38d15269212f47f4876f0e1e05046c58091050a01cc0b682cf067a006c0538265059a0a6417b8047082e4e0444b889906da1ee40c28f04850b1c3c0c6818905920a1424f429787ce04fc14b849ea9af13fc65854d5959a31e456a54d3959a3b9456a54d1959e4e1c55054c9961631e457a53958a7a4e5445a8b6f2992139433288b329421e5ca668073299f4fcc7f154cd80da058404482c4a997034c30754c9a83a500418e8016a88b1b1ca228a0ca72b14f4a6584bd10ea1c3c43b94c90ebe13949c8942b1a2a362c363866527a6504c6c89395270a17bc20e8ab88593362c048806d02c20b240fc93faa99714f43ab94c9a83a3452a63d2e3041d4db630781850c1539e61a78ada8a7b14f49b68e79011e01dc6c594a58aca4e32a36c10314cd500e58a8adf223a2a5a9dfd403159539e6a36853d26da39e49df8769294a138c9c654c3817a0102a52d36d18e6529433153bfa8da14f49b68e47277e510443a86d0a8db14f49b6946d0d4a39e425e94c3116a4f24a62c3151155530e29e936d28da1a9473c84bd10ea21e473ad3c91d3239d2a60c16d2586171c33354bf875e21eaa5ec31d0aca52843cb82b529310c763ca831d0f3552ee1db83c3150152e657394b796d22b4a29ece790a7a2362a56d3e10ff62b64a2bce8515d94f865748e8515a946be00a8085002e469497348c3856a52e4044453d9cf2230c8d793e10ed214e429e852d0a6e3914a5284e30d9252b4a2b866d252a196c76494ab1af53b264188ec8a8af39e446191af27c21da429c852d0a6e391429e86c9294a138c25e861f28ae52dc03954b9849a07e2a5bc4bd27e65162a59cad329662af2a5acad9158652ce1db836ca8af038ca2b88312963528404454ad897a52c430c94ad252952c630f80e501da01cca2b88311f1e0222a2bcd7b010a005ca2b54af9afa0082a52c5ed09e231cc0378071294914f673c853d11b1524e10b81f8a8bb0f9c0a25367811a20e229ece79118646bc9f087691afe138c29b852d0a7a12f4a49866d0c324a5443b93f328ba067c9b387f1295a52ac59689fb14ea2cdc56e8ac70dca1c1c94d81fb040a08d4122872514ce029c04382b903f152b61119412a6cf067c16787971f1e526c17482e705ca099404380c3070a0a6405380f5021236441d89367005252ac5788b2d1476)) (q (ReplayFast.packedGroup 6 0x209c15e824d06720c926b1c8c7265622d409981412a860adc84e93389a2b04cca6d8169118e0e9499581410ed255343638017057a45dca6d81692a9a1b1c00b82bd081a058c8e484e32575231e995813326e61a947b58d3713622814a4a8133074a4dcc7b58d371a2a022425e88c7210934569b98f6b1a6e28144d584bd194a00821d2d32b026613bc25e870f2492006c68a87590eae015c99c92b5114a105c21f84411d5e550ca0e866900ee10240fc82350da20244131863f074a0eb49cd8d632846507c1bb937f2a722afa95ad32b0e1e492468a8759267204cc0a0954d1ed619a495a8163097a3abcaa8c6a52a9f543c9da4825904a22aaaa6d2b52a854ce609988b50cc6550c6c582b70122422268ac13324924cac0a08d15111e12f499c875f256a550c3528f6b0cd2058c03984e92a1e5092aa1c6630cca162c0b18072a6731dbc27295431ed64ce433455438cca4ce60b195349a2b04cc92481411a2a536c0b1858b2a694926387932b026613bc25e93730d4a3dac69b866900ee26d44d88a0502c64ce43ac8757133a26e492494959bfe281a924c6ed130e25b401a86a5118e278450684ff288a21b47578d750bf617e416787291e62492447e533982664dcc7b58d37140a4cac4d886a52672008450387f311554f1e020804307620edc1d78a10a67304cc9b9932b097a536c364816b02c600844d88a051ca626e427384e5288a4ce403953718e961d34a4a5339887e2292995d32b0266050499c872d1d854ce6995813310ea050499c86a51d12162c33082e9881e1054174843500e53a2669b8e890f294ce6995813326e24b2a995c13309de4cac9e3874b0e9a3dd4276930b1a6e01c411995432a9a22942049338aa9b4cac09993c70e9651347ba807709de1d3469b88752a8613b4038823304b2167c3528575097a4dac39a88792a962b045348a2f13de2b5c59f954508be117421284231709552e4558fe92a922b4c22f9546aa934cec74387a927a9551e40689e7144e2af447d8b2caa8b2cf45938ac115522b5c10590e2aa8712f423d53c7826621d444788d8a6a310cc2064259a78e096400b532b82661c3c3a0932b261613a40b4816b02c601cc43a873326a254b615b81f8a6a3022c9b986a52a594cae3a281330e8213bc25e941d0cc621d444786a526a24caca868cd914662d1492e8b0eaa5b1ccc9e3952d004233645025541a16e2a6a23dc9b51356267423d8a04aa6f0a0419253d5a7aa2aba9a6cb2d155e2b1c9a68b3e917754dc45d553f968a1fd45a6553da7622c3aa9ccc3d151954d603992b588664ad2a97c2b700e528d6161841489df04cc0a084ef146a165c30c92951c2348147088d60946b21fc09984ef146a14e4321948188624ac2744c7f11156281a51ac133019613bc0a084bd0c3e488c06280ed01ca28d4a978e892a6a1d34a4a874d10f23a2e745948116913a2e7458aaf16062b74a088a949d1751e4a9c8e8b2a772a2c57c9411154954e657e8a8f28222aa2a9ac1330196509c51a4e89897a138c9028073081a103c15b82bb056605a4506808b1d1154be3a0942790ea236251ac13309de12f40a080cb2446187c07680e5018a28d4a97858b24763764271876d284e10c4487552fa40a01cc20682b7057654bc4d54a35a84e1c3c27384e90eb23abc9039205059e0ec420682b7057628244dc803512da261c5069373136626c44ce8a050d4a1bb4024922d201249549888a350255509e25e94270ed2138ca999205256a01caa13c4e709d24814039840d05760adc4dc8a0d136200846ce8a04a82303fc91644ef8266050425e84ef0cda165c2f692050e1e1034207838502d620d415b83a2a7f70e1409e837e8a7b2d3459b8b3f26f22c0a277c13302824fec69b80cb097a5044278806f09de509c218840d03ea14f2a98c683161913bea0884ef0266032ca98874b2a6a2362a9bcca10dce5432a9ac8752a63504409984ef02824feca9a87651a6e13c4038806f2a62499245dc8bb165954d6a0884f100de04cc065814127f634dc25e876b2a66086469b9264aa670224045808728b154c611681f522d954be5028c17141954ae7028b84a82304cc3878ded0e1e04cc0a093fb1a6e50443a2952aa78f4f1c00b552d940e4f1c97354118e1e04cc0a093fb1a6e50443ab952b89d601bc932c43121ce4992a94c81b26395046099814127f634dca088c6d0edd549e904808b2a4b1e5418e8838a8231c3c3af84e5240a3584206840f02c620d4a3082bb056e50429fdc58b18e64814387840d081e35840b5883505760adc9fd4e7f812239fa7d9d36b26921ac47d95523a92e187aa90c0890116021c8d74887910e54841788380826721fc0995521910e0e0aa8fca9919f22acaa8ed4972616362ca5ec08f27a5345e18e915f1a2d3d067a08ab4a73b4e7456153cf917e2c2a9d8c683168922fe3418b368a7b0e141bf83e501e104ce29e870f026622fc3498c6b0e8a1d7c3ab94bd0d2619b425e94170d26165c33684bd27164ec49e754bd919222fa91bc7ff1b1922fea5e853d117e1d04099874518d618643a385970cda1c3ca098fdf27fa2b8491b8aeca97b21d445f53958042321450248bfa72a04cc2cb853d0e1e12f445f87570eb231ac30c866d252a0b3c7f494131fbe4ff44eb8a1715c22bc457488991972302435888112803) (q (ReplayFast.packedGroup 6 0x126443887548ec7223424f4755874a4a543aa84d90ec21d243368e810ec6363c9a488271af222ea3aac3a50cba05043aa4763874a196c5ad8799057604ca3b0c74909320e9432d86a50e863a043ca91c88eab43fc09947498932232c1d284990eaa165c3b084f30d264a5430c87630e9219740a084bd265643fc4438fdf21a64e9a5ecccf715c12436a628b4689330e945ec937d267219b425e933526fa0e945ec9339257619b425e84db093221d466e8b0f161a2bd47298b0a89334ce41d2890d1cfe12f40a085972576007c5ec939b059a1c3c5c6866d17ca0bdc19e849928314e6e32e91f2a6fb2354486cbd926720e9433684bd26fa1cbe397890d190a54329bfc1a523c14df61d2859717b24ce435288cf097a4ed49be84f30e96543a9bec4bd0e82553a5ecd33925760e9433684bd09c21a4ca249339074a1a4c9be92bb0d2a165c0a088cf09b2138435284bd17b21d349f692cf210a4ac4758537d874a19742cb814123e549269b5853d2492226299cd2bb074a196c5ad90ab063a1fc400c86c926721a9433684bd115651aa99cd2bb074a196c18e90ab00321b2434988d926570e9432d8e7aa5770e9432e8597028247cc09952b5856e1052929c5c7106d482e3418acea39312f443894c528521d6c9b551a98e1e137c8bbd2bd10c601ca869caeb182e2b9a1d2c87f0749209696788b9070a0dfc0ae83dd01e10e961d284b7104a198a748c34307a6127a45cd1a9291d20961d284b7003a209445c866900ee4f72745c3bb159d2f6625e936b0d4a4f44a44853d249222642c38896917320941d284b70282231c5ec8e8b096e01dc3638019003e00743348e9100da0b2c0c491a91172434c8e484d90ee1434e26d88750edd22e645c8eac9d17233c5ecc8d9097a05041d28825096e01dc4638669003a46a474881891d161a946e890850e961d945ec83cb28f942166e890850e9a4daca469484a10b1db41a1849f07a6521a745ce8b11b13ab619b849f05120c92745c4e1097a1d04aa84d2b9572082c5504825904a10dc6954d639d5a2bf2695c8a5104b22d44124d1581fe327a412c82511b133c62198862921b2c3ca9e8cdc90c70acca734825874a12dc46380770cd220944318431082e1d343a587410d4a12f49f188792a8a552c9e14863904a1d343a5874110c6058c00f801d028224342068cf100e21374116926499e312f403984f305ce21e46b080c501d63a2a486c71d107a243403893d919e1243600f822f0d4a12f403982cf05ee0acc00c859f27a24dac4868ac516922cf45958aad0f523dba486cfe911560c34486954913de2cfc57e8d0390262694804490d91560c344f38aa5164e2cb457c8abd2a8e0f047988d75201206940d78dab170624343708635129a1474869482582c6340c68a8431097a4df495e84d709ba20943b64d1589be4af2681c141097a340c695936b081a340c25e8d1509ae13743b686a51052243c0e6908524162cfc34186dc9a2b1a9425e807305ce3454a83876c9a57340c69587651ac542169b488aa9d5b2c346778b30904b1a9441488251b1e22ac9b4915b0e0e1c0c1b493e911261842744c2b32a6e0bda6b1cd8f0d4a12f49b593d10a7a49248bb937b11561c1c102915a9a57340c6c786a5097a1db49af8d1589b2543a681c4bd09c25542678c01f058e1032463c07722be0c7400c48bba6f62cba413cb3116822bf418a8c52874b21fc1d2932b0266050441388c71176340c25e8ead0b164ae46788d631a2a54ca681d32b11760e94413915f1a0634aca924d03828204cc92988269177421445d4cf1a412198451a48bb904e1a941d28133028237dc45d945500de01c42c58d3700ee02240458c19aa524c7468192e691774cac4638827074a04cc2778141097a3a2468a88ba918f209c1d2932b0266050425e870f22be231c3ac875f19e23ab42c58ead0cc228d460c8d639d5a198451a86a5082a0aec1608073032e4ad46b19434a56b26c40108cff140d33c695d92b51833345467848c78e1e209c1d2932b0266050484288c70eae306495dc2c31c1e07e260cd15f18323a2635292531d113066352881b0d9234543ca94a1136226744dc866109fe30645088cb110ce31e2463c3a5210a240c8af870f104e4cac0998141097a1dbc27388c7256b5494929c661081d421641383a50266050445a8ead0b16198451a8ead0cc2105484282bb038e021c0398197018542167568661082a0b04a1a8e7c9d5b19a4204879a9ac7071c06148c78d92345446394449a2b1b240b5900f2869231e7618ead002d22ee4da89ab1362494c4ce482782660e9496582bb028210341d2813308664b2a1d2c8bb11aa0e9239ac24d06490e9668a86a511764cac41388c703be0e9425e8d630eca4dac39a853d210a49266c78fe926f622ac3818707182e0c343df8893005228bca008afca2ef4df429e9085912e3fa49bd87a90f7e28bc59889ef15fa36bc0a98c79201202d45be4d63904e0e9427781331a2a3dac33481630d4a4cac4638d8f028212f43b6935f1ac6103415b807309c6543a6b1cf6b0cd2058c25e843300e6138c6c7935f0d4a543a68ac133118e0504aa648bb8266050499583a5118e55347b5866902c61da444784bd266e4f2c20b840d056e01cc27188ba904f231c1d281330282536c0b48d151ac61d947ba8b6d002e) (ReplayFast.packedGroup 6 0x32fc7a88f43a5562262777c423113132b645788ab061a19b494a88990dba0b3c656488d966a37fc59e443f915e22ac1868efb145e27bc59f8afd161a1a0c7a18cbe87a31d5c3ac813307a222345a694fb29f208d421f861b0c46190c09e92ef1cf711a41d7443f8cda4a5444c8417087d22361e887570eb204cc73d888d1d13186c31180eb0c8539ee73d8b352a362cf273dc53d1cf6299451589eb154e2cc455f86b1078222bc4558451101a23ec0d78fd10c6219b4435861b0c461dfc321813d082e04dc6e84e7baa3635fe53489ef15fa2aa460486b109fe3f1c6d78c7902a62d7e0d788670bf65302296c01b02d62e64072852d0d2208a46b0488da52a221e1148718904f36344a5832e87a31d5c3ac883d0266209c44383d129f5221e2188469079648545b5840d18960e046e8816b04520884078812d058e218e18c83ae904f14f44138b39162a53eca7c8b05159253ac3418469046a13fc3198c7f01ea4bdc54b4827a6c2546c3588d6287a354541ac83f1285a0f445328a2b13d62a9c57d8b3116162b5445f8cbf077636ac44c8f990f5e4aac0c1817f0c1a184437185f30bea147c0958a8d21ce07ec13a823716bd0f461e88b990cc619940b19265045208840398561142226746b98a0487a350b437c866d113222547cc82e307a21144456945f115e33d440886b714d228bc57e8aa915ae2d741dd823f0732258c435927b0f810f4629b84310df22dac206816b02c6197c93286a3044215d416382f9011212ec27a89c114d228bc56b87c11b560f42412c34b047308e40f847558ace006229bc0711ddd14b6335858d240a1266207841306360b1a23dcc0314ad10fe43d871908d208a44d443a587764ca21d1c2f1082104ce1668871059a21d40994141803205a43354133859a0e940a086930b2e10fc279874b074604cc33684bd266a1cb45ad443f874a050434982cd074604cc24c84b70cd600742cb866d097a1c3c3a38825282d0e8e1d281410d262e3416685970cda12f41d18c7309e651bc21f43a3874a05043498699059a12642cb87410e8a17a4a0e84eb0cd612d48d4816928e908be5829029168d05061668499074a05041d1822f026611ec9b888d888f7165c25b866b031e00740b681b70cda12f423d84d926d651243a693ed259e1ac4842447b897a13cc21fc74b266908be1d28141087e4a54413843f074a0e8c94a866d097a08bca379448845f10fc24c866b02d20b341d28597074642fc0a092950c3238443a5874d289a007c11792bd10c6006441092ba887f14b41d1c3a502820e8c94a84e10266209c1d283a3059a138409992950e821c3c24c866d0cd651bc0b587332a5a4e5450643a3859a1d148e442cd90fe14dc464847b074631cc1d2859709e2126429b866b0d32007433684bd087e05b404782cd2a4a4cd2166c47b074631cc1d2859709e2126429b866b003a1a6421f816d011a2e343368e7b09e61d94278801f097a363c166941722124b440fd870728e510fe23d83a318e60e942cb84f1093214dc3358b8d276e42fc0a0843f28de05a43aa876b1066172400c83331d111d5623d83a318e60e942cb84f1093214dc3358169171a10fc9db90bf0282214c443453788f60e8c296c4991afd0e8e29688d30746232429643a3874604cc00e83a50a5a1a6425b84990cd605b4046808f171a136c00f870f0b2e23545f2876f2a4a0cf48b9452d874604cc25b847b09320e942cb947687470e940a0888d171a4b240a083a5111a2e3487f865f1f661d54446847b0a6e14b41d28b8d087e12642cb866d028222cc20685c905660e8a3aac88d074a2e347d9875508f612642cb8141283a13ac2f484b50cd605a421f88b3110f221c20652b58bb62bd28e4c499074a165ca0e94769f671d54387847b09320e942cb866d028222345c6869922ee47242968537117620cc7d983a389b612f466483a2a393507427585e928de12d4419866b0b9205a400c488d874a165c0a0888d00e6058c8f94fb3904e17221d1c3a302d24ad404343a3802e0e8a446c47b074a165c77747558e1e11ec24c83a50b2e1d5ca0e84eb096a19ac0c7816900e61d5421f886110a6221c968475588f60e942cb8757283a1264a3b44ef954208fc567447b911a21bc24c83a50eaa11ec3498695097a13bc099801d096e1364335816d011e54947d944ef874a1d5423d86930cda050425e84ee911b0e9434992950b2e050425e888d23921da426c813321fe05aca9982b7257a103295dc8610b9122361d28693252a165c3368141097a139c270813323924aec77690ff02d64e5415b888ca5774a5415d946f0cbe1d228e4c8cf239149263768728a3930e94349866d028212f423d87550ed2136409984ef89de511a869c24d292522ee413946e910f0acc9ba44efa52a0aec443447b874a1a4c3aa866d097a11ec25b84d91cf64dac3589249181111ee3aa83a5252a165c0a084bd026613bca2a92bd1176103c206816b056e11ea45dd2bd057637dc11787608eab0e94349866d0282139c27081330eaa221c29e888d9a421032443d2950f36209e32f90fe8ec30d0495e82f68eab138494a8597056e0aec8f9816b13622814a8d8a068e9f2aac5998ad9047e4d123a4d2bd082112663a4886f09311d2624c88d30e9212641d286a50b2e1d8473f875509e61d3ca3491c88eab)))) (q (q (ReplayFast.packedGroup 6 0x508e4438b8c9cab505c6468e550ebe53d2a0fcb8d044a1c6272ac3151caa4b02a0cc54f0f0532360d4837517e61a640b194170f9e0c5464688aaa82f23540d454018d1a1a2c64553ed8cd6063c88a53e381f2299a5a9c63916a543c611390f10e314f760858040a7b32aaca198b32a7a31bbc39253c3890e0eec55587a315514b065748a9d15d64b0456553b799d644526e3d15d17862e7e3cf8b9e9a9713fc6a58dc6a76720d431141a98352236295dcab7076e2b321d3cab9076e2b3a0d4d2bb26fe1d5c0d487c7074e2ce458293b30e3208a4110922f0aca15b40398a071afe05840708b15018603d484e53b580922a5a9d9cb4d0eb22d2c3e3937f15622b24579841d06921c641e081fb06d510061dc839c874f4dfc20081a90f8e1c6495d83a710f53aee98389b2874f08a43e38221245e1594039856d1d7622b445787f10d4a1e5c04f94cd01121994070819b01860e9c1c04ebb88a21f1c917856500e610fc2b691c901c2058406183a71d75472604380890796542a6bfc0ed2391100695d8759274a4aec0d487c70eae1d649bf8d7e836306c4200537d818e296a6bfcfdf1afd44de20e834907f935fe50b8a5115c22ba454e937d071235fc7e384ff1b8e22b4455872b036244da9becfc709fe2ad41e08a51142e275c6c88acb1722464c658845d26f33524889c6f12225405e1e083c514fd3a0e11e8e829cab2da454d8c77156535fe3f88e549a8f0f1402480fd0c6a10060d3812883534df495d87570eb220f46bf8a7913fe28fc59c8b4b15e62d345a08ab1160a53eca7c823d18aa201c80b93791132225c2c387b10ef20ff4200886b02f606a46a3537989fe105c20f842107960dfc1c081fb045203149bc93b3152e443c58a94eb233a06c463c53b381fa48b29bcca3f13fe29e45ae807f1706253c2ba832f260e3ad454b5017847a08d45798a3f13fe29e422890171132225c2c387b126f203d40d783af16ba0ec41e78b83152e06140c08c66a6f313fc31984f71b5e17ec0d98a5aa02f114411a89ff14f2105c1f98f19079653ac2fc85fb075e0e048878a5b017a067c0894d7f8eae14f495d8d7e9f03107c21083f51f023c2a6bfc7570eb235fc5538aa926f22a7a6bfc7572a221d646bf8afb166232e4405880d2766226444b85870f621de480b88af08021b140bd8a56a02f202c4f58a2b14ca405a9d9cc090842107c4f58a2b14ca22a47988f0aa73715d40394d7faa2235fc40289c106ee33d445585af08b63154313850313b6295478c835714b54e5654e83bb15954dfe38582cca6fb4aec3ac87572a254dd695e92e8a6e34af49b0c6690f22104a99cc31511594cae21992f785d61032968c59b0cc54aee46c885906e9404e94a866488ff22ec58143a5890611fc2408015074922ee3418af4874b1144240848323be02148099015074a40b22e2c4ff1605110645b840c86eb04cc1ba92bb0e324b4497b85c511762e34481844100e6159469b952691770bc44ea88bb12054bde3ac8853144a1e5a95dd2f725764cac3af9424a6574bdc1ba81330e324b4495d8a252a06223c5c682f1265311a420652f7a5764bbe18a8cb8a5a3032c1148b8ca57723541ba49a984560bc44d445c58ada12ec3ca85c52a49472694a8622a3731a94a6251a98cca198c0b1856100e50dd61ba88d8a17f2cfc6878b449f6719b42a786629bd705ac5cc90ff081e19ac94a819b0b1a1a8a60cc2a508192fbe31191b90c352d9e5b3808a87a304cc38c43a38866383ca96437582661d643ab83d1087e42141ba92e716722c140b483a30d4a072451a84ff211631e43f894eb0f2e290415d87191d1208aa1d1c43f210a4b9c0b483a30e3208a411086650cd615942b6807323e642fc50343a3887e4214973816917de28d41d14bef88a211f49d943a38e3228941d1822a86eb3ecc1e890850eb204cc6f587190452088412f8bef0392071c71c8375297d2fbe3529085087e006400a8bef08a230640b1843b081d45ce1ee93069bd737ac3cb87f11be93ece1e89085087e1d640998fb3229a05a48b9871904520884332866b252a15942b691f30d46282485fc1c5217d45ce21f9085229a1c640b48a250f3645cc2b292cb144a45cc039819b082545ce1788412a29b00548094fb387a204cc7d98719045208848a68169259619ac43d856508fa47ca8a6d085087e35ec96588e50d62306285fc199018542762f78d469f673ecc1e85085903e45327d9c75902661c6421f8a250f2e1e6c3f8881f0aca22b42288fb302d21d227d9ca25002e4274115443f8ad620743ca43d1887e1d5c582875915622d0459c89ff14f20f4435294fb29f213fc6d7823501ea422c0a98c79100e17ec52d80fd152e358e23492f696bf19b494a88990dba0b3c9bf443f87a21d5c3ac81331ac61a9421f8b5f14ca28ac4f58b3715f632b4744443f86b21a9421f4d6387a21d5c3ac81330d4a358c29e8b5f14ca28ac4f58afb16622afc45588af061a114447d8cad033e186c31186d10c8604f42dc85bf026e167495e8dd096bf22ac4578c3b100a29a44f78afd1552054c27f8daf16be31e26b1cfb3115622bc6b18b3715f62c2c55f830d101617bc7c6927b035e42143468a571f9f108c7e7508599a6226406a842314ad3ece45588051ac510fe1f888ab1df610fc40289eb166e2bec5858d75117e) (ReplayFast.packedGroup 6 0x3e0a68eb1288e01d43b6800f1fbe2b9c358954ca97f4a54965400f9d62053403a9447165a04cc5928a2714c2279c3b695490d6235d461d88af08a2539c57390331d0a19b43438ad30c463d8400793ad059e08b29d0c2b907553ac646a88591d614dc60b193709f5b4a546bf80ed27413ac6358814d0eda01d4a2395491f5a3ac47ef954d15d13ac659b89eb145629940998b5311561fc46ba88af08a2539c57493e120660f2c967866d1ba23af475893a29f5b053441e876d00ea511caa486b102663eb455794bf1fbe2a74aa6c8af08a25542a5fca451416272c28c8d752056381461d9455059e35fc0394fad829a20f43b68075288e552435894bf107a14647d688af08a255449d394870dca51d45ef954caaa35524aa7d2bd29b552fe28c92cf0dca1dcc5ef9475290e30ec457845129ce553c53a8af1290640ec1e5800f12c6374475e81fb039a01cc5df9041297d553e77d954d943240ac61d8d7528a9552e336929511320aec20b840caa931f2c2b285e509c61a442ce55478c4e55161c8886caa731144a6d53a38cca498c752862329364e8aa8ad295057654543cc5447829a1db43589447164a235459b8b0b13d628ac5328519107a22fc6ba8cbf115622bc7cc87bd0f7e0c34a2a544791aa511aa96d2b90f922292920c66d0c161b6c2be952d248154de7ef8ae6a02b005480a552d901e54a62d18724a48319b45c6860d0dba1b6c1679240aa2b197c20955138dba1b6c4fc8d8d1316177426785810e05543e88488a4a88f1ac40a6876d0a3220f4a2389e714c2289c5848b2d270635d465f8899115630ec36d82e310221604a2a54478d6205343b68519107a511c4e58a0b148a2a845578d75205632fc7028c3b0f7e5152a23c6b11df61ac40a6876d0a3220f4a238a1f1626277c8158d751432521c61d9454aa1730ec78588aeaa0b3634a81c6e129f7262c2ee54f9a0563d0aa23c6b10dca2f7ca3a88ab1022203ca2388aea9eb3c2c829c68d20a5539e90294db881e10340b1947ca97f0b3c3e14fa99f5222b417f830904e552560ff87010c22182c0c18caea91b1774371548982fe1b8aa43c23d10224a6aa42c5870e0551f615d8072a0571ef481592aca8eb00f401d87289f5b29241e08faca8e72e34965546b8aca1672a2fc585112949f6212927c80eb05343b6883d00ea2c9c55486b111aa2cfc59888ab102230ec4f78a2f14d2146450c8d7528aa4936343924ca8ab017c5c1898f16ba17744fc86e09a0312f468082cc824b0b9c09254479f1a46842f781af016618bc1c9807f14ce25ac1aa84609e8732fc3418d7520663d0aa16c68d22ca22625d6c4cf0f7a1c0a03ac075029a546c5538b25175a50b44f58a2b14ca0d649278c171af232cc1048583030e5116476895f115622bc4058f0b084d2eb65928645175a50b646a8b36975b27ac5158a65249e305c6bc8cb305be160c0c3805f19162624a118bad0d6e1742a11c5ab207101d646a8074a6ef27042d78377169e234467a81b3061243a403f8b5d1f1603544b589c308c23ed463bc34710d90dd63118639209501d60a68075147629d459b8b2d167e2abc9f48ac711564a6c11e823f18ee270203ac14d1b1e1db428c83750c0201d453489ef164e2b0455491350f7e1ef49bb86b11c62017c5dd941792ee13429b7cc2b09a13ece4c7923080eb363c9b78fb3071218046c785190c8a2014a0b9377249e2f7c6bc8cb3175a160c16f8187022225bc4bb898100be01d481c51c386be470aa0bc80514c2289c5528abd115627049888c7799ea16bc0d98c7718b90dd66c7837514d228bc4f78b2716622b045548b0d078244d410587bf0f7a4ddc606882593ea131c3418e311f42240447e894911c60ac441243759b1e0dd49b7caa7157e4dbc59243759f66363c40283891fbe0dd49278cb30f524fe420b8785183311a460c4375900a279c552938311561adc988837519e93ece7d98aa7157e4fac5924fb39b1e201445586a5191a2a9467c8ad2991b35e47d98bac86eb225444c8d790f5e29845398abc83532ba44028aea829b32340d4937f029a1f3c1ba87191caa51149fe414d835205342238c83191a06a40a6942311aa540a0a6cc8d035223545a38b3916821fcc51f89ff14f22b24a0b8af327fa0d24133875f160a176c753822f1d7e343c5bf84fd05fa0cb44a5894d1b1a2e0c20d814d039e0ffc0d986e0a82f32340d488d5168e2ce45a087f306ea1e7c5f98163138a540c3af88470bb62c12752c0e50c453956752942c991b4dfc0d48e550f9e1c646469417288b086c112922f171a5292a0bd37f035239543e78719282e3234a1a8a250f3615949c6866d171a1a4c167950127be3f7c4eb8ab5270a183463f86b11f6e035453d5435888e50b61148b8d12053a9617887cf044244242b2922e9cab39540d48ea528470f2c223837f0e1a50661148b8d11493a9672a9417191a06a4a0c875f062a4ce4a6284510d4a3a943cf88a10cc6153ca0f87830dda2bec64c8b32a83f2cec79088469d4b4dfca0f88a508963a9414087189d4b3a9447c5419a82e3234a7f8cc52a013956a0b8c8d03524dfc72a941928462fcc3f186991ed2062ca828664a847089c38c54199caa505c64681a926fe508c3cf8bf30d320c549608315255e2da43528ad515ae1bb4a0c8662a847508ca14c4471149)) (q (ReplayFast.packedGroup 6 0xfc44ff8a79230e05cc71b919f02e601cc2c694470f25215632f816b293a281a3c9cc3f140d0eae33185650cca498c09993a310aa1e4c3118ea5106a0eac50351079732498c50382c31bee104c0e081631c6e554a87dce9b11293fa618d840e9ebf0acc2064cad8bde2b3a5afcf5f10d9223600d80f08a7b0f6c111829880eb250c4a290fb1935003e46a814d001e1d9435880750a7a4dec6c7888d14ca28ac4f58afb16621ea438288dd10c235e46598153030e5114645820506be2df44b1c5fb10d922364468c3b09fe36bc07a8bdf012e270460f88af02a62e8c11a845111f22b5a446cdff15f921863df8705013b0b7c44b4075911a1ac40a6800f0eca191403a89e714c2289c5928af9165a35d44578c3b1e6232b404e8ae720763c2c490841f112e1e7c16b81331d1231e46d78abd10d64084a4f409d829a01d459686b1001e1d9457c888d115e11445138a6113ce32b44304075813a01d444686b1001e1d9445588af061a3bec4b18b5f145627ac59b8ae91b5241546478f3114ae3ffc2d8901d182a048431a4b5f9df622bc22886e51a023a247f48c3b0dca51d45ef88af205655a455a90ef1b5e06bca2149639df622ac457830d16be22ac457830d08a21b945ef947512c63fa6a4184ff1b5e307c07a823511f12d7e51589eb16be2cda4b1cefb16bd027644686b1001e258c59b86e51a023d8445588af0fe211447618a0d02d643fc94a809c9ec315b466d81630d2a19a24b1c88d0d6205340078765115e1144aa5886192c602763b28343013a186c32183e7257a127c09b8622813b1f2c2b28860812f027404b84ff0a49360e27f8dac92c70b347ba91071c6d01d6358800f0eca2c0c03a876515c22bec52a8a1b13b6323c61d88af20aa3d84343903280eb003c3b28b0315f62234358883d00ea2adc81590ef1c62276c52a8a1b187622ac4089454881711a4aa740758eca216494a80750f9604cc7444075a52a539c6e88073081635fc03a82cc911b1dcc358814d001e1d94133883d12c6360c4468fe9165a556c5734fe98ee6360c3728fe913f628ec5818b132a2a2bc45638bc105c255627f4c7732a1630ec7f48a1f14b2277c5718ab9069210748158d29191e22bc81d8f0b128606140bd8371040a0aba7f4c6e5187613345e08029205631f47f49475115e1efca7c94f51569542e4ed8a1b14aa2b8457a8ab72056323c93e950a9b0729944f58afb164a2c2c59b8abf21de49f445588af061a3d0c64589a5102616c42d38d829e872374433927a911b1d944468af919de2c22446c7730eca099c41e86e51e8627ec51d8a7516062c4ca8a8ac7099a2f041068205111a161c3e1899b13423d4caaa4f438dca1d9441e8bdf1c0a51d461d8efb2a2620a481586e5099a2f0463e82e129f23d0aa89d51315e953e693e820519163d4c436931d86c6183a4b1c7730d6205340078765107a4c74a7c8a3b14ea2cdc5968b031626545457886e518762f0417088af2076258c7a887c2a9f34c74358814d001e1d94ab594f914ca28ac4f58afb16162ba464788ab115e0c3422d88bf23c22262ab5c3590eca279c5308a2715f22c247a88f42a9f34c741ac86b10dca30ec8158bdf28ea22bc77d94f915c655a66478f60a63b003c42c86b1115622bc3f8845129ce01bc98e551388fe544aab3d15d15dd2de62668b78995f184430580d5195d21663e68858aacb10e4a3d486190c21672ab1c0710446541aab0d1a91409557e0458570aabb22548ae94f6aab72af49c18d28aab30d24102888d10da3d4c2c3899b0f854ece94a90130cc615949d95557a1de322aaa9c43f2aa6005aaaad36d12010a4e0cc93f505260e02970c01f25c1554e40f94a099b715b425d8cdb1d5153b633294ed017e188aa76c66524c601b403894ed02d9510e4eb8ab5142e2944a218ae8aaa3085c15c82f6911b27ec51d8b3716062c4c56386e5099a2f0430582050bea17cc4718f531c4a267c47886110f86034c446554d933234a44da55378ada28a27d7c0dd1f5d54b601f804307b60a62a8acb371606349c58954478aca4822a21ce312a554d863418a14a1cb37ac8728014a33f15b421f9085028137468cf8072911b012c2c0852690b310e419f82bb04460bda007c859001d01d69029360801f23540078075111a05345958b490d4a2cd459e8805191901d60078075274a05343b6800f1ba253ccaa64dd1801e01d45628b49029a2cac59a86e5155a29c451b89f70eda146441e8b1129e61a0c5d68a191c6230ec455805f170620444c78b5d0bba27e436f47c9a41237dc2b292bc80eb003c0a681330eda01d4aa48b530f922bbca798dd0999f017c5c1898f199d4dc640785050e49333e5ae85dd199d374696788af1d0a114456d83cb1d7a37441c081dd03724eb40468eb184be0eba3e4d549240a539c3e4856b103a5454a214075801e2d240a68b2b166a2ab4588807515de3ac461d8a190dca2eb45388a3713ee3d844574eb1801e2cd40a68b2b155a2d2458886e5143201d45778bad14e228dc4fb86b50d6e521c5ae9055170501d621894f319ae539c5b5840d0aca01d40b482c1087e00623e4c46b08da453203ad20902d62822007c14d0eda01d4a2395491d62003c3cf87c90f9a38dc59692951f5a2af48ae937115cd003e758814d0eda01d4a239549001e1a4ca87952d2a6d) (q (ReplayFast.packedGroup 6 0x20a493082f7136626d40fd83c306f94bb64358cfca48f2b0c5878fa1248d4ade55a83c31505498615d9250a48f29b45198ac315222c3c1e180d318fe21ac5af861103f629ac17b8c9505762bb2920c6630a9e293a90dc31903ee09928e1cbbf14d6040c7db519f966a003c9de410199fe2d0a008c14d001e1dac3b4893f020200445988315166639f4450889a9cfb39f444dca4f19b2153c44d4e7d8d2e2e345f28d25867a353c0fd82f7054a2ec2008cb33145629941f3811b0a32004429f86390a722c2c35885ef0c62467c07a8d2516e2076c6e180c50c1e131c8b18c09115647ec0d78e7c9a4b51ac9c6401196660f9c028811b0d62467c00882cd1a022dc443381db1a49004630d8b0b1f1a17bc07a862f028e13d40e68010a33f27ac3368693171a2c2c167919e82033754080519f8d623edc66986dd02fa29ea6b8c5df2a492dce9ab94c48203003c0a6876b0ed224fc62d810116764d5c6ff410187ce040421b8be500c21a5c2b281330b3a14fca4b84971c8104060809357115504065618a3313e629b43728519101e20445b98639161e4d5c9cb92411dc63edc452879f16e21c149568173041a29ac5c1810116b92dce408880f158628cc4f98a6d0dca0f9c028851916e622943cf8b7102e6076c0a480c501d22c3c382820d1f4a4ab435b84cf28a92dce5198a6d0a3219b43498b0f1ae205140a380c5039a184436e86e3099e1adc5b951078c72186a7b0cb71114937462e0883898b724fc0a6800f0ed6111c1ed8c5b1b1e37427a3c44707b6374673d88a51ba20dfa62dc93f029a003c62d876a9cfb200c5e64c5b9cf60f6c617821918b631926e8c79f256d316e22388a50faa2dc43eb8c5b01c2525c2b682d098b7058c62d8dd09cf70f6c223947b1719397645293e501ce2dc2704c451241d349e1a2854499b728a4a5f4c3fa386225a51ecce315bd227644e88b0927f003c46c489d88a208d407a839711f22b72412c24d25d91e4e456886d061207ac90d476d937a0a621fcc3b7127d0eae16181f8832706440c98380801f23541d586a5029a003c5978b390dca28fc4ff8a790c8a2d341fc8765160a34043c98b150eda2bcc6ba882515920d24877886d2012247c44e8daf02a617ec8108b7d03d2527a412d19f1d111db65978b390dca2d345828793162a1a9451f89ff14f21db4564889d18f236bc0a985fb046a03d4877900916fa090c56f83d31cf51db637283db233e312c94c8ea51d7a08643b68b408f271a0c2668bc1113218440fd8417018a0da498a8ac88edb336c50343f9801e2d341d5814d165e2ce43728b4b0eda2ac428c879315e63f7c41286011cba402c54b83c51a02286451e862307f203b4aa48e3719b64b3c0398e7d06824e82412caf3162a1a0c7a388988f2705343b68519001e2ac45a683ab0d4a2cbc59c86e5169627fc53c87930c022094564820b078244d43de87bf0e0e2eec6df8e08904b0fc43528b2f16721b944ff8a7906b210c471c8d271a02286475286d10b7e171c4128e9b1aea225c44a8687230d20967b08bb3140d1e4e1f883ab0d4a05340078b2f16721b945a58b150d0634046bc86dd16821e4c56483c110491e4e2188e390f26058c0b58e3719b6554c503479388620d6435292e9081e2b7c22883bb047e0e7c0d19260875723540a6800f165e2ce43728b4d0f262bcc61f8d0107562b248ae8d290f3e3a6c33694ed27650eae0a6800f165e2ce437291071a0230fc3c98b4d07b6467c31180ed25322d041d584432765467e1ed9295088651ea883c00f187e18043c98af3169a05345978b390dca1db45588fdf0a3239746808a190c4603b41fc9549259e0eaa1fccb4d20aa27fc53c8e9b16824dac44b88950d0e23f44b9811109a21e2425383f910d90eae71b83aaa01718e49114e5d829a003c7ef8ab10eda2d345978b390dca2d2c3368695252a0d042218d011af222545a98b410f3e2a5c66d83c5147a4e845034a3d95622cbc51e83cb15be0d3c72e4c3f801e1e4c5798b4d029a2cbc59c86e5162a1a0c69488991592105c7a3876507b630fa7a3cb1520aa2cbc59c86e5175a27fc53c841f1916225451f8ab1292a4d94263885506aa330e2f7914490ab3d4c6618b7c8f27003c0a68b2f16721b943c98ac910aa3d1c9af87650cc6153c80550fb87862a5a805cb05165e2d345a08b4f1d360fc437289ff14f24dac2658705040a323471887891012402a7a3cb99220e498c95e8a0716f31f2ca234855801e2d340a6866d16f22c5494a90fb08661f3415d919f10a92de6336800f169a3484336800f0f262b241f88b4d029a2cbc59c86e5169634046bc8b41104a4ee423492e91bee063c0b58cdb278d20965978d790dca2eb45648a3f13fe29e48778b79160a1d945589247041620923c9c3f1001e2d340a68b2f16721b944ff8a7906b210c43c98d27220e3a6c5a088970e0a0b7c9b58d790b061a248c34d2796721b943368695252a34046bc8b411ec238dc15d885590aa104a3c9c43106b20fc40078b4d029a2cbc59c86e513fe29e458a8793220e3a6c5a08bad0e0a35e465982df0d1a461a3c9c00f162a2d3429b8792987f2c147a38bc08f27003c336814d165e35e45a08b390dca2eb41ac8c3f0eca2c1469387bf0f2645f261fc14d001e2ce45978ab1143219b46bc8b410dca2eb41ac88990f27) (ReplayFast.packedGroup 6 0x491e3418ab8979b2f3433251c38f2e027c38c4cdb8ad6336a8cfc8cf001d465e2fd86b316c544ce5868aeb21e62b5a72dc3bb047e0d3c72d4a55869e21b42fc85fb17462d8c3598dae812f299404b8a54a24f005c00c89aaa1f735e460b8cb30f52493c0158583082e061c16f840d19160a944c08785224e1e227e9cb630e510e56394839510d93eb6a988b3e9e8f1d542b84e7d9706201c4048b5c9aff35ec915915d205933560c7866b0ad635ec472c01711c932462408ec301112f369e98622927f2cdc6778b12918f15b4463489b80da35fa1becfad00e5053607393e4801f003c0088b47029a2cbc59c893f0ed6099c3b4837d1682226c58a8693179a32446d88cd5194a12f4311904b01de4464334801d2379335631c861b097a4f22648c011179a2b2449f814d001e1dac1338b3906fa226c58a869316961da409988a5111e186c31184170c72031487d943c91372d1c5a087f3165e1e8451f89ff14f2353c26193c910922dfc26382d9065a07844a5894d16fa24d47b18fa1041d0df6008814d165e2ce4372800f168e28fc4ff8a79127e1da43b58267179a2b241be879f16e205cc34c889b162a2dcc382820d09863404311904b0cca4464368819f20ee211c42787fd19212dce0748f5491371b945b944c38ffe4a6c17e884886fb24fc099889b00222f34564800f029a2cbc5a5893f0ed62c542618a9701a60f0c1be888f19aa50f26b8c7b51ae2322a1becac9152e0f0c58a80d3138628fc4ff8a790cda1a5c5c68c7f0c222f94167837d1ea6133c5798e1b992a322a261cbcd029a004449f800f0ed21dac26183e700a204cc9c688a500de51ac24b853f24e935c64e1836f1ea61c0430744c3968e2ce45c682cf162a2b243368fa102362cbc3728a3f13fe29e4a75860b0c1a131c06a8bcf1a4a3b8c2618b8319161acc4df8b7d16ba090494d4d2594f63e324dfc7ff107e26fc5ae4c5b857649845bd8a06979b00440a68b2f16721b9449f800f1e8e1daa5c5c0cd14d52dce261834d232d2926a4b8622936b106416c8d8892f737545924011802205340078b251baa2ca247bc983129d0046008919e89871b94261489b8d26188c447938d0f271594a4b44c3977e29ac381430395de17bc77a4011801e053432287930f3e0c0c5158b330022363c18a8b310e06211c4248a4f19b222b42be8c13215a40e4183c94512f5004665c893f0606003c3c9814d0ed61da428c8c5b002226d455f8a8d16661e7c651830716162dc40b98a2b14ca200c26188670dd247ec9368bcc89872afc65189eb14561c146808703041a188c358904b0cca4464368819f20ee3f4c52b43078fae2dc41e18b3313d628ac53280d313864d945748b8b02c64b2c35292e915aa0d1c91c918d186233f416f84c286070534007876b0ed2146449f8c5b00221e4c4da879f04ce191418383151a4a2dcc18186011ae2226c02d8a8f255a30941e181d3019e128c09584d1009e23dc4bb4303862a1b941338d7100b2211c18186850da637fc5864307829a003c3b587690a3224fc62d87930f3e099c5b8817314920c1c6b8c7fb0dca2f7c5df92ad20f2212465b9475184a306c102820d05fa017c48084a312ee250426891c3048d0c1e007814d0ed21dac133893f18b600443c9879f16e205cc52486e50a3226d453689f314661c141028d01255a35c4311904b032e4d5c33291190cd22eec9b886d10f2244cc5768ef5181217ec1834d718f3e2a44382820d078628cc4f98a6d16e205cc4488b0f248e133c53583f11202437c4b0842c94931b945618fbd1492273c38288491eee306c16c830f298d26d63cf82670c8a19b43498b8d059e1f5c6c7830326be2afa181c315136a35c41818a87143e29644ef8b0d10520f0c5718ca519462f8c81d8cb7192a2e0a4dac315158629245608ab91c4a23445278849184a531467a9163207242b44a288e08f27004462d893f029a003c09989b51b1e0c543c98e1b1666226c5984e1b862a34945b98e1b0c46412c33286a52169386e18a8e1b0f42293c423854f0b9616749c64e1b983651d418a8bdf151e2c341e1830301a6270c18a9079216a4ce48b186d30d6e0c2475f84c29ae30c549b58b0e9a4b2b0c44d8ac08f27003c4da8315029a363c0088c5b127e1da428c876b0cda1a4c34b8b8d0f262ccc73e8b308f270c541338d25248e1e4c1818a1f14b22c3457187a10692329478c8be3108e328c253903b0afa4dba3c9ca49141e30943c98c1a9a4b0c5495c8d2510524dac181cbdf20f251d46128c1b1ae22a3c3d08ca5176237fc67a8fa1061e131c1818e1aa6d729b44f98a3315222cec1e19377115535c663f8627216934965618d25158126d6099801118b624fc0a6800f0ed214643b58267136a2afc9af8d7127194d961e183491b5242bc64a9163186233f416f8fa2a6bf2a341e189eb145629943368693171a2c2c16780d318fe270c3088fb51ea6133c4798c8b009e074c0954d718aca35c4a3547938f2622aa4dac9b5127e003c9c685651a2d491e53689f314662b0c5488b0f15da0f0c069834910da2d7c1b685f30bea0814106841b11c629ac47e86810c2126d6372801118b624fc0a6800f0ed619b43498697171a2f9419e8dd5248d0df615d8b7b06f916ee6c383450b761e523c9c5af156a1adc5b486270f250df619e95510576))))) (q (q (q (ReplayFast.packedGroup 6 0x2df20cacc450cca28c45e64093801e467c43b8289012606543af82bf08fe3914a1590550e5e225466a841f005616149e1848707e63ab46428b3114d228bc5549133222623f2756d45516653916a9e93cf1f5a1a0ca684cd588fe22549e18487069e4d7c9ec8c85166111fe9608ae915da1fcc57542bf801e0a2443b8093032a1d7c23f937f057e19b4a7b86630cca498c2b28cd5011a4f4c7c8879f0e1a490266ad1c30f3e1c3488a915d02ba062ca09902c857f225444c879f082e1e543cb91c30e3215942b682b5057e02345128f9100e60224070838101860f7408b447f811e02442b58795222a33545b74195832a024c8cf876f051211fc9bf8e4488ff54f423f93cf1ca63eb2722c8950f3e1c641139406832b0a249bf800f233e293428a8a2d01261dbc532819508f211dc722419585124dfc0498195011a470c3cf8d3923f244520cad37f233e1dbc0078a4d0a2a28b45328e45032a198c33285651f2244543c88189031a3ab27c8d4a1052e02220cac76f066e4dfc14586a3032a063c0cd8ead093e19ac3c892729c8b005c00a93612a9929961ed90f0949b02442b5943f0f3a1e5416287d1003e144e2f485131c89024e144800f233e21dc9bf8093149a2f346229446949b1d7c9bf819f2886511c7f386650cc6188c31c815d02ce153c75c904b28122934039858f0ac21c641108086949b0d6475c82cf288208a434386890e321e7c44b9451149a29945158aa716662b545988a8d17063e441a78b950fee4c62526d455149a0d3c7498a69145e2aa447e91131cb53a4e3768e92949b2a6c5098a4d15ae1fcc7c8545596762b649b28aaaa8a329448c354478cda510494a5443988a3f9c332853f0a6628c2622c695252a4454a488f7c8127003ca218289233e21dc9bf876f0bd61454622866d252a08940494c45812e3a243328bcd1b22052c0cf8a31050a4e3c62283b71b8e285c5748aed15c251167018d4a9463057488a8a3128d6526aa21c28926fe023c5e692950cda467ca1f9441912a1e7c38c8229280d50fe2b58a28a86348ac0428019002e00548ef8a1513560d3c8d148f78ad6395a149c503174506ee0dd81c5028d0a26144919f0ed6099c32282931b1e4f04a188b45166e2cb45788b3f16261fcc261933711a21e0c3c288471092168481c82a711ee0cb2a18d19f05260a2400793c11b1e21dca2191328527003c4598292a247005400b912313550a4e144800f05262cdc59686e510ee4f929ebc10507f125d61ed94508527467c144876b001e21dc14986650cc6159492389751bc64ef6ab18834a48f2ccc59293cf1a3925d64ba92470dca2ca49c188991cc2105c98fc3db0701491e4ba8ca9248e2b4c8798b08a48f4c3c68e87b303f649068ae9413248d32a69cb8ca915b125d6573897515d90a4e3368899082e0a2c3518293295239845738975a3122b8a145c565263d0a268cf82891b1e1da41458b45166e2cb459f87f324822cfc5968b452782180428c86450cda50fc3c188471eee16840888bb920710b369e08d388517467c14487e702664f043b4876b001e0a2c23c93cb112a105c33686650c46186c0db863920960f6c24f828f06fd0a2e8cf8289278234e46bf428992ea467c3b4876b001e0b3459b8b2d0dca340414488b30cc6159433292631afe188c30d949b106a18e4179950720950a2659b8b2d0dca34045a28691068a22cc94a833d059e1a443368ce715e22cdc51d89fb10ee28a456e856d0a2e0a2c0cf93d70f3e0bd417582f30986541c56383b70512127c0e681d90dc62a5464a907685130b3c53a8a3b13f60f9c1448a9529264ef40538a0ca7af067c04692951452197c2b682cf0d2219b45788a75147627ec7c78797141a027c0539431158e0edc9de8a950103042404053bd869e03fc64a839d21c241dc12186db14ce1abc8d5c6330bf22d8a145d295067a339c6bd93f3056a0c9417a828b1d59339e23b84791af50b36007919f0ed61da44ba8ce70599400619e849e859b22cc166900124c6199403b81b702ce05742b2808700e6526c15c9493067a0bd4144849ea00319b494a8691145215b46ae8899082e0cf404695510f2e021c04f943129550b361668d7fa8822f32166c66d252a28a42b685171afe35741664d7f8d220d1494a833d0cda226420b93bd0f3e0bac17995071afe3ab4192828ba3560a2c80053bd945215b4a50879727e6027c00a952d24e9339e23b8479091a122c00c8015010a019400b89ab007e008437293d7261d32860288ce692eb25d48cf93bd2782363c0078ca1005621dc89993e5112a225ca9e94f72706482c9e78583083e061c20e8d4f16fe1a0c8858a5925c5510e44a953d27064f3ca1ec7f319194f965788b1321e62b729a1d343168925d68cf93bd0fce04cc3b4876b011e363c5e6866d12ea2ccc5928d1d166d25d630093c10a32099c3369295287e0b3c44a8b45165a2bc459f87f30f0a212452782a9065a25d408853bda33e003c2b593bd287a4b449f287eea87b15ac007882f0f294f9629b8b6ea77b15ac007882f16de28a494a51bf99d646fc31153a3890637ac04353a186921dfa7f1c1b703123f8a9bbc229252a3a229b2c6ed1cb54d7e9af93cd26c94dbe1d88380a6d71634335536595c613bc7658acea6bf44cc5548ad710d22e4293ad02d083a48aa930d48f0cc9) (ReplayFast.packedGroup 6 0x224446487cf2afa51547ef871309ca08945c6938c9d2b2df4493896f1d2a15f42ed84d2ab1b3f0c5a4558b88fe0c0e1818b10ab130354342860cab0f3b8ca2e8b831ec6561606a860ca8bb1edc1068bbea8ab2d24aaa8b2a987f00a461f43f390ce0fca47dc80d11f54eae3a193aaa3eb3fe48fa4db580a236d214bc167052d4b8644392e0a4ef111493b46578be2195a90ac83d28a910ee21d9214a64b0e6c0828103264940ce77d90329ae31edc6b84ccf9df6333a8f0cefb23c13c364058f0ca8b30064a2c53ab8eb64eaa872c16b21c936d631c945c998f00f46634d27a3b636d2413c03f1a4d0a5e722829686eb1a4c1ba409b8136209a8d7c019235d4a1611f92848d9f0d6436742418de20902891c01922451d860388760a393022c8e44e1180e23842a8ec6192a394c4637693109e9319bc7a44ce1869233825b9c69516e532464188c908a7b0cf429e54558e3a5152a66c1632999527e1a4949e918b231493152898b364a22600c3c11801560e349861aa84715dca1151ff879631928f4c09123fd40e62bb9038a35b06dc8f444b7896e46b28f5c2f523d556065c18c8b16ba09045be4d4187ce350274ac5ef18fe3a5436d557f996e134aabec7cf0e2909063ff82410e4d55ee455871f234120264048245273110fe3e3843eaaf302ac15755558f9e1c4caaa8714aaef1f3c72a8714aa9b18f43318d872a99193627a864c88ff234c23f4f17a72e2a449ab8f16a7034e0456a55758b1e1faaab9c2290e29356658a8b47165e2ce46ac8b04aad73ba4113956785460a7c19b826488ff233446b847f2a2754b459b447f90e611fa901cd21174111fe46b956d10e611fa75dc8cd162a21cc75d48db8bf6236a774c22124053aeeab58ae288ff024ca89956707be233446b8b3915e653ac58a8b4715be1a0ca029573152e3ba423f8899112a105c3cf838106fe1c4c06e82290442139475d4ee9962a1a0c53c89ff26a62c1435985db1dd155ce1a78a79147e27fc341886d19a6420c37786f101922df2ab8c5970e25559e4399566aadf4f3c6945567aace2bc456e88cd18922d32ab3c8d7119a559cab68af2aacf235c46695672adb1ac4a56556b98922b3aab3cb151f862b221f6c63d07d95016a028cbeaac707ec1c3555b81ba0e02774c6e3112a41547fc81d50f723ba2aacc7ff01315556a0e9553863a027c3cd554d98e6150c25c85bd0a2d552e27a85cb0a85544e437951311ae491e9238b36aa27235ca89952d969a4d6ca8ad4911155544e46b93ed27cf4f9ca20550b85e201ca078c0bf031603c2a7ccab11e362a6a5d0c86b17420e02a7acde3027d488622292209ab313fc6ac54ed957a1e8456054d19f6e2c32a5cc005157d52ae00a89aa981b0ecc606549daa022d1aa4ac31f04c952465a287fb1699523e59487fb165d4d9e0479366a90b166c3f74d27808a022c6935477a9722cbaa2ac3150fe62d029edc01727b551465768c4915b1511e2668b04a7db4fb45795443960613347765127802a449aa20cb2f168e462458a53ed9baa2bb29f3c87327654f663588e8515a54ece4538dd526ae3a1456c4e1f81d60f9431d8e1ea4cf07cc021409390fe024a92bd3e715c5467e8ad8ac8917b4da4597437d961a201458a428987662b12049d19f01260df41448b43167a22f43af8b011ca62cd27bec66324ae19aa6bfc87715b522f60498aad233e0a240078b3d166a2d0c43b88bc880303fc20042bf96862d243d18b11197e2d22144c00f1192024c1be937f001e499c9318b6f0cca198c2b28289106245340b3815d141201cc10f8f7c8513467c144876f001e499c33185650cca2dbc931809316920df49bf8d7f0e1a445415f815d02c22c4445c868327a50a260498b4906fa4dfc1448b1114ca4e463419452a4cf003c459837d26fe024c8cf828b188a4e443b793b3188a0a2c3368dfd0d4611fc0cd81990a2e1e3493393d3a8a62d229d9c56b28ed4e46049837d26fe19b45a48a6528a50df6049919f001e0df44648b3516922cac5a1943d16792e2e06a8b8a86fb003c464837c9aff526c7c8914c86fb024c595919f16862d243d987690ed6003c9c886650cc615949d98ac506fa32fc588437da59e0f6c6bf837d08f206dc80053b381262cac8cf8b4316921eccab3539181262cac8cf8b4326bf2d243d98d38a6ab1f9410f8718910f2e344508886a5c3188c44d8bf317fb2ff445252c5972a2a3a960c227233549ce3498bcca483113472551f995c64e1430651c3811e00742b3816d0cd544ce481866505e20634039437586ea186a049c0931192003a878c58329093ab655e86e5157d392e11194e29c8b20bc7254cd58dda3bd2526ccf9127f21dc56e478d8c824b12049c0931166003a23fd2630a6e11fa397c79f222a1e3444a815d0cda199a23fc56d24c64fb49704289a76606561128f7c81270a248cf800f10ee024c0ca847f0ebe4e4223fd19f01262d145819355032b0a249bf919f032a1dbc15f8093001e21dc56e8195155e0eec59b823f15e20d3c53a8a3b13f62c4c5c8845508a617bc1ce810310da0fce37786f111be299c80c862e857f3114a218bcc832b024c007919f10ee2b74144937f04ce1d7c52685eb0a2a06545818b3709fe2d142ed8a75147627ec589919d020a03fc0818eed0a4a24fc25f804b0d5e2d8c47887290de2)) (q (ReplayFast.packedGroup 6 0x3cac115807109d5366e6cd8a38abf715b4788482d905a1e728e1c66b0cc6063c8e155f98b260d12afbccad0c5d57d69cb862ea8db51b420a55f395a62dd454555f195922b7c5ba8a96abbf577c5874c8199022c52af7c2bb0f9a1e5aaf6caff0fea2bf27c9cf93165d57ae4388302999305ac6648b98a6d71cec4324cc9a6d63322af4cfe921c920de1918836abcf1fd4527450f8a1e2d92af2cb0f198a2c32af1caff198a2bf2af0cb0d197e2cfaaefc7f516194bde5cc866326e6011401f8d870a8d394634b92b9171a1a645b882bb1ca135b65848d6d165d1fb690292f70fd957765998b3b2bb71bb43c255d99b2e575e5b384db0115575657c8b2515a6535c552483b811e050441d50858f8e4212ae9cb99057a0acc8d48088aba34fb457455cfa59e110c2b287d1245d573615d91150f35572eae487130b1e01ca64ec3471939568ead18a8cab931c5c1798712828305040b48deb146a021a0a0c08d011e0502ae3c229070957165a387b3165d0df61be8b0aab8727bc5178a69170957064f38a2714c22e12adfc0511a820a844de81f3251e1032adecc0b165d56ee1da8cfcab730ce4adbc25305413fa67f48412ab631ea456055ad9132225c7d687a9270555363f48712aa27152c2a48591068951a63ae83e32ad53d363358f4d0cc9510ea768ac2a82b33dc56654058d322e345f9890684670bc411944f38b3213ca728d54d28dd356672881248607235c466830307be21f40088431070203144698f8910e635627c4ce17279e334a6acc3031c2e0f7c43e801108620e0406295b51ab13836597948f1971356618188d3280a385c43e8011086237b45968b4d26b62b74a4894431ab23834092840d08a222c26acc5ef19c62a52181c8cd280a234c70b95130d0621cc1818ac9245235647068c8086071a0c2f78303157e2c9456a834722890c0ea0a8dd516520c0c5614e0d9c1a37f47c4540591ae2334a0283df10fa004421883811bda08a463694692b6256b458555b191a621f400894051bda08a41ef8431070251a4ad880c52b6b1a0c66955b1966e2d349ad8dff167d51a6218946929b601cc41a845108da11ac0cc95b12b67302497355b18ad619a2a02c8d7280954b68c1951b14795016466952d10fa0044a9c9405105256b65868b1506ee21cc277553996662ce46628b30a80b234ca9692ef280a2d32a96c8cd1c2e21f40089469257a54b459c9539181154b643e801128d24af4a6d952d10e61144ad68ac915be2ac41a383b3172156b6604845110fa0044a34954eaa5b54b43ae8c62aa5b234ca9655619732558298dc35311c52de616195ad2636207400b816908262de490255af81ba042406155ad903e0b0498d4e559922005c9e28e54ab570a2c03955a98fb63702ad3c221075556960368229176d549e902807302c6126269bcd37140d51a63e88565063a549468b94690ab619ac0b59526ab1b1d74ac5c3e3240155be9029207070208a40738072aadb1c640998714aa9b197c20854ab9776141a8fecefb0db6169c8fe8814a8db43fc16353d18a064f42a20c8f1191601341038278a7cf1a149a9c1d30db93e263b380510c7a3e24aa6500f890639526bfcd7f1caa449c648cc9102d6403a72ac169146a34fa6bfc481278a120c00c94aa9a7f023436493a3028315b40a04c9190620b04648856d0f3929c63728c530e4a3ddc28184d0940722bc45584510fe23b0a181c5ef239d06f658a8b4d1d3632fa080c10528d9004618181bd16222cd45628d3f1696004408086e50dda2cac59e8a0318c62d22080c1bd1a7e2d2c5778303158a53cc008810114e22354abb94c494e32c442f78b491d0a1a0c56d83cb215504065888b35165629c45a488d5020129c62f78fc7146e29c44fb88af1dc655a269fc1bd1afe2bbc69f88c9166a39544678b4316922c449a986a52767024c6315353946e29c44fb86f10dde17bc3188ebb82062df48414e698ebe480272acd7f162243cc5774d3f91922cac58888cf169246245a14a038f9e3954abb937f0e3106f618188d327660f7c0de8b0b117e2cdc6698d3f113111fe20b8380837b234c23f86a5119a06f446b9514837b0c0c75d93b311ae21cc46686ed0dca280c0de8ae69407233437693e7037b11fc35281bd2ada4d4a0dece811cfe0f7c3ad8ee92ada2d049008e69140638ec36892cf039206f424f53b391ae23349c8cac91f7a32e275dc47f0d4a3aec4668b3910e64f8275dc8cd11ae4fb443988d3119a235c23f86a52a2a233423f88d70d4a4e4475d8c630eb64d4c67f8ca8a6a74d4c5a34c638bde1a0c44a8c630c154e469d99440a157480c4364303aade2bbc59a8b112b160c0c37286ed16562cf49c88e7f2b1a1f3c46a90ab2a4a51a4a52539186b223249c88b48860755bc181559d965e1f3c5a0556fab16234cace8ae92ade2cdaacec6a5119a234cace8af311561fec46b8aecab3b233446b959d0d4a3f0ca8ad5151699568e65c87fb1521568604f8796ab3f3754579559d8d4a2c3c67f8b149903320454b4a3d947a2a5aaccc01500325662706c63d00a21d9c76286d1038e06f4706559b802a006400b89b8ab33005c50a55978b2a0d12acac5f910d9564ea4d815d2229564619e82251a81563e27280729f13152c7c4854cab1711fc5888aef166a024c1ac958b0dca1bb45958b3d2b1a) (q (ReplayFast.packedGroup 6 0x4c0226ad0550bb6313442387b30f7213542ed84ff2605135655e84ff27a213542904f2f8fe22bb427f8f730bb6148457384bd0e5e1c4a737cb03168a13fc7b985db26062cb271fc875116a27246dc809310ee39ba518c7f101260214acd8015002e00646bd802109fe176c4239303224504f64e4851310de36e443a88b501260cd414288771cde3cbc23c8fd3027a2adc9398ae0827b025c6c885150bd604f49398ac3139e176c84184ff0a4212f4518866d188a3982518ca2d139e283c3328e3f1462021c75681df11b621b2939d15d1a521e7c336879524c619942b2949a827b025c6c8851513ae2bb455a8acb09fe176c1db8521097a28b409e866d252a311416788991e823b9c573842504ce2e3c26184cb17013f4e0498e6f1e5e025c6c88515158e27ec5818b4515e23bb456e84ff097a0edc516813d0cda311467b8b2d0d5e1b9452a8c1e827b198c332877f0c46186c71f85651fc6057420b883501de04f4a4d82ef093d3cbe9158d7b205a477c93a915d21c61e7c79791228a2722d4142887516de15ac8e186910a2539be5998abf288a2ba26dcc875116a024c14286930cca498c33191330aca05745b88e6e939322d414294bf00e211bc21994da866b22d41428875011a32444188093066a44cc23b8db90cda4a549f9879f1392225458149c9811a024c8998f91112a27227c8c895166d36e645a828510623244046809124c6198c3328bcd0aca4ea47c84c2d8d66363219ac28519220be443a8097119230b419a89db15fe2c0c50d8ae10d661abc610cd8d21050cd661688b5050a20c423b88c910ee21d4a32809719220be44e48335146627cc5768ac329522b6435986af20aa10748ae868716ba36e48714335850a20c423b8c911fa619b494a833527e60ad43e983251cc208d46108ae69fa70a14648808d116a2f346e2c4bd1ab527260468eed09fe12f45e69295188a0cd415a8b2d13920c92616c8b5050a232443b946510ea324404982f91fa630b457f8ab715c24aec8ae8bc30f3e1ecc0fd871515f130b617c9465116a23247e982851922023443a8c2d179a19b46e251338d2649cc931944d09d244ccabe546590ea22d41428c9101262ccc55f8ae9119221dca22cb372c362b548ae90e30f3e1ecc0fd8715164913567fc915d11fa1ecc4b984d4a81b1bbcaca53a98b32470488a8711265b03b4a0952c595da13fc2ed8cf70a42490e33684bd1d1147b615294d8a0eb533c2014c2d897a025c6168cdf10ee31527e9ca3b16062d1484a84ff1b5e3c0c2ed87fd0a4a1b840d1812101313d6678190749cfb21dc8ef4e3fa486188a6e2ccf72951337e27f8daf02a631e4290908b016a041443385a71fa531569968ad894a7090c46d428590ea21bc1428b01167a2cd44648b49119e50321d1c33d1c7d0aa64678b44850b0e8c1548693050a21d445a8093252a19b44679349112a1e7cab993c0867f0cfc11182a29373172c66f47ed8452294a1d1c8cf05521a4c43a82850cda4ea4a329348850b21bc15486930d224a5443a864508de10cc46783a30fda3844206861905ce21dca83876f0e36363caea9349050a025c87d92f4874721bc43a88b505524a54467869308de37ac336887708660fc41428f5926924e3c62a95c909c226e410f83a298ab0edc6288347059e1dbc19e8c5507f20e6473e8f21258a1b8c1f38dc49cfb00e444c8c8516662bfc78c8245020a18a48f04c55812e314462a8b31145e2bf459d8fd12889315644c8c85112a10945998a3315fe1ebc62a8fd11cf93d669e0889526913b965988d7916490aa646782a89c3b087c38a42a9a3da22d4332814b0cc621d443788c92a6a387425e951d1b16162c43b859f0c3e190c15492cf25610aa69d482851eb23b945368a3313e62cec5a2961f280e1a1c35982a705521a245c24e1d90ea22d4331866523da2324a9a80930a9e21bc7448e1d179a0574ae54e1da7524f04b078e1d22ba4d22a9ac46f1732058c0b487551372005c2ae9534a7e310245d288a4a3db22d433180911b1602345e688b50cc602446c5886f1d1211dc467866510ea33240b195d327e2188c30d95cb20961dbc09e8137066e58248d489b923da1cd29f8c8b5119e198c0488d8b10de3a2443a88c9269219946648477011a188c30d904b027a04dcb0491a913724fc415e562197022e3ab0ec0eb070d4f1619f82a305e6219297acb3115fa535c55442bd802e0af49e2840c9eb30d3c7728b3314da28cc4f98aff16762d14b0f8daf0dda0a9c15581032b2a3d62772c34f2c3a4bd4b1087f31dc9588e1f09200ac434bd47768e2307fe352c57e52f596622afc97a8b36ac3f2d14a4f8ac2ac3b3bb420e938eac372afc20e8b369373281401089b91ca626c2b0ccd8f0e062c945948b7f164d585e5968ac7226a2abab0acb43165634745a45613867a127c13e82f6ac231c2c099560fa782507c3c186e71652326457c4c0d96562d245568aef15b63034562560d8f42211ab05c0e52c05143e2878018ac1310cc19a849ea487490c30d4d6983b235a2b03cb3d16561ea45a4560599ee2bf2b01cd6108720b9c20953a3803a05ac9d181171732580630a80c2a20b4414a8955ff8d8e1b2400c52dd91b64b72784c0c51e1134fe69f8c91205a336e363882f19b534fe0478d3e86670ad41998324abfb037c3104bb5976a) (ReplayFast.packedGroup 6 0xdd497844838a32180431c81c1a80e0702220d3c1145510e645a8283006d0dd61f38e4e859b01bc2b0808702d90a0e8838f44846722d411982830a5a21d422082bd806e139c94a8691045210e4166837517de358415e80190c2a209a220c8b5050608cc01b84e710ee21d429686630cca188c0b4844100e210e41ba8bef1e8d11060b488350aba163c220848184421c62220d1a92ac2284404489b100424bdc37687f30ebe33e480a4283846650bc45a80370506136427188c92782110494a86192c0635840b581fb043a1c144d54441806e138c90293730882550a141c23305064a543488483090205acb0544838872110615b8440890308cc141929508720dd4166866d119200dc5b383a5803228c21bac4811ebd0a0e46487e710de22d41198875006e2d4c33186651d4a361c0b4837500e210e41d287552abe15c415b821d0b7a481c17b815d0506524a1d2d5d322510dd633281690cc6153c3118ea5278220d42ae837508620af21bad1a92ac226c47498020846722d401b886f0466139c241866d0d2621dc9b188b5046621d401b84e709064a54526862106ea2fbc0b580df0cd6361c2de85430a8a1d7c0294375806e08cc2738a4d0c42031445a848306ea0e943cf848723b20edc1a38ec0874b22d46648a4d046600dc273848310de0dd443a8691252a19b490682cd0ebe0e9444f8417081a0af41598c558032209a526c8b5046621d401b84e709061a4c94a886f18aa2fbc526879f0fc21c643af8a2505e20e942064c55806e18e400d93a297df024401b84e716ce572410f82b70ebe4222526c037116a08cc27384831a720dd643a8693252a00dc2738b3f168a2cdc37687f306ea293455743758ebe5722119c8b510de08cc59e8b4316560dd45a48875287a2cd2241c6651732058c5f7437590de2cac59e8b430f421b9c01b86930cca36041ba42cd890605a487f423384661a4c33682cd097a5122166c877059a21d41198693278219b401b85190c0222540e0d3c1167e2d144fd8a7514762cb45638a95166e2b743f994bb2536211c65282450ba6176485f84a309a225bc0e08d8d0bf6031c4f642cd90ea00dc11986930c7231541198693059931565a28b37167e1fcc9e08c550b96211a62acd8f2782585c59b8ca1217d08ce45a866502c6198c5cc803717de12f49b995431b160adc048887511924f041199493046a5862119d089046611025dccb3715ba2abc9b28af094372d14561841d15d91faea878a1b0fd529560e89076822304445dc90389463449ca2d8d7a945722549a64a1baa1e44249454a0992f2236c2838fea93932cfc3738b2c8ed7160c2be86da866b0cd459b472f8a1612ea142d42f246907069a18a3b165a4bcc563415d8ed6014c2a340978fe62dfc42482d9221500de467886f006e27245778875116a024c14280970382057434a92950d2644545a4871503f608a41128ac5155a21dc5e183b315b5057693186630cca15940ae816700e6445470e8a08838321bc01b81c10cda1a4cb0a41c190ea21bc01b8b351656025c58088b5050a498ca2681c10a271fc47b941c1850a00dc45a926310de19940b38a090cc615940ae8073057221d40478e89011a27247f181c129362e2417782f3093e3d141f39088812f0a1404b8b6f105e50fc94a4097850a025c437803716022d0c2ed8875166a453427f85130d2a4a5488a93f28a2722d44e4886f006e2c045e684d5897a148204bc87510de00dc5958b43139222d4049828522664d7c04b43d9a01e453219acb33157e2ba4a538b24827b3e3c048856b2386022c3cc80e5013e512a04bd263289a2f3201bc8cf027a21bc14288b509aa21d404983350a2636e471f8877033e025c397803713b62bfc50d8ae1159a420c1a783d915f2175454283dd25623ba4ae745d581fe0ef48708cba87b31ecc95692431a3900de3b9803707b212f49bb871687b31be404b8c551ab627cc576934119be415429086d30baa226444a841f23ad00de04b8037146627cc576934116522b6460f86e5069e295411f824310da495488188db07b100de5158c4d2106176c01b84ff0a4212f4744866d19ee34743578ad31b1a1ffc122872a94570d6450b92c51dce2b9c56584ff0d5e2e3c2618bbf183e352416c893722151cbe4378875012e0a1445a8335027a13542898db91c7e067c04989eb15f62ccc57485db20aa420c7fc8a3114561cbc3f890f7108e21349818aa70f7213ec1948a5694572ba4515819f10ee2b541a78e3b259e4ac454680ff077a43846c684fb220528c65928d1d0cda28c271fc0932b36005400b8085003213fc01085db0a4212f45e6866d252a2254ae491229b7321bc14288b5027a135443a80931b72144c19a8b371af627ec53a8a3b16062d140cf85db09fe39bc77685250fe21ff43ff84bd10ee35246c68e8915ba23d43369295188a1b8c1678b2d0dca43f46588c8b03a6012a6dcc6932aee28c6931944d1d11135609e88b5050a52fc038843908de536a233c5db1d7e40a4372929b1eee1c9417e8c8b09fa363209ec9c91b7221d445a8093066a0a144538513027a1fc4518819f1c7e025c73784d513b62bfc55b8ae1210610748ae8d2912761e7c3d9866d15f2199438a814b03f64e7ca4f90e3060a119a26ac7f101261804797809709aa2b0ca5493411ee642548ae8b290da6)))) (q (q (ReplayFast.packedGroup 6 0x20c4520921081df07040b680ef02bb336c09c40ef90de00dc09784e702da21d427184d9097a0704464815d201e021c43b82c900da101c15e80ef050d0af60e08037025e13640ae808710ee2324807816d10ea21bc15e428789c60b241678093033e139c25e8335050e1fc42de823500762fbc62286150cda0e9429dc53b0c3d185601d8d911d723d047368bd3047e291453e882715550e9610b83a48b7b364494d8a291652279c5308a27141d0e9619e829c85930b2480942bd8126139c27184bd0c722dcc882807300a2303419a82870fe20af40628f550cda0b365dc86e52a3e1c1c10593f927aa398455542bd9b220af45158abc857b3b3c6c886e52a3e1c1c1b693f9083a4f52143cf8f0f3e4ab455e8ae724e62cb20aec15d119221bc01b812f09ce21d427184d9097a0704a99801710ee4b0c41882cd0f2e2e2403981dd05de0bcc0fc88c300fa0fbc24f415d806e04bc2718b7300e618e427388c902da21d426c84bd038205740499105007e005c14393f282db070409784bd006e139c26c8875119205b436486c70eaa20c404494a1050f1e7c19a92ad157a2b9c8ae8b2c82db1b24363815d992239546bf8085295e35ea097c1c1006e21bc45a816d252a1a443498875025e2d4c143801d01ca0af404995c9074a10e40ae882f027905761a2851702b910e60728974874b47ac94542bd9922336c8724287806e04bc5a981c1116a05b443a86930d224a54336886f057a024c09c95c9068a10e41d2819f0b7a1fc439a85430c2a0a1a39ac4f510ee1cd45958c2316690a1eae48a2d0a8e0574043822305720e0c14381f88e6b1cd43f5872b0e4a00ec44a88690dca3b9c59489e714c226c23f5cb2516661ecc7c84735965a308c59b45bda52a1a54a9b80870a2e087415c85431712324a21cc08d2bf6145c2de815c857b1a4c34881c11922336c72a900f0e6a0af40428019224e35ec30a86e500424c3c0fd8d60825f22d40b68439038221d43499295025e2d9c04995c9006e070445a816d10ea04bc00e88c50d2610e45b380930fd62f3466447eb8c2a412c335856b1b0e1faa5e6c86f038222d40b68875006e04bc462869308722d9c94a82cf0cda1fc44178bcd002a00f40cf8c8c999321bc0e088b502da21d401b812f118a1a4c21c8b67252a0b3c3368cbb033e059c9e98ca190ee029c5268ca10076315419a80c301ea3324a548e6114a2380a664c723168a27ec53a8add0ffa46aa65dc1c1287e0052650cd91194252a47308ab515062dd45654ca1952a2b1c56e83c317292d9e66d900f0029231631c95fc825f22d40b68875252a04bc46280932b9205b40e088b5025e231409c886f10ea10e43499295059e19b41d2819f16ce1fc45e6803d191b21dc9e98c55866a31166c88bef29522264730907913ae2ad45418acb15ce175421291b497df36445a289fb14ea2cb45788a95158e2b742ea8f770786386a5e6c3350e4a1b945dccb2915ce39845964b6790de05b43368693116a10e446281c102720e9443a8691068a4a5401b88772a6e145c043815d0572085c0fc823527a6293651494a91cc22ad45418acb256e3452514ca95158e2b741e18d14874b005c1d248c590de070445a816d08724a543498cdb1caa403c15d91d11a7e453473e83c3068e2e542289350825f22d40b68439038221d43498691252a00dc43786390c421cd4049920d025e04e6047856b1e2104be04980c5068a48742a1812f00a204e427a8517003e15b4462825f14520ebc3f88c0d1b220cd43928c231d5a28ae5738b2d083a52ca39ac1c1006e336c72a900f18a910e60e088750d224a5401b8091011a32444188345012621dc62284390e6a007451481170a2e197cb0085428e6b0704048808d192210e415a8831006e21bcafd80892942145c177815d08ee1cd221cc093006e18e4310854301be57ec28b416d916a070493186630cca159421c889b1d4a01cc0b68a2b179a021c43a8a31843a0ae4a8390889457070423794e682db0234648816c941f2b9c4d8ca8b15a6209e2ea90828fd7145c2a147558d921b1c6bd922b205a448c8ae45bd81120ad4869452d9b222b0c5078a7f156a2b1c5599083172a120e22a85d4859b01bc0368e570fde15b4a58425b8ebe4b1a119d4bb228229fa0e0c03710de08cc0e0825b16860b3425e84e709c621d45958d8f090634c45a442cd90de096c5a18b3d10ea2cd43f98233116a07044648b49059a323459542859bb2127a12dc037050a139c45a8233038221d42718483097a096c336944884b7363c9e086630a9e096a241d51d0d261faa142c1c1046622d4166887705090b3644d88750126572cae492950cc50a1611988c903824f0443a82850cda1a4444a8b3f26862ee40fd9506850b21bc46493c1046600dc0e08b53116a198c3328ea5179a188c2a78d87011e0a149e58417059a3bc40ae42cd87b64ef41bf821905990a1659f8b451d262cda0e0c233119200dc0e084e7097a0a120e0c233116a00dc0e08283252a110404995c888831d14ae441c1846621bc21c8693286e10e4349866d046622d401b8875012607046c3865f0882150c43b8482888316f425c8f4c838321d421c86930cda08cc45a80370cd63df429680bf10ee146430084411b6a0702296c233116a3df4335887508721a4c33680371e2206dc43b84410906) (ReplayFast.packedGroup 6 0x28c68278fa11d2a3372515c4bd044e1c6a507c74118c50f461e88b129363416c04b8adc857b363c15e47ed8cda2e3445087ed19b924d617382c6918b089c1f0837e8fd714143f540978fe641e42f786ed179e4f445bf8e5317f6101c1228ba316ba3e3449a83a50f42353cac380969187058c5f948bf848a4a6a45cc7f91e1d22d63d3832b1091209e6c68b7d020628023f5c6af20d11d561a791ba807b00f401c919c8e6b0d1c8d0453b89922e12107cae315e22bac82d8aec8383233c01b8297119221d40e0853b041e024c2de887718c617bc37c82f9168a29d44fd8a3b15ba101c19286af16ba1b1c9f2472387760edc1de8aaf158e588c54a46c9a33a1c8c1ce46c78d5e1bbc37888df020642748ce871f0749185659f86ed27c916f66318b368a772c4c57188cf1616287c52c89df05f22c3c43b8acf21060b343578c2c841f233c1074333869e4512107c20f0bde21d40e0803711920be45fd9247214a21dc29686830a762ca45738a6115a647d419984070d5e363229dc6e523120af2296d247165a1b949f2420f806e2c24467803710ea2c2c0e08ae311922c4c0468297161e1ecc6058d1d112e45740fd866d082e498455c41c1919e00dc4648875192214b410786f905f207047d68b3f1676225444c82930f721eec8b286b30d5e570a0e0c28717f617bc1f881c114da2d149d88f191132334c44a916506c21ebc95541c18bde1bb45e787f31ca6343c9e885ef214a2fec83c83a5038218c2143cb33166e416c598420f85f20a1c1078b3f16764624593420f841e2d146608b28841f2fec3f98b7f20b6083c5964287850e2cda296c8c9192221d401b864509072c4c46783d088732edc1128072880f1acc8c743d1961a2c2c52c89df161e1e8c3f98c8528563a4c424884727a21a1c34482db0b423332107d0791a9e1e8446881e1109209a416c832d170225348278935041d0e9635988ef16ba25dcabf8cdd0da63afc7b143359b0e4bf214bc6c90d8e0a5c00b95ff002a00dc3528875119235ec9b08e7d010a00dcacc8017002a261c4b6803502da233c010416d8bde33dc3058bbb0ed6334c7c6906919c6401436e81050a0a05f404c816d04823bda0b6c1030a0a140c0828b630bde1b94771816d0ffe4a6a177c03912390a5e43b82ef052e324443a88c90d4a0cce17c832505271a0c2f78d7519a641a47c690a50db61b742d18292864b29d459b89fb15e22b741a781018bde21b4378906902023e32177c297192200dc43a88c905f21a944ef8a59143e2c2c5898ae3119e2c3c1668877159d0b361a78d751ff2420c16685051b1a041422a863114a60e82166c6351b5a041453d90771ff90b263e783d12af90afe46782bf16790a5e4678875006e0be4352829711920b245198b3b2a7a2d1459986ed0bde35d46698bcf1f1a0a4c36e42c9859228bc5988fad19a63e3483486dd023a14140d18f0685933e348348efb03832fec2f7905b166e1bb443b8b3703822b7215ecca915d90a5e01b864513be29645869393161e2c2c3f9908b0a0a140c4648b130f4635d46428e230f06542434382db19990a4e0d1811d01310a1e45f8ee4840717bc3188103020a338c852906916ba35244898bcb01ae141c5dd860e83832f3c1498b7e82db140c08281032b02299c3db82030e09059e4bc86310c6a236c28382ab0fee16a43c3415da56a2c3a01bc8cf006d04f60b09034825f01448d840ef8fd23f92040c3d700a256e201bc1c1006e04bc27384e3010222d443a815d11920e9404980ef02da04f404781670cca56bc30991050872014a09ec0151c9220bc09e929482db00dc09784e709c602040ae81c1116a232414b80ef81de1fba0aec037025e22d443a808109c613640e0816d02ba021c51882c882bb04bc04088b502da00dc27381c11192057443a84bd28b105b60e0803709b2138c464815d09ce02346488831011252843f782f505e622e41c286190cc903be17a82f31a15020643b828710de04bc0b68875097a00dc27382bd038203bc1d284070126138c04087f1105e00540cf816705921994167866d0c2644141668051149a00ec62a42cd859a0cd2040c287057a04bc0b680ef038202041778e4919764a52177c86f025e12f401b84e702da21d40e080ef074a101c271819f02ce0b2433282cf0cda18646504081806e138c5b9921100e600dc27184e7038250fc72b80150cbe0202143c86f025e12f401b84e7057a05b443a81c101de0e9420384e310ee36441778335050e0a5c3cf92ad14c20cca14bc29727e6404a177c037025e070441884e3057a05b443b8091068a21d407783a50126006c31c8b73243a01cc02882b527e60984177847706490e966488b66857b05b40778037025e138c0e086930cca05845b8829682db21dc09784bd006e139c0e086c701de1b2400a8c91119221bc0b68875080e0cd414386a51df620c400d8d9108ee0ccc95682bd0f3e4a5432d8ec886672ca44f38a27157a2a2c5968ad32be6120c84142bd897a139c19a92ad0dca340415e94bb15861ecc56342bd897a139c95686e50e0e0b840fd947517be0a1c77d82f90a3214b410582bd066e0ccc11a8a4d14521c9c39485871e3e1ecc2d88ccf15210cce27184d906660c9414e94990a750af655787b315550a1e5768af11afa2b9a0b6c03703821b1c07786c9002a)) (q (ReplayFast.packedGroup 6 0x494c45f490d8d26111c97088a51ed64c2c5f98711070a058ca4b48bf80222b7c51f869327722b241a388e5160a176c78188bf0dc2101c3178ce309f602643fc8db7045d23963a284e70e2e2e748a348bf802229e44ff86010c8a33dc2ed8f03117e213c3d287a7132522fe2fc834714f227fc37c88bf0a4213d447248bf8c0212f445f82db0efd239629385211cb208d4136873f0e8e2ac245fc76b208d080e10188b7967a00445a595171685080e352801104062d3459f8cd91689080e35280110406243445b86a5216a004459c8a3f15be2d0404b8b14916f1a94008890d23721804352801116722b7c135d215165e29e451f89ff2116141428193c92536381c5388ba312de236c318420384d6080c5948b3b0dce00445a38ad90d4a22bc3c6d3970c620e4c436420380221c743528efb0f1a4abc66c8437161a2b5c59394d1247217bc6718103020a460c45b8ac107ba38e463286d1018a167c307860d099a1a1410148b78bde47344f7904f116e1edc5c195c312523f3245bca2f13de328c5ae95c31f720834382478d947e2b7c5a08b2f162a53ac9e48d4f1f1a28f40fd81030f1a2b24873875515e51e368278a6a84d709ac5948ad9146629b459d8011168e1a4c35282d38dce19149578e99115636ac447880b101a1e7c5ae87051d0e250c4a290390f12078c16982ac84d71a9438e826b0e3a1c8e74b8693255e33644478b270f3e328c6d58cd914d228bc4f7923916ba1c8cac184bd0e06219c7dc81030c611c8e5349239145e35245e587230c86460c54785190bf2141c6d64723945e046c31c95e31e423d62364c45f27ad09ae352801116822cbc0b3c01115be1a4c65284bd2b06451c0b393b9077a03ac54b4167818a32945dd876b097a353c3d08adf147e27fc30086c915923a2428c84d104d603ac4b78af3152e03fc0b3426b83f62b7ca408c4b152e28f41ed80ff1b5a049c72c826b15611b266528bbb0ed6353c3d08adf0c022d3c1a390b7040a1b24b0688490bb636dc4a846c997761dac56f8a7913fe18045c387f70d922c14268863912de282451e46c98bb63c0c5c0884e8d8f1d1cb11462b808e149a30ad2af168116f658a9447165d14b600c93da89071d1c87b43a59506327455a4325844a2eda15fc019002a005c50242978ebe5762143c7b922dd09062f783b7254a413c77187eb080e2e12008c86f002107065898b0f1a3a2c2209cc4bd0c2100de5768ae715e253dc68e4011806e0afc00882bf050e070414b8241105e15aca1f879d0272006c162424190ee00dc14382bf119209041928297038221d4166887527650e867fc940123e90c9614b81c110ea024c01b82cd0b7a1be456e8d7b19ce233c39183a10fe238ec19243a18fd62bc456e834f13f629d49e883a126490c9604985bd168a1fac0cf8af115ba0d3c51d89fb14ea1be43ff86c9064a2d7407a80ff0c5a1b1c54a872903b22e8c0e584a12b250e865a293d10fd62b745788a3b13f629d42298d4b074a0c92166c9df14b2287c5898ae3159e5664585819f119e2c3c84182cd0ffa48da166c34f1c0e4f4446d882716fa091422981030741090643b8875006e23240e082bf119e491c166803d17f61fac241852d28621a0c4ec889920aa067c8248895083e16145c18b5d0b4e2ca456989bf04820d3c98c824527a23aec1d045a78dca3474654452d806e0afc464852c8a6f1ffc45f448395e22b9c8c48aec859b070401b89df14b2287c5898ae3159e56645858b09069e067c372886d20aa120c394862b0c4e0e8422988cf059a2c3a241c5fb0bf209141218b6311b6299c3579103124e1c940ea85a70dc10f660fb825c857f0a1c0e08297006e120c15f853707b1120e43b84828a6f20bc2b58b6d0cd614dc0b195aa890711bc1438483105e39145b791eb0516536a241c483052e37ac1438141006e070443a95991af6477c00c8017010a145c4b6803526c222dc3f8881b1bfa008466e84bd19a64f4470380c50c2a1be4518954f205a1f44532843107021c4c3b783dd0f1922de0a08d7b1b7a0aec96588e505161a8a30ac0372b3235ec8c48d7e89070a5c14382bfa8e622dc964401190ea0042143c287119200dc15f428790ee21d414b82870126232401b8645119e083a1e8cd4103e60992107c3d1041e17bc154848315b20af49d88a6d167628cc4f98bb917de2254305879f14564f0a241c2a918c626c2154c615166d0a1e3228037052e232443a848308de37ac0e082a9050e233c341846f006e2ee42188b6b081a058c60688c097732ee459d4287806e232443a8645052e120c154846f1bd607044d8828708622dac2068163181b49941108229058d0a1e341883d0bde2fc4669905b050e518c93e8fe1112a00f482480cd15ae0d1c3dc886d230a23f24d8c683107a17bc9e0933519a6416c772889f0fd62b5c5938183080e130c60584cf05be570a154ca3b167e2cdc4d882a897df0d3c8d086f30dea226444a9055080e107c3d78a52979b2b641db8ac297731a0c2f7860d004e416ca318895007a412456c83471f4203543d787b123422d9e47e86f321712d4e1a485ef23421bcc37a8a31209e1a0452680cd0c1e0db41b7841900be24044bb893909a608442ed884d065209bc80e8fa294a723f464588e3104e040c8704a4d96fa238c6458923054e1064520c1570805) (q (ReplayFast.packedGroup 6 0x30b406280f5075a530c26b85450b2616542c494ef285228c21d6c1c5185a1d7c3b280f507520eb42a28d870b2653bc518c5ed118300cc58345ed8bde28c430643ad8752007c07a8c730bda53bc1d6841714e10eb610c933e87530864223933e837f14d409883e700a20eb4047810d03b255ac67281bf003e35ba0dfc13107ce0eb40ec8e4101ce339429a810d00a255ac047921d037e0714a6183a92ace1524111837b097201cc48785930b2a53bc2079553114a23045b743ad855214d409883e700a20374073812d075a530c1d485490a123a3408c83372b6d0ea6a6184d7259e01cc19e83a88a6b04c41f380510ea630346228e8d0a1a14d406e9224988b1d4c1f38051260a04c408481c503b2021c720850b01ce152c2a48591185b4b3c611d00100e5303612a833705412fbe2868a4f8bbe151a098ca4f0ea604c41544bb980662c72527c13107ce293c1c04b898d4e05b25b7cb1316422d4e33786a70c99293e52780110c7203d420b844714e329c40198b2094e3388444c4a4f87ce04c431c80f514e2293c1c38417088e2d4a5b6d2c10ebe55aa5a9ce1722fa018a538c3430eca3504527c22703f618e409880f507ce319452787650551293e70b85ef0c62018c7db93572b7a2ce2518ce210cde2c821d4c7390542127c1d482648e7302440468337054201f424f453587ce0144720854b0a92076c2c883eda59e4bfc03942bd9a9e0af21d6c1190432093c14f42a987ce01441c082a9092a0a82154c3e7070608641c0897518ca4804028827b075a0fb472082a910ea095439c873d261228c451780650bbe23642a385990a690aa61f3838304320aa21d6c3e7092e0e02154c3e70702110c21880a1088a319402883ed19ca04fc1d6887b04ca00441908b89119e0aa4460ce21118128c61f380510082499c6e18493054128be08481d91b8528ae1e1834d22a527463a287128c9b337400986db097a19324c9c3df1d7924363ad88bf8c6e483245bc0ed07ca18ec94881488fdb3b3467b478d8be22c8a391c7672b151686435835306a218cc2038a66860f0e0490380ed05e601ca169ca6b0c1d0a5e124893d1282237c03f85f90d5e1404317426b95964574559422f8bee2742101c6930d562b920b3c16700222d345a28b3f0fea2cb44e493c114761914527960d0b424cdc3c28cd9115a40e4182830682cf059c5948011168e2cec3498ad9146629b49ab82d282cf025c34986630a9e00440b38adf15ae579c569416782ce1ac467f872282cf004451f8a7916822cbc3d08d4f279212f4ac19147018a059c2d282030a3218e454b86b3077a03fc03381270dae583442787f904de4b7a101c01116821e842d286931a9e1b9c58285db2c1a213c3fc82d914f228fc74486b31592363489a881682cf00445978b410c0209ac0b34097812e22da09ec2350e7d025e04b813d00222d1c59d8ad9146629b43528dff115622bc6d5880b101a23bc6a4897f2bea1e3410186f30a0d080e4f98a33272e1e3431881530dea444209ec09704062d140088b4716762b645198a6d0d4a24345618347076e1a4c45592af1d3236ac44785d117e6256c0b981632616451c3bf80c5085a0b7c1b740978d4a004445f813d04061a9400880971d2e2b7a04bc6a5045e0a5c22380970d4a4abc66c8c6d15fa2aa41dd94c5161a1a944c994d1072622ba04bc2970d4a08bc0088a3f16822c54582809700222c5422386a50e8a53ac3f68a3d114a0f74504d2d317e50a5e14b86a5045e4abc66c8437161a2b0457e83b7068e53144c9c6a500221d1473f92530bde18bc27a873f046a38e41cc86d108a2383c207816b2bad0a5e352822f002228fc5a08b1527722b245828993052e025e04b8b38852f0d1c0088b15168229e451f89ff0df21a9432287451cfe53ac50292530c5e13d439f8235073211445a98af3086e38e4206840f1a22383c368816b120a0a5a502d4eb080d26c606a817f06d9264e1a38b05168229e451f87f1242a1fdc3fc8b390e8a53ac203862f11de23fc27a897f12d21cfc28382350de60e6477a8464845f004428c822f088e264c9578cd92c0a19b44528bf30fca1f8c0b1952722e62dac24589089327111c28c8efb16822c5467b85db1ea219b434286e1114a1e7c3f287e3108e213c90a87f70ff22ce44728327147e27fc08d81d100aa3634645832b15621d1c68248e5a2e62a5a117c519045e4abc66c9239161a28bc5608f212c0a3d441db83470dc219b4342895111ca223c400879f0132570c42782db186108be28c8efb13fe28fc5a08b1527722b2467b85db1ea20d1c33686850dc2264c11788471d7e36dc3cf8b81111e099c9fe4993868e25445c387f7013236346188cfd05be322a4a8c1a503460e6a09ec6a5002204f445fcb4d19b22cfa09ec203117e1a9409e90b491cb176c42392af0f3e223a09ec6a5121a3a5c3498cd915820edc1a388e5255e3c8421b888f0dc22fcc0e6816323e204f498580e90c864bc245fc2030d4a22fc0088b39242a2d043768adf14f227fc3498cf90e4a2024393899312a22c149dc83bd20162a5a4a8c01115be2d0459c86ed242a33e44a8499399ee176c8148ea70dc23afc0c08b8092a3004459c8adf1c0e29e451f89ff284a146484784e727a2141431c914717462a5ca9680c525ba049a45fc203121a00445a086a51cfe) (ReplayFast.packedGroup 6 0x49140de873b0a5e4f120dec6a30a8e215c228879723aa06f476688ae837f0144021834307ce4c346a08251012601cc118817124ce142c26d854710b627420b8c3e701b628ba049c06f00e2179411884e50fd24dac2a3404387ce0144049862d02e21d4c6069305037e01cc1478343261a3504154806503b204fc06e80430a16499a154c5e517de20842cc8864851f024c1f3828f01ba370c24b83e72ab60a3e147862d037e01cc0b883e700a21d4c9828c0d0646354c5f782a90a160c6a191c75309ca135c045831a85530a3c31681bf00e605c41f380510ea64c146068d5317de0aa418dc0870a6a4a7400887f1057b32e497342a9826201440b887530c72354c19a872e851f18b40df807302e20f9c0288753260a0aa42a480dd05a2142c26b8546837f05c43a988c082e318b409886390c7a024c1f38051037e111c46a83d10ebe14e4299817107da01cc06e8137044614f41d48c2d29c652520b8c3e718ca042422383e7026e05c419b81ef093e0c7c191831b08d611dc14c8ecd03f6496415e417181ba0ea416881370212111c1f3859504ca126446486cb051e312c14c8171091a072a147c10911923b34047883903f60a3c24f846d057a2dc42d3c5630f290af630a82bd164a523ca3b449981ba0ea409b8071088e0f9c0b793fb051e127c06284471192121441484990bde33b472e4595a8c20a3c24f8473180a00621e8c1bf088e18b409886390c7a024c1f3805107a20cf419b80730a9203741d482d1075a4fec13d88c910f6157623983ae8a930f9c63243d1837e0f9c632862d1a82088c039821907ce014415081bf088e04c406e813724ce1ce41e883ac8553111c2c98595114906fe1f381bf018a0aa41c0454596262c843378c5e8a6b28344d580211cca34721d6c4d70032142452742a9837e031404983e7092e370a0dfc3e71cd2024c02883e7037e073409f80dd026218e415484f5075a14d470b85ef1f121834a9e86830daa2cb45a6949100c6227460d45358c5a0f9c1a187651a7a010c6a0801f24cd0eb60df81cd026218e400888770a6a0d0c3b283ac8a6b14d42f68b128a6b38842f68b09161620a42d38ae2855306fc0988639055200442f68013160d0eb62a4820e855318e41f38535046a0aa41a18d3c8553385c2f7860d0daa41a20dfc1310c720f9c02881bf09ea0aa45b683ad068634f411a88cf0a6b14d45848c1f161514d62f7860d1ada307c9e743ad875a004470b85ef0c1a41a4341935a855304c40df852b0a6613d431c863d07ce014406e81370a922d44154821906f60114284801907a20a841a183ad002223621e8c27b0a8a0992154c63907ce014414f8d41046a0d0c1d680111f12307c6b641bf82620aa406e862d0aba06fc04886390c7a0f9c028853507a20a841078d4103e621dc02188d8855304c431c863d0a6a0aa2316c09307ce039c0ed8dc28abb024c02883e703b204fc04681310c7218f429a83d11a82083c1bd854588e635a21e8c535064e0d0c1d680111c2e17bc7c4860f097a18342a3953d0d06172ca48884c841f0f9c02883d1054106fe09886390c7a024c1f38051037e037400a8b6d07da0cdc0f7820f0a6b04241d6420f802a0b34150807d1a6a0c6410785e510ca16642a3420f875a0cd432280111bd650ec10792d10f3106fe02883e70a6a04c431e81bf0a8a00440848043235e1526049805107ce04fc19b873906f635022a2c1310c720eb2021c3e700a20cfc0218072837f01441f38535026218e409b8b6d07da06fc1d6c6cd0bda3b6a0dfc2cd0c7218f402880110212010c19a952109ae198c2c9854680870f9c02883430bca34f42a384d7008504c604983e700a205140988375018a03ac0e681bf0aba151431683ad060604242a4462d8a8a1574049837503b201441f3814501d61d4c3638c0d0032357a2a4d21d0a92544c2c8833f00e51516049837500a20f9c0a280dd026203ac0df85450aba076429a80450a1612e441281cd0c59209618181090cc636ec90e455d94e2151402883e7012605140758131104a0c0c0848b6f067a01cc2ef855d27ee15325b7ca71012601441f3814501d60c0c08480dd02620a846a081f30086088c284930900e529c609880510ea614342a585df00e62306111833d1a8120960df809306ea073402883e7028a03ac316c0c5075b0eb436685ed160e18b40094545837e024c1ba81cd00a20f9c0a280eb018a1a942a28ec50ea61d9c08486cd8bda1b747108b128a8b024c1ba81d9059914d610c8825002d145e28482cd8d9a004436841bf837e024c1ba805107ce051406e80eb02620ea416881d90a1200640f7850b1192234c43d41bf80a20f9c049814501ba03ac09883a905a2111c0df807304464cfa0dfc4d70a9215143b285df2b2e164c452413187ce039c096c1db1c81024e049812d0a6a06fc3b381090eca03d443b82cc825b04c409640938262024c096c0eb0c42402c2cb8974812714d40df8767021204c407a83e700a2024c91e81cd025a31941d6c8c1233a00cc27a8b211c4227646e986e2859b385c7668f8c821300440074093837e1d9c3b28535026203d41f38051011e04240ec81c71c82031407383ad0a2e12e41668093146319b466940939052024c46042cd838a023404780c129de28c446c8b6b0bda0b32518c447093e0a3c99f43ad838a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc40b881090ea604cc2f5946a9a0b12749738017002a006469b88d500422e244cb87f11a621fd422b82bf133236f468294cd081d34de24e84512b6534c624e95b29a1712749738c57093a4b9c00c8017002a53948ef91a723a20f9c00c8017002a00fc032840d1a160b1c68ac33d05ce0a62685c01700320054a7291df205a2e244cb849d25ce1034a6d85750aca0aec00c8017002a342c16694be9a170d1c8c98e31130e25b401a8a1526c232fc44c879f08461e547ff87f11c8534167288f60971312749738019002e005401f80351d1a19143558beb1156114418694e523be0d1c8c98e85133208bc8e883e71712283421b840f235a05bc0c5813e97131aac3398e3113c33e6404c86dc937719cc777449d893a21d4042449d893a3414acd8e8d00ca26ec8ef80111df2342c74680111df2006400b8015007e0dd41f3813f0c7203149668a14893b3414acd8e8d00ca26ec8ef8d01229a006400b8015007e34c48e8804307ce40b44f083b7171203141b781fb093a0a625c4c019002e0054682959b008640b44f08e8d00ca26ec8ef8d01229a261c4b680351a2a26ac6da8b89142a1d941208537004134c68ef8011045e3be268ace8d00ca26ec8ef80111df21d7c5c48d0b845e47425c4c71d1d1a01944dd91df00223be400c8017002a261c4b68035041e36d41a18a15004219bc5c44d058022008c77c4b778e9a2dda680c8cd002e005400c88d700424b9c43880850ff60af266fc7f10e7d288697388af08a212f400b8019002a01144c3896d006a0194510873f010a21ec27f8c791b5e337c61d94e50a4617ec0d7901500922472510d6110e162882676c7450e7d339e0458087011221e404291a509ce1d5c7f7951b057d194636d86dd23fa2d742ec8921128a3bcc2ab8650999301b415d925893670e2443e88a7002a006400b804500ca21ec166873f0ee30edc36486b1068e005400b8019130e25b401a88ab170e1dc428c874b0ea6008480a880104162d741b78c2b200a3ee44368b5f226a1c1c2fc87b509a11dc61db83470d6222ac5c386c9002a005c00c80352b361dc4133874d1992008450688010bb63c0ca3986e11df208bc04c477190fa1be400c8017002a40543b889b31b0933964338019002a005c1db8389114e21f443d87f1008a019439f86c9068e2e1c01a91270e821d14010959b1002176c3588f030dc2338c04c49e58bf22792145c01125ce11446de82bb19ca01cc2b2828b29f93396228806f2a9d267665c87f10d62336c8ef8dab114e005400b8019130e25b401a804500ca21f443d871d0e7e497c50a92b123a2338c07f83bd1b5a21ac2fc85fb073a16c45ae88ef11be25fc11b8507133a33243a3912699b7006400b801518ae4722664c017003200544ce8ccd199233944c3896d006a36ac66d86870d122d7403f8b83135a1efc44b82df05b62efc5c7924f102533264018e0519913396407916319930214664852c99b736ac00b8019002a2674666898712da00d468e8d79112a22647cc852d057e0b8c3de8cc9010a38145ae91e117061a943558e3120aa265c81689990cae52fa666c015002e006450a9361099a22643058611082e031430381fb06d24c5481649b3ab36006400b80151366285426689d89367566c45386d11365332645380150032005c02280650da232e43f8873f0e961d34acd9015136621e450849b39972302418686b11122005400b8019130e25b401a8e851b56266466482cf21de1efc104902d112e2254a4082db1d6a26ca664cf311aea40247ff90371b19330600a80170032261c4b68035142a4d844578dab08ba35d465f88991f324c8265dc8d50a5932a658a868316991e9e3d3901e994703443064ca1a5ae127a649c3db2401324607691e4991b165c1c293f50c321a7a472c3c511c9315606280eb0c1a2c52622cb2321225474ac1465787b6559225fc8c71a6d0c8e4678b1c863729740088a78815b17c48a488950c160b8c0c18585191623b402f891712ee268c25f80ad01ae0d8418d832310d902b600480ad228a134a25fc5f10c16161426684bf0f820c6c06b80ad015621b43bd86568637182c2c28fa106362df2616c6b10d4e301656f801115a12fbe56a8adf16df1fec6fc4b6d969a1aac5904a399d662d3205eca39017a366a538d20b15b926ce3368a950ce62a248d48b991365293e35d9068945f53ac008873a91833adc56e489d9d362d3242bcb1716421ea458d482596061334596473b8bde3722366c15928151b1e44a88990af605e4955462d8d562b4230ac6ab19ed165695c840e8a931aac58c4539a8f601ca29acae119ee2bb2299c63b2bf914be3da929689331e5c5128f12891f08a4039447989f213f45b0447791a62d321f6c67526a50f465948b3314da28cc8f18b1c866b3884590866f16250c8e89686f30f810c6e875834b1a121f02154cf9328ed0a3e0e382cc846323bc4bf85ef1f1a18bc48e80090a0d0716ac8958e83772c54a75860e82e30a8414f833d046103ce049805107ce3034021848d091e0a846a080650376071423c863d0c7204fc46c80f3046206f40b89267037f142c26d8546837b01cc5f98dc081e701b411280f3248a1cf42a3409380a20f9c606804306864c346a0825100ca076404981bf00da0bcc17382f1044a584c0dd81c508f2235431c813f01e6) (ReplayFast.packedGroup 6 0x23f48028b5d122a44b42d88b5f1b5a0362168c03f0a460d643f8800f010a005c00c8015008a0b44680914d00ca21e48ef8629115e11446de8a25202a0f041a38b87114e449c6728ced234221b4acd8a150bee28844cb87190fa2553a314cd01229a00fc80a83c1068e2e1c3648019002e00544c3896d006a22a42d983f916ba040c314886d1f723392291c523181119462458c4a8a470b448168431003234048a6823d1af6005c00a84512392477c22e899c85a300fc80a8019002e00544cc8c0908a21b3c22b902d23922842145c36f06d6060c1718068847b32e411e82bf0fea32ea11ec7f1007e34048a680150032005c168902d114e003c042887923be0d1c7ef82cd13323324a3989b31df217dc672886c81f71dac305400f802e006400a800f141a194497380fb17c632ea07dc23d002e006400a800f141a03ec4cc865125ce1c7446a802110721fec1458df91df108f600c8015002e03ec4cc803f202a194497382bf1ae6201498888ab0a4633d207dc03f002a006400b800f141a0b44685400f8ca24b9c01f90151a02453400c8017002a003c4cc8b892946336c508400f8ca24b9c6048017003200540078a151a02453401f90150ca24b9c4c3896d1d1a019422880fb1156204411e8a112392358c81691d1202e034c6008f8d0bde27b49f19068847b194497380fb1156204400b8019002a003c50a898712da3e341c9810081f703ec00b8019002a003c50a8d01229a00fc80a865125ce25b401a88a91f9608f429183bb047e341467c88690dde0e7447180a90d061832291c1b307e2006400b8015130e00d4230896b0d8601fa11ecd01229a00fc80a865125ce3f2c22880fb12e6005c00c8015001e28544b680351d1a0194a43823d08ba1c9c50888670dde47246b188e3205a474480b80cd1f423a0c307868b0092134a07dc017003200540078a151a02453401f90150ca24b9c4c3896d006a3a340328523205a0f0493e8b8907e203ec66088ab0366259c11e845d05fe1c9c508827310ce358c10391d111fa1a2c63f496792ce3524230823f19cd330632892e7002e006400a800f142a03ec4c38035101e20444548d49035e3e325c4d02d007e405400c8017002a3332291c0fb0ca24b9c01f90150032005c00a8987006a11448e491df047e117422f8ce71a9103ee32892e70032005c00a8987006a22b44578c0f10221adc6a4400f9a02453401f90150ca24b9c00c8017002a261c4b68035001e0eec11f8ce70a4621a41a3834f06a60d4467c902d13322044a4091d11982238c6a4845f01f60e7a291cd01229a00fc80a865125ce003c1dd8b890032005c00a898712da00d4436943308ba148a673cc3b101e16bc3954523a326444c7e38d48801f2e24680803f202a1944973871d0032005c00a898712da00d47468065142233047e38d1508d2358c8e491d1205a49b4698886d0dca449c673959b250e13fc02489970a46003c7964d3190d20d2c1a688e314b6352440887269a2b006400a8017142219449738cdb0032005400b8999007e342e80a865129e13336367899899832e2432892e70a0637725c4c5fb0bf2340432892e70e3a333467f8c3b115e14b443d8451007e40545c482bf10ce19449738019002e00544c3896d239240b42fb8cc10d9e265cacd89992a92102a666c03f202a19449738019002e00544c3896d0d8a3332682c86b10ce33e44549432999b219c7e386272981330627f8daf0e5206bc52d4b898ca24b9c6ff8627138127763e7905c8ca3004477c88a7007e4054680914d0032005c00a898712da00d44648d7b13ba0fc473e88cf004239949c38013006617dc5e3849d020a1a9c28187ff0ca1277600c8017002a277400c8015002e2664680914d00223be401f9015130e25b401a8771877608fc765845308aa0d3c5e393791cb5127611f83bb0e4e21a41ce8399035e1bbc3958fcb1a9603fc0818a6716fa428474142bd8bee1aec76a862f0956155a01fc49d25ce1ac400c8017002a00fc3b8899918da26ac21882bd1a02127497382d11af6342c8ef83db115e33042288ebd03ba243c46c4771893a4b9c6858c4923bd0af624e92e7002a006400b8d0b23be469c01f80432b36005400c801705a235ec6369481199a26aa01fcd01229a006400b8015205a00fc1db8d0b142100fe816849d25ce006400b8015130e25b401a8b89132e342c8ef83471a0a46346248999007e10cc21b92bd082e35ec2ba836b193a225c7188a150f3e0b8464582bd057e23ec45688ab08ba1ad46c642bda52a1594a5f86690d4a102445587f10f3100fe8168d05007e127415e403f893a4b9c00b8019002a011403287f1007e0afc40287f5010a14b43a6873e807f340424e92e71a16477c1a38b870032005400b8b89189226644cb918d008a261c01f896d006a01945ca84510ee214b41a18b7711aa02140078d7b101e0a747188d8d03f60dac2118c8b0aea536a3b8c7f1093a4b9c680914d002e006400a804500ca1fec042873f1b7a1d1c16682bb0ee226aa682d02d1a16477c1a38015002e006401f8e8d00ca474468283e7082e0dac1b681fb018a0a64249813e9a1712749738019002e005462b94e49a0b005c00c80151a1628348e883e7205a2e244cb8d01093a4b9c01f80651a6e23546828b691332103420794cd1a2a2e3416380731206)) (q (ReplayFast.packedGroup 6 0x138438c4cbb8b3647ac65d4d999bee231c9e3447587623b3c54c83c314fa11d40088ab10d622aac67f905088eb2a8c3538a9908ea366455788c91fbe2a7421b8aa30d4e2aac4e28d85039a46b436e8c43017e19b43378a9f1eaa2a826ccc6730dba226469481cd082e2a746c2c49f1afe0b942064d7f85f60c44206447588ea11a45588005153935f643c825e85931f3c82b82c91919295636e8a550db534de76e86b100222b22698c75b1ade34c42278d369af707241664d7181ce0f3c1c04c8d991a2292070c0e1010d35be3f295728a5314a49914d5f81e20e026acc3bf0252049c0e8937c9a97171c1664d3f891e0dfa69bc3e525a534c63ad81bc9a2b0f5c9754d0b969a382c5914c3d903a207c00749b381a60f0c3db8d0b0c1e30f443589b29a17034c1e189c30e0228ac1b98187223d34163fe9529108d339e46f84c5170533963cb85c10f35275631786330d4e39aa41dd04b081d066e074819b0c3d135631d83e501d6051224ccb1511ae2d1c438890d162a18ec5828b3909fe176c24c866d09aa186a24ccb1507d6046c5828b390bb620f451f8d9d168212646ab8cf70dc62c8c35286b30d5e073441d8b2f0eba324c5648d2915e652fc21990010fa6275241dc7b3113e32640bf955889332c5402b8b39160a36745a088910c760fac2ed883d1aae33dc3718b230d4a07340a48d1301d24ff4a5f8071081648a491e911509320234236883a8fdb0c0c3f68ce18cde2c8a66dc4510b293336afc921c99831a541814cbb881e4cac0c780729843038c0434b99868e56ea5c4c6b718412dde9318b99010d2d5ea8a8b3694b3064c0ee4a498586104a510c81108b222b250ac6ef1e75096e273825a8fdf13b45ab80868f3b1c54389822909d201ca39bca970fea2a3a398c2f304591b363558e848b1f22545a645318d562c12287cb2f0d562c5a279d1db13cd12e61ed931f01ba28542c7931f018a022402183a90a624454279879f09722f44179948510ea1cdc3ce86cd00ee525c160850e8d9b07ec398873b0d9a1fbc41446cd8e761cc43668a210fdf183c89c87ee8b1f4c7c06e808900860ea4298911509e60f6c2c7837e9443296450f89df161e2c1c33e8ae28fdf366458b458f85e608643f780870b1e12ea50ac37f0432021a509c46d08191cce236800e8e632c0c5968f9716251b365918b150b7a45e2298c06f00da111407393170fdd0ea636688d5075214c45b843a987b6111c1c088a111920f6c366804311a6111c04480e701ba0ea443c8bf311220dfc17995750e6243e439980970cc51cce01f816f011a3562398d4971d9a39d495785bc8d9b21e44648a150ea601543a388a111aa111c04483db0e660e04398837f0a7a03140788219142619a4332858f18e655d473f85bf1d3e01cc51686cc942b228446a88c9088e02241ed88790702324c1bf80c501e20bcc10c8a130cd219942c795751cfe16fc74f80730ada1b3600786cd22d5284e39d8ecd280622bc2288bff277e495c22b860d0cde2b424f6cad9077a2a42044c3db011616642c7859b1d4a0224223837f0432021c39788d31d11265e3fa8b428113022c2cc859b1d4a354c2c783db0f3e022420b843113da094410c8383142221d4a4b8879132d28463a68343053527b60448431082e022c2cc8d530b36163c1ed80870e5e27b4075837b00aa21e4508874d225d28463cf8875292e265e44b89fb14ea28ec5a28b2d15ba2c845a6948322d2265a044c3db07020dfc07282191422021e0438088942321c4045859907b6443c2c7872f0b36190c30d408b87b63af496785388113022c044800e940f225495049ed87b60e044ba91eb0b32188a295c8d50a5514c60379109029914ae43c874d16962d341a185890a621e7c3e38e370f9a28445a68e0b164614ac65488948a571d341a1858910f22b7c94a8b73152e0ef407f89ed09b2281c4ba861f159214ac64f823516ed281e06280ed01c6065c56495f1140e33842288df715e527b6311889b018a2b24af88ce108a227b2508c173165e2d2c7058b23141a4a5450884bd237d284656f8a79147e27fc381870910ce21a437586e903f6225c44a84072a0e0b7c34393b914a528362de93468a6314c411a834310321d34432858910f22b7c5a587950b6a40bc0498a97077a03fc1cf839d006611441a78b2313db553c5794531868620643a688650b122ddc2db85e70f2e14c4294930d053a3fbc1ed89bc8b1320643e588650b121e524d9c1871ae126ae3009346933b2c4433c8b1e9333208c410800e932f36ac2fb86bb17d6187415f8fdb16b9261e4558b4a92db0b9417d496786a20d4c47185531da909760f9825c90734a54805477b840a001c4e1836b03063c12361c8df1f6a14b6251860e8a471dec327403ba52a292201cc0390076327c50942bf91560c34457423d8ebe1f82042cdf915bd01962cc861a808b186c30f8599106900fe21e92bf241d00d63378cf680332b5c4ca8ad2802f1ecc705401595f21e8457e400f801e021400a887525cd005665c8035057e148c11e8d7b001e021401f9015002e006400a804500ca1fc43fa873f0a5a1d049f589aa8c531a2c168c7af112900d665c800f010a00fc80a8d01229a148c1e0823d1af6005c00c8015130e25b401a887923be1b241a38b870c520b448c890ef041636fc1b78b831916) (ReplayFast.packedGroup 6 0x193636e866d1ec11506a708ef487a30f541d98639161e1f2407a87e70c9a150443c83d08f933edc5dc8011168d0f461e888c916662d1c9ab8dff18ae2cec1d78b7120890f465998b0f10ee2d1c9ab8dff07a22cec5b88c57075e1f240f98c2f2939150632683d50fce0ecc31c8b0f10fe18e458781310e8a04242a08b1d17721a9c33780f519a61b7406291308c9b0f543f383b30c722c3c0ed891d116e193458e8bb90a8219bc07a927119a5247607391fe8c9b05cc55583890fce0ecc31c8b0f02622d0c08d8a6d146627cc56188b707822c745dc86a70cde3d24326801319ba3e8436e9167008e168c5dd8fd9034609e413a82fd123922de008949d02c6271243fcbf3037a1c4c03884bd19ba19b49c647ef89b6021a3f3c3b30c72046c3f380111bb91f9e09888d88a2704c45a183bb076e2aac0218ac285270afc14943e5877612749428cb1020a219c43491131f922e1c6a4413395fe046c5368a3313e60f94599934102650ece098863f03360ecc1f2448389ea137425d43b387662d1c624848307120ecc9ab8b470c0204c45a18aed29022b0c1db83470d92144a3a7c1db23e1144e0988b431586046c5368a33057e144ca5a836f05be14cc216895b12c236344978fd48a6705fc0c386dc8a270afc8028513030a33ca289c0d9122224546c6892b1fa9120e1d99357168e2bfc0988b43023629b451989f31aea36ac15f8e851e623ffc576948115860edc1a3842312e2225a1d9c19b15fe046c53689f300222c742fb86a711922d1433983e50766382c44c865317721b741718ef3123e40221f5c08909050f9643c8ad8876719cc35385f71aea22642038f330dba107c775419b95fe4d04599811b14da28cc4f9813380462c740088b4726ae31e40a9863510ce17ec61d872918120afc5d181af123904c6466887102660c0c58e8b0f02622bfc5998b4709fe293a099c871166604c457f813300462c72099c3e50c7604cc1f584e109d22334438819b168e0ecc0398513222a4bba289d56d1c3a0bc411282e7010e4944a8043b381d21a5430f413391a60f940988aff10e22ccc2998b1d02664dfc59487e70a260eca299c871166604c426ac02315fd0f9643f88cd07ca0fac43888730c761d3c9db871287cb18ec30d8ceb07d61d74ae492db0e250f8e0088b1c833718ec0758621026221cc08c84d501d60f9431d906f221e0f8c111808709ba066c03944d58c76006c00e85331f5e488c11385970fdd046607583e500ae22dc08c8e1f09d2443ca858382823313541f2863b1a2606e42998118943703ac72f43eb91a62d14466887116662ca4372813115fe18ec4398c5315b237ac3f881710a66186c31083eb01d6473c56143eb8cda17dc58e92952a6e00846ae8f8e82e33dd40b843b38266398c8e041719cc647043ca4131a0d604c458e887106062dcc1f5890d165237f45618b330dca180431e8a6d146627cc1c4834710da0ecc555876711a62d1471885f90bf643bc70d8171249a23f20b8c0511586046c51989f3122a238c06c81df06e205c4ab39495143609ecadf4e1b83f608146a088e3067a4e6c47e43b3868e1b941d98f3e9bfb0fac41c80eb08860e02098c8d3168a04c4594875b121a37f2098c87116661b944398ad902620d1c698c5f710d904c656181310eb634c44868b451bfb318c587413187d618f44668b470d7621cc56c887116662b0c0988e8527da10c493b86451bfa0494aad84310826284c0b74dfda1ce515a006c00d282d01ee03c807b102537765878b1d168a19cc5368a3313e602b42f64dd39eae2c3a10bc871042e1d9c6fe421787d257ac43888d31bba374c9e08dfd0c6e34e430d861f09c64c2c26c8835017e412c043833d00a2085c1514dfd802237ae97794249bbb3774af5935d11020e0404580e50d222fd40434ddd882e234c9e0889710e2374e4698011169a4d6c85a8b4496ab266439f43e387c62d5218fc31f04c537265828b93165d37067ef93fd293a2b8430a8ae48a770ca429d8f7a9b77200c75f4d99ab462a5a418c7a3193120be4178831001d33866708b149afb2a8c2f88aa0986b17dc5684a458bee2c8a505d2571629030e0618086874b2b2c1d28ae293073efc55e47df89ea04f2087caf306922b22020c10f00811e363c68b148da310f48bd8413017e062c01f44758b560ab44a4898300fe1b04a1141f78eae56a2085c47502162a744678fde8217042c5518ecf08d21a9c2fb81f722ea2abc33988990ca6105c0a5841083ef3b3c43c83b11d9e11a40858aa314161f7c0fb86d08fbf3b3c234810b07621f7a505c3190da11f7e551825f0da30ebc43b80f50c3a2ac2085ca99078629f476783b100223f7c54e84690da2006c0858c35075e0c646be46d180222ac47678a991fbe2a7423486b10c8a11d450586d125d2058c3ef8d99155221e40088ab11bfe2a9a3efc469148a1f7c71b87e9155e2aa455286e710f243ea368ca0b00223f7c54e847510fa105c95e8437155e348444b879f0da215942c58aa90f522a9452381090e251b463cf80110cc619a403b86d10b72171c204859d0f3213a46dccaa90f522a92690d17d1541282e23a866d11aa2abc6908a99002211d446a8aaf1562282c6dc869124ba2a826dccecf00223f7c54e846925d2058c23a866d15620ec43588073068236d688d849e9b37))) (q (q (ReplayFast.packedGroup 6 0x316a421c0111a2d05be341889e81cb2064754408781ca021a0afc15f010d05660ac808682cb059404340db81b6021a06fc0df010d037606e808682d705ac04340bf817e021a053c0a7010d007600e816e822b007408a401b803605ba089c01b0225209e55792d9160519de55186791541189654a8aaf245a2c0a0b6c5f10cee49e2097c7cf00761f4c3e3812f152a2c842fb854919c624fa097c7cf0f8e2d143b18b49166e00ec59091150fa6209c0ed816d0bee2cdc53a89fb00262f1c019948b0a0603d45d1812e82db29d451d89fb16260cd40b6412f94ea28ec4fd80e90c72139c09791b1028618945578047076219b424e827710861b6a413c7cf15ba1f3c3e3803b10ee15223f7c05116b11f9e35e81051f191f4e3538b2083f307e459147638f8e1f3c01d88cd0a921e7c7058603963a209c59141d78eba22fa098c13115210626439886f0f9e062401d879f1a16075c45741f9963a2c648328af683af00ec766418990de1f3c01d86030fa644543e887c708a21f9c0fc87630fde4af46fb8d7f1e562ed4a0e84b50312220c24f41898bd20cd43cf818903ae1d24160878f1a0217243528895168a33dc581476383f21f9c228886f0c0600ec3e991150fa21f3c3e387ef257a35fc6ed87628fdf0cd46e041f988a221bc301803b0f8e1d6c3f781f927f91fbe88a87d1257a37dc2078f2b02be1fba3f3c90d0f8e21bc301803b0f9e1e7c3f38b45166e524464c8b028fcf1f9c44481312739222644a8673104f375458c47e7947222523e4c86719f1196663c8af68c0721bc3e7803b222a1f1c3cf8993066a3b3444a8b568bbb1aac55145a38d562a222a4cb45169a2cdc5b78b208a271fec2a441f99d9a52b201dd1150076144c0fc83031982226c07687110c3e22241c141f990e2144a071cb4d292222b201dc0110f9e10542d188790cb217742d186030fa6105443c929500221f1c88a81730f3e00ec08d80e91eaa038c13381f922ba2b246248ab283f3275c5288aed15e62ad457086b11972225c67b880308461a1cb1040e39fbe4ff45768a1715c21ac465c8c431002200c4fc8098807700442d1841510f21f1c88a81730f3e00ec9fe8fdf2a02275c5288a17156a2b2c44b8423112a36ac8b1926f0d0e2e1201dc7d30c064a542d184150fa21f3c8ee803b0436094438b81f909ce1e44321952280771f4c20a860300764a5488a808701c61dde3118e730c3d1d3e3418c7e8cb321c42d146038c06168c3e786590e9e21c45a4474f8f3e1f3c20a955c8cb321c4562460380221f3c3e381348bbb2bc45a68add26b63a122d1c7cf0f8e10543cf85a3168a2bb48ae8ac28b4700443e787c7082a1e7c46c80110b462ba459c86b1115e115c83945a38022168c5798b4d22ba2b222d1c0112b3e1fec4558b6910e630b21bac0f506e905860b080868a833ba40708380807715b4270803a882b144c20a95ea8a2700443e787c711b11056289911502c61f4c94a866922321e446bd84148a2744540b1851314921f4495e4513a22a058c5f387d30f9e2ddc289808723d60664af4451396ee15ac335818f02d601cc2ad808687c717bc60142e58c32571c94a402185ca2b0c01088c9168e111c1bf81fb18ca031443483e3161e35dc3378b1d114a1e7c1798705165208844818bf30fc6549c0c58aed069e2b64332887923710f8e1728ac3088e3194076802106fe07ec43488a50f3e2fcc3828b2880430b94561844706fe07ec632889110d621a451989f30cda0f8c576834f06ae0d5456c85130d36368c34980e5275a0b3c1148b1d00422ca425088c911c62d1c3828707133e1aac2c287770f85144e58782e51586319433680c51aed0f8e33680c5007e35dc587403f8332368c34980e505ce00fa172c349068e2bb456c843708d227148ba814b11922d1c1f1866d0a260b9424f81cd26ae1b72289c66d171a368c58e8b0f08171aac86843e386922bb41a38ad911922d1c4e2814b08d245d421b834d069621ac51989f3114a0f8c3b987d516e2102c6fb82c102b6057c58e8087001e1aac250859f11c62614280c6591216155a1f1c79f054a0d1c56c8879062a57721e8c867112a180c38143b38d4e0f8c9ab4257876618e49cb8b0f0a32046c12b8ad9080e0f440088b1d0d4e19bc7a4801319a61b748b385a30bba05f40ea8931131d0f461d98639161e1f2412b8ad902064e5c203851301ea1f9c28c811b14da28cc4f98b4726ae3a148348aed07a2150456183472b1221fc3378681163a1d3c1f38051116e24746d08501039a075409f8927125203144138c2b0c1e270c269491d94da28cc04c9504916f11745c388b08e9f19b45618aed086e4e5c5878a6d146627cc55588b7018a1d3c452879f1ec22fcc9a748b786de183c5dd8fd890ff41a466e86dd0db62eec0ea85a3124e25e42834541886e0f748738c6503f60314073860d0cda3d840658b3b0f3e2fcc6658b2887a34d5c12b8ad9168e3a1457683b30c722c3c0988b4320d21f240819397080e144c28c811b14da28cc4f987eb0a062d8c1e88ac30086439c55581fb093a09d440890a287a34d5c5a38a6d146627cc1a39589264a11746c68099131641049184257876618e458787c901ea1f9c9cb83d507a2010c56188c9168e4d5c62b906911f2095c5998dff167615045768437138a378c6e181cd03b6) (ReplayFast.packedGroup 6 0x100456f4db986561eec5c74d6b963a1fd458d4cb190e232c2689d215167132c665883151a26233490a4d13919a2ce2658c315119a2d1a646cb37168a1fcc59f4c53a9222cda623c8190f2d2e6e5cd8fe90cca19a42df800e973705a45cd4133871204ca5fec87916652fe61ee8e66920b24142084a69870608a45fc838094c3211c42782d906022e02496c0d9000e55e245ec5570c9d113e227844d9b46113445e444f925a2fcc076844f23c924b6530892d17f92986311892d89d2543a45ecda30d2622841148c8d0e31215e3db87048b9b1aa433885cd0db51bde27f88eb196229f235ecdab11f513e62fb86bd01fa18c2239c68911310c2e394830b0e490fee1e7910e80eb39dc4488e1f1cee233c03a88570b6613e437b892d07f6224472780391d06227445e8e050d6e11cc3448e3120aa226471f8e8d030652046b58e5090af00e46c7892d07f6314c72740759d2a24b41fd88911c9e00e46c7889d1a2624b41fd88911c9e35d444e80750072363ca3a8c471cae24b41fd8e4f09fb298445744f98072363c49683fb1122393ca3a8c4709f21ea427e8e95113a215c6ba88af1cae29860d78dae90af24b41fd88911c9e13e474a889d1c0a1ea427e8a690072363ca3a887d188e39dc3cf86ab0d6e215c72b81090d12074c82a88990dc6060c2e58a610fe221941a18db9007a319a530d4750e4a22b428e8c5d077a04aa27ec92d0072363c4488d1309fa173c44e8725002216cc74e86da89f322441fd8e4f00ea3a5444e4075964e1ec4530892d0072363c6238e831a264da41bb89c11bfe33d46fc830909f243a4470905500e9344606f814487f73a54448889d125a00e46c78c471d0651d47e383fb164e29843d88dff06ee33d44e086b7061243a482a954718b90fee4488e95113a24b47e38519188e3a0c73b883d0f521efc53483fb13f228cc344817f11310fee7028fc707f61adc5198d8d0d12262ca4643fb9aea426c37040b38d4e19cc44c82e30bee18c429986dd209221b432981a30166322c1fd92f89a0719fc717492d9cca00e64488e771c3e39dc4488e49125a21e444888a71a06215c688846d1d2e00e2715c46d02d2103a681c89110f2230435586731aea3e6473e492d925a003c2cf8e771122233c44e8d0310ae3a0c737492d9cee26643cf892d1122233c44e8d0310ae0cec43285cb1495340e43c80111a0634467468891113a31244604d0380221e7c73b892d1332224443c88c11a0611ac007859f1c56393c2f18e749a07004443c8d03007338fc44888c1076e227474186b1197231446d58d75057e00e477d847311f616c45938dad0f7e3ffa681c0110f3e39dc4968999112221e4460843116d610340b18e9b0122167c7158e4f2546178c6818d109c57224444e86b11c561a2473e4e9b801e0b3419d82b32ba621942c980729d2f05a45b54e7d9d0636ac73e492d91223a54496889c9d2b233c73b4e8d95d61ea4573492d9cee1d2c4968e4e9d071ef43d78b269cfb0afc239407d933201f439f4e75891a2192739c055261939be33986ab1aea0afc36e89f908e539b604591b312e9399659287a91661398e33c80ac9cc33f7c5da4d0986a2342272ec21914213926467889c9c8726644324e2b8d6222bc15f8f991e623f446ba84729a070d0c432492d8d623bec6ba8f31125a3e64681492d8d62161c77d88ab0d12340c4058c1509f627bc59386350f7e23b480e892d0242267a681c8ab057e22bc73b883d112211cc22f81af118236bc83387a90f7e27bc681447388e62c9c3df95c288e71ec43d495c0807b11cc6dc8e432c0e0eec46088792782233c2398d8f1c920d6444e8e2b1ca2307401e85ef07c63954ad6889322ca337472b8585164e298459288bd25563e0467a4e2b88e6390cb03889d076238ac7248db90776230450d910f03f6105c72e4e5f89c6188272ec0eb1b1e2264336900b0c4637a49bd4e578f521efc5348a331661395636292829c9311cc6dc93c11c9238fa728cb0d0f522c22727cafd0f522be2724c3c11c3d11ce55793c108e623041dd8e1e88e72cfc9e088cf113a546c7bf447188e211cc0074e2b9c561bdc6dc83c51c8b581c721c8d7278138fead88abc9c574f045578a95078a387e46b96068def2a3c3d48a8a857b17dc15e8fdd00121bda70dcc8b0a5e08343844ddb915e0afc6c681ab2119370626688670e0e31f4105820d040a3d4c4788c8b0b0e1604308852701a6012a6bfc7470211345e10287069a27203c5ed4d05868e0edc680c4251c562262679c74d0686339e86e886499831b944368c0b06be225a62dc6ff228530be669860b1f4244825dac87117692f9e5c8886919f12ee62d0839c976b235c5da41a183422bc25dacaed15d22334acf4b8580462b82390c8690e420e725b9c20512e243aa5afd0f11dc12d66349938c96af16cc1808d8c94a31edc1048f968343275c2f8866f0c1a22640c1860b112a161452882e31916247c32980ab02aa068436e4a6d970623f45ae8a7721c1293e3468ca294771a2ca2f8cdc946740aca954a17802e2bb24cfc9f903a9264e35b89f90db9263e35b925a815b02b489c4979869a03341b7497190ce21ac5af49319f721c14381820519cd056602081590185242ea3a9580917f55ec83445ed8c0217b244dc869222522263728d04897f004425f48838022)) (q (ReplayFast.packedGroup 6 0x239443c842f1d361824384442f95be2a5ca0186d500cd059e58a86850d022d2c5a38a7913fe28fc564842f098a059c43486e518b62ce443c93b8898b386c30788671a2e3d4a217cac9162a1a143408b4714f227fc51f80cd0c12386c8968167885e2c5446c800d0f3e1be4262844702ce47fc45285bd018a19b430844c5962a00345a58b4714f227fc51f8ac9098a2a5c4d983c301a635dc89f44c582362b2458a88d9168e00343d08b410f6a1edc3cf8a2f0e6a13148278a7913fe349474a857c8e6b27fc5a387b714f22c543d08b410f3e28fc39a90eb185d1cd63368ce110f25294a92457d9b42413c53c89ff1f42182c36e84c71d9a1acc723890b16711316336915f19c110be5648adf0e6a2c520e7c3ed01f2242a0b3c8d9168e00340b381ce85b3131458a41cf962a1e7c22388a50cda073c8ff80c50989073e58a879f088e229433687b50f6e2d2c4ff8a3f15be073c36d86dd108a0b649f383bd14aa10bc55883db1cf62e843c690e1023a1832217c23b04ee09cc091913c85b32c5453c89ff152e0f740218ba115620eec4a88eeb02fa13120e7c79f088e229433681cf152e0f745178c550701073e56f879f088e22943368a0515be2c543da87b7169629e44ff8a3f077a334c66e86af01fe03442638a6c82cf2364006879f088e229471f8166834f33e411f839d073e0d3c701416796461a6c3368ecd148a004c01986dd0db613d407a81cd0b96059c51e91ff0116014c8db41678c722fe2006cb4b168e1be446c87050e0607ec0d3817305b2176c2e9800d039e2b24223842f152e074c36e857d1d9a1a4c0b3457d91b2111c2178a97162a0344262ca2f0c1910be1ee837e839f413c1ac8b05097a2c54217864500b629e451f8ecd00262eec36e8e8309a2073c2618f34885f2c8c3499583050618e43529353152d00365a385db160a05cc02d84bd03f62d2c37c89ff147e19b436986750d0a2c8c58a91472b06059c31c8ac9254e453c1028bbb014e003216cc17300b22d2c5a3870503f61be453c8a3f109e211c18082d90cda060433a86850dc22c8c58a81671592082c196894b0d662d5a0b3c891088e4e247b0816685b3211c427830100b21c140fd8a7913fe28fc37186db03a6073c2d28a9700fe2d744a7832d226a07fc564844707ba0e1c0758c551f6a2c520d3cb4716961c140fd870314f227fc51f82d900ba15d42c184c50afa3ddc3b586e3109e16940d383010132352403f894f065a44d40ff83c504d22b24471938b15be0d4c07bc0f707390b665a58b470e061c140fd88d914f227fc51f82d9041608141068ab114c2322c47e85db11ea013c2178b1514d63d4c6a8442f8bb62c144ff8a7911fa25cc25e860109a2128c4b080c5085e2a5c53b8639067a368c30d4a7787ce01446a082990ea608d460f8b38885f0f0c2174961a28e004c591442f82561b5c5dd42d9968e2d2c38281fb0e0623645648447085e4e2456f82d9094e128c95888eb152d0b660fd844727122b7c3008a7913fe28fc16c83b107b60f745588a97041227a447e835301ee25cc1ce84d104d22e3a16cc1fb088e4e2456f860114f227fc51f8387018a03ac16c8a9711fa25cc26885db14c227a407b922c85b3111c0fd82cf05b208246d188491562229404483db1a260e1c0768f60885f23645648447168e1c140fd842f04122f44558442f8e062c542638ac9088e1c140fd889114f227fc51f8c8b11fa24045c18961085e29dc43685f51ea627a40f18ab114c20f6ca7185d318962b7c579931907f929de4ff8a3f14ee0dfc1e58ade9d3707ec53c8a3f018a0e1c1ed83dd15624b9454b489f884a1a2444f4e97a41208aa18ec46b063a1594aa74e9591da069c7fd4bb9977255b203bc077059a198a746c74502113a0e2838f2309a139f63758e7786aa21b273ac5d30fee5832737c8ed11fa249447184a5035901a610583c100d2215c16d912d288128e651c88991699399e0bf8183025539467288af29ccb007c7174e3f8d2622926fec2f1032e01ca5dcc21b044a01cc0b090128eb71aac58e447789ca15321c5ccdd097a1b6caa59068831355f43e795530e2612dc27284db0122027c717411991a604641c5890d2bd604641c5890d162a1d6c0c48713195212f43c6860a83130e2c46b883110e206221c5c47707162b2446b8b4710e22ce45588c89165d0e2e438838a8b4303ac887862109c648121c5cb3915620e2c11f8f38871704645978b390dca38fc46b88d3168e1ca494d87ff1e721b945a688d7168e1ecc6fe8a7913fe2ee41c585a09bfb32fc4368b151bfa29125dcca7913fe39643728bb9080e040c533835110d938fe5978b39156229e44ff8a9710e62b7c1dc80ff047e235c5a38bb98a6e2ee26e4c017164512fe46b883082332c145588119152e21c459c88731c7d046646b8118893312fca379294823321cc3f6860102322d1c4698b4d10e212649ac47ed91ae28bc58a8b05168e234c5a68ca91b921fb43a18c628fdb1fb458a4e57897a415a534c0eb14d139466948ac89c7f2b7c71f886729ad38fe56f84ff11d538be3cb879b0b8215ba418ce2f162a20c44868e3e90632d045a38e2f11a62d343d18b1519622cbc6bc866d10622c1431b8e4f8c36392625e8e869c7f21c4a1240fd81fa03e45b04e2f9682234c5a3905b1699387e04893ee8803) (q (ReplayFast.packedGroup 6 0x2f744488011083a226419a860102623b1c25f8e7122ba161c3cf847d06b2278c71885a907820f0c08588cf163a1eec5c188fd11e625cc11e804b15ee176c71a45a9802238c44f18891083a226419a84bf1ce218048ae85870f3e11f41a48bc306da0b8448088fd1916252448a891f119e2c747118b1b125a437c6e384e909c247b471744bf8022233c20e915d0f662f7458e41318b5204c425f915d119641b43d99023162d131617092e3080104c625f8131002213122d4c4bf0262131659788d7294e2d1a25fc131098a16a40088871097e0044181863b152e10743b1956d10e607ec56f83b51b1116a620e8131119a224451c44c582621074448834910de04643ae915d11321e7c336871503f60dc4062861f195104c646b847d083a457444c8587098a529c8778cb3026227cc5ee8689120223b44398949124a2b646d98457076a44dc5e190df219615de03c8156898b21c420e88a7113219b48ae879f1fea0d241f88bdd098a00143ae8603085e188c27484e10aee2ee438a8e811cfe56822bbcff5083a229c44c866d17ba21cc301834922ba1e7c2178623090e36cc0a5930a898b229c592948f10e652da23ec41d08fa2f7452e447d8c8a0c6c21fc6b11df510be062837103f655b2200c6fd218d0fa62538fa687471c2438284cb21ea44b473382db191502b658a8b4d0cf229e44ff8a3f11b220f405642178952193c8348577096216a40a0c4d31e46141a04bc011012e2cbc46b8b47023257ac10b88710c761a4c5a687b3252a0b3c439864506360cf459c8b470232099c3368a3f05ca2c142ed814085cb1d9c028820f0122333210bc01111ae025caf58693169a1a4408c821710e619b47368e512a9e1144af841418db6211c42786b30ffe2d5c40b4097812e21cc172814100220e8c5a680970cda236421783e9252a089438d861923362b2444c841d098a2bca1f4c011169a0fa47288899044e105ca7143e980222d3444c841708010b960088141169a23641d180970cda226420b82e5162a0fa4200c6a9210a10fc973847d08010fa69fe83cb070203141f442e5802205045a6866d085e226420b83a3252a131417293fc898b0e8c008814114ee2362217c141002234ec5a643a38022050421787430e8223620a0c097074621e421740978022025c217814107462d32217c0110212291408c42e584520b9438d4201897a222a0a0c1410022025c100842f060620c494a803b044a55b2217c0111bc908060088891023223620a0c011012e2ce456f88e50cda28fc41e82011696050456495a5252a2c546ae8c592ada1c4c55881fb097a08fc139917d0c163b64433886b13ea1c9c3949433073a16c40d7809a8403004408c8325060505061ac801102822c541928a7727f905060088adf068e224404b8b390df219b44ff8a3f0c8a0c6c3008fc31f422bcc93e8d5d085e421421f800f033e11b40a086a50cb61b6c36e94030f3628bc9a3916702360a943f58c7920d22eec77b8eeb16c6331c10081f0885f224430084c487472e343c695c8864b4a5434a8324812f025c2178871074510be3c68886874700443368b4d11b21d04ad292951aba1c4c25e9346812f004404b8ac911aa1d0439a8a970cda0e8c58a80d307d32d3491386108747025c3a0801115be4a5434a8bb7044a10ba04bc0110e6a025c349929511b2243408c875d07d201541d1409780221cd454b866d12c22e3434c878d17e6112446993552b92025c6bf888327f9258600895eb11b11cd60088ac915be258408c8ab102360d1c472866d13fe28fc322831b0e6a2d1c46c93fd0d262e3434c878d17e611249aa8b15059e2744ab68883160a07ec5a08cf70bb60dbc45c86e301aa254404c8e950fee3a9a39ac961085f004446a8b4d02321cd4472866d27fa29dc2178d5d1ef110be00893fd15920d1c0fd836b082e10bc2624a77a52a1a54ae487dd08662edc2708e1d05ce29b60b5841292c300443a38a6d0d264a5434a887112c129b60088747280a2d34535cc63162929163ae810891cb0044472803b148a12fc5a54a4591ca00445228ac914d621f46bf879f280a34e45a648e5802229145648a6b2ada08945c692952bd62d2c6bf88e50e2529ae08c8ab107822d2a522c3b1002229b45358229044e2e3408c88d90e6a4dbc52291eb2ae129ae535838694db00445368b4b2b1a0462536c199002221f45368229171a01cc2cd859711b21cd43894a6d87620dfc535d1eb2ad92916967936e93572b7c1dd8ab091cb584443e801107822ac44728b15252a1a544b0c225176e2362472c4bd002226ac5a64845a212222c1c2478d80221a4c25e8b150cda28bc30546a9802213145a68ca916820fc44ff86450636225444c87af0d524aaa39ac74102111aa60089165162913160088b4d162a49f40088b4d19522c5444c84c50afb0d846bb44c580222c545a68b41195222543d889ff0c8a0c6c7d08a3f145e182c436858516cd10be21f9085001e11b4200ce3902810b663a6810883db174c35486da812f0b640628b1501a62b2446c8447262e2ac40648891012e28bc30584bd110e22945f98adf02362d0453c89ff147e19940b18af3069e2814a01840110da2794357823b03da2d820b3cb151696236433686810d0a059c22388a50f3e003437286e90dce2ce45a083a91ec21f5c3ea8ab124ee) (ReplayFast.packedGroup 6 0x338a027c2d7004a1e04027440386860f9c69e43f981ea0fe2200c75f24190dc60af8072863b19e466e431b879a39a2170c22705b10b5e21f82d685b3111c9c442d785ae29d418d867320910b5e4648a7883c71aaca6241d781a631a20c4c0751129055e3e38c46826355f4a1a8d6f0f9e1c4caa981890b1650746d1950e823342b419640b9a32a1b72057c3db1895028e18e80a30aca15ac95e8e2b001d028e9048498812f058c5cd40838dda2d02020c8710106235c4188b4702322ce40208b2f0eba1d8c0eb87131b8a2c12020c8d311ae2d1c5a68dc911ae2d1c5a687b316721b940418041012e360430d4083abd62c8c58a88d7168e3b3404188d3169a318c00b8b2e810704643b38751281e2c12020c87111ae010431b8b05167218ec02a8a9702322d1c41888d3169a21cc56f8083159251a459787b31a16025c05186a51b05028e3318565011501060208b2f11ae234c5a68b4710e20c0c6e4404182321fb44698b4d00821c8c564408396722a5c56f89ff14f218dc582807989fe03fc1da8c9f11d613dc6c1897d232d01063f688910c6e18f46548c80800f0d6425f8fdf20aa099c020802908fa10741a48bdd22ba2264170858711da1314492886d010601e400381e320e9020e20e8899008244dc9cf81e30c9601e6020915d05c2107444c858708fa00a4480894911fa24dc47689250692084465982af0172055c03c81ab102d01061a4841d06e2009c6c483a108fa457444c8587030a028c37c80af008223b48eb8925122e020c1e1886d0efa0ff420181ab015615dc0ab408388fa0e8420e889922ba161c1a48371004e028c37c81850082475c05784bf02622d2c0418adb10da115c16b4083869204c4057847d0742107444c915d0b0e0dc401380a30df2061402091d70e361c743cf84011b120ec416c8a9301a60efc5888aad01063b5c73942d982360e2425f81311696107444c915d0b0e0d241b88027030a11f40208b8312aa0b646c442d78efa44da020c41d11321a0c1a4841d06e2457416b8403015640fc0d58899030a362402083c301b2244448f8bdd02ad01061a4841d06e2457416b8403015640fc44c81851b1212fc0988b4b1622115c02080d91226255416cc6cf07910106200915d0f3e028c0988fe5069240fc25f8b4b08ae2b6c22c841d06e20b5c20180ab029606ac05780c51b120ec423e811b077e015455686fd0eb221e410d87132b722cd4270886d0de21bbc39a80c30b3e010400740af81460d2420e837111320614336915d0f3e10040628d89026211f430280af085e0b5c81f84030356192c0ab8923122a036408d83c3077e2c4458f8aad05b23fcc3f08642885f02bc30281850cda161c062802711da245c06c811b07861ddc58840a3869210741b88899030a45742c380271b1212fc098847d01461814057842f01b20f0c1da8a3716962cac56d90ef10f22cd42d483ff1f8e3c2a2d4c8ed124a19b40a5864b02ae2c7c0cf866522320b32217c41d113245742c384bf08fa0d244888917123e23b487782d7207e2cbc201845b0c96055a051c349083a0dc444c818522ba161c0138d89026211f443680a30786031c51b8b2b225a555a051c34910da457403a8773083a0dc444c81850b0e009c6c483a1097e04c423e8359085e2cac5138b2f23ae51c416b903f10f2100c59280ab0de21bbc47388e9124a245c4a480a30aef452406c442f883a22640c2915d0b0e009c23e834921de43ac4768901124a245c4a4892d055e19e42bb4401874210746c4813116860f0c54883b715b20d241b88891113219b4062953d0c3e18e409943a1826211f420e834922ba22647118fe10b0e0e84300842f0c8a19fc2008d8906e2009c4768901122e252449683c31d8d1006217841d097e388c7f0889922ba161c23e867f005224044a4878d0c9624e41a4835910da29bc200442f897e0d64537842f0e8645743d9841d11323f84711888a885f0fc41ac8131097e45743cf87b3083a226433683a10c02161c7f08e2308fa0d244fb8b1f16564e9411e8d7f0e2a10bc0fd8ff306e206144768901122e252430c892c874311f4098888713ee12fc58883a11232247c93e8b4b0b52107444c915d06921b3c44183710c0a03342bb886d01460ffa443c5a9097e45743d98fe1083a388c44c8743110e2c54367888b910605eca4f878d03c642a44a34883805245743d9841d1132161c7f08e2308fa0d244768901098a249449c894910da08443c680b91105221e3a1802922ba1ecc20e88990b0e3f84711847d069249f41d08901123e246449c878d0aee0db41e08211000e220e0f194d28aef49f420e889922ba0d2430280cd10da055c0d585768e87107425f889922ba161c7f08e2308fa0d241ac8d8906e20f0c013818511da240447e8925122e25244968605019a21b42bb80a3147e4ee443c91851671028e22c845b014629022bbd137273e15dc05145a9883a04c425f889922ba161c7f08e2308fa0d2432291490cfe267458a89df143e23b448088fd122e252436785a91b120dc41e1892c8b53107444c867f22ba161c23e83490b521d0a40bd0cb226d1e3620e834907fe527c18290ca8e8713144364735946e27dc5b0471b9e322cd237ec75906860f4c15146a9818a18043bf80af09ce187c06c86198236190a2d4c64b1e96078ca4f44bf883a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc61080c28c5b41cc4378dd5008100e601c88948c0b493c5968b13139220943834545a412163473245438bee1aec67145178386352a26bce7915dd0ffe9f08b38801b2ce459786e500190ff603681dc834322ac6fc862d16d22b9209ac091289e3282056c0ad119219dc056874300860f7408d8519119e04d20b3c0dd070104d600883351bba04d40b381a1086211bc2068db505f30c444b6416780221f4c008833506b23b6c44c8895050e0ff209ac2d7066a1cec1f8834f02ce04d43e988951ff210843dc8edb17f60ffa09ac3f102ce0cd439d81351ff2108417c43ff80be25dc3a842f98c62307453d4167866a181444c87d3026b0b5c32583350e762c8455789fb0ec62c4a056c0ad026a20e422192b0826b0b5c32580ad0cee150c1ee811b0a3204d40b382f907fe3eb46d584a922a2279426b8b13198a1ac465c86890d0e202c2e880992a05135e16b864b22a236ac8d083e30bde2fec37a86ed11de35244bf878111c512a643586b118120e4c318441585ae192c1a9835110d21274521878a87ff1514254834f0ece105c218889915e10be628c82f9082e4b3c218856507fe151444c84a9069e2bc21ffc66d29ee0d3c22b8e8507fe1a940a5866685f314643be82f90a8a1ac462488af29ee11447158a0329b6103c5bb816b0a2e135c51642f98a321df43b38d1f10fa0f8c6d58bfb0bde146430784bd0b061e341a794f71c560be43f68e8d082a1c4a17cc2f908ba0afc00788ad0d4a15ac3f88bb316ed1fb616b864b06a60d446a48b5d0c7a1b0c2638d6c8f1b0b5c32583e31b562fec2f7915123420fa46c688ef16ba25bc4bf84d31f721b943c0c10321911df633687670a891dde0be887e8ecf2e8425447518c1645141f4858509a512a616b864b22a2464c7cc8d8d12de468482185ef17f6337435884a922ce18ec2694545962636ac35882bc82cf150c33b80ad026a14642238167080a19b44508b8d0a8a1d446248ae28ea30b5c32584470c8a0f745d0919322a21d4422b8b691e36303c3f888ff0f2e249415281788ea30b5c32593851806182c35888ef177618bc45f897f0a0d151687382bb043a2dec5364405888e49dc7b041678c9602b42238677026a0f740b38b0d13de534462485ef020a1ac457590e718ca039c3a8863b164d059e46a84470cee04d408d8519080a059c33688a50f3e151422e845f0ece1fd48ac4767a6ae2c3c1f186810d0a24722a2cf9526791016662939682cf19dc09a88d507ba1d743068cc5161d04d608d8519145e04d446a844707ba21f4202866d02ce22945048b2e880b0f7462a8c64826b0b5c58a89ff10fa23646548b4d19ba20f444c858f285a2814171858517063bac4c680b8815b19dc08d887d026a1d0c2028b2311aa02b2202c11b11aa192c39d8ecd066a22bc15f845f057a2c8458990d118064b342a2817701310af632582bf1aea27820d0cae503422b8a09ac677008614642028ecd07ba046c39d8135088e0af48738c65018a039c3b387770cda1dc23bbc8a517e622bc0928e088ee318348c08b068ecf338462a42bd85ae192c39d8ecd057a27fc5588b2319c22c54579876393fa101c3b8887e857b192c16b8e85115e22ac15f8aed15ca2b8c22f88010fea23bc8e68989057910161ee887d01d6319446c43fd85ae2fec3b1417987fa10140bc90208ec7459495546778cee1d8c336900b14e11d8e33b8add1132105c1ee867725621dda33bc44707ba19dc5688c65256203149668ace8e1b232456f46778086111c3b190588a87150c1dd804307ba19dc958870d15a21d9c46a83bb0eef2b3c5388381018a32b43064767802221f456c88d90ec70f74632837f01ce07ec3a88ad3024a353c56b8f6116e22dec5c6821d01b91c362a183bb25622b3c1ee866f0be218343868add0ebb0314632475197e65062386cd1f227119de2a183bb082e111c2218add0cee20e45ee8ad08cef150c1dd844715ba105c53888988a87010c3a183dd0ea2150c552875d0cee2abc632837f24ee03140fd821d0e1a2e3446a8f611556353c554470d80861c3233bc75d0a861d0c0218aa515422a6c08d86770ec6347444a8aab00ea2de4860833315391d8e3418aa08cef0b5c3258aa113962a8c33b8d1d1cc51d763a883dd0702037406280430a862a943a8874315420f741bf81fb024a1cc43868b7b1552353c55588d5155e00f465f470d95422a8c6be8f1c8a87010c3a8874315420f7443e837f0702088411480c501ce03748b981f715561d749ca8543154e1d8c084870d154635f489c860d155e19b4065476389b61c4cae5911515524034687454389b61d142858c6f0a8604ec2a3475d83ee2aac26d8a9b0eba2ac45b48f650ff62aa455387d113a11d7654d834f07e200446be8875154e1d7478c8aa88ebb1f442b195528ea31d0c0218447155e105c69047438c7203ac9588e5f259d1c8e0ed849e8e370f6c5f48759044e11145db467f9fe208946d1457b85ae19cc70588990c9e194c171857b02f2475a325c64b144617dc852464b802228fc3588fec8c7b0d4498d463b85ae3e3408183e3115e0afc1c990bc8c330584061460595c62bc48a48ae48b532a2c4758ad28aef0b0c15d816502b6158c03944f7892a126615082a304a24a3a23ecc2d2bed10fe8348b12885f1a2c770441d81fe0e741cf886b0366) (ReplayFast.packedGroup 6 0x1cc04a84d91852093c9ee8d1098530a7c17682a08bbf138c2ef854c981f2c8419a8d1c97f31a2431e4be990021df25e8c8db07bd2f0e048808d05992ee63b38bd7048d2ede435839497672f944814ba394ca13a40454b9b877254625c6cbe526952e2e35286671d992e265e587669707017c4bb4b7996f2155a4d0c98107bd1f1630c89a10f8919fe3af867e87c303ac6d188a307c12e0610c919a87c30f8497f4b7d810e187a17bc8a505ee368a5bdc62309d24b3a33fc8a10cfd2de64a2877c96ef03ac1f0822707052dd63ac83cd879a4802247c48f27152d9e074819c96cb1fec856884891af32c446b4b6390f20c525b0c09107a611c46274b5d840e108c8714b5793fe27ac40289ee94f308640574a77967a2b041db8ad6932f1eac14548d7932e2cf244dcb4919662caa1d5c23500ee0eac05342f185e208741e7816690e31ec43d783de90df53cc3538011163d0a267678aad05122b6a316c22121cd152643483bb093a226c5c38766872b0e54319403b91a618b4437803b10e2235c2a44a73857201ca316ca730bee21bc01d8ecd0c5a338c437804114e600ec766862d14eb19cc2fb8407057929ce46b803b10e221bc3014a6f824a1e5a536c78b0ecd196632c8b1894cf1f4c4924a6398522c2a363c6530c9e3a14363464b8f020f7a31ec76307bd18ee325863c85af192c31d407985ae01e239ac2d70e69131616b84c494c30b5c8eb43a385ae192c1d14a5d8c960b5c61741cf85ae073a0d3c64b05ae069a52dc2d71dd5295632582d71cdd01a616b864b00d1294e32582d71b81293632582d71cc5291616b864b1bb503f632582d701f9290e16b8a6094830b5c70d46bd8c960b5c35e453b85ae192c29d493185ae192c4984a3f8c960b5c62e4a3385ae192c51943e58c960b5c1f244758c960b5c23a46c38c961b0a4b3c2d70c96259a4d9c64b05ae26ca51cc2d71ab114be16b852e8ef70b5c3bd4a378c962952516c64b05ae2e2223cc64b05ae11e224ec64b05ae12720a8c2d70c960542118c64b05ae08c2513c64b05ae447a14bc64b05ae0a5a169c2d70c960b4a363c2d70d8d0a2e16b828a94470b5c3258a4c8bab0b5c32585d488cf0b5c325846682030b5c0804a1f85ae531a504c64b05ae294a120c64b05ae09024fac2d726490bbe16b82ee91b7192c46d490b85ae242a4f4c64b1ded278616b8b80937f0b5ca2048558c9621524cec2d70c9655a24bec2d70c962e2a4b6c64b05ae26fa4b0c2d7230d24de16b8c3e87e70b5c32583f28137192c04d492d8c96333a48ec2d70c9632ba48cc2d70c9631d2489c2d70c964c620a7c64b05ae053a488c64b2259243632582d725f5174632582d70ba119f616b864b0cf9240616b92aa91ff0b5c95448fd8c960b5c7d848fb8c96497247bc2d70c96478a477c64b05ae3b52476c64b1e9523ae16b8a7291d30b5c325912491cf192c8f048e58c960b5c4f4489b8c96226a470c2d711c1238e16b900891bf0b5c84148cd85ae299a465c2d721d1231e3258fb49117192c7a9488785ae3d8a442c2d70c963c32441c64b1f71220632582d71f4521f616b864b1f4921ce32582d7207520e632582d714c520d616b864b1e1520c632582d71ffd02663258098902f192c83b47ed8c9640ca3eec64b05ae40623e9c64b11cd1e3632588de8f17192c47147818c962df23bec64b05ae2d723b3c64b05ae35223b1c2d70c9636323a8c64b05ae23ba33bc64b05ae23fa03fc64b05ae01fa330c2d711d9186616b890080bf0b5c02f45c385ae23f22ccc2d717050f7e16b8c8a86070b5c52d42f58c960b5c70142eb85ae192c47d42e585ae2e8a03bc2d716c500ee4388303007601dc486886f11a60bac1728fdf176a0bd446b859885eb1d4403b42e585d621c4181803b0c6e0bd403b862d10de010443988d724321ac41ef9295067a0b946cc8e85176a4af4a6d845116e90f7e437804111a621c4181803b121a01dc46b86b110e61664a5642eb90e20c0c01d863705ea022c17542f58d223042175c871060600ec48688d700ee21bc02086b110e621c460494ad197211446f687f1024a36f203bc8d710de010443892ee807721c42e1803b11a601dc30c879f0fba0bd417582f3269219841ef837e8cc321c49c7866122ba2ed2330c86f196231ec020461980ee00ec2e1886f008255b411482e705e2186438993ab18ae103230cc0770b8655b411282f105ce08a401d887110de010430c8413176a235c002938e8c3321c418185c309c201dcab68225043e08a4437816b1cc101de01d85c310e20c0c94a861900ee4c2c27488350ced186601d887106064a5430c930b1102011230cc87106064a54440861a80ef2214389403b8b8621c4181803b2ada1d8c94a88c722be01dc2b280730cc203b4110861902c20a3c809466190e20c0c2e1803b0ec64a548af80770aca231cab6866100e621bc1158e61297e058c6bd8a348ec7170c01d956d10de089411482e7043e0bc45bd8a6d1cc1170e46b886f10e237ac469887110de010431687510b323124ae8459990e20c0c437876300e2159491d92cb108601dc74085c30b322ecc3118b65017d1d8e43788712a9e11ac236800f11ee15aca6f475190de01043588871060618b43488c49176a335caa7462d90e618b446b8ad88cef220430f46619772089410d828f0cc2)) (q (ReplayFast.packedGroup 6 0x3ccc36d85cf096219cc705889905c614cc530805f131202cc37488bc860700ec1818642896319cc67b430386062a6c0088c3515022b4401980f91192004c616851915ba12c47058ad30f3e08f2194c79f222a225c076910c8607233c0088ad1148a2b4c56c8303185a0ca25acc8c915b90ca60088c3510ea5352181c03b15b6099c4e9863909ce2a0475c8c2d09f200cc00983ed01f22d6476b871915aa07ec5e38503060609cc13a83290656048440b86e096b31e7c3e78e0b15b9291646488cf15b20044568801715b912c64e98add0ce6382c32787bd096202ca3f6cd750db6225444c87ed0b0224022eecaa300222ac2000c00900021772521c68d0d16183c1b7836d18b6079c21190a90b850096012802904f126d63dd8ed9112d25b61e28f8691a7323c455880f106a22ba42ec24b17ae170a3e9c34721c119c602e85cd1eee1ed42ec8671109e1b6c18086ad065a01fe03f894e8f27382c59b475b8786225c65c8dbf0846203440587f505a224b22efc5df0102003a368c85d093d0b4634382d0863f43bc1ef42639582034c547426184c2098c18f83211d851b3e3e989168d3b155c0d64653839a050a2eecb8309a5168e8348bfb198e3d2229ec6ab115e0afc7e38653035628fa0aac0ab02ee055229ac421106914c695391c0854f21b43c1878506aa154c2a882a70c95144e0b2840e8a1f401448844ed857e1df2244cb13066a364a17bc2f7168908ee11d839888cf17441ef43d998261d8ca7d43a3818e220a1bcc4d10e0d0c6678180990dc10c5e43c8adc85ef0cd45b68cf6856b0c641ec426583e6097a101c9430ef907e606680d50c95077686e8798819f1d8c43840a39012233204bc0a3012e22843e78b710faa03b4996862309da007c0458730812f028c01f84471192234c46a8e3f114a0ae46d1844d012e0b9c15a82d904ca074402a853d019e52b40cd81a0819f2c145a38a97165e003455880cf0bb61c047bd41d187ba58720cdc5130eb5033e5a58b0516722a5c5588adf047e4b6204bc0a311aa232422388a50d3a368c9588097019e47fc34d808b089a38fc01f87970fe2068459c8b2f156233ec56f40cf8f2e1e6c9b385c103ba003ca74831706f2127a04bc8c911aa1e5c3cd93bb1ba100fe2238097019e223c6d182bb25921b44245803f18c9033e3e78b710faa3af4076808b091645ec092920e8147234c46a80a3040610dc04b848911aa234c464819b0146080c21b8097019e19b46d182cf03f20aec45083a315ee2c6454489e303a2176c3fd898f109a119c1938b1705ee313c112876e874718542ee41f993e62bfc5488b330eb62c7462e8f33131e436c1f688110c79033e46a80a3040610dc1d180971192223c7b089030f3e05cc0fc84f3019e2bfc599875b16523ccc61d92ad177e12f42608205041a188c1ef85c3018a1e04476834d1489025e34980971ec10e8e5618fbd1bf22aec71f879f0a61080e05188d504060e8c7de8df915750e8e46a88d30336028c1018489074627cc57f8a9116661d6c5768b1d17d63f1c1e183ed1e660d2441a82cf254a368c1408b288747235446980a3040612241d185dd0a1e14d4140450f9192234c05188d50336080c24483a30bba143c7ef80550ed2033c3cf86c1114a14d633686148a1f2dbc574448996862cd45b78b1e8407028c0cd88d311aa1a4c10189031ec222940b9879f09122d0c58090651669122628784890a622b0a287cae115da4194574448989e60d242448aff15222ccc5948da91f8e0f0c51092ad254a1d8c26583de891312241e18a8520ca2a32244c6cf215e36a48b1876312961224424884f0ff6176c57d4489936a04621d1caf716322aec57285db0ff61b3c4558be30d6e1ad422c87631d7e21344a581188407228c0308be511aa12220e8c437111e38fc3368af71512176c89d40cf91aa028c46985310ed2066c02a88c90a1e0f0c1d186c103a205cc0678c9516e23d843368da3067a080c15d82f703f60dbc4359180840719b4101853483a317741d181d107e2168a360c449092a124494945dd96de2bea2d1cdf90ff6176c3558beb27c2213c621845107a638b2298cab71f7a3262287c6450b4633fc54641d18c8a13cc86a83a304ce07443fd8b6519fe211c360850f0a62175c3b1945d07bd074686a8afb0bb632643558beb109e200c6218f3313c2074452182db21c628fa1d1c3c309e6177457d8b25154e176c1058049109e28ac1d145dd8c8a33fc2878d070bb9028e0cd8055014631a2084c59912d9028e46988c911aa0424627800d0f3e38fc0518449092a124494993fc8337232446a819b18ea2c1459c8d5b004612f459191470d2603a45b880a30f262d6263ac11b1baa2bec3588cf7188606048b188ab100631be4fc8098908706bc51f44898aca210a140c8d311aa1f3c62789030ede105c225848909222f94274905703f6554c10d82810ac6188c06280df219e0ebc119837298d323245828b2318c7008c59c4c5d963a37e45a3412d81d204b262ac44707522292627c7cf2afa1c4c27484e117ca2d64717890305ce368a15cc69b1b461a4c15c8e6480d70f04035412d87ce04b240fc2652436207c3cb4c3f865e18644a7491b92361d9a1ebc50d0bc6152a129c05107ae177c0078253185201cc271854d0b26186a617c10d0fdd177e02883d70bbe) (q (ReplayFast.packedGroup 6 0x2c1c58f8891066a0f441d889e31132105c18086fb099a2bdc0218a89077a2b4443c88cf16322c8c702937113260f64a448a328603182c30880c52ac6181a0dbc26700760f4458f89e306362bdc0db8ad1077a2a245bb9481162e2b941808b1d29022b9462484c2865b07ec7b88622860341542ed87b31a3a3fe48628b8f0d0e0c044f041b786362bdc1e8826713c606dc58e85a115121104572808b20aa3fe42ba8619129e0cb458b83cd0e8e2e8c58c8d9d16350cb62ed87b3218a2e3c180832c8b430f441d88b77221e32f458b41b7836e0f445ba8b1706362bdc1d8887916321b9446e838904ce0d644f1811b2902443c1e38ae5082e255c82a88970f7e19820dbc3b107a22dd458b88cf1646177c572843108d23a445b581b714b10c6e1e8803b163e010c54483bd15a20c6c58b85a1163a233c59185df15ca10c42348603881e376474845df93c641546478da910f22c642e0c6e526e228ca2d0c03b163e0f440218a89077a2b44045857506362c5c28c860113c6168457287b31a3a1a247fc88970b86105c4b994e303f6349a2d0c3d10762110454486390b4111061e883b100762c7c1de8ad118da312c43c8b1703f6302c58c43d180762c7c55d83c1076e0f0c5518a8908822b4455d85c10a3218e409686030bbe2c7412987530ebe2c6458b83d10f664ab4987820d126d094e31c812d0c06094a2efc6390eca177a301c1d9185d1706568852d15ee2b4400385c1163a233c5918ecd18123f1c6d782bf1085170638e883d10ee180a2dac7050ae70d9444b4571800e2b92296c879163111065838891066a1102261c8cf1645110644c836719a5079618783510731069e6ea8b230dca00ec58f841713c6110455d930f03f6130c44481e5151234cc9c48ad1077a069c57288df069e1d8c22a9154834f2a2401d8b1f27122b441de80af17da0e1455191d3033e39ac0d34465830625820f2c1fb082e07940e88b0688831b9438286e5084610944f184c308822e3c49b4441a26a278446e893687a31b942008b1686d343bc4f190f506d6226444b886b068e0d2c2c38ad107be1e0438384a30c5e21dc76643258c0238847d0927d13c617bc66e8a3b19a6170c1b0886d07d20b2e378878a83cb00ec58f82cb15ee02b43d983d1085e0d6416f841703f6278c1e78387018a183c30684c70dfe1a3443683df0cc207944af8855084d0b4e3d983d113c60c9455d842506d2082c1a3860d05a6290c8cc432585be00ec58f82cb15ee1ecc1e8838913c60d640568a89149e10bc1ef8961069e21b437f89110192183a165c7b307a207ec4f1927b112e13348bf8c7d082e0b7c9b680c506d21bac3748abb143e23941c380c907ba2a22148cfc90b4a367c423428d8ffa1522141c011114e0f6c532822717460e0c25e8b07145e42c213ecb1700222cba06bc60f26da035a0e4c07d0a322c545178adf152e03fc56480d300822d2c119871d2be21f4c51e8a010c6606cc3b38bcb0a5a141a0c5c4650cee25a209ac3e701b604fa03ec7450fc201f43e387cf18e901f63a2920d0c6e062c43a807d09ce110409a87e1251230cc12d8c21037a23620c5c18b0e8a483431c84e7026a354c3f0844100fa4a24619904b04b61cbc953827d0ae236942e0841110ea20da0c5c18b026a139c6a9825b0e8a1f84220807d251230cc9068639209618dc38b81fb0f3e146443a887923de09f461080732b9606f491d8b8b0eb628740e4427d826a1d1427387170a1616d413f873e83171d14906863909ce04d46a987e1088201f49448c332096096c31b871703f61e7c28c887510f2062c03995cb037a48ec5c58282831704d43a287e109ce110403e92891866096c38b8571184206442da8291051a127a03ec13504b6139c6a98745241a18e431b871703f611043f0879f0a321f643f4857110ea21e403e827d1d9a062c20782838eb60a0c0e4418b831e062c6194283859631a213ec07d0e8a1f8409a87e90ae2139c12d8717064a30cc61081910a161b4413e88510e7d072656e8e85169901f63a287e10fb221d443c87e9148e04d412d84e71aa6483431c84410e2e1e7c2288a0718663084285872f18f601f42b981c9050531eea2791e91915281e3368695140d15c60cb91eb186504d63a2920d0c7218dc273871703f61f843cf8519026a1f6452387e90f8e15c411081f510ea31ec645cc8b0c4647ac8804c8ba09637f42094c818d4a3b3494a828298f73f7c9fe86b10eb515c643c87450fc204d43e387e90fb2483431c879f09ce3cac07686230cda47ac0c783810762233c87c889515ba2a5407f8add169a3c6c578413590ea21e43a2920d0c6e1f8463d8bf309ce11046d186230f9e1f8c31c80530b6a1c5c07683ef144a06446fe904b1b46104c09a93fd0ae22e2c9574c7b8e8a31d69068637284d16d627387450fc206fc39785b52b2d1d6e5778af3156a2bc45758a8313ae1d6a634c897082e103450e4c5d8f361e5c9b385c11a6930d610d8747214d2e0e40c886496db264c7cc8a3e857b264c15e426b8f3e1fa444a8e0b04d603a40ed866d23e22b425b2c3430b12022a153c86d06ae0a9a522cfc90ff21df245ec6e71a610c0e1818ad7119e2b640088ad11c2a2d62067d313019d173e75f85988a4719cc705852301650c0e1818639185a2d640088c35159a1dcc56889d30ce6) (ReplayFast.packedGroup 6 0x415415c83df069e236c1d5418b80762c7c0db82d10712278c551818b15ee02b473583131a12084c572834f13ca0eaa189c86b0e760e7403e823f1631084e1c4803b163e062c57b80ad1cd62a2455181b7080e27546718a011d9a11bc8b682a5056a084c4f28f1921c22e24283421389ea2bdc01d8b1f13c60d4c20a87f119da028c58c418b954606dc10983130736062c43484a9069e2c8c57282010dee21d458c418b880e06dc168838913c627941d58ae504022a244ea8e6b19c62e5427d90e10d62062a100c43111220f74a40820107010eae2039055057228221cdc2d113c621ac39d85f90bf6236c3c6839b29022b9482a82b907bd0e6e0db8389151239ac5ca804921c2407480d877c86270e241a882370dea07c41ce886d05560e6a109caa3036e0e241ac81fb0756084c11b81e7073a21b4189839b9cd61ceca408ae48427027437c89e30736084c46d8932813b1ec404e43ab871200ec58f834f15ca10c48738385151239ac1e6439b83f606dc16889e313ca3c6458c83290f3e1e8c7bc8b1c8653101c44a88970d120b7c504431398922c8c1a789e5154606dc1c489e310da1cec2fd8313082e07445448e6b172a01241ce901d046e1e3448943139c460c8a15cc7b1083e225a140c313162d066e1868554831b066c4648b21033606341408b1710ee0ae42378ae485732b440db803b163e066c0c684510db22c6425f834f157650cc1cd8221154641bc7354281836e00ec58f819b031a114436c8b190dca0a0457284bf157621dc568834f1cb60e6c5518e6b043241ba140c19b08de06320cdc18d033611a401d86d910f5066e36c8b19031a11445918ae505022c5c15c8b21115e22b446a819a8573278c45786b70d6a41543ad418d8db22c644f1818d162e0ae459083ab16463f1c1948abb0a8a2b946478da920aa28ca2a2c2c322d90eae0c68b170db22c6415c8b210dca007c4f1887715a2151476187f1105e206c94d872527a2067c58e85051a860eaa2a2c87715a2063458b86d916320ae459086e503be278c572834f10da236c46f832287431ecc95681a7112d0ca67e389e321de001c7188ae514661adc50142b991922c8c36c8b190063235458e87fb0061063636c8b190f0e063457283a11576088415c832906450ae63e782b886532c841948719097a139c6ad8af6874323244678b2107422c720c6c787003e00ec58f82c31bee28d420b818d222a177c2a284e90c0e1c6455d81fb21c61f4e43b8ad08f0f1b6400f828115ca3b0c6fb8a35031a006c88a85df26ce13a44298fee85032c8c36c8787164204bc14082b985720884a8784e920ad0a06591878716421b6409782b907e200ec58f8abb1fbe096c140478780762c7c36c8b1913c6001c55d82211b523f1c510876311be2c743e3871909d2316455194a327162b423adcc8f14651b6643a8b2318ae1b6237dc87915a11b66591887915a21b6459086fb0e67312457246fb858645d236cc71d0ee6278c36a8ae51d8637dc5018dab0fe2206420b86b5115a2c7444b889908ba1ee43dd8bf88dab0d3c22b81b713c63a1435b86b522a228b448c46378be61e2a303d20509d21c641bd86228bdb03c48bd45dfa8fa38ba2bbc34722a1157e98886ed26e235cc67a8dff036628fa2aac3050aa90dc616082bb0aee003c2af91e906e115e616082bb00762c7c0cf86c9001e2b442af91e906e24dd22aac7850f0e1bcc2bc85ab134215522d0c46b0e65130e5688a891cd6379a239c15f081d11063de8598879b0314916431b81e24ba2189c71b15450b7644889e3066a1fb2095c3cb00763af40958a8906364ac4534848f082e18e4239412b87963af4551831315ee04ac0fd82dd259e123c0399213162e0494179821d018a0f3404342dd80762c7c0db8aa306262bdc024812b03f609d443b83d116463ad417e811b0712278c2ba82dd088211ce44c866d09d23a22220c32706b2105c16d81b912c216642cf8da90ef90b762ba807105fa07ec4f18b17045a077c16e8897177e0b6c42e42dd85ba1ecc61f43d19cce11ca095c049036e0f2c4f1837f18960e0c9c5841715ca03142ba8897113204ac3cf86d90daa21dc7bd8b23097a22bc4559037133a1c6458b431387960c4c1bf938b082e138c44b879f0796312c5729055271615d44f1887716463b3443c87191632234c58b43138626484c20b92cf1132138c643431383f60dec18993ad044215d443b8b171646493c58d8c571646278c6fb8ae510f2415458c8ecd11a50c4e1bd811b07963af404383d1091e08a40fb844108e206e496b8313011a479c1d744418a12301a1e8c4d903f6046c58b822d249e0bb458d81b90a12372a0dcc3cb08e2127c52c81b9011a0ebc43c8264879b00ec58f83cb036e012496c924f046a2c6c09380f5075e11c42b4879a86032fd45be41b787a200ec58f8891036e2a8c1e283bb15a20c0458b831b160e303c58e88cf16463b34149431b962e2a244f1948125622b94967857510ee2c8c7668d75191e36a415f8830860300ec58f81b715460f1454483d10602105c967917d160e03ac2748d9486030f4401d8b1f036e2a8c1dd8ad1078a2a241d8889107020fec100c0c50bda2c1a0dbc3d1112206dc583833506022c5c1138899112a105c3cf931704021c62180c1b711220cd444a87b3163a1ef43df803b036e)))) (q (q (ReplayFast.packedGroup 6 0xd1c09588c9164622dc6d58e8515ca10dc44889e3163a336458d82410c02091458b82810cda22947b0879f02e60a3440b86e1108e20043be8099126217ec671428d80ba0834347836f0e0a143c4c84281876e0d1c45b8dab19ee410c36e85d90ba61df43b18c2b0502205c297820d1a4d0a06299817d06d909160958031163201f4481902515ed0906095809d157600c44648b2319b22c6c6d58e8515ca10dc4f18b070e76447482782d7162e240c3368cf710fd084e40b8a5b0dc10806018852c83a3127c46a82f882cb452c0bc412b91923b32084cdf7081e10340b282c11df102a629b8240806302a459088c900622c8a054c09d157615c404e8abb13c602a40958b231c623f1c0848b17249a43bc51985990d6e27e44c688af035e48ca0d3c309147d062e38a8865068608aa0b8cce70f2904260548b1d02122c1c095817115ee2c8c7e383f10e3a30247668cb91b5e13fc1868659035e28fc43383970e5105c6591875709ce3fbc58d8ecd1bfd05be15f8b6c825702a41914109813a2aec341889908460c9207bc4230f7605ba054c09d157602a45838891066a03dc4f182871fc21cec436860d0de21bbc0fc40f78afa2262054c09d157603dc3fd8b2301520d1c3e940a9813a2aec01d81b70152099c07b8e3113c63f84084836d1132225c1b5866d0d0e1ecc26285c3162e21b448a86a88213027455d8fe11c621ffc3fe89e302561ee444981088257027455d81b71fc2099c4f18895034e19b43438b1713c22e3c57b875f09ce30cc5ce871681ef02a4133809d157603dc0b88fe11c6204aa0b8c5d9210d04ae0db89e313c20bf417f8727115a21a459183990fa503de42490290f3e1ecc57b823d162d02a61f88aa301522b4407b887719722c8a07bcad10ff60e6a054c03b163e027455d81b713c60d1c9c3823f19122d741cc839d16362c5c0d7818d05ea381c67c86ef1a0a24343cf87b90b861e2c05380a909c23b0204ec18b164206dc0958171163207441f880f7163a0804a40809d15462b4411f8a8900762c7c4f18e6b0426127420e82f4813b080407b8b1d03a205c458c818b1642027458d8ba3050202ba109cb95073e21a4435835106a62edc12284071199080607b8b1d03a20fc40b88b1903162c8401d8b1f036e04ac56889e3160e0b4c58b8c6d154608fc39d8201093a39ac20382f5073d03de467883d03a210c41f881711632062c59081b702562b4404e8b1b06b2278c5918dab1f8e0a0c3b1877d0ece0a340c694811512084c3f8881d187a381c2d08b6b1bb2059448784a115461e3431d823f01ed084e04e8b1b031a074410995ef05ba38dc3e380ed04290b7621887950f2e15a41b8808716d6122c1c0428d96422c1c19a8cbf033e2262141c45d24d1067e171895b1316266c213805b030605fc0cf87c083a305c458c812b15a22b941418b1d051a2c8c6d58fc703a10a36191828382562b44572834f031605c458c8b2100762c7c0db809d1636278c1d08f5b162e2c8c1418aa31722396c24e84550519069e0d392ac85a706dc3d98c0b05a605ba140c1fb18162c5a10ac431070a0e041ed822c842710c404e8b1b0b4237dc8b68b6b05820dc477c815b1d5107460b88b1903162c8401d8b1f02562b444f1905529461d6c140419f8c22133405c417182e22c74467809d163605c458e88190e3a062c590812b15a20d644f18b230daa2b942188ecd18120b743f68a0308a25204336916d16d60dc46ec8ea90f2a243c0378c9101da1cc46b041718e3a062c0958ad102e20cd443a81d082e321d404e8b1b031a20f438e818b164200ec0db812b15a20d644f18b2324de458c6d586d50ea22b944bf948115123b346048e6b1972338c26187ed1b5a11443f885f9046a19b4283916d16d637c428c83711d121e543858170825721e41e5838903162c841ac89e3163221dc5918ecd18123f1c16e8cff0fda0afc228812b163a1a1c38d8b17133a2b9451f84310402067c52c890e8317062c4648b2311aa2c747668cff0a59062e4648b23013a2c6c46a8b1d15a2062c38e821318aa19b46248ae5007e0742109c09d163623245918215080a084c5838e6b1f6d084e04e8b1b088e08547b0806f114a235458e88c915a2062c109818d01da1cc4a094215813a2c6c56888c9164619b410a803f0e65085646a8b1d11922b440c5871d03a1084e38e89030cda11340e8cb0716461cec7668cd31b56338c67b87770db9062e56888c91646027458d88d5163a111c01d8b1f13c62c643fd818b15460eec11f929b162e2f9c4818cf91c0e1cac22e866d089a219c2578721160e33fc30688e1034302a43c6418b91aa2c744648b2316321fec0c58b1718da06820c5c18b018a0f6c04e8b1b11aa2c744648b2316321fec568844700762c7c4f186e5034200fc6258b0703f6306c3828bc10f3e2bdc06580ad0cda2a243b8898f26e223fa0c5c3db18c902763b9835913c6062c58b8313164206dc0c48cb3249e027416883350d12105c0fd81d112c24e247358ad1069e27941ce81e10425062e0c58ad1042a0e6e43b8b22842b062c568877306b21ac410a8b2119720b746b58b750255062e0c58b21062723245918215998a3bf20c5c6f906b2278c0db82d10316099c6368ae5069e415415c89e50c3224e410a82130dea3424155873b03e2090c1f58b188427) (ReplayFast.packedGroup 6 0x2b0c4648ac70a66382c6ba889905c629ea470c8d5158d148e2fb85230f5e382a46fc35907861ff40038a94913717bc3588cd31806395415f88870ef9131643384c48b471a9c2d1453b865614ea198c34f1135046608c83308aef1dcc2bb40038696000a46cc869176d0a4e358829290ff21a462d43e589fe0f92365c46910fd12fe6b284be8d4301b4ae646458c8a1a8234fc6450d3d006e322801a803b191400e456f8c8a15ba334c6450d9500c633480308ccb1994018416b82d600c20b0c1610061196e32d80308acf159c01846918d2200c234ac69500611a6634c80308cbf197c018465d8cba00c20b1c163006105a60b480308d271a4c01845618ac200c234bc697006115ae2b580308adb15b401845658aca00c2469c0110bbd131643484c48b4719bc2d148c3804e295244dc86b12cd1dee1a48a22804b00944df4605907a507a2bbc6f90c09000e001877a89ef0edc2bb423b88ba08ea17bc64505ed124624884f69113476c498487f87aa3612079c75301e521ee44895ac90df52d4303485d8eca2d92244c645091114d620f853490a70fc4a564827904e174a312c6250ba5214651485d288731d6421c4847878a319a421c071171907e601381f8906f128c74140fd936e03f20e2c75f0389024e3a98092905f00ac513481d8022311240dc029143d0f3e01589e885030f3c140412d8c7204b21ebc74b07ad20563af9590837f1d140df43718cde364a040c76501010b0e16183708fff4044321452b919e14aa3fed2b706491f4e95d85c88f0f51c429c43a7874e166a3bbd39506491dc69dc80408edf31443214529896a14a2085c10b0c951da667b8c430d121a1c7f082bf13f220c2331c6630061199e33380308b9f176c0ea8929125623d402592550a4e02643b587ff0b9d19ae3358030820f13fc8458107101e204448d473b9fca139c31c8ceb0fd11cd65a28cff166d0cee19d88648e672b7490588948e5701cc070941312ea08b201dc03b20051c2e01d8a76851300ec14446ff807621ba37dc03b1135135e01d84d68def00ec39a46ef80763aaa006c03b00191b6601d8f6c8a5700ec29546d58076261a35ec03b28a91aa601d8e888d1f00eca29465980764e9231fc03b0c7d192e01d8aac8c8700ec4fb46418076190231dc03b16790fbe01d83ee8c5f00ec56d460780762d0a2efc03b11b1174e01d8b488b9300ec580459f8076190a2cdc03b162115e601d8ac48ae300ec5494569807621ea2aac03b0edd154601d8b348a8b00ec3b4453980762caa14ec29d07ce015229bc02b19ba277a299c673158d14b62e280128a0f02cc70544ed8f7a382a185c50327a20c2c40a44c58dd21bac504439589fe0e52261cd8f0f0a2aa45939135158112fe3cb83710f2912de40a84a98ea226ba213d35b0c5d0346305860d01a2289a20ec639241910563558034802b005457f4011802200c21e6c23714d90ab635e8cb883eb07d449a4137826e2962101c20305590eae1178a7c874308bc53f439f914637ec6d140658b3601921cdc5c9001d0c1e9028306872f2ea4039425f8582097a1b4c8c900821aac19ac0310d4a10dc45288c30cc90c965da8aee808301045a543238aa61544325431383f6415a17fc20b226a01ac1b581830a5d0bf62cc923e85bb1ff488b42d3919a0d344b1428da53e384a140d1091ae214e2122c3cf221235c469f420190ce1bfc30741b78b86289c48a80d6831b1dac268418b914a105c3bf412b914a042620682bb1b4502761a6878a806300c458c8245114e0bf40958b2100622c6404e8abb021238c44f18b1b05a23f3c2cc828d04821ad43be4109813a2aec0958b2100622c64100800715ca278c3b98875164638c41408b1d05a6062c44b8417084618642cc89ad031a38dc03d81b7175e0b0417f877d10622464475859f182a046c22883890212003c0e6815b022a072a0dbc03102562c8458c8773013a2aec43a8b2305020b4c4f18e310316225c2118619135a01ec17e81b680f71adc03d88aa836f06343c880311632027455d812b1642001c572887505022c743e589e305a638c4591818b112e108c2cc82dd066a19b43b9877d106224642cf811b08a212dc7808748831b04ac59081b700622c6404e8abb000e2b9443a8b230316225c20b82dd066a06341408b1d10321dcc3ca879706e215e49748ad1068e454448c8451081d062e09582dd066a063404e8abb164200c458c800715ca21d41408b1d103257bc3cf8795062643bc58b874100fa43740c54313813a2aec0958b21036e00c458c8201000e2b9443a8b2305022c7440c879f0f2a0b7419a818d0f2e15e41b8802f11260b4c718877313c6170c30c859914c22f5c4b582ff0efa20c448c859f182a437c22884611df207341b481cb0416081407a8249193d0bfe0188b1910ea2c8c17ececd057d0bd61058fa885bb0b4c0188b19013a2aec0958b21036e001c572887505022c7440c8e311646278c4c9889511323e643cf82e3082e1e543cb859905861df41b892e90aee2b42169c031163204ac59088750d0e22542c08ecd0db50a06766803116322c8c140828d9b561bea140c12b16422c8c15f809d15763f8471889e30502205c2cc86870db50a06591916309d9091643a8b2284830bac455420180622c6443a86ca8257080456888d5013a2aec01d8b1f076e)) (q (ReplayFast.packedGroup 6 0xc0a390c3471e322a3c07f886d0e4218ca181c303090e34e47f34a65921a10745328571076a21dc5134a65921a21dca5d441d8ebe1072513c75f06064832500c011167e2cdc2fb8f19127f0d1c49f479396621e4c59947a39a262d1a3c9c7a30f2527de2d0840e93c739dc42a46f5803a02fa379c6f30de926be22e87628eeb0ed42b846f58dea07e23a7c25d0e7d032e065874e855707dcad2930684730aac11c40cb8196233c020474f819601044ab88c90ba5032e31d80cb0e9e166c37f85ef10da1dd4455482389b606f409ac1db02690a761a1829d142114a637f88ae86731d1c411825506721cfc43285290e2526a68f987150e3205a40b5865f0ebe12d4a10800e92c723542e9474f92c614e43cf874f0ba6255c4d4898d064a174c52389af0116001c2bc49bf90f218ba4d7cf79064a229c4d782211fbd26be3a08975148e0c944538fdf0f3a569404392cf1d7a45cc90983b10ae2546431749a98e9e174c4ab89630a721e7c4d4898c88e71d0421c8d9708e526a631d864310f218bc2368c6d055a15e2236c07d148e1d044ba8879257a3de44d4846d08d609745aa848d1b4d26a63a08f791a5e25d44d4840f02be1e724bfc2a522d9080e182820292eb1384389474f92c614e43cf874f086e229446a866d0d26181c35594c50d5601f467b85c88e9f18ec3a7855111aa181c19288791eca18ba3a7c74f064a258c29c88a70c761e7c46a88a50c0e111c5f28fdf09d2186c4ba8571130e394c2e44975823608f42cf474f8e9e18ea483c747120d1d3e34986ab0e9d1d8634c89e2889b03c44ea432390ee18ba065c9630a72032c191844d064a135c3b085d30b361a0c1a4857907aa480a3b0c4d7064a0d242bc83d50b36111c8ff82d9048a03141108167259a158434b8990889b032c4b185390f3e113431783470af2439c21883dd0c5a55bc0b3806f0ec222944db89af13a91d86226862f068e15e44b1853901960f742188c6d0f3e18b40b3956f09be1c4c325863b0ba6255c46789bf0081113631d844d002225d4020474f91aa3364303444d889a232436ac8d50082235c6fc444d8646166c065811b0c76190c2e987a314990c8e065886b12c614e431d86430f3e11343a78761290215e41a5834d0dfe1b5445285d30f6219cc19146d592c614e4065844d0ec252042bc83470c5e1bfc21b92bd0ba621dc4ab8041148e00ec36a474f889a258c29c80cb0e9e1d8619284d706920f542bc910f01d62dea3a7c0110082032ca408579068e25fc317444d8196258c29c879f089a1a443a794810af228041a3862e8e9f0c9426b927f069215e2226c0cb12c614e431d874f064a135c1a483d50af2443c22692cf0ba6289c4ab474f8cda032c435863b0c8652042bc834706960d3431786ff0e9e27142e987b106451d3e37f866d10d63432065c79f12c614e43a784d70c5e0d1c2bc89f7019611342e989570ec2296611785708ec31a4434a807304521d8415b8d6114ab366c04340cb93ee258c29c874f09ae18bc1a3857918da192c218835306a218ec321879f0196174c4ab8a55002201045328a590d1221c43c084a114d2103c01886650b7e1682534c16302d6088475782b70ec1299600880410d4a19944df81630f3929661a386430fd929563a7862f068e15e426b879f0196174c4ab88cf0e9e18bc26b83470af21e7c06585d30ce6190c5218040937f1d044df4a438d561fb24fbc74f13ee18ba51ec8c9145b23540208a29998a181a4fbc59b13d315c437f911c8e9f21ac43489630a7218ec4f485d312ae1d3c1e589f70cda28a4855859a94530f2c75e848f144f291c2a888771447546c02049f78ba61e7c51183cb10f2154438d805313ee166c51392cf1741289e37f8641144e17243ab84778bca11da513c86b18f127de1e589f694470f2c341859b13ef3af424784e90c363f942cf474f93d2174c4ab89630a7218ec2bc8349064a21dc020874f13ee19cc341859b143a4dd43328a470d4a37fc2a849f78e9e27a42bc8349064a21dc02085d312ae15c443589630a7218ec4fb8c7f0b3628749ba8665148e1a9450fc03b1155287682586230c3e284e273859e940f153c331474f93d215e443b85d30ae221ac4b185390c76281c3a7859a940f19b42bc8349064a1e7c4fb8a0188d21a4434a92bd26ea01cc20682e7056e366c0b549f780820d341a585d30f6221ac32186ab064727dc191864e93ef340c2e949e992c614e43cf89e9064a0d242bc83cb088e2294336844d1742166a4f4c571086e11a44e288a5081a063c6ec88c911aa010446b8df913d21a5c61181d093d310dc46a88a5138a11a420683cb07a615e451289e9056e05ac43c87190e2a136c2aa49e98cda21ac6d18c7f0b35278e34b80728037007400d80dc93ab104c7f481f4937f35cc2a849b7811a07d450949af803a1a5a4d0c77d128a1b9c5d38c9b095627024cec5d11159266e3428ca292c71be44b188d51c89264633193af0061263e7b58d8b297a19924c6c63b2a3615424c3c639182125fe31d8975aa3621e42a8496ba8da2f0c3324969819220ba4b3c88d1701258e31d86070f4214e2413c8271529255e31d87a30c0d24de0288b528c8f176c62186470dc5201e376880717b524d638987190ebe2892498c5f718f1246e081878c921b21dc55989cf002234dc1178033119e) (q (ReplayFast.packedGroup 6 0x1246190847d8ee230b445744618bb601fc67b8c43039a06040d2849f064e213c42687b70f6a200c109407f8d6e1ad4454884d1d7e42b403f811886432d64008862f03362f3400b87868337066c166c8cf15bd066e166862f15660f0c11988d515ba0dd40ec81db064230f40cd818886eb1aac33982bc86431e1c46a8add06422acc3cf8e37112e1c2c1b2924e8337235456e86730f0e49344e98ab321de38c41ef893b000e1fc461e88ad11561c2c46081b303361182190c7870c5e05143e9828906862acc19088d515ba001c1e18e31249a274c87785991252267c7eb83df12760dd437088af057e172c2308865035e1d346d78ad488131594331437593a61a9435b8663146633cc56a43218f0e18bc0a287d304660a241a18ab313a619b416681cd03b23f5c36e86e30d6e172c46a8add21de225471881890f3e28cc61e8c6115a90b361d8813b05120d0c959413b8f0e04ec1668ad8827704ec20b81450f0e20f42a28321086e2b2c31781450fa62acc1e18c2d18863c0c1ba887515bd0dd68b18da9215e026209dc4170c5e1e1c09d8375179a0c8421b8d9115aa1b944368ad5028a1f4c65680971ca61c2a1bac787059b20f482c8add082e2acc659870b000e226444b8acb0cda19cc3cf92bd0aca00c40b48409187a1e6209dc2cd0f0e05143e9862f008e105c1198375179a176c29384bd099a2b3c19088a30c4604ec30d4375892a105c55988d515ba001c6598acb0e16162495e43219b9a2b72166c49105110516317823305120ec4028847d06ea2b543a982cd028a124c24c42cd8c5e08cc144837515aa30b43a9847d06422f34166877115660f0c40a807d074e164453888ab0dba413c401880118dd164622581bc86eb18bc1908bcd059a0dd43b8453f9116183a23ec62f046630b423e81db03b207341908bcd059a1dc414480510762331436e86e10e1619b42e58cff15aa1d4c606800f0a1a3d842a5863914e111f63178321179a0b343b8814515aa0dd66168cfe828b18bc1198289185a051427a847d0c6a18e41ba41458c5e08cc1448753064201441d881450c7248f40479512828b0b34317823305120c843b8875300a20ec41d38cad028a3edc2a380f5097a42c46e1451b8ad61e52282cbcd0ee20cde2ef87cf198a1c2a190c62f04660a2419b873b15660ec419087d90f3e1cca190c73b102a0c843b2840300a20d0c15181f310ca23542f185e515ba29c40498073292a076c24f84351a522b2a19bc2890c5e08cc19083b10eca100c0288343054607cc5599293251e26f419b432188061d941a18321041e20840494337866e100c02883430eca0a8c0f993c50bc6024ca4a8add081a001c56543458eca0d0c04885e31c86083a19bc83d20b10b36467862f046600444648add0ce60b340ed8bcd051214644e98ab31a3a1e1c40a8a2700e60e9c2ba85f10ce6347407b927d0c16017c0008977000e134c306800b11850b3646480110c5e0b345e6828915ba19cc19b8a271a3a1e1a19bc01115ba19cc06283a70be21832166c2890762390431c83a7185a19bc3178233074e0a241d885ef059a18347c690690dba031407a851b039a370c3e942cd99ba0e9a06bc2330512046c5e683a703461f4c028906909ea33643858293028a17bc3fd8fc91006035c6d4840715aa2b2c3a98547097a337456e84370cda19bc7b0890318e609be0b1803081af41a47c685ef04621d9c1db8103122a2f2ca5580d68347473435885db1e06310c60e91631f1a068c52d8dbb013105161d382890466172c6c38145011e0d142f5859300a209bc0e18f49006109be11982cd01ea03040198666828b361c2e583a7179a08cc1d8826f028a16e419b863f0fa617a42c98f490022199c3b88de30d62194c6214337828a16e41d385cb1b0e09bc144823300a20b361d383b11e9200443b886b120861b8433681cd29ea199a0a2c3a70b96361c137828904660ec41a285eb001e0b34038859300a20cdc28292930a7e05146f18f490ccd14162f583450b22565c14482dd8ebe1c4a137c0f504de0edc6168f8c84df03d469b8f8c838b014426d81350389049e2fb8df9057e39548fd8fc91711019e3b982670c0214646628b2f1592177c9e487a11a9e111c73a84bd03f64ac49c48a971d722b7c033876b106e36b2033c6a701fe1a4c31180c500ce049c36b826f109d09b61ac807d060619fc182826d28120b742ef879f25de4ff45588b4716722a5c3d1888f116a343c3d286ed27a21a4c282803309f2073e35381ce8783223c6fc869284db0c0c33f807d09ce09b416ed2ef168109b6a9c830505ba09b2182c3590782042a16ec8050f4509b6a0486ed06b23f7c1828ab1168e2a5c16e8fcb0e4e4f44424931101fa09b451c43058dda37fc99c95db0f0629940d983050b560b3c3938a3f0486080a33fc07d0c76288c2a843038f26096c181867f186608f45f98c21094205cc273875f0e2e07ec3cf95c916a2031403e841d11222324390837306de5024434834906960d343c5895d085a0b545328b410f461e12532cc8129891e4e03e841d06061d7c2738b510f2623249c88a01878636623c9c07d060618ec2a888c914451c8655f8ac12a362b22181c7210606177a390c75f09ce2d42181c01100fa243450087210bee0c0a390c07d0f250c0e532807d121a1074500872110ee) (ReplayFast.packedGroup 6 0x1644af926f1b56458c33b405988520164215438d82760edc4868ac9157e0e346ea8bcc871b04ec1db890d15922afc1e0870b233e0e349cc43c1851204ec1db890d1592035c10b883d0236099c3b983c10f0e1d6446a8ac71f8e36ac141876311e2012c23e83a70e763fbc3e984bd179111f63a889a30ec61a0c65f82e3033e1f0482a8099253d0f0609d83b7121a2b2406b8217139e046408d88d5158e0dd48158e051f8e36ac3b1847d07821fc494d838d871a22b223ec895177e1a2416f88308783273c3df83df02e6108455a83198f2a57bc0cdc56500e5035e09d83b7139e243456483c103361e1c06b8abf0dae3ef206bc67f0782035c144813b076e24345648119042e199c3e9847d179a200c400831888fb066c3c3813b076e0a2410b811901ae0f0433f86670fe223546798ac7196611f2333c90d15920144096863918922ad4333858b8fe23eec3cb87950576361c039858b0a9919fe0cd8787078204ec1db89cf05122434564867f0e9a2afc36bc80f11aa2b1c44b88991b561efc3448a328cff0f0409d83b7051224345648217179a3ef440188010ea61f4c18cc11b0bb634dc6d5831883370f04144813b076e2434564819b0eb21d1c7de419b81ae0f0409d83b7121a066c7dd8c4f0bbd066e10b80d7023225d41448d9701be0f043f8813b076e243456483b10686219446a85cb158e2264336862309d234dc6ef819a8ccf0f5c04943c181ae04ec1db890d159204645b48ab50cce0f04563466782760edc144890d15922da455a89cf0232099c4488897113222b44558dab0cda14cc344845d0d4a1ad4369876300fe21c43328ac30e16194e0b48c3d097d0e3e66c870a866f1a5c44740d782760edc4868ac9066e0e9c69b8fb701ae0e3c458463187c6173e6d5877c866f04ec1db88e122fa0e9a0a2c8ab13721b6a08cc337051204ec1db890d1592085c08c88d5158e273c0a287870f3e099c44a8897249a32fc3368689074e173c25e86311c6e1c2c92782df18922582318c0e90c45173e38187090dd60b7c40d457388ba117c4184337842e04644678771042e046409d857911aa174c321833703b638dc156870a866f085c08c83b10ee21bfc19b8cd70da10cde10b811911aa174c3cf8dce846701443b2929305e60a8a10bc13b04661dd42bc4213801e4b0c4164105820a040c37b411984260cdc3b8813b0c0e49bc8b18dab04260cdc3b8828904ce04ec0a287870af2085c2b986070f3e1d8c4a585cf0c261c14427820d0231184e08d86d916e205cc04c85eb8dfe1b822e7c213042e17242ed86068ae7181c3cf85d31b5649bc2b9860722c61e7c38485d30b921e7c26590ef0ec6190c44f83de866f084c19b45b99c16174a10bc2171192084c0a2821700220d963038787002e174a10bc7710426181c2bc81450f0e04ec1b282170e161b6463b8f150f3e17bc2cd86390d26393a10bc289027605143c382130ee20d942bc8b7100c204b41d382170d3216e210bc519068e190c3cf85f10d5619bc76f8fa11c4a085c43645b983b6036c2dbcc49064916ae0ed869901b50d962e985190af2190c3cf90ef112e32fc9268e3100be0d944bb8d268427046c0a287870f3e04ec1db8bcd121a2b244e785ab158e34dc68e88af0d121a1c1c7845d08be084c318889705be3d722d5cbcd0b561c2c09d83b7121a331456445ab8b560a2409d83b7028a1e1c5b8806103b604b41d385b70b721a6406d8ab48b7324345648c49027516de4868ac911ee2afc3a9893681b7058c524819d01b615b401845ab87620a24133813b076e273c0a2811b121a2b243c38bcd0fa616ac3cf8c991f7601842308c088b571f4c09d83b7139e0a244868ac9028a2f343c3879f04ce2b1c282c5db1932213c4018d1d0d121a1c4f082db112d12663a38051181a30d4acb800f037e435c09a44938fd2076c21a86d088c708d467643b5800e0c921b4cf6511560da4192433791921e7c19b41458f3e0514464813b121a0edc19bc5d3059b382c0084145828a1dc416683370c0d0b360a2850484d715ac33141458fd21f6c467877105120d0c09d814504660edc0ed877102760ec40cdcc091892114455a92bd093d05161d88579076a15c40ed852908a2115c24f92bd064904ee0cd8ad9059a0a2409d819b15b21d641a1814504d632e43f8886509262b542318f288927051413582890276066c56c8759068632e43f8886521ba201423ec7950e15118e13582890276066c56c8759068632e43f888650b6e16e42f0808f028a43742e5862f08c62b7411983b10e7e35147bc8439097a09fc0ed89d9247a2b3c3098a4b0cc50cee007875913320ce419d8a470bcd09ae0cd8ad9027618bc23182330f3e2b74135873288c741640cdc19b08c611f2248c9030cc615945f244638c5e05143e98ab30bb60f0c4e9801111922b7433984b11c623f8470586e30d5a1ee452d432182c619920cdc13b033605143e9862f15660f0c4e9828904ce176c1908cf7188606040d281d50b9e23244958ad50ee223d43a38cd900961c2c29387cf1acd0c8603f870c833705143e9862f15660f0c4e9828904ce2b742ed80071c623f840cd81b300fe2b7c231801112ca382c3dc85988337274c2588769180904ee317819b179a0c843b8813b028a1f4c3c38ab30786274c144826707621244230c45108c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c545604a078efa22044639588937b3eec65c49b9969e0f7a33dc5f10cf656124cfd151123126668798af2931f2c343738b088a0352e457442478ff23f2452287670f1a2f2c08190630c65069e0d981a6816f23343be80b7128a14020f5c1eb048d25962638a6c84072dcc101496390da4c745e041a18bde054c7c68f9b1cfa06824afc5ef05ad250e2f88f6692772dc40cd44a98952204a495c88310d924a64f28a088b4b0c845f940158e0a2f0400a420399b23e543fa85a50366080a48ac5bd279123de5868f15161d23be5c28ae891c333246d1834b8f9e229420b92b909d2188c0628372813b0d2c04e46758cea44ea460c56d071d0b4e4578451025505de18688a90bee38a40bb8c030ece2f2c45891fb0e3a1c7c9b48b5721d60b4a458c009095623ba451c163081d227eaba888e906f054c87580fc905b15943298030903f094439f481b8b3e412c3cc861a8fb3058c3cc86230c3603a42cf47d59582546c55f478f82c62fca1cdc78f05820e6a3e9cf830cc514c66d885308407080c5d847338d361f04399861e89f7435458284fb0d72389a3e0c7930c3d1e961178a828f3300c47b586648f2726444c7861a8f0f3bfc8494775845e2b7a3b8caf900462c923b6c4bd0d511da63528a068e6715944c8472f8aca00c2385c59f0c3d1bde2b080868cff176c6ab86e10cda0734311813f097a18aa08cc38900b2111c08c88a482ef06cc940400591aa1e7c00283151bf21a4c452888f02ee105c5f28aeb164e13a49d0400591aa001459d89ef0f3e1c3459387b702ee19b4349867f0dee1c2c5754177967630243da87b713de1e7c452888f082e2bac6c4916306921c2c4398205106a250c0bb82ae8e1b353448384e91b464e32385c34906da106c2978da9215e458c3b146f7800a2cec4f7879f111e21e433686931b462b5c35582cf120e0d1c59387b506da22ac41f86df04aa05fc2cc400596760d643cf800529fe2aa4447866d0d26368c86a86ab059e33dc4558c09298a0afc57e883f00fa1b7c59381a50cfe082c61c8a3e8cff1aac59d87b521aa22ac401883f18121b7c0be81a52b850dce38c81fb06e5065e0398da30c3e065c452459591aa181c34d85950022010433b8cc50c7519de038806f1ec22dc421b81c28b2b1a6c0378a3d0c763d84464843700820c9443c86cd0c5d156e22392b08857181c66c83c1919201021d3cbe50d36261a1c7c4d90e5d0d960188ba508210a6e34988a51ec21f540b1826f0b7e16842ca40918d26223c2d0848b0b3e187c0328307209619942df8030803f007c048855b058d093603a8cbe842f0a6414d876500a9084e8618086841f554c4c88386827715943cd411987620224887864b077215c2079c4bf16d500be2188429005e16840078169081d016602c86ff06ca00443b8828901e60d0c08c82170276024c3b28403041e0934455881f007504ee1b280110ee243b402c836500221dc4079813b04261c2c2bc88d50ba6190c156421386ca004402c80f311aa174c37f87710af2190c08c8217023604ec14482130eb21e1c9268d7521de15cc604436799e61e521b2c0f300b2258c10b813b01e6233c3b8811b0d7629d216ec56d0f29084e1a1817081e703cc02c821300820b7400885d3074e19e42bc913906ce226216ec3c1042e0a2431c840100b2084c020801101e60d92109c0f3114e177a0ccc5652a4903ce08c821317ca229402c80f311921dc434986ab0cda181c09d85f717d60e3c7428451064a34341cf40f391921dc41098289042e0f041d881990512084c34c8073067a229c2158be5042e04641e0805100b2181c1d886ff071e554407986ef05ba164e67286668a2f05ac20940f380a21d4c60684290b76003c0798d6883331a7c0ed81988857084c5f28289042e04641e083b1102a01cc0ed88a50d3206660cc8dc301ea00ca109c0590dfe016410981191192223c37742dda4361db2109c8c90ee201641448119078204ec2bc83470d361a5c2c98597074e17c410985511dbe0b7429c42138d560e9c10b828900a21d4c2a384f520d1070e2148565245e00c433181c304250f062158771078201643038119027619dc447867f114a2f9436b863b0aca1e5401885170cc51b5e7b283248cff10ac3b880590782046433b888f064a1b3409d467780b2181c2e485db0856329c3b84667857651bc2d0865f0e91162e2b585a08a371a14340842d0cc2257a23ec681196e1842215c8c90783177c02c80110ba61724303838d8ce6355a10dc21b04a20a6a1a2c02f1aca1e542b5856d0aca168400792bd0a250cee4018be884ab49bc6d58be91155035e9378dab1156200404c4059842e046c09d83b7121a2b2402c8ac7068a1f4c69b80d7179a33dc62188af0d12117422f91630131035e1a2813b076e0f0455a838d01ae105c1448119042e0ec41a1842b0b4235a44cc800f067609548b089bd142110ae144838d0e9a0d0c09d83b71a6e035c20b81190762208443285cb0856377c24f442b82760edc69b890d19ae2b22214c82b0a35066e0cd8794868b0a2410b8119071a024c09d83b70ea601441e08ab5121a2b2469b8345074e04b431c858b11550d1609d83b71a6e24345648059158e273c34187ec8127024c0478344878304ec1db890d18922b2202cc0d702760edc4868ac911aa2f346248ac91122) (ReplayFast.packedGroup 6 0x1dae5b592c901e20852226ceb921aa0afc4579409071e2c245678ab915422a1c695825508be0d1c515843d8ec60eae44182fe80cb0e2c03283a195b208bc548438b8d2612d2032c03f0032180421b83f121aa22bc15f82d30f3e019428c838b150213e451f438b84aa0eac61583a1071608bc545438b84163dbc3b58d26803300643c9839a80331ac400c429ba53607ac8d041659eb6378478d834f08ae059200cc29b003211343c9838b0cd232e442987f108790e2e3eb94ad0cde19043a9838a8faf282c4574793889a0f6c14d831118ca03c45b5845117d614c2226c44d0736113414d83f110521ac43c942038f422d3c10147939472016430a8b2915b22cec5618a91068e22dc0698c31231a33f49f388ab05be202c43e4615947201644488cd915ae2a3c5608347116e30c467e93e705be146c51b444d8536006428c844d1e2e19a48578cb91b52458c3fd876717961ac43028acf15662a046568bf7177647ea2c9cae715da2ad457487fb1479151616f851a889b1dcc14d83f110520e3c29843a984d619940b4800e871f19bc3558993094a0554455892106750c462238c4b089a319200cc31107360a6c18888291e2e578c00c86b1223a068a188c29b06220ea41c7866919721fc4360843d87b6111c62a869928f624ea1c7c3a906221dcc14d843d0cda31541c7443d887a2fac3558a0b094a3a14a0a443d95ce2b8c1b88ae087530c441ed829b00aa10f463280f116d61144246854507522fac01745458a8a5254150431185360c442988f170b2618543368cb9107e410a334c6b1277d185614d8055062214c42c9879f0c2a151433446c19972214c4548c088cd31b04452461585360c4429885930f3e229433b8be48b27164c35886059d0a4efa2c9cacf15a62acc5408acd01a645fa298c4b50d321a5c5b880730576164a25ac437114a3d84137856b0f2216848ba4311862220a45058bea86230c447ab8a91082a2a12188cac3082a2ada14dc29b06220e6e35892ae86230e6c14d83110d621a4c25a805928a23644a5688ab057e22bc8b187530cee1fc45f288a51ec21f5c46084ad150214c40ef8251103e37c427a907d01f914c60b08c2113723a7c06144ad9d0a506c6f9439b853612b41cd44b598aa15a2256cdf917d622a4a568c550d36022a1cdc29b062214646c894511bf22fac3fd88a907362b4c2fb81270dd221b21c7c6ab29590a6e21b829b07b600fc32b80af14f231946d1889f13aa26dc0438ebd18aa007418a83219bea198a14dc31100b228e414d83210d26223c4de838f15b22a441d980ff193e36b4a6288ab046a13d43a98cde871f1e7c53a8b2715ae2a3c1a3919301fe327c3588dad19c622ac19d830f095a17ec3c6432187e214646fc8beb02ee26f214dc437071e1a4c14d83211ec10e3e1888df917d61fc42288569086e3b0c0848f6122ea103c161838f02bd0c461888531096917a64418702896b167c0329451096a1a4c0e544b59bf22fac27d830d11520e6c5698ab315022b342fb883700650e6e74287a48397186c08ac61f1eea2642032c59f086e18146fc8beb0cd21fc42288cc9021204ac022861b0c3e3d8403291c108223dd40c885e9096a04540e5839a8c0b10dc349829b0fa514c61888097088e0f6c62a866d0d26368c6fc8beb08a222a488d900086230c4430295e30c2a167c30f853114d21e4a30ac66d0c2a1a4a298c88f0c3614c430f460594722ca456c8b3b15862a4457f86c9169e13dc604845108ae2bb4302866d0d263e64355877d07da3ccc2cc4605886e223c3cf8e87097a20ec31143118622099c30292af05523024355807f1e421a4c35c460587b6111c32b80af14f2368c4ea89b7042a021c75e888f18aa00743cf831514ea1812188c3db088e2b64604845108ae2bb4057916d17fe07d418882848217405c08547698ed22c22551c44719052a4e184896c8e4f2afc5598ead1f7a1c9c5f18cff036623fa525cad91586473c5994a41899a3e6c52080cd12211f9e44880cd12f20db416f842c8ed32c3455c882926611ae666c87692bcd18263f3867b12860d1c4368b730dd2131410687b706d60dbc4bc8709083218243c58a4b1246261435c869c9513040c30e4a77a176198a53accd91f2a1a942288663265655d2534c6bb255d299e5798acb28361872532c1551f42299a524c347142b168c8d045ed8d5a254436e42cb8cf62f141b14141942a0b2c43640fb8cde07b430586a70026355c5dd80fb028105465c3815083f307e4100836e887b10f452482190bd9028e37680a294973e842f8860b098e43ac53381548b6719bc252c6ab0be2264c47e80fb0c16193c15f90db094a2de219cc1570672027a25bc5b3096d26e620486650d3201ca340c6e51f8e2dcc43688c70ef903ee34080fa82ab17c40aa48d98d2e22923d6c76111490d8e4dc8b4f0dce2dcc445886d069a20bc30783632675028e43688d92332342405146c38dce1eb452541558c1a0554868411d857e17bc72a8fb720d221b4771877d147e0d5c1aa81a105de1b0c1ec811d0dc1292e104870491ff23fcaa249b991a226e2204c697081128f660d86e507231adc35a88ad23420e441848349147d035e3e787970f2a2894a0e905680533d5c06b86dc804f00ac0138029243e273a51cc7ff139d289e8318b969447329481c95e69423)) (q (ReplayFast.packedGroup 6 0x49bc3be87630ece24844788bd702ca012c1b2cae317c22b82088c09707c23152012c0150736005402c8027004a04445658ab3159e3e2c8578da922c62dcc4408419041a3622088c0250032046c00a80591b22009c44881111fbe4fe49ef8a9d156a438c4b889791dc6562412ac86d148201a2088c01500b23644012805d04ce009c8b1926f23261d8c3be876712b624845eb8165156a1284571405d8d562fac74281551415009602c8027002a006408d916300ba3f7c5658a9d004a2ad202ec11b00b2302402e8693004e099c1f3811108ae30b4a56867717ca11847b0812d159904461f3826702360164604805d0d26009c35894ad0cee2f942308f61025a2b8202ec05922c6009c6c886ab057e33fc02e8acb1b5217dc714876710da27f45e590630132310a02ec6ab04aa17dc544892a802b006400a8b2900ba2cec3738111015a439ca408aff03f62f045874111802a2ca402e8b3b0dce2b6421b801915860d1c0888177a3422c3a088cac316762ca40888693114a1e7c724869304ae186a088cb2902130d1c45e405d802a2ca400c805d015a0f7401f90e715fe2c3c63281fb099a03148958bc080bb005459485310ee62b0c56c8df90bee292c6d58c030e3a13dc254401580ba00547c98cb880cb176c03f401580ba006408d801500ca02b41ee90e7290231940fd80c51a9e2bf45868109178101961f8805900ca1da408881770879044602c8a1102aa0b2c56b406580b2009c1f886010222019434986b915ae2b048b1802480cb016450890d5216e009456b401580ba00641f38065015a439ca408c6503f620a40628d4f15fa0054084c8671f35019602e843707e2006402c802700ca0424414836515ae080c559436587e2009c21b8065021220a40bbc02722c649bc6d587630ea21df44ad89890942288c560410987ce099c21b811b0d26302445286b908a211846d8836515fa18e4995804480cb009c1f38267023628446fc8beb08c205da02ec06515a6042455289e70032017428f85ab164a126e3fd849c80bb0fc402e8155161104260328ad3003214c41f8805d02aa20a202ec6ab1bf233fc40188011b560172032c01900ca042424d8058821301941f880190936042455982a90716147c2d58acf15aa1fec51e8cfe85534354154449ba4ee439c5b8812522da33942d04109803201941f8811b09360e2c28f85ab004e458c9378dab02121d8c3be872712b612822d5cb71111e10a434b866700e5147e21b85aa89430d1c5b988c72b1221b43f388828213009c084449b804e0fc408d90d51bf205549378dab0ff60174084caa1004a2ae202ecbeb08a21aac501843702360b4c0848b7102e6076c5b3815f013212846218126804b49bc44883470d92082c035876321c6060c4ad842d05b614bc02e8279109e3dbc28f802480cb10dc298806500b200fc1d5c7931051019629883f121aa0194154c6ab17d60afc51f81af0065019629883f100320554414803f004e01920aac6ab02a901961f38267086e046c1c58c090d5611841698cff14062dc445081db16ce057c25081268033019400c82a928a2019400c92af22c61aac1d58ad715963e54511894510e50066032945100ca006423acad305ff3124573401980ca0eac4e98acb150242bc6d491630ec61d9c3be8bcb00322b3c6169069195a4f9c67f81a123f614bc5134019875600640328acb22c636a4857877d0ec62a044e982ff088e30b41e68693114a3d843cf80ed0702188c24d84bd033a1c0c2f4814b10ce21a4802844d81f202ea1e6c3ed0bee00cc2978e7d01f203f45dd85e882ab19bc6d58255124205521d5c0191d7201949378c0922c636ac22b877d13ae2a7454186b11b5a338c72c85f90bf6113217fceb91b223f7c57389d7156a2b2c54e8a831e6e4634515916324de1d8c1d5877c80cb006475c806505fe2b6459d8a91155636ac4f98c0908ba0ecc4558dad19c6202c1d1ce590bf217ec1e642ff85fe01941d18ad30f062b5a1d1c06507460bfc03284750f062c344f88a8e8f2717c433791808f073e543fa845112fe2ec223ac01905fe01943008111181211445b5916d024a45c407684750d4a1aac34993f10cc511d675c8cd913de2a3c8c18dad0bf217ec72c8255089b08dc3c64111955233643fa95e7194a1e848b186ab1932044217fc06507e2006475c889107de0bfc4f98b2916762aac561934f0042082c4cb42ff8032019417f8ad3087b2b5caa08ab285ff006403283f11d720bfc3b48a390c2a1adc35a843d1f262c9c5458abd154a22b406988b508ba3004503443d887a3eeca218ac1264e2a644c1926f0f061c143c286c303fe11d221ec203155215fc54742ff8032019421b8eb9181226f451c82ff0747331459342ff85fe1a4c45286b90f3e2aa454791350d62219c67142ff88be11743558a1121aa37e466c8255068e1d8c39b8aa900d60e8c17f438f9aee21a44d9913480cb1ac400c8065071e104c21e8b2915b22aac5878ac30afe2a42209c437096a1a6434b807305764b24209848b1abd10f603280191d725024226843d223a2a2c16bc5ef1b560b5a226ceb915a62b3c5598a811536034c10593e700d6270c515921f10d2215c417443da47250245848ab915422a1c69583471456464c8b1843d04a90e3e00c80650ee60fc450188af08a21dac1c7844d161d) (q (ReplayFast.packedGroup 6 0x4abc74c86151051005602c80151b220d1c5f78530802b00241b5836f082e060c481866d0ec237e43558bef0052409a004c01500122ca400c83d50042018422381c707f62cec373817680c3002400a801907aa008459489f3071222445618061155654047ef8305041610dc36583b3039a0afc4579041182a28fc1458f5d1ca9018600480150712099c0308009002a00641ea80211652095c43c8b330dca21b49cb85f7012e04b434981eb053500660048015003202f61d9802590f2531200cc009002a00641e5802123fe2ca443c8b330dca21b42fb8365272d00660048a91165227cc00a889115860f0c0128aab2a023f7c10589c50296412c00c8b3b269e4cec3d584bd051621ac05e8b0f0c4619b46208692817b0f0c4cd8362803307ac00c8dd2804b002400a838904ce0094030c87916762ca418a8b33268a078c99c94c51f8e0c240d989a103d22ee2012c009002a0f4c0108a9115862ca41e68b330dca21b49cb85f700122ccc59486e526e20f0c9528015012e3024012869317ca0184271818a804b17ec2fb81eb0d262bb44528c9510e61e7c4444009802a009400a800905b202f40fd88791a9e375459840bd8012071c05e843c838f005416c91ff088e35c41fd8b711ec2071c0928281043a1e6c2c691728503049406e822d00e21e6c34f856c838f111c00a8d711ec22dc416c91ff0502086434b80dd0b4e06863f88df8817b005400483cb05b247fc15481a110f2309c8578da922c630243be845105fe0d9407880bd195622341d786990226071c33240bd824a1cc405e8c5d075d0d9622380ed0d263d820d0c2a907e2005400491ff018a0f2c2238e4b10f2309c8578da922c61d9c3be8bcb05fe0d9407889b90d4a33fc58585ef034241a430784a323f50d96223809706ca084a154c01500120b640fd91ff018a111c154812505de275c1e68ae9177e1fec3cf87b71bf22294349889b15c50bbe234917485530b640fd84471c96086443c82a915d21fec6fc8bbf0f3e1eb2154c469007e1daa004c00907c1068e43c92ee80130054004802590f225ea004c025002a0024154887902360e248578da922c60bbc3588cff034608c2177cab9204e2c2c53188ab184a189c77a42a9801200540258ae310f22ba42c98cfe84071fec1c888aa80130054012804b02360e248b182031fbe42bc6d48879012e146431c812d00121a4c14dc73304c72f947b040099bf21aac3fd8033024e00241774203802a012c3588cff10f22ba2025c38907e20aa40f54025802a0e24012804b13ce2a2c55e8b0901a64b341018ae703d63e4c5938cd91f2a458c35b8a3f215a0c242048aa508fa213445a8c0112da1b4c7d08c7f123a17cc1e7420381a6279c1a48c310832226a0f5c469138a4b248ba82c105860a6a025c025002a012c1c7810b1fbe009c0f584690ed245d415282031f762ec456042038216009c448820304c62aa40358ce9041621a46bb88570a350e3e025801510f20c540f1840922c64ce41c787fd10e625141d58a2309430f0c547438f804a012c00a8879062a078c20494c52672458c2508873071e25141d5440987a610dc23489c51bb2058c24f900100e60c9c34b8f26871f36a48b190af0efa2514013838f1f16130c1b18a8e87572b045088a22871f2c34aef8df91445012e01280150096042c7ef802703d610dc23489c5259245d443c82c105860a6c3c990271bf10a6e0b48163001e2dc403987950b8e10220f5c10b27f24f7c54e8a83156a33f4069838e8097005401283ab10f2099c1c4916300961ff48578da90ece2f5c13881eb07860d248d18a8c83d72afc75691a103d6306a138ca8707862ae2025c015004a458c1d58879184e099c1c482710d6e1284857876717ae012c14d83490d02130c546429b9f7a2afc756829a89870d247c580d31862106443e404b950e2ae45858c95009512862c98ae284e3458c43c88ab115e33fc7de902704e221cc546834901a62dcc4638c7f0c1e21fc43643ab886e0eac298444d938a412c00c4025804a10f61e6897a804b00941f0c3cd25dd009601283cd1402485a1e6c8790029009660480250c02005443c80970a3209c41e68dd515190f3685791631b521d8c4398cb91856009c4548fbd0692325429783cd07d206321e6c7030bd2219c0638fdd08990d9634984d90ada264431142ffa15e458c6d487631bf21aac3fd83cd151909c68b1838910f22ba460d8cff0612059635b8a3e809742bca2e86e517c6306c9b8883508b62ee43da830e804b00544e2904b1bb2006402580250215012e00a89c5209600646ec8025002a11a48ba82a510f20c542618bb1000a53b2012c469086e0f4c43c9001093e0c546d183271c66223a00cc9c508d210dc6fb92c91b4621e47b08623012e13640af401580320054a28401980322b4c00a82fe803300541cd8019004a02b400a811b02ca156c8b1836513a62b2c5678acd215e36a426685db0efa1d8c29388f10096294413888871f550d9600a8025003202b42ad916302ca046c1dd8dab24de1d8c478804b18920d920b2c019004a02b400a811b0ab6458c0b289d315962b3c56690af1b5213342ed877d0ec6149c478804b14a2221c71286110dc605f42974165815a458c08d805d1b5649bc0b2877d080a19b462489d715c62b847d58b9303fe231a0b2d1631b56) (ReplayFast.packedGroup 6 0x243499031004a04cc0028009002a1a4c818801900420acc00480150032099c181802516c6302445580652bc5009600a800900320e6c010c693111e1f645f940198d2605dc4818be509d215944ee4015800a006400a8b0f0be2009459d803507aa008478c8bfc806b19bc2f886ab158627cc56c8e85068e264c6848f3d14c9009600a8019161e19bc3b984a4802b0064002811b0012005401a804b004a079c21b86cb05de076c5128bf3111e1c64272869e809700d400c80151fbe1aac66c8ad702aa2c3201ac019002a00240e986ab006a044c67f804b0a01074e00c80151fbe002401a81130d5633fc56a81551615044e3e787451f822744abe882b09ca136c512856f0f3500d60d080d6802b005400c80050012046c355811300a21d7c5a988f6802b006400280090f9e005443c80450d5637e467f9027006a2bea022c8150ebe01446cb87131046136c9ee401580121f3c00283e7002a20543af80511b2e1c4c2c881bd1046136c48181db21ae19b439c85f7001e33948c082c4802b1aac00487cf003222ac3f88795283a415c0ca8d4d03f600547de4019800a00240e98ac3008a0c1400c81e3059204ca0f1c30515b20d1c56c800900322cec35589f3115622bc406880b08be3cf43b38a890bee34243c54045800a074c12b86ab001205dc181813315b23a14576804503c5074e0e980050236002416480258d5600946fc41d383a600243e78df917d61fc445484510f2e289482b84e909ce2f94481812b0cda3f7c5ec41d38d5600240bb8303000a046c089c8ab004b200c40095ed188633dc45781a503020262002c009000a044c012844705b20f2c114802103a61d84227887912062ccc9cb94dc83a7044c0048005004a47fc06292cd089e2c3a012c113000a00240e980252a02080e0eb8202804b044c01281d3000a00241d280bc83a7044c5488ac30786001400486ab1eae22ac587801916c5044e00280090552044c17091ff05b20f2c078822104520bfc3b08879006219942df828f178611c4758415b9bf24b34aef4113800a00241b9811302b6074c0eb82b3998a53fa0ebc9c505de058c0b48bf3111e1d8432f82b3056e003c0b585091c79074e0ad82a90226042ca048fdf06e60014004820329fe4f7c55a8a83153a2b843fa8cd922c6075c2ed86b703a614ec4264203938a0bbc0b18a2517e61c5443c855483cf3c54a7f411386e60aa400283890012099c5b183ab10f2044c0f38ab915822afc55a86ed19fe468435b86b506aa4e648578bb883cf080c1a48dd7079a0f0c61893390832106c22d845919fa2f548b1888103ce46821e6ca8f279a2a32101caeb15c62ba4376820327310eae0ad800506e62d8c13382a910f2102499c90b500ff01fc2ed8f2102ba2adc5708afb06924f320adc00506e60eaa089c75f07a610dc23489c505de37645b09001058e06f4127815b022623e21d5cb631bf10dce154800500121be43e782ff03d60e940858fdf27be2ad45418a9d01a630041d58519079a14043fd847d06e6240c33686111f4231fc25383ce86e7105c5f284e506e50f363e7874513a255f425e81fb25da532a1d5ca9d156a034c4eb87730df2224406b8ae10fe2075c2ed8c9908fa074c75f87c4874b07ac1e98879074a1d7cabe822503d31d840f443a58f9e0154188890307231d8434c8697032a507427587952a4a4d9c2e390d90cd50c465f28449092a04ec2b280a12aa60a6217fc009000a21e415486f90bee37e43fd80fb204d0aa6004844f004b0aa40028009004a1a4c17f87c106220c546fa86930cca412c5098622862321e400242ff8d2628744e242c980fa078a012c6ab0552009400242a9800a00243e78177089e017451282a902761a4c5d942a980121f3c0bb844f000a017451281a10f2d017682b84e710f2025a002c00500ba3c5a0cbc0d3193a2e6420b82a880bb00140049451181210dc22883a10d2622944518bf2803305dc2278ac32a020e2c0d088e0800b002400c800500ba065c1cd81c7888e0c44245840f01e2058c7088bf30ec2223a02ec005088e0024481805d02631d8411482c880bb00240028447120619b43e780190d562fac4558cff19ee11443f880f3026201749f087451599001600c80051fbe071c3588cd90c2a2c320e3c019000a3f7c00487cf038e0bfc3b086970cd20e3e333856b0d410bfe48184b5082e0e92154c90303f619b409c905684db12d434c85aa838f002400c80051fbe1aac45587f101ae3f045f78155204d0066004844f001200640e3807d04da1c820e3c0190b3e065c349881b0c3d065e6fc87f50e6e08bc56b4019800a00243e78019012e139c49a87970fe23a046fc8693092100660048c4f0e8a167c604845100320e2c3498733176500662cf87cf07de37e43f887970f2a289482b8d9b09d22f942b7819703a2023c1fe400580122a8c0e380050d62006214dc8a10b4900160e3805904ce0024181859f0736578c0228315181200140328cd8808b0024181870d0fca2fcc3f19289008a1f6466d8bea838f00240bb81c7053614c4360866885371aac2fb8cff2701071e0bb87cf0e8e241c0e385310ec255540f4c5911205071e3e786ab1bf217dc3f887951c76153c5f28ed10c9d05de3e7823d0e1a025a030cafb159a3d6c5704029886e19943c788a4800b2b04002941e8033)))) (q (q (ReplayFast.packedGroup 6 0x2b2454b83c300122cbc5a3844d27fa043c0348693008e21e4006879f114a062c2718be4808f1a4c023406995922a5c1e189ff04ce19c42fb84f9002600cc43c8b390dca4a945e78503039d00260028b47165e2b244ff8adf00b201a45a093c900fe002458a904f06c500265978b41097a42dc3d0834713fe0424349861b0efe18e458285db099600240c3948880ff00145648b2f00d22d045a387a11996081485b805915be27fc54b807f162a265464e83632b12399c46391c680ff001454b8ac9165e01a45a08b470f42332c1028059279212f45a790b715be0d1c4ff860100fe1a4c0c586231b62412c9538665006216fc8de407f9e7a19c48dd85ff11da1e042e1896f0cea176c2684069800a2d1c5978ac915be0d1c02c89ff112201fc08d80c1162a01a45588fdf041601ac84c836b12f225c406a825480d30014597807f01822c54034811b0ee62d1c5648adf068e01644ff83e70a622bcc7c580d7160a01445178a0501523b8c59c8753181a056c0a8879f0f6e14bc2148a5b027e003c6d080c503b21d8c6e180f521c1054614881511091056e13383271b6e4a4c16789e0827f30e44e187010a7d035e529886d1dc62902060c069000a2d1c564805907161a4c9fe826707ce0304063c12d130e098a060c69315be27fc58280970bb619dc5f288a51ec21e7c0b981db01d2067400480c1099618ac09f4069823600145a38ac915be0d1c02c89ff1122031c5588fdf041601ac1b5818301ae2c541b8894312f201a206bc00515922b7c1a380c7156201ac02c820b06d6060c08d89ff0c023bfc2fb900510da43ac06c86e90d9d031e3b98005168e2b2456f805913fe031c58a85f10c11031e1f3811b0ee600145648adf068e01645a38eff006603d405e812d0c7201440a381cd092e193205ec5f7080e3bfc4ff8b0509f6176c0118f0318863ccc0a88ebf14b501fe0028b2f15922b7c54b802500fe2ac49fe857f07162c5203fc025000a2a5c5a38b2f15922b7c1a3805913fe14c45798c9500fe2c5464e80d319fa10644e1820101761c0c26384cf145e281450440bb81a626cc89f407f800a2b245a38b2f00b22a5c012853115e632541338adf068e27fc34995f101fe1154229839d00fe02ec59c800d0baa14ba05dc71d0cee0a5c5f28cb5061d01fe2fd80c721be0fdc05d40658d2614c4023c59f0395009600280158eea2a5a004c5db068e32644278b871a322782002c009000a0054223844f004a47fc16c8245018a088411487e301ba011c0ad88d8808f1f8c48185a703421d82012c009000a00540128047073601861ee956f0fc60cda023c3dd088e29a431690e72ade275463289b700de1bd2012c005002a02b41ee8447023600243b98903089e19b4012876104520dfa012c6ab1326393415f86dd21a205d425281ed013100560028009002a00940238061017a1f3c0aa9501008b011402d4061808e0054004806103ae01943588cff10f21402032c009008e00540308005102a1d8402581a280c3011c1c48025002a00240308fdf04062b8454e85db207a035c5758cd91f2a458c0b24061804a011c00a800904ce016c5b18061115622b443c807e80c311a44e2887902c60bbc4198bf3111e1d8434b865d044a33c415b89a880b71f3c0aa88790722012e3e7887912062f94224844b0aca24eca9293671a9609aa023c025002a001408d8009008e2b0c5878ad91b5613dca28804b0cda018428c83b31f321b6c36e83d900b60262030c047001200140128b0f15b22b0c6d5801509ee5144025866d0ec23e643b182cf15fe0ecc5618ad9068e27cc7a886dd07be03540bf886e80972b646d5811b111e012c5f98f9902e6026419a86dc80972b0c56c834713e6016444883f1086e223c5f981db02c60674062886f0a8a0dba023c04b073600940258015008e19b43b082cf198a016451c8ad715822c3435883470db61b7445b89511362205a023c437004a011c7ef804b00b2005400280091122223c5f981e302e6076c0b189ef15ae2b045548b0d033a0d1c062836d06de3004103851b085a3e84306863712b9011e025839b002a00140048047102a1d84028875f07ce012c02c8437111e2fcc0ed81630e72067406281e315ae2b0461c81fb05460a7c2468e0f1209011e133804b004a00540028009008e4abc352806102861d843f2890680c34abc03080652671050e1f387470cca198c6f1941d2b96076c31f80c10285011e02c8025147200141f3804b002a002441481e70cda1d8434c86971142241c112833d22ee20cc421921b056e0a64023828f15823e840f4428f99b23e543528451135107a618a8ad715fa3c84598834719ee21342928e070d6e36dc23c41e7804a20a421b83f100b228e4133804b002a00140048891111e1e7c5f981e302e6076c0b18ad715822bf4790819d068e326442780c506da200c16d89e10a36132430841e399b21a9414d404b802a00240aa9451001200540aa8d910f9e0164012800500963f7c9ef8a9d156a275c56580d703a6240c33681e3093614020f1c9d1097a4cba0e9c41717ca0dac272831281af055406b95550e5a15520aac7cf096a1d8434b838e80970f9c02588150ebe07a2099c7611205012e29887cf2aaa1d1c03085db006a0c444818761044a0cf4aa894e9251900d602382951cae149a012c015000a) (ReplayFast.packedGroup 6 0x2cbc56f802515620eec5a389ff04da2bcc5178a05069e447407f8b951dc6266c357919d21c21d9c4658bcb0412418c42b4029802a00140108b15165e2b7c0128ab107762d1c00489ff0b7a2c1448a8a510bb609b47bd8af3152e0d3c202866d1c4a184437187b512a205f452d4015800a008458a8b2f00120dc458280ad002900860028b2f004a2ac45a38009088e0d640108693114a1e7c006871d25622a5c014806716820d94196838480532ac45a38b050bb61db47bd4025800a0024223802500520f6c223947b0ec100a662a88a50f3e0032012c00907b600140108b150eba4b32010c00515be00842ad8008804308bc54b4009800a0024010802527fa080c0128021000a4ff41778a25159210dc0048029162a17c43378f570c162a5c25e86cb0e32076c5f94029804a008400293fd05de289415289c5029610dc004805d168221e459c87a32bb61e7c452866d0f0d00960108009000a2b2443c8b39004a00a401a81d715e6011c40a8761145e012c66a8b40808f00140048021004a2b245a38879167200a458a803503ae043c57989ff152e0e941e180d319fa30c45a087a31f163c6423e82df16fe0f7c0f0888a806b016ca124029803200a4a124025800a2b240048025160a1d7c0148b150be219bc63f8937152d00a60bb8302804b0014010887918c50086004800515922d1c4ff8adf00b200d45a08025008e00a45588fdf27fa10dc9c38b3900422c54034874500fe031404889d1114a1c5426d8761144a087c28b4091886e2fcc45081db02c6067203fc347112230e41b681fb040e146c09c871680d300140048035004a011c01493fd168e2d045588adf00b22b249c38b3900422c5421b811b068e27fc58285db11721e9c03488a50cda33dc371895100fe12f4264871914b607ec06a8c3880ff148430885af01aa0262034c5db0f4e22e421b83470f3e2fcc4508c99109e05cc0ed81630fee06740628c39180209a44408399035e327a010c07d004100a60238025000a00d45a08adf00122b245a389ff04ce0f9c0348b1500522ce43d1880916fe381c11a807f160a20543af80510ec20a7c15081fb064e401c871407f8bb640a4753905f1d7e252c4f0888b2b1100a60028ac900d22c5401283e7008e00d45a08adf068e00245a389ff0e3a1d1c03f8519102a01440de85910ec230d46068a2f140a05cc0ed88a50f3e1264047802915e6266424289e51a12091c24f83271096172c2ec81bf014e1dea014c26f0b7e00a203fc0090e8e00145648069162a011c012803516822b7c5a38b05145e2814827807f120e1c543b081fb014a229203fc11b0f3e1f9464c82910ec21fe40a18099186d01a601283e7008e00d40048005168e1a4c1818b050bb650943a3870d0f3e2fcc427844b03b603a41938b670c46086c2708160808f009408d8005006a2d045648adf068e002437c8b4713fe01a40238ab11dfe3cf42fb80330206101c9c38d0916721e3403e8a45160a22d47538c431e06296a034c347142a2c52023c005006a2d045648adf068e01640048b4713fe0c0c582804716721e8c78c88091a1e381c32385ff12a211e2023c005168e00d4004830315be2d04012811b160a1c3477f84fb0f3e17dc6218f031932101c3fc8098804b001401a8b4100b22b7c0048ac9168e27fc4488a97004a011c5588fdf27fa0fbc9c38b3903922c142ed80491ef61e9c25e8069162a32745cc84c90a36399c41c8c7e80d310dc3498091114a188c5f9904b032207442084047800a2b2454b803515be002437c8b4713fe099c0238b15193a034c5cc81fb05be01a459c87a31c0e11f410889331272222cac4861880d32a5c5648b1501a61d1c38b84bd0375011e1338025000a2b2454b80351682016456f8009168e27fc3498303160a176c0238b390f4620246aa90291d7e3a9c3cf89e1111e3254579404780120c0c34980050e1a2fcc2cf87d9103900d600480050f9e00d49fe8155111e19b40238b150be2182c25e905713ba28942c68ce50d3e16848e24047800a2d1c02c8ac9006a2ac400493fd02aa011c08d877315be0d1c4ff88e1017a1fc403e849d167100d602380090f9e00145648adf068e01640bb83e7162a01a401a881503a604ca01ac7cf02aa00140bb8b47160a55542ed8747006a0c44481866d0ec21a6467b81950d4a50746358b5b0cd64d9c86c4069968e17c4337860b097a1c4c3af8d571609011e00487cf00b2001456f8ac9152e065c58a801902ee4ff41f784370696368c34d82bb0d4233942d0856f073e366c6ec82ed093d00260028b47165e002403f800500d22c54004804727fa07ac4e2866f02961e1a023c005168e2cbc0348b150012011c08d8ac913fe025c0f5810f01522c140288879145e2ce4006879f017619b40f583d50622229205dc7eb28ba1b94771904f1f42182c69284c70d66242a054c9ff209e035a04bc11b13fe19ec33788791dfe2ce4a2e8d2480d300240028b47165e01fc0238009000a01a434981eb27fa21e4063809680d300140238009006603d403493fd086e11a41778d631bee21e412f406990f2025c0968639074e3d843f7866d039a317a023c009000a2cbc5a3807f000a2b2454b8047162a3d5c1e18009168e2cbc4ff81eb021e02ec0344047800a00245a38b2f008e01fe5a087a100d321e40064047800a)) (q (ReplayFast.packedGroup 6 0x43bc01f8bd301aa016a06bca5b0dc500fe434886b007d030600089fb169a2cdc3728b731c0a0304340886d254a1adc4fc89931116410434283de818f233c05e80c701ae43bc8d080d590ce1bac06a40e990320d1206bc0c717a61c7405e851900022d349ad946700c610fc15f90eb10da0b5c1f18e55095e03f411840d58dd210bc0fc40cd80020c5a063c0bd107a03060008bfb068e21ac434803f169a4d6c45783e3023902f60008ac7121a0a4c56440bb86b61c1a055c34307ce08ca054c0010bde1544372803f0ba5029e4e0837719ea0c24466403f96e621b4877927d007d02964148304812f1b1427e40918bf217ec03fc05f07be25dc3c084d11a2d01a633c8537149901860b18e370ca5012e03080690dca309c02585ef21d501a64f58afb0bde133493e8b931f361a2c066896312220c7a030c00128ce2c0c4128b370dca258a02dcb73009743bc93e8bad07be222c436803f869a20bc98e8706806b406c457402989ee0bd454d40259472293200cc001162601d4584898f226a2a848ae882915c500261a1874d18e100160008b4d165e2ac49f58b408003235400086ff000a0024464801911aa0004020803f064a012c742862e80330014004844f000a002446484470096006446a86930002181c452862f0c760104958857114ea00943258b9b0649006603486d4801300142238009006a240c09888c900d20104025862f0d560064014403580d22324020804b0c5e18ec01a832511aa3d94303403580d200242cd80051192010401a814b00b601840e3405b8cde102a01ac44717fe2754328400980d21bfc025806911921bbc0048005004a006425a841311421d8434c83dd21ce08741408c64803300140348447119201043c9859a8013232403486d90c76032c29c804b0c5e001402088d50c0e1b5c223870503f6439c1bf838501e2462a002c8c9000a01a40128041006a016c3e780190d56002432c405b806a01a40208005009618bc31d88d50c0e235c66c83690d561a4a01ac069008200142bc804b0c5e0d1c012864b00b214e403f88d50c0e19641c585f7047631dc37486eb22c6041430e400591920014034859b004a010401a88d50c0e016c20a85c916de044c2a8403580d228b431d4005919201a429c859b004a192c025862f008201fc46a86070dfe19644f88571006a147c2d58004806b17bc01a407f80d215e401288d50c76192c29c90b70c0d01a646a800080cf244c5c8400d801a2cba032c6b5101622aa02ec6ab1156202c15f8beb0cde17c49668b6d21a2193c4c98d090156154c536404b91aa012a02dc001004a055432c404b91920004020860710f2012a022cad71d0a2baa012c8d500020f04000802500b618ea012c00100ba166c01286f90c0e22443e786ff008a15443a388791a9a365c3178fb7223a03d42b881c50b921af420a8530808b009400086ff0f9e01742cd80450c5e3edc88e8cef01ea15c42e4875f1b2e07143894045914e009402e80010c0e2dbc3e7804507490176012800102ee28a431d4025800200941e0405b800228a2012c0010c0e0094025cdd50aa100a67428324804b21e400080250c76000451483c0804b00943a980010c5e2324020802900960f9c02885950c7204b45b880730b7630a439e854a809715c407f861d0d260e2c08c8f1b064900a64648001008218bc37f859b0bde00a401ac0010cde3a1419284372301009600086ff004a10ac31d4025800218bc4648041004a00d42ca811117ca0164025838b0b6d012e0008035022215e41a385f710da000430385c90bb600d40888579068e012c8b18c49064a2fac2f58451034a184c095404b88ba200c691884c806b000430385c90b361054014c5310b6d009646480010c5e01042b880ff004a00cc032402580023edc2cd401589422b02006cad30d9a2b9a004c43705a500162a887fb19f500064648005168e0024223800d0df2005458a8025156200a48ff82d9018a08a496687611206229443c81bb16821e8c5f98b391a1e128c72988b508fa3f2c0b98001079d00a60028b47004a2ac40068009088e2b7c014803516724e1c5a08131120500d60148005002a009458a800d0012111c01a80ad00ae28bc31f804717e62294336876104523e7a023c3dd03b6039c0a44035801a00a4002802515622b7c1dd8015168e2c5400489ff152e014c5178a050c82447407f899b0d4a1abc8ce84f5006a2c143a28d6f0a961d846c38662806b176c0248f7b0a7612f44278b9f04f100a6002802515622b7c1dd8015168e2c5400686f9001217c433792cd0c1612f40148b39047e4e1c5a0959d20ae1c4c0fd855504ea09cc056832b152e266c08f80c902460e7466886e306a217644614029962a17c437c871d01f500960068aa300110056006844f001100360048447000a2d1c597801523fe03140128b1510f200343cf8a311149009616c81fb23fe111c1fd80ed1a9e2d045b88f611b464904173802185da33940dc4015800a2d1c5978009088e2b7c0128ab10776008458a801500522ce400686e5047e1e7c67c88a5108219b434b827303f61c044224029800a008458a8b2f15be009455883bb168e002401480ad152e00d45a093c91a9e234436184c7165e07fc58a89ff145e28144cd8a0906a6239201ac005001200a40568a970a321c7400a8021162a) (q (ReplayFast.packedGroup 6 0x1fc457889fb0f3e0d1459f87ab10160a2c4358347018100a60008029009a2ca43a68b2f165a0d0c05d404d800200a40268b4d168e14ac03a80011c162d32026c04d00fe43bc681802901ee27cc43c86730d56493456c82bf0b321b247cc877c81ef0d0c3a680ba818f01d470540bb9bf22fac4548e0b0ce61e7c0a2406b8bee1aec6fc8c031caa0afc254404d800221e456e807f09ee0d1c38e86ab1d0a0132007c513001d01365f586ab0bee004c0268c031162049a026c8bd007d00a603f8029165e01340008e0b165901360008b2d00ea1e7c59488190f2a153c681877313ce1c7433986ab1bf226ec5f58655057e29840d585cd095100a6000807f003200a45a68e0b00022d3455893eb16822d1c40c879f0f2a153c8c890ef13fe340c2cc88f30c32253c1ef820b0c02427c035804d14562444059406ba32243bc6818661124a170c003820b139a012404e800300d60dac4768893035900a60148e0b000200a403f8aaf27aa585c384886710d21b9c25e806b018a000438e80190d5621e456e86c9190e23f2014c07f0e3a00643008879004e02ec3df87bd1a0600a42cc80c715361b243be86731f31031e3df8d030f7a18644a7832f0b8625cc4a085990f52082c005827321c61b2411b88930efa23b435f88fc81770004013871d27aa2b741a386c91fbe0a2c35587ab0b0a161c83888fc8017082c7d4832f04e6092c00580030dd63ad41bc40a582de2faa03fc0010e3a00643008ac7139e2af45648879156602ec13380a51a3a1ecc44b818724de14143438dab01f601fc16f8c2b1a4d029605d887915920294561874d04ce0d0c0008ac315662af44e78ac70e3a031c44a88970cda061c3438dab01f60b3c16f8c8f249e1c1455a8ac110d220642c49151068a01cc48c816304de11443c88748814b2b0c0008ac701ee029444a40fb8b32258449e834f08ae37848a881e5049103de00080bb06861d3443c8ab315922af44e78ac70f3e01d43de8b830b9614cc35588991d0a1b7c0bf8900817721e45598abd0032180405d8001158e347454c87b3112e061c4e78ac924de1a1c8b18dab1fbe1d9c4b0897305be36e469340bb800202ec5618abd153221e45598ac9139e2b1c38e80c7112a225c3368417030e3f7c55a86871b56258416f86c31f522b0448c881908a20d1471b816322ae09ba063c00115862acc55e8ac70e3a1e7c03a87a910320d1455a8d91017b115c8c9899e8177000456380bb0a66225205dc001157a2b244e78ac70f7a029444c8fdf120202ae3558d74814b00042994099907a177a01fc5f717d637e472a8fc5061a12a200cc001007e166c29c85d300324624303407f8efa0cec60990c4807f000400c803f00fe2c4c70b80110ce6070203fc001003200fc03f89e7165a4e0c55e8b29164a03dc93e8fa111320a1c2be85c30132004470640998be2050203fc019007e01fc04c8093002217c433c90eb184e43bc52e40998002006403f803f168a2cdc372945d0132519c82790eb10da0d3441780ba813300045a289fb013100fe38e80a5157200fc00080a516262c2455c8019161e277c68e86870ce61a240088007162a43bc01b91630b3220a443c8acf0052173a052c019014a2af40008b2d27062ca493e8fe1050e02ac43a8b2e8157458c4c995c124de21e456940a58002029400c807f11a619e468e89f301534b340698a4c814b006403f80a5076e0332052c00100322d144fd807f0133234c5b985f10cde4b3433d82cb128607b47d0860b14ba25f4263885721ea1e2c20c8923130a1a72049c0010bbd01fe0008ac723122b0a01fc3b721010066467807f00321544020803f00b20e242cd85790002174c37f85ef1f8e3f0c45782bf018101fe01f805b90f2016201fc0190b3615e401f80a90a7100fe01f8578809721e40558092807f14e443c862f00020d1c07d85d28033000401f8ab91626001c57180a5007e2ae4584807f15ea20f400c8773119e2c540008b13157243bc71889df249a16644d3894d0b86001c5718829154234ac84f8fa9139a0124418809d00f6264c1b588931a0d00fe000883d007e012c4f38b2d157a0f0c52680c704f9012e01f807f00b2016c43c804a80b700044868ac7139e2b2455b8683099a264c712861111321efc7cc818314663d3a01fc00100fe20f401f89e7165a4e0c55e8af91f862b9c93e8189113222543b988cf082e108c3cf8a61165e132494f89931f321294308865301a64ba404c84f715a500fe467807f017a016c03f80bd007e0426000887915ba04160008b4d1b5627ec9ad895e817b00044868ac7139e2b2455b8683197e13345c989930f7e1ef444c886b0c223e640c18a330b322afc3be915110f22aca03fc00100fe02f455c8b13060a20a407ec00715c502f605e8abd018e233c59740c7800223ec59640bd919e01fc02c80bd10f2031c03f80bd01aa03ee3418cc281ab1a0c1ae8d76818f00041c48b4d166e1b949ad946707c622bc77a8e050183395451f407f81822c2428c883d119e2c540008b13157238c492689df21de16644a685c317ae23d41ef800715c620a45508d2b1f52427c197804d04e628ac488870700fe002c1f4834704963f1c51986b712590306000883d017a03044f38b2d270649f444c8189112a108c3b98a3b14c1030605e80c700b720f446780c1007f) (ReplayFast.packedGroup 6 0x42dc41cf8002209a0e6c0010c89072e00088de8393000439a41c7800214b20e2c0010911070600082f6837f000437d41bd800217120d6c0010aed00f6000803c83570004a9f41a58002314a0d1c00119190686000862481c70004071419d8002163a0cbc001104906560009466831b0004654418b800229c20bbc001113905d600089c882df00040e04037800200da0b2c0012bc105860008fac82b700049ad415580024e9a0a9c00127d10546000948a8293000499b4143800253da0a0c001290504fe000950c80c700040314139800227ea099c001167d04c60008adc825b00042e9412b80022b1a093c0011529048e0008b12823f00045a2411980022cda07dc001169903de0008b0281d30004351409d80022cb2048c001155d01fe0008af0800b1aac45787bd0f7e19cc02f800513121df46d581ab023214f2026c0010af20ed42e940058f7e1102001c00100062cb40268b29000a004400589e7157a3f846818661124a001c339807b8066317c7798c40800b000c002804d1c1a2c92026c8cf009901e603081130063162c018404d8002000c5968b2f107a00145928abd13ce00643588cb926d220140038ae7115e114408985f70af500a6088806126e9000e0008005000600440148b370ce634744678b328053000402686e50006243400885f700510136002804d184e000c00880c70ee624340088d030dca2184003924d002e170c30c894910ee01fc56c886b11da08141218e07073207c418682b0809b233c001c0010bbe00040028019009a01ec3728c2710c203a400380f715e638c492683df000622743828897040a03ea001c619135a0f7c2e186e5107a18043b9809d0bee024446d80610222000c9ba807915bd02764368bcf0616027207bc6e510c20014613902b26e238c42e086b713f222bc0d780f6823317f433985570ca9044e03082e902231a443e5882c821f19cc29e40f7907a1b846d782fc81d3013403d8005184e20f405a8ac881b71a9433540b58dca4dc481588611a6e35d42e0809980be27e404b8fb280f701340028b3900321804002883d157e27ac3588d75249a43bc15f807710d635d4877924d07be236c102836b10ce18644d682bf0122043c927807b1126239a03bce5508f501360008005158e2cdc0008b4d1c0a1b949b889fb107a546c6048b3f013217dc2fc85fb009a2bc403080b515ba36ac03b80d99cb2307a05ac38916da19b43979374809b000470286e526e227ec6d488730f1a08145df87070b0a013204cc6e510da43ac1a68001169a27ec2138e55119901fe52587b31981013e16f8704809b00044fd87510ece268c04e92a50f85012e43583571caa23343a8877d1c5226243c685590965001643a8004805324fc4364005800a000404c400b8f72492a002c00100fe0064014800b169a2d1c59789ff00962c1400390ef1c622bcc002874d0a5621e45a08e8f15be1b9c168924f09820d1c43683df03f6081414e8781046a02d464f400580022d3459790ef13fe2d1c55880050416464430c894f213e036c9da404b8002002c4ff8b2f168e2d3403f80190c021464025852b10f201d45a08adf112e1b9c1a38423084a21b46bc86870121012e000800b13fe2cbc5a38b4d005201fc00c860115624ff410590ef1c6246442e18973004e349a005c02900fe002c0258001165221e45698b2d13ce1c7435893d91972036444b8dab055a35d42118895181213dc254868701ee15ca025c00b005201fc026804b13e60ecc65c8d7521de493445782bf07be21e456c8dab0ae61d8c2d88dac809721e451c800721de036444b8425249a0f7c0258111021e2b32025c00701b2225c212887914720f7c13385190096013c07481119b5613dc41887630d6a22ac07bc5b1220503a66168a81115e0afc80d88ea81b321e41a1874d0f3e01d4013858908522e0c3588d911596179c65c8c09009612b2026c0010052002c5a2800100fe21e456e834706861d3400c935b1d0a2bc46d584f711561fc402680c100962c0c0a980d901b703a43e58e37257a1a540ed80da81b300044fd89c9167e1c144368065040a17ec53640c180022b7454a88510fbe36b2026c00111561fc46048af113f61e7c02680e910ca05141068b3f0b96161c2e886e103020f7a005c019005201fc0058aa51fbe2b9c0008b2d1652009c30088950d0e1a2444b842313ce198448b8619129e0f7c35882bf065e030446d85fb03fa300406c909f0246305475a892c8183395460195c0804f1e7c074807480170004014807f0e3a0064300800b168a27cca4e8aab04164fac877924d1c623ea459d83df0c32170c4d2894f12e601ec84f87630d6a22ac3f883450f3e0444693400b9fbe00a403f80190c02030400580f7004e49340874111809220c2087c897112a061c87783df0b861ac40a9809d021e1c14287836e821f32e4604830d040a236c1948e5511d503ee1af88db10d903de0138897112a061c87780f70e121c0c102835f10ce1ba49268c0919723954504830d11d503de0c385830b861ac44b98bbb0319002e877871d003218043cf80750f521ef440c834527f21ac454e8bd51aea32e415f86190b8625044a789ad12e6427c03d8813001620c460a8123187103060008fdf005201fc38e93d526b622ac15f88af009a585c43386e71caa300c254404d8002))))) (q (q (q (ReplayFast.packedGroup 6 0x56c0ca806307c6302415f8e550ece28fc1a38d09020627943c540cd824603ec09c815f0266033427b8347032a018c4f286311a12246a0aac0bb01f6003c02681551fbe076c0fb807e82ab013403e8a47068610e443c81010d2a04c462487d900fd02ee026800f0176076c0aa81bd162a06345648b41145e183444c88950f5e0d8417186f310d906f60de820910f228e41008993040d08261498b0c840f0ab461682408403482c156953082ab02ec026800f03b605540fb8e0b0f3e11b20fcc6730d560dd445582bf13263e647fb84a904821fb20fbc07d08da1fa434a87d882ab013400780bb03b63f7c9fe90b313ae21e40aa41db82ae28947c240bb801e02ec0ed8b15031a2b242958899112a49f4211857d16821ebc43c8adf13fe28bc5028d091251076e0ed82931051076e0da81bd85262ae20dac00703cd057e40c87c7068a0ce47c240bb868601340078741148e10e443c80bb159214ac56f800715e64af40da8e0b0f3e25d46cb8c2108e6057c22883f9018506d63a081f7036902ee0b9804d00fa1d0405d869502021f6451c8155156a2acc5608da916d20ae4168846682ab001c56582ad15d504063a088190401003e02681bd02023f7c00780410b3604b411083250f8e04b4341821b0be21aac45587f103b5026e1c481f90be214f2007c101037a013437c883d001e2ce458a80fb13fe06345648ab127fa49f444a889905c6105c2be820716820b4478c931110e216644458839129a4332007c1bd02023f7c04d804d04620554095811901223f1c1048139107a1dcc3e3820b0b6604c41a3943308a2003c119c7f1093908c60de81011fbe0a4c04d422b8abe29f204dc04d107a2ae409189df16162b8c5508e310abe3f1c586822b159e13bc14186c916ba327c3b183df0136249c3438277112a4a7c09081d484570e2405281f88443032c65f421b8dfe14a445584510fe2003a108c6ab028b1a0c0a2419d8f8e0d0c09686830eb21bfc0a24101837a013437c810116722c5407d89ff031a2b247e18af324fa067444c82e3082e15f41038b41145e3c62103c83d0ee629842c085850db6182c35285f1040903f607e812283f31f1c2348206820306f40fc8829068601343ac821b04222fec41e87730f8e16cc110811902b6018c0988c09057e0e4c08042218d0622640a28417043f1a94102421b837a07e4414804d041608461498202841711a441e87730f8e16cc103c00f00c21fc49ba88ab0aca036a007c061146a1e5c3ca831905ba0b042b58435001d0816030866b0ad627da0fcc1bd03ce07e40fecab9052604aa0fcc349000e04640ad88bf0245079e571829300fd06f60de804d0af2079c7ef83250aa2010437f81d703e71f1c4558205115d079e2a8804103ce075c0f4c1e90ad1079e1da812c837b06f402681fd167203ec4ff8ac915624ff4718820716821bb416893110a0e07cc58281f909fe201c924823504161d8c0f3420b89fe1acc6a38daf152e03d46b141f38ad21d5c0f9420793fe1f1c7f28b0500460f940148ade83fb06f47ef804d035207f4103820283fb06f47ef820b009a06a441e820718121f540fe8fc7041a08442af876f1b56152497a41fd9c6227ac3588afb16622a9c15f8f311f9e09041ef859900ee27e40d788db129a1b8431a81fd0a3a427a108c20d0abe27bc57e84ff012e1ac44748106841b546c55442078f8e081c03c8111071e1a54039420b809a06f47ef81a90ad21d5c1c480a503e506a635889d715d22a7445588af057e30ec0d487c71fca2b8404b83e5147d033e33980cf1c1508260998d73034d029635586730149081e35587c717d622ac102ca0308a21fc4af784bf04563abc21a840e840704640ad8dff026506f60268759068606f45648cb90fe2456c3e38fe502e1079615c82d10b3106f61a1804d0eb2079407d811902b637fc45581330fe21f1c7f788651fca12f42e580f7037a1482100c7c702e107960f2856883f31ffc59c8b41160a2b7c37684ff072a0d1c40488070e5217ec2fc824313ea0b943c687dd1b5d07de0b186950f3106d638987170f3e1fa40fd8e0b0d2a06d461c41f18d2a1a4403941e79f9e0f7a0f2c343009a1d6400381e508d207a40f581f109ce096c38b8225190250240f38b410a4607ce3f081f70fd2058c9ba41f183d607a423483d306861d6402a859f054256e437e81f303ea07c427484e1257a10e40af841083e31d64675954c83d711a41e987590926365c4ba93dd01be030c389815f09d210e20f4c7590f8e3fbc6cb897509d210e40af937483cf0e2445782bf16da02ec3368a1d12d507961c483430eb2001c5748af31f8e069c57587c71fde365c4ba84e90fc210e46108159187a05c20d3ccf51bfe069c1bb41e1abde0e5a026c0030a7201340f08607025a078e00b801083c3233c02641d1a1de49347188598822719cc620404d8126000c37f80410a7200640268113064a04b429c924d0af200640f081d30c762d3c3218e3107be07444df41e1825a1e7c0658027103219cc2fb81db8f2a153c327411380823a144df404d8af204b42a8804d0226074c0ebd51b0c75074e44a8e0b0cda01e2089c12d0f7a1efc06586431c620f7c089862f05063f1c6d58762822738c423480058f520fc4002811283a336ac17588ab115a1ad44d740058d563f1c15f80048003) (ReplayFast.packedGroup 6 0xc0078011006a01442b8822f06450146001800f000a181c008812d0ce6355c2e480510c72139c8188ceb039a4454038858d1d2e1c62028c011025a08f43cf8e0a806b003c0088003025a19cc3474025807e01240128e67113206040c28846804b458c0248025006a166419d877d115a42b454940358d8a00d201fc7bb0656225c16f8eb4807727e464b40258f72175c44a85831ef5000e0018875001d00661498ace800f458c3be90610b31000e00380290262000c093800f045e0042003c00f121a00440148673003228e40038e311fc2382c3dc8661124a01ea00cc00f0022000c01480050741000e00c8003027204ac08c8091060a00a40988347047e50cc1ce81af001e00442fb8bc70a9221b2001c0190052046c007890d00060044339803a8007003c00886730512000c37c8005166627cc56c8aab068e2d7444a8d010766076c36d858114c10066014805900061be40078011121a009408c8131003200fc5248828807f004420e81c6804b003c48680110052046c3398025007728e468189bb0d4e29ec0194025801e004401d802900b2000c08d80051666009441482570802135201dc00f121a006600c8010805321dc00740198032046403f83490d4e17dc43689310dca03dc04e85a3083a048a00cc0050032057c3af8051083a2d4c07e4019800e005650b8ae6801f024c002c00f00b6233c0078059000a04b42bc8041005215c41df864b002a00642cd80d32b6900662a88041025a001c19281e90c76032c01d88972bb6105c60c40158af2003c2a88059003204b40038325002a075a014c029000a1bfc2a88041001e016402e85c9007e3f7c4c6832503e633bc2cd403f931a00fc0ce859a80bb00a400286ff0aa201042bc812d001e01641d8805d1fbe0c9423484931fca166c50f8757107a056202ec041083a100c2cd823506ee067431d4029823600142a880410af2190c09680190a7201742e4898d00c6003c02c83890792099c7ef8325004600a2031c1d112a9017629c86e5003201042bc812d001e01641038fdf064a005401e85b4802b0e2401485f7021d001600783b1107a00144e78ac9157e34dc02e8abd00c6042c53f83430eb2005402a8ab7054213fc04b8daf046a22bc07c8729057e0fca00ac00f000a2afc031883d1592017455e810b0eb202042738fef00290206095829304e1018e69b8ac9001e01641c4811b00c6041c55b4063907a2b2402e8abd0e7607f202ec12b139e02d2002c00f00b20e241e1800500ba2a5c54686b100c6041c5424063801e018c00ad51b0029018e358800f0786049c182875906861f1c7f2814504e10176002800f060a0f0c02c80df0102018c054830507860e2402e882911f6056c08c809b81ee065463c4063801e01641e18305000a037c040863f07620334031800f07620164182800501020f0c06f863f019a0e2404d80a4819b1f1c3ac834308d205c461e810d03b234540a3827f0e29026e002800f00b20f0c18280df03690206007805907860c1400280df01360204054c0fb16722c5451780cd168102060078059000a026c101800f060a01640408403049e001440a809b058e01441e180df0eb220f406a8469105202a4206946d257a05a41d6816a81ab03540038ae881ab003c07e800715d64e14066c0d51e31026e18284030eb20d0c6a08051102a0f0c06f883d0f8e026c07d8b1502b227fc07d824f0142293409a409b8f8e0c143ac83431a82014420188150786037c0bb81190246072c1f880cd0cde026a0e5c1230ee6093c41e80a10b6604d20bbc3c3060a037c1828759107a06d44148159819a02a65fd80a8819b03347f741358276554c039856d27ba04d206fc38903d61cec01f805d00c703ec0038af280bb0174052403f8e7607ac3ac83430f8e3fbc4ba871500c613a49ee80df044a10e40f782c502b230f40ee8200800b003c18283c300b2006401f8207152e049c54689c715161ac437288af0b6a11440e58d75000a01d201fc03f165e03ec59c8b050dca001c01185b515e600a40bb403f87860e24052803f26f601d46c785b4814b056c08c810701ed00fe3b9883d000e02945748afb007e00a2052c38904160294014420b8d622b84083c097020d081e3b2825284031f1c61e886483ef41546d485c0801f233c00741db8dda0b4451c8506819f012406741bd8d4e148a0afc00711dd03f607e8ab882ab01f43a089751ef214443a741018e8229dc39f40cd89ca136c95e93752652058ca97816a81832a842af8b0c81772bf49168a8e80c71d646cb405d800e5442007c06300ba003c02680c103b602ea060c05d0182166c0318041025a01340078741068602ec3e38210817702ec09640c180ba018c026800f025a03040ed80ba818301f40968343020202ee0658e0a80c7017409680630b36013400780bb03b6088205dc12d0b3601340af822080c7013402e8041001e018c7ef81db03ee0c92031c04d00fa291c1a1843910f2040434a862f0dfe3a143ec832480bb003c41e80bb027203ec03186ab0182048c33784a500ba0fc445788790281030605d80fb00c61aac026800f0e82291c5f588ab08a21fc40608fdf00fe4af400984f50e7e21e415a840c818311445238741068610e443c8141257a03041f3872280c702ec09580fb027201340078155024603347ef81db0266)) (q (ReplayFast.packedGroup 6 0x46c0648007002203e400b8e0b10ee042c00587bb020e19cc82a81ed00ce31342ed84b1021f1b8c3568a5a80cf2bec56689db153e0d3c2cc8066821727cc5268b0e820f275c5768ae3050e01ea00bc003019203e4077855507ba005c00380110207000c7748e0b17ba1e7c20b897502cd03e600180f9000d005e00380c90022005c07ec00301f321dc05640ef81de000c003801117ba105c64140ef8192037c00380170021008e0778af8802f1dc40778023002e2cca077c01715fd037e0218002817702ec02d40d98286297c57140d5800602d405640d38f4a2b2a067c8072622033a068cbc5149903360018ae725322baa064c8cf000d017e0078ae7009721844b04007809603ec02f8007013706946fc40078096046402f883d000e048c07d8e010b65001e001804b000e1c6c04880fb00fe046404d94a30261026e02580fb00be1aac00380bb0bee054202fc093000e012c03f805f0006046438d809101f6528c098805b02b6026a02fc00302321c6c04880fb014e4134098404b8126000c0258af31672001c37c883d0e362ac406680c900be2b7a064c0030096033459c80070e362ac441e8af30df20322066c0030096001c38d8ab1019a2bcc59c80d115be0d3c2fb89ff093a21b438f801281a3012c59c8007019a02ec77f85f718f22c12066c09300962bcc00380cd01a1017e58a823f069e27fc0c694331132225422984550842107c02f8a610b02161436d860b096e1f2202fc1e52492017c9cc40d180061c6c59c8ab115be08fc1a789ff2866114c22a8cd102060fcc72d40cd8006012c003871b156220f45798b390df2029c064c003162a0f2c4ff818d1132225420b8421083e484c1bf8ba1018a07ec308860d0b0a0fa443383df14c208e442a406d800615b4107404b8126001c025806d17d637e422b88a9019a0324001871b00b617dca648bf1009903364e9804c8193000c6fc8beb11520f2c75e848f0aea13a405d86a90cda226420b83f707f61954a0485ad0a6902ee00183cb1d7a03ba05cc0030fd21e7205bc8ad16d220d415c8ad680db01b42b440958b3a1bdc311406d80060f2c003871b014e016c02b863f016e1f1c023890900ee01b4222922f242615b40704077800601dc24740478006011c04a40b7852602da04ac003091e1fa41e580770aca120496a85971321016e3ab80b50c82014c23b8003016a014c3ab83cb259e123c9c5854109b6153404a805b0e2502de1be8cb8816b000c1e587570555029e00183cb1d7a1fa424784e90d223f9435440998a6a2672040c3751fee013203bc071222a1594917406380da45ca02ec0bb1551016e42f81b8809b003c02640599746000a025c00703ce000c57486b119fe2bb438d81a8800f001c08c807f01f60274372804b28fe04c2025c007013a046437280fb00fe04e402c8123032a21b473e86e526e20d5c72a8b5f1442029c4b2804a80b3001c04e811901f61b949b88051800601fc07d8da9023228841e58ebd013a1b9409c815b0406546c0e488ab1c6e1fc402885f71c5221b473e8503016d014600183cb0156022c537938a800f001c0288475165d0146007800700b22ce44ff8af315be1b941a791a11cb62c544368ab110c217ec2fb85f901b2090c46d878b1266251c8858bbf249e1e7c03a87bd00a20f7c20b889902f60aba02cc05900ee017402cc00700b2003c6fc8beb11524f845ef808080b3001c02d805900c61ac41ff4063991e2f7c0fb4007800e2cbc03182931611018e0038063165e003c35d89e7010319cc3f6406380060f2c75e8007001e279c5738b2f164a1ac465c87f1101e20449b4948f1c6e35d43f68da90d0e5704167819a800f02040318b39000e01de1498b0a800f001c00189eb079619f494c806a800f000c1e59299166236a46478ebd13d61ac465c9055249a302415f83df14ae114400380770b622ccc46d86351c6e077c07a80ab075e022c8224063801e02043728c2710c2026405a8a2f162a39f44368bad20a60d5c1ef882f179e06dc4c089e3182e018c2ac8503096502d604c8c270dca008600183cb25322d0475e80931c6e493428380ab259e022c9c5807307f6049401040ab80061a44054c5651322554c1c14099984e00a4040409788a211c445786a504d502061c495d115d22bcc41e86e520562184702937113ae1ac46048d75013228fa03dc00f2292119489c405d8dca2f7c43081f700b9018e2f88679227239f406480d080bb003cae88ae915c6050c573883d1c0a32fc7e388991af2067c4c9876280b7309c02d805d16722b7c13e8ab11a361b941a7924d20aa286467c8b910b32017e2d8891280bb309c02e8b25154a528c569405d991e00a456a83ff249a41546d4834f22a21ad431e405b8006309cae88ae915962bcc54e8ae7107a0a0c50c924d1b563f1c51987630d12262c44c841702fe060c9588a83108e02e202cd5d115d2275c5658af315ce1b9443093711b5628cc0b986891132062420b8e370156014600183db06fe022c2b29552809b19cc521403580064a645988b4110c207da014cc8f03ed003e1ac8003800600a402c400588663862001c04d0df2000c0078011000a181c2bc812d0ce600d46ab86ff0b3617c4096864313b2562470587b90f76017c4bb8bbb09a500d60078011000604b43398005006a255c44a4035809a) (q (ReplayFast.packedGroup 6 0x3aa409d8c3d014204342ae40b180064b3c058856d06fe0bc48b940b180064b3c05840b38006001c1fd8a1b082e4b3c09288970f3e04ec01e409980061c6c1c480070762026459c8b2f15e61b9482a8861016602ac54b8a2f031a2c549a38e7d12d2334a059c003001e27fc133811b00860f1c582895511ba166204cc0030e360d0c00383b1013202ac0f38009016601bc03887cb0aca259c91740b380064b3c059856d0ad611c41c0849f1c96064c446872a801301d40048cbf1f8e2c2a059c003259e3074058c0b113220e02058c00f0cda03a40c780db0fd902ae001808b0d22027c2cf81150d51027e001808b0d220d0c271862301560dec10b824f013e021a055c00301161a4427186230426027e2b089908133003c1338389000e046c1e3895312aa25644978c270132079c6d4905503aa305414687630b3228846478b248133000c02183fb1436022c20b844304321a4444b86a90f3e01d47ba922e812f36a482a8a8d138e2a2c7e3875a811f38dc055407f93be004e0268b14801301d482a8189112e063434195310d0e107c6d489df0011001e009800680130f7c41a899c800f002403f800701f621e4098815b1d0900960128aa8811b000c3a38c9280ab2bfc5558a9128222b62010c0030c46187c3878bbc80130024049801390ea001a004c8cf0026382c003800900261d0402a883d0e3a1e7c38984bd0ce6297c083401380aa00840098894810b11444579402802719b40048013000e06340a18879031637845b48e85046a1fc43528100804301540038013001200843a0879f0e2612f4042808d1132108443c8c1d027e00649a38cb910e2115c78d834f0ef2247c0bc408d831a54c444988790316115c5b4834f27fd02164eb8ae315d6050c31487b1001e2264232861080d7000c3a08c9280ab233c00180070026002452392cf0e82011403980550f3e22543368c9080ab000c01c8a47259e1d04022807301da49ac90983eb22e6299c001874112ea0114523807301da167c059861f031e030c08b808f011a05543f8822f010900e60018a47259e1d04022807301da1a541c0861f07ba167a010c741008a20640ab8f851fde028404f8e1f0e7d00260048055002100260048092801b000c336876d1d0d00260068021000e002401c8075112e107c21084f3031a4e0c0b086e721e201946d4809907bd00260048055801a031a004c83d0012003403a84f3000e225c44a8021030e107c43c8055165e2d0456f85dd1d1e493c3aa858303fe2f4202ac00d00ea015444a405fa562000a004c003001a01d444b84172562002202ac41f001a01d42798187000e1c7402a805f15a651dc6d5880b101a1a1cae0405f883e061c37390f11b5201941ef85d1016d015605e8ad6804301d42798189112e061c5758ae70dce43c402f40098006004c02a800d000e0f6c3a6834300124c34151823503f60084597924f1681008600680211bc22b5c9278ad280432bac9278ae6801b001c43a8093000e233c41e80970ee6004c38e800d00d62c542de831c801b0084467883d012e001c38e800d03f2382c3398eff1aea49344ff8af315be1efc69686dd069e17b452d40218026001c467883d012e1c740fc8e0b0ce63bfc4ff8b2f160a1efc76988e3004231040588910820f07e458a40978022025c04940fd8022024a04bc0110ee6004c00380c9026a03f43cf8e37012e041c0b98013183a225c09e8af3165e2c545828ab1152e2b7c20f8f4318fa012488e81b1098904f641e80070e3a006405e8668812f000c3e592cf1c6e1e7c00883cb141a22543368381012e064436840fd8006004c00380c9026a206441e80110ee61e543cb82dd10f2159409292cf01fa0e1406280f1028a001c38e813d0d4a199433691f9017a334c56741458b7a06ea09ec013277e001c38e8605115e22ac15f8acd15362a0422d9037095104d60018013000e0f6c3a683430b124b3c0958e370f9a04d402a930d260a02845d7856d0e5504d60a68002825720641b340c98006206409080c91c6e03b434a92770e15032600180c90f2e0b74092941301da29cc0434121800620640448366820f49dc00140bd869e02f207ec003259e0f741c380dd01ce29ca009c00710ea004a07cc7b3151608bc56940ef9cfa0d5c41740d384461caa064c0710d22070a009c01301250116ad280028027001c43a8003000e1d2c0228879015a004c05980d3019229aa00cc01915bd034e0648b2f15be2c540c68a2f06650326a8c8018808b000c003874b00fa21e40569409002602cc02280ff069e54645ca90e1165e115482a80c9031201d45a08687112e1b9c15c83f50b321e143c485ad0ef9032682a8cd1046a2064295873f29f2493427a82370c66236c433886107bd0116001800700fa21e405694090e96004c059883d0a321c7456f8ad3185a323c65c924d20aa0afc4968599101630542d8893d129a011431a832f10ba04847928a9a81672a5c6248a8080272bcc54186b1159622ac6718dad0fe213d409e8e588017274c56b84870fe6388c64286ed1d26108432482a6800f001c009800b024e0044033c877045e04c2009c00710ee001c0088673001603247058bdd05c6034ca0483a10f7217dc3538013188202cc327938109561bc40a7400b80160464003801101fa071a00bc00301d618e483f400b81de) (ReplayFast.packedGroup 6 0xe04ab7807101ba137c2b084bb2652007c28a400b800e002c011809300060f74218801117da11bc8b6812505f20e1c24f80e703b2006a011c003000e520402188290052027407b802306e20042011c003000e520441480430052065c005809d0292000c07d80072902010c07b811f0272099c1ee8431023607042308023007900a60018007290220a4005811b0052004433c800707e2382c0858d1d0f721eec4f3807a8053002c0494023800610c425c802e8017000c003948107ba002c4678023012202740918029032e000c07b8123000e10c40e28033026606b446881fb070e03147cd86110be617d434288e48067000c003843100c2041497481308053000c00394810246233c07d83f1015a0e2443c815b02323f1c7c688ab115e06bc4088a3e8047000c00388cf2902046c011883d000e0fc4014801500262f144ef4013949a004a014c00f00ea062443d84f3270622ec0c395310dce218446e89608047000c003800b07ba520421880ad08d221e401180051bee08b41bf4023801e309c00383f100ea06246c78897270643c40c3804a8017000c00394810236010c414800b119e008c04e81050261008e0038829107a093406880158006001c218806116d62834228821f115d002e00180072902010c2188829107a046c43c8877013201a497480610499002652a8002800f001c0058015001221dc75c40158016002400380230006001c0058015012e01ac05680770012004433c85f10eee046c46780630c1612c42ed8e0b113205b401586ad0f76108406b402390ee02c200ac0030012001c0758011076219cc23f88988017000c04b800b002a008c11380090022001c05280470cf217c4705860b0f3e3e72011c007002a025ca1c80090022029400580470cf2347446789ec802b000c00580090022010c0508015004603dc00181230be2047c11392cd0cde03143058f691f3e12f43cf87d11932354c0d1402380060024008800b0ce6010c0508015044e046c705810b0f3e1ee43dd8719097a036444c841708424c5c062913913be05740878e4c802b000c021800b0012004400a809d02460dc407b40158006010c050811b0016002400880370ce6042c705816f1a3a1ee43dd89e715f2176c2589053021d002e0018097002a0fac5bb80590e360c0c00380a513da00a403680090022002c1de8ea0802b001c04b80152872002446789ed03c6029200ac0030012233c04b8011000e0ec408d804301d6005408f80f700661a9c07a867e802b0024008801500460e34004801113e62b641d9867320aa382c5ee85f718be101c79882e314b502864678008812f21dc0044077953e0eec566406b9d162a82031cad907762aaa02bc00300c6123a014c029000d00260048092807b038c08c4009800601ac03b80071d7202b44d580b100121ddc01e89ab0162312400c403d800e0ec401e8741020600e201ec00700ae032401e80b280d7002403580070762020c03b80a1012e02d42cf80bd008e1a0c0c488950f3e04aa05ec00300d6048403a8e0b01161a44180408b8116000a05bc6950c3d02d600480a100ee02d405b806b0006025c03a8007076205940c49299270502de00183430e9a04ac2c48e37259e053205ac077001201ac0508097024202d204bc09701f502d603a80b38006373c95840a1800600240358077000e0ec405680a5012a19040598819014102ce0038077014a093402340a180060d0c3a68589259e0284059850b0e7e09fc1bf40b386861d342c4808300d6000c96780d306fd028600183430e9a1624035930d067e0284059850b0f2e13c442d854c8167152c42d8c46812b000c041806b0112217403a808b000617942718e0b0d220252058c091077604c2054c8210bc22192052c131077a049a041c00304a2397203bc8790011014604883c5024d002600180090232001c03b8127078a024438d809d0dca0ef407d8139107a3f1c0288083024501460018009023203ec0038077024e0ef409883c501221c6c7e3805080ef002407d8077012f050407d815b115d01de1c4800900ee025a04cc389012f046c05280fa80ef000c41e80ad016a000c08c809d0dca02b41c480fb027201dc0918fc70107056c08e8c0880ef1d0c001406d951a0ef456a4047959e0ef45434009801215a2010c00301d60e0c11481f1000600841c08445017100a654183bd1595002600380090052011c05d805718c62c1202bc375009a0f144e54047984e3bfc3398e0b009a1b6c59c8b2f0b0200d637285068053000c004871b00522ce44ff8b2f0dca13b428340298006002438d8c27009900260018007076202640048b3915620f1454b8029014e02d4517818d162a015c31f8047010642aa014caf316722ac482a8007078a2a5c59780b30dca28645178b15268e03bc43640098006026400383b10012029c01a890900b600a41e2820d154d016e00187c700ee1114910838100da038201ac0990012029c02d863f00ae046c02380298d620af4455868306f9002604c8007184e002401a81e7012e0f145538029154900d600180070132002461383b11d7a02c434880a91b1e033404b8035078a2a92054c0031c6e02a2058c0031d7a4b3c9c58073070204941a082f3043a06e40438ce50ace06243368990801302640598c27000e0ec40f38009016201bc03887cb0aca)))) (q (q (ReplayFast.packedGroup 6 0x2c6628025151d00c6005859f07660154784800e805300a4006803100162a5ca048879006500a6014800c806300340408029800e0014001879f0fa2445444a802902c619b40184029a57a00a2028c6910ac2198a014c40f081a058ca3e400d801a024a00ac0710052025a006c00d002a002ca048601006a180400c860105262ce45a08a05145e028a01ac007006e002c18d80ee802b00340038037107a005400fc06125d215a200ac00b2812001c1f886790be24524526889514be293c2c280a0801b0014003806d0016502400a80c1001a00ac00f8033809a1dd200fc007000a01b400a80c10056003400594090176007c08b402b814e15a200fc01f0092002ca04804d07a22ce40678b40802b0014003806d0ad2004e003807b006e002c074806308d24ba4132802d075d00260fd800900850036005800707e22a5c546822b151d001600a8875001a004c015811f002a046404e8007006e11bc20682a5000a1fcc5d840058016001c07380f108de00dc0998df7000a042a015c8cf002b003404e80130246042400680fb023200ac00a813302a6003404e86e501f6004c0918139000e0fc49b8929b1bfe33d40d386b711fd00ae006809d02321b9407d8013024604e400383f1023e07240d280e30e4a06cc2d78c1b1c0a23fc51f4015907a1dcc00680fb0026048c04e85b30065004e0098875001a03ec0098015001600ac09340138026003400a800b00ce049a009c00d002a004c04d80fa802b03f4009c035002a003400981750266233c044809100a604c400680fb013a002c09381391bf21aac5f5806507da0142029c0dd000d0146361880d08be1d9c442833103fe23b44364035801a002c00a801301120144048887902620044099800d01f6002c0938dab0272056c0328ce3057e0e8c6d64015919e0054006801301f600be0a98df8802b0034009801101f6054c0038119013a005404880dd253608fc0984015800e00dc0068013002203ec0a980230206022c01e8691010e158419040138016003409388cf01f6004c00a802b90f2150c0984015801a005400380dd0262002c00988cf01f6150c0934015919e03242b44013919e001c0178079006e047410286950cb60392006c00d10ea00d2006c093001a005403a8897031205840099382802b002c0158053006a0034003807f0c82018400a804707ae1682015c00d000e20a40158084801b036403a8e0b01b200d4044800b031219b40298007006e037400684510b4211ac02e859f018e1f4c25e86a5266501763a592a307ae178c286825d0a8e185c021400d800e00d404480dd001606243368075006e011c07a8125056a010c06280a9018e12f402e9479001a54ea02ec00b151e2b5c07f805c815305a43a592a316aa0964285816a8113001c01b800b0e9a022c1a180890152168408d840e81b3001c01b8035103257bc07c87cb1c6e0364025810b091637da07cd5ef01e635942d0810b0096078201ac035001604ac0038121002203741d080f91c1504ae46781208183001c1f88b1501822c2a03fc02b00fd048601a8007023b03742b44117809a2ac206ec037265204940744035806a037400388290056004206ec035000e20a408b8d8f00ea001c1f88897184e0624346868b01b9045e0038035105200ac0428092805719e40158894810b001c005803700c2081497480470d4a021206ec0d110c20b545928b2f164e4da4aed407b88d60b0407a402b8be219e400383f11132182c171802b0b0a01ea01ac03501920b342b440c9800e008c0578037001611a4974802d11f209ec142403580ea00d43d980c9002217dc003800b006e008c081808b01ce11bc06e887701ea04542d482c3090503263d98b25107a383201ac0c90022233c4f98b3316521ef401a40dd81ba042a064c117019257144f9804c819301d400380c90f3e002c01b80230206022c085811509ba158c2d384bb0ad22eac301411b9bb201a208bc0750f3e001c01780370046040c04580dd02161a4408a819923ee0ea426e8ea2805f001c088808a800700bc00140f381e6000a08ac2130005043e09b8002821b0c04001410b842a000a007c00f0fd9041e0dc8002820b003c363410394f2000a080c62d000503d68b6800281df484c00140edaade000a075c71b000502be057800281d34e2400140e797da000a043c0870005038650d80028113022400140dd8cae000a06dcc9100050366183800281af39a400140d5ab4e000a069d00b000503460078960819b4a6400140c990b2000a063c6a90005030ea408002816b4e2c00140b3a59e000a058d173000502b648480028143003c48040998876000a04bd207000501de75e800280db31b4001406b9896000a034c90f0005018e1e58002809703b4001404796d6000a021c385000500f61c08002806f10c400140298452000a011c3db0005006e1ee80028027003c3738895030e001c1f891db21e2012a005c003000e10c41ee800b2ade18b4462838100de03740098011119e2fb4237801d22da076417c849e8027024c0018013000e520409183dd08620e0406292cd0035004e049800307ba001c2188381018a520408d883d0036004c89c89de8037000c0058007086203541ee956f070218b406e84df0fb6351400d8568803f001c1f88b05153e2bec2af8afc8037000c31683dd0862) (ReplayFast.packedGroup 5 0x8c04180950b3e02f2006c8cf0006004c31780c30019004e43c800b919e002400380030082013400180190026002c01b801e8017000c00580250025002e0018041001603ac32583250aa2029c31784d708ae08fc1cc800307620ee40108570804b000c01287f119720102012c01900161f1c3ca85690aca018c02d805701590066015800a8027032c0018007197e166a005c00b0006001c004804d0081002e00180070082002c009859b0d0600640308c57008d00660c480068027002c08e8003001600dc0208023020602bc045803d0d2204440868115136e043c02891cb00d1003e061803708d24ba408d80dc8017000c005862f001b0c9462480408017002c0018009000e166c34180410dfe003a005c003001201042a8800b0c9600342e480130ae21bfc27f88e88027000c031807700be02cc047898c801b000c29c806300ee0034009863b1c6e023c05980b500e604941a08ce5020d004e0668006801b017c06986910165002e031808b0d22002c05580030a721b9407080c703f637a2005c06301be027a004c0030c85001e001812c800b012c05c4003800621d40068009023e002c08c8139000e000c00280e700da00d40488131270e04cc0978233097d002e0068119000e000c002806d00120244005813310ee068c3768cf902610036003800301ce052c0898010801711bc00588b301e5002e01b91151976036a004c8cf0007003400180090262048c005812702b64472004c035000700340058013014a04c4002800900fa03dc07d81270272001c03680910092006408f926f0076000c09981ab19b222d475390970ec60f7c07f80f7024e0244024812902fa0682001c00700da01f400581270a8603fc00181a10b3e445406280b68033001c036803700fa002c3a08a47008a01cc025846d00861c442cf8620802721e4004c093001a001407d8013003200bc08c800700da0244098823f006e002c09782611fca035400481ce8033004c0068005000e03ec23480990fd237e43f880f302a5004e0158004801b0034002800b000e01b400988791d71004e00383b1001600dc036806b1d7211a49749329002600b443181f4801b0034014800b281200640de8b4080330204006c00d000a001c014800b28120fc4046887900322a5c5a08ab115be03fc0128b15285a467427a8031168e388c14380d120f600fc4da87f108c62c12018ca0f16290096006800500fa00e40494019801a21e401280190052002caf28f1720b6082200cc00d004a21e400c80050e82002c14986b1197230245438def19c636b46f882351cb10096006800510f20234014800b281201f401c95e30062)) (q (ReplayFast.packedGroup 3 0x4433c8d568033002c00380030a721ecc006800180020042009c8770019003e01180d6801b0014049400b800a000c30340058006001c0048013119e010431780050b36002c33c85f10d560412005c003000a166c009862f13d2000c00380050b361a0c00880410036334c062800b006e00f2005c0030b6e18ba002c0030016003403e8741000a291c05988cf008203bc3178045007202c42a18570801b233c001800f0c5e00342b8822f0006001c00c83f10a72002c01381d30c761b649268003000e002429c8895037e1a2402780d0801f003c00cc0030032192c1928041001a15c40098b9b0c5d006600680070016) (q (ReplayFast.packedGroup 2 0x2a004c003002218bc00b8a59000a004400d8009006e039c237807b020203b400a803d017e0bec037849f03b20072004c003000e0c9426b8e0b000600240058007281a166c33c87bb0f72007c378814f1881005e00185f7002e1bfc6718570803f17c4436400f801a00640058003000e003c2e480590b36) (ReplayFast.packedGroup 1 0xd10ea001c00180050012255c006800300010026001800d00221544009800f003200242e48007071a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469306 : (runProg 6 (evenMask 217) (s2469306,get4 s2469306 0) p2469306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h43 h44 h48 h52 h58 h59 h61 h96 h105 h107 h112 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z850,Z3938,Z850,Z850⟩,(R (R Z1452 u61 61) u157 157),Z2117⟩,⟨⟨(R u71 Z301 71),(R u128 (R u123 Z3084 123) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,Z4017,Z981,Z981⟩,Z1575,(R u48 Z2340 48)⟩,⟨⟨(R u43 Z487 43),Z3378,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u7 Z1120 7),Z4110,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u43 Z1757 43),Z2560⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1921 6),Z2719⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2838,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3958,Z880,Z880⟩,Z1491,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u128 Z3198 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,Z1640,(R Z2379 u112 112)⟩,⟨⟨Z532,Z3443,Z532,Z532⟩,⟨(R u71 Z1155 71),Z4138,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2610⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1962 7),Z2754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3978,Z911,Z911⟩,Z1517,(R (R Z2272 u107 107) u112 112)⟩,⟨⟨(R u65 Z405 65),(R u123 Z3255 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1045,Z4058,Z1045,Z1045⟩,Z1696,Z2398⟩,⟨⟨Z575,Z3505,Z575,Z575⟩,⟨(R u96 Z1204 96),Z4161,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1845,Z2674⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1390,(R u71 Z2000 71),Z2776⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z2902 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z948,Z4001,Z948,Z948⟩,(R Z1555 u32 32),Z2317⟩,⟨⟨Z453,Z3320,Z453,Z453⟩,⟨(R u6 Z1076 6),Z4078,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z613,Z3603,Z613,Z613⟩,Z1275,Z1883,Z2690⟩,⟨⟨(R u1 Z795 1),Z3918,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1415,Z2040,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3944,Z858,Z858⟩,Z1462,Z2135⟩,⟨⟨(R u71 Z309 71),(R u123 Z3088 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z4023,Z986,Z986⟩,(R u128 (R u96 Z1617 96) 128),(R u48 Z2345 48)⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1322,(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2843,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3966,Z889,Z889⟩,(R Z1503 u32 32),(R u43 Z2183 43)⟩,⟨⟨(R u1 Z370 1),Z3231,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1019,Z4043,Z1019,Z1019⟩,(R u1 Z1650 1),(R u48 Z2384 48)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3470,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1170,Z4149,Z1170,Z1170⟩,Z1826,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3821,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1365,(R u7 Z1971 7),Z2758⟩⟩,⟨⟨⟨Z161,(R (R (R Z2881 u52 52) u64 64) u184 184),Z161,Z161⟩,⟨Z921,Z3983,Z921,Z921⟩,(R u96 Z1522 96),Z2281⟩,⟨⟨Z425,(R u128 (R u96 Z3294 96) 128),Z425,Z425⟩,⟨(R Z1054 u69 69),Z4062,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1704,Z2424⟩,⟨⟨Z579,Z3524,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4165,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,Z2678⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1400 u32 32),Z2005,Z2781⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2927 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z4005,Z952,Z952⟩,(R u96 Z1561 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z460,Z3325,Z460,Z460⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨Z622,Z3610,Z622,Z622⟩,Z1286,Z1890,Z2694⟩,⟨⟨(R u1 Z804 1),Z3926,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1419 96),(R Z2061 u112 112),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2824,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3948,Z868,Z868⟩,(R Z1478 u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z313 71),Z3158,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,Z4028,Z991,Z991⟩,(R u128 (R u96 Z1626 96) 128),Z2360⟩,⟨⟨Z521,Z3412,Z521,Z521⟩,⟨(R u71 Z1139 71),Z4120,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1794 u107 107),Z2586⟩,⟨⟨(R u70 Z670 70),Z3742,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1333,(R u70 Z1944 70),Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2847,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3970,Z896,Z896⟩,(R u96 Z1508 96),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1028 u5 5),Z4047,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1659 1),(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨Z557,Z3475,Z557,Z557⟩,⟨(R Z1189 u32 32),Z4153,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1832,(R u123 Z2628 123)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1375,(R u7 Z1977 7),Z2762⟩⟩,⟨⟨⟨Z187,(R u128 Z2887 128),Z187,Z187⟩,⟨Z928,Z3987,Z928,Z928⟩,Z1534,(R Z2298 u173 173)⟩,⟨⟨Z434,(R u128 Z3301 128),Z434,Z434⟩,⟨(R u6 Z1060 6),Z4068,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1715,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z596,Z3551,Z596,Z596⟩,(R u57 Z1231 57),Z1860,Z2682⟩,⟨⟨(R u48 Z746 48),Z3908,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1405,Z2017,Z2785⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u123 (R u121 Z3027 121) 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z965,Z4009,Z965,Z965⟩,(R u96 Z1565 96),(R u48 Z2331 48)⟩,⟨⟨Z469,Z3351,Z469,Z469⟩,⟨(R u70 Z1100 70),Z4088,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨(R Z631 u69 69),Z3633,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1294 u58 58) u154 154),(R Z1901 u69 69),Z2699⟩,⟨⟨(R Z814 u145 145),Z3930,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1428,(R u57 Z2070 57),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3952,Z873,Z873⟩,Z1486,Z2161⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z998,Z4032,Z998,Z998⟩,(R u128 (R u96 Z1631 96) 128),Z2365⟩,⟨⟨(R Z526 u107 107),Z3422,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u71 Z1148 71),Z4134,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3773,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1950 70),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2857,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3974,Z902,Z902⟩,Z1512,Z2264⟩,⟨⟨(R u1 Z386 1),(R u128 Z3245 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,(R u65 Z1679 65),(R u43 Z2393 43)⟩,⟨⟨Z567,Z3495,Z567,Z567⟩,⟨Z1196,Z4157,Z1196,Z1196⟩,Z1839,(R u123 Z2638 123)⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1383,(R u71 Z1993 71),Z2767⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z2896 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3993,Z937,Z937⟩,Z1549,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z443,(R u128 (R Z3311 u112 112) 128),Z443,Z443⟩,⟨(R u6 Z1069 6),Z4073,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R u48 Z2450 48)⟩,⟨⟨Z607,Z3586,Z607,Z607⟩,Z1269,(R Z1876 u5 5),Z2686⟩,⟨⟨(R u96 Z771 96),Z3912,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1410,(R u48 Z2025 48),Z2790⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 (R u121 Z3040 121) 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4013,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1570 96),Z2335⟩,⟨⟨(R u43 Z478 43),Z3372,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1110,Z4106,Z1110,Z1110⟩,Z1749,Z2541⟩,⟨⟨(R u6 Z641 6),Z3642,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1309,(R u6 Z1914 6),Z2704⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3934,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1433,(R u57 (R u43 Z2078 43) 57),Z2810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2815,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z852,Z3940,Z852,Z852⟩,(R (R Z1453 u61 61) u157 157),Z2122⟩,⟨⟨(R u71 Z302 71),(R u128 (R u123 Z3085 123) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z4018,Z982,Z982⟩,Z1576,(R u48 Z2341 48)⟩,⟨⟨(R u43 Z490 43),Z3380,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u7 Z1122 7),Z4111,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u43 Z1760 43),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1923 6),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z35,Z2839,Z35,Z35⟩,⟨Z882,Z3961,Z882,Z882⟩,Z1499,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3200 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1003,Z4039,Z1003,Z1003⟩,(R u1 Z1644 1),(R Z2381 u112 112)⟩,⟨⟨Z538,Z3445,Z538,Z538⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2613⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u123 Z1355 123),(R u7 Z1965 7),Z2755⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2869,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z3980,Z913,Z913⟩,(R u96 Z1518 96),(R (R Z2274 u107 107) u112 112)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 Z3256 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1048,Z4059,Z1048,Z1048⟩,Z1698,(R u43 Z2399 43)⟩,⟨⟨Z576,Z3517,Z576,Z576⟩,⟨(R u96 Z1207 96),Z4162,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1846,Z2675⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1391,(R u71 Z2002 71),Z2777⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z2903 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z949,Z4002,Z949,Z949⟩,(R Z1557 u32 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z454,Z3321,Z454,Z454⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z616,Z3606,Z616,Z616⟩,Z1277,Z1884,Z2691⟩,⟨⟨(R u1 Z798 1),Z3921,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1416,Z2043,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2820,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3945,Z860,Z860⟩,Z1468,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),(R u128 Z3095 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z4025,Z987,Z987⟩,(R u128 (R u96 Z1620 96) 128),Z2346⟩,⟨⟨Z503,Z3386,Z503,Z503⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2579⟩,⟨⟨(R u70 Z664 70),Z3689,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1325,(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2844,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3967,Z892,Z892⟩,(R Z1504 u32 32),(R u43 Z2185 43)⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1022,Z4044,Z1022,Z1022⟩,(R u1 Z1653 1),(R u48 Z2385 48)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3471,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1176,Z4150,Z1176,Z1176⟩,Z1827,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3823,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u123 Z1366 123),(R u7 Z1973 7),Z2759⟩⟩,⟨⟨⟨Z162,(R (R Z2883 u64 64) u184 184),Z162,Z162⟩,⟨Z924,Z3984,Z924,Z924⟩,(R u96 Z1523 96),Z2283⟩,⟨⟨Z428,(R u128 Z3295 128),Z428,Z428⟩,⟨(R Z1055 u69 69),Z4063,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1705,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z580,Z3545,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4166,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,Z2679⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,(R u96 Z1402 96),Z2011,Z2782⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z2928 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,Z4006,Z954,Z954⟩,(R u96 Z1562 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z463,Z3326,Z463,Z463⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1741,(R u57 Z2497 57)⟩,⟨⟨Z625,Z3611,Z625,Z625⟩,(R (R Z1291 u58 58) u154 154),Z1892,Z2695⟩,⟨⟨(R u1 Z806 1),Z3927,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1420 96),(R Z2062 u112 112),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z870,Z3949,Z870,Z870⟩,(R (R Z1479 u89 89) u125 125),Z2154⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3178,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z4029,Z992,Z992⟩,(R u96 Z1627 96),Z2361⟩,⟨⟨(R Z522 u107 107),Z3413,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1142 71),Z4121,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1796 u107 107),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3749,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1334,(R u70 Z1946 70),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2853,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3971,Z897,Z897⟩,(R u96 Z1509 96),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z382 1),(R u128 (R u123 Z3242 123) 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z4048,Z1032,Z1032⟩,(R Z1661 u161 161),(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨Z562,Z3488,Z562,Z562⟩,⟨Z1190,Z4154,Z1190,Z1190⟩,Z1833,(R u123 Z2629 123)⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1377,(R u7 Z1978 7),Z2764⟩⟩,⟨⟨⟨Z188,(R u128 Z2890 128),Z188,Z188⟩,⟨Z929,Z3988,Z929,Z929⟩,Z1545,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z437,(R u128 (R u96 Z3303 96) 128),Z437,Z437⟩,⟨(R u6 Z1063 6),Z4070,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,(R u48 Z2437 48)⟩,⟨⟨Z599,Z3581,Z599,Z599⟩,(R u57 Z1232 57),Z1869,Z2683⟩,⟨⟨(R u48 Z752 48),Z3909,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1406 96),(R u48 Z2019 48),Z2786⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u123 (R u121 Z3029 121) 123),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4010,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1566 96),(R u48 Z2332 48)⟩,⟨⟨Z472,Z3352,Z472,Z472⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1745,(R u57 Z2505 57)⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,(R (R Z1295 u58 58) u154 154),(R Z1902 u69 69),Z2700⟩,⟨⟨(R u65 Z821 65),Z3931,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1429,(R u57 Z2072 57),Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2834,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3955,Z875,Z875⟩,Z1487,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z999,Z4033,Z999,Z999⟩,(R u128 (R u96 Z1632 96) 128),Z2372⟩,⟨⟨Z527,Z3425,Z527,Z527⟩,⟨(R u71 Z1150 71),Z4135,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3810,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z3975,Z903,Z903⟩,Z1513,Z2265⟩,⟨⟨(R Z391 u137 137),(R u128 Z3246 128),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1039,Z4054,Z1039,Z1039⟩,(R (R Z1687 u105 105) u113 113),(R u43 Z2394 43)⟩,⟨⟨Z568,Z3498,Z568,Z568⟩,⟨(R u96 Z1198 96),Z4158,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1840,Z2639⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1384,(R u71 Z1994 71),Z2768⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z2899 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3994,Z939,Z939⟩,Z1550,Z2304⟩,⟨⟨Z448,Z3317,Z448,Z448⟩,⟨(R u6 Z1071 6),Z4074,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z609,Z3598,Z609,Z609⟩,Z1271,Z1879,Z2687⟩,⟨⟨(R u96 Z777 96),Z3915,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1412 96),(R u48 Z2028 48),Z2791⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u123 (R Z3050 u107 107) 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z4014,Z978,Z978⟩,Z1571,Z2336⟩,⟨⟨Z480,Z3373,Z480,Z480⟩,⟨(R u7 Z1113 7),Z4107,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u43 Z1751 43),Z2547⟩,⟨⟨(R u6 Z642 6),Z3644,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1312,(R u6 Z1915 6),Z2706⟩,⟨⟨Z845,Z3935,Z845,Z845⟩,Z1434,(R u57 (R u43 Z2080 43) 57),Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2817,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3941,Z854,Z854⟩,(R (R Z1454 u61 61) u157 157),Z2124⟩,⟨⟨(R u71 Z303 71),(R u123 Z3086 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z984,Z4020,Z984,Z984⟩,Z1586,(R u48 Z2342 48)⟩,⟨⟨(R u43 Z493 43),Z3382,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u7 Z1124 7),Z4112,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u43 Z1763 43),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1924 6),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2840,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3962,Z884,Z884⟩,Z1500,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3446,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3818,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u123 Z1357 123),(R u7 Z1967 7),Z2756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z3981,Z916,Z916⟩,(R u96 Z1519 96),Z2276⟩,⟨⟨Z421,Z3257,Z421,Z421⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1699,(R u43 Z2401 43)⟩,⟨⟨Z577,Z3519,Z577,Z577⟩,⟨Z1212,Z4163,Z1212,Z1212⟩,Z1847,Z2676⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1395,(R u71 Z2003 71),Z2778⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z950,Z4003,Z950,Z950⟩,(R Z1558 u32 32),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z457,Z3322,Z457,Z457⟩,⟨(R u70 Z1086 70),Z4081,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R u57 Z2490 57)⟩,⟨⟨Z618,Z3608,Z618,Z618⟩,Z1280,Z1886,Z2692⟩,⟨⟨(R u1 Z800 1),Z3922,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1417,Z2049,Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2821,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3946,Z863,Z863⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z311 71),(R u128 Z3096 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z4026,Z989,Z989⟩,(R u128 (R u96 Z1622 96) 128),Z2348⟩,⟨⟨Z506,Z3388,Z506,Z506⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,Z2580⟩,⟨⟨(R u70 Z667 70),Z3690,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1327,(R u70 Z1940 70),Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2845,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3968,Z894,Z894⟩,(R Z1505 u32 32),(R u43 Z2188 43)⟩,⟨⟨(R u1 Z376 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z4045,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),(R u48 Z2386 48)⟩,⟨⟨Z554,Z3472,Z554,Z554⟩,⟨(R Z1184 u32 32),Z4151,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1828,(R u123 Z2625 123)⟩,⟨⟨(R u7 Z701 7),Z3824,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u123 Z1368 123),(R u7 Z1974 7),Z2760⟩⟩,⟨⟨⟨Z163,(R (R (R Z2884 u52 52) u64 64) u184 184),Z163,Z163⟩,⟨Z925,Z3985,Z925,Z925⟩,Z1525,Z2287⟩,⟨⟨Z431,(R u128 (R u96 Z3297 96) 128),Z431,Z431⟩,⟨(R Z1056 u69 69),Z4065,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1707,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z583,Z3546,Z583,Z583⟩,⟨(R u57 Z1226 57),Z4167,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,Z2680⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1403,(R u48 Z2013 48),Z2783⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z957,Z4007,Z957,Z957⟩,(R u96 Z1563 96),Z2329⟩,⟨⟨Z466,Z3327,Z466,Z466⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3613,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1292 u58 58) u154 154),Z1895,Z2697⟩,⟨⟨(R u1 Z808 1),Z3928,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1421,(R Z2063 u112 112),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,Z3950,Z871,Z871⟩,(R (R Z1480 u89 89) u125 125),Z2156⟩,⟨⟨Z315,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z315,Z315⟩,⟨Z993,Z4030,Z993,Z993⟩,(R u128 (R u96 Z1628 96) 128),Z2362⟩,⟨⟨(R Z524 u107 107),Z3415,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u71 Z1144 71),Z4122,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1797 u107 107),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3756,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1336,(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z88,Z2854,Z88,Z88⟩,⟨Z898,Z3972,Z898,Z898⟩,(R u96 Z1510 96),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z383 1),(R u128 (R u123 Z3243 123) 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,(R u65 Z1670 65),(R u48 Z2390 48)⟩,⟨⟨Z563,Z3489,Z563,Z563⟩,⟨(R u96 Z1191 96),Z4155,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1836,Z2630⟩,⟨⟨(R Z709 u143 143),Z3868,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1378,(R u71 Z1988 71),Z2765⟩⟩,⟨⟨⟨Z189,Z2892,Z189,Z189⟩,⟨Z931,Z3991,Z931,Z931⟩,Z1546,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z440,(R u128 (R u96 Z3305 96) 128),Z440,Z440⟩,⟨(R u6 Z1065 6),Z4071,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1718,(R u48 Z2439 48)⟩,⟨⟨(R Z601 u5 5),Z3582,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1234 57),(R Z1874 u5 5),Z2684⟩,⟨⟨(R Z760 u32 32),Z3910,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1407 96),(R u48 Z2022 48),Z2787⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 (R u121 Z3036 121) 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4011,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1567 96),(R u48 Z2333 48)⟩,⟨⟨Z474,Z3353,Z474,Z474⟩,⟨(R u70 Z1103 70),Z4102,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3639,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1306,Z1905,Z2701⟩,⟨⟨(R u65 Z824 65),Z3932,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1430,(R u57 Z2074 57),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3956,Z876,Z876⟩,Z1488,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1000,Z4034,Z1000,Z1000⟩,(R u128 (R u96 Z1633 96) 128),Z2374⟩,⟨⟨Z528,Z3427,Z528,Z528⟩,⟨(R u71 Z1152 71),Z4136,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1806,Z2594⟩,⟨⟨Z682,Z3811,Z682,Z682⟩,(R (R Z1346 u59 59) u155 155),Z1952,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3976,Z905,Z905⟩,Z1514,Z2269⟩,⟨⟨(R u65 Z396 65),(R u128 Z3247 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,Z1693,(R u43 Z2395 43)⟩,⟨⟨Z569,Z3500,Z569,Z569⟩,⟨(R u96 Z1200 96),Z4159,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1841,(R u123 Z2640 123)⟩,⟨⟨(R u71 Z721 71),Z3898,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1385,(R u71 Z1997 71),Z2770⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z2900 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z945,Z3997,Z945,Z945⟩,Z1552,Z2306⟩,⟨⟨Z450,Z3318,Z450,Z450⟩,⟨(R u6 Z1073 6),Z4075,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z610,Z3601,Z610,Z610⟩,Z1272,Z1880,Z2688⟩,⟨⟨(R Z787 u112 112),Z3916,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1413 96),Z2034,Z2792⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3052,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z4015,Z979,Z979⟩,Z1572,Z2337⟩,⟨⟨(R u43 Z481 43),Z3375,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u7 Z1116 7),Z4108,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1752,Z2548⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1316 u89 89),(R u6 Z1918 6),Z2707⟩,⟨⟨Z847,Z3936,Z847,Z847⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2081 57),Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3942,Z856,Z856⟩,Z1457,Z2126⟩,⟨⟨(R u71 Z308 71),(R u123 Z3087 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z985,Z4021,Z985,Z985⟩,(R u96 Z1614 96),(R u48 Z2343 48)⟩,⟨⟨Z495,Z3384,Z495,Z495⟩,⟨(R u7 Z1126 7),Z4114,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1769,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3668,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1321 u122 122),(R u6 Z1925 6),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2841,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3965,Z886,Z886⟩,(R Z1502 u32 32),(R u43 Z2181 43)⟩,⟨⟨Z368,Z3211,Z368,Z368⟩,⟨Z1013,Z4042,Z1013,Z1013⟩,(R u1 Z1649 1),(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3469,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3820,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u123 Z1358 123),(R u7 Z1968 7),Z2757⟩⟩,⟨⟨⟨Z141,(R (R (R Z2880 u52 52) u64 64) u184 184),Z141,Z141⟩,⟨Z919,Z3982,Z919,Z919⟩,(R u96 Z1520 96),Z2277⟩,⟨⟨Z424,(R u128 Z3292 128),Z424,Z424⟩,⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,Z2422⟩,⟨⟨Z578,Z3521,Z578,Z578⟩,⟨(R u57 Z1220 57),Z4164,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,Z2677⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1396 u32 32),(R u71 Z2004 71),Z2780⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2926 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z4004,Z951,Z951⟩,(R Z1559 u32 32),(R Z2326 u125 125)⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,(R u57 Z2493 57)⟩,⟨⟨Z619,Z3609,Z619,Z619⟩,Z1281,Z1889,Z2693⟩,⟨⟨(R u1 Z802 1),Z3925,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1418 96),(R Z2059 u112 112),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3947,Z866,Z866⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z312 71),(R u128 Z3097 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4027,Z990,Z990⟩,(R u128 (R u96 Z1623 96) 128),Z2354⟩,⟨⟨Z512,Z3390,Z512,Z512⟩,⟨(R Z1132 u151 151),Z4119,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1784,Z2583⟩,⟨⟨(R u70 Z668 70),Z3696,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1328,(R u70 Z1941 70),Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2846,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3969,Z895,Z895⟩,(R Z1507 u32 32),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨Z555,Z3473,Z555,Z555⟩,⟨(R Z1187 u32 32),Z4152,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1830,Z2627⟩,⟨⟨(R u7 Z703 7),Z3825,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1369 u89 89),(R u7 Z1976 7),Z2761⟩⟩,⟨⟨⟨Z164,(R (R (R Z2885 u52 52) u64 64) u184 184),Z164,Z164⟩,⟨Z926,Z3986,Z926,Z926⟩,Z1526,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z433,(R u128 (R u96 Z3299 96) 128),Z433,Z433⟩,⟨Z1057,Z4066,Z1057,Z1057⟩,Z1710,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z590,Z3550,Z590,Z590⟩,(R u57 Z1229 57),Z1852,Z2681⟩,⟨⟨(R u48 Z743 48),Z3907,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1404,(R u48 Z2016 48),Z2784⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 (R u121 Z3026 121) 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z4008,Z963,Z963⟩,(R u96 Z1564 96),(R u48 Z2330 48)⟩,⟨⟨Z468,Z3328,Z468,Z468⟩,⟨(R u70 Z1099 70),Z4087,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1743,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1293 u58 58) u154 154),(R Z1900 u69 69),Z2698⟩,⟨⟨(R u1 Z811 1),Z3929,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1425,(R u57 (R u43 Z2067 43) 57),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3951,Z872,Z872⟩,Z1481,Z2158⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z996,Z4031,Z996,Z996⟩,(R u128 (R u96 Z1629 96) 128),Z2363⟩,⟨⟨(R Z525 u107 107),Z3417,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1146 71),Z4133,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1798 u107 107),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3769,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1339,(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2856,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3973,Z900,Z900⟩,(R u96 Z1511 96),Z2263⟩,⟨⟨(R u1 Z385 1),(R u128 (R u123 Z3244 123) 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,(R u65 Z1673 65),(R u48 Z2392 48)⟩,⟨⟨Z566,Z3491,Z566,Z566⟩,⟨(R u96 Z1194 96),Z4156,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1837,(R u123 Z2637 123)⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1379,(R u71 Z1991 71),Z2766⟩⟩,⟨⟨⟨Z190,(R u128 Z2893 128),Z190,Z190⟩,⟨Z933,Z3992,Z933,Z933⟩,Z1547,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z442,(R u128 (R u96 Z3308 96) 128),Z442,Z442⟩,⟨(R u6 Z1067 6),Z4072,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,(R u48 Z2444 48)⟩,⟨⟨(R Z602 u5 5),Z3585,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1235 57),(R Z1875 u5 5),Z2685⟩,⟨⟨(R u96 Z768 96),Z3911,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1409,Z2023,Z2788⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u123 (R u121 Z3038 121) 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4012,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1569 96),Z2334⟩,⟨⟨Z477,Z3359,Z477,Z477⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,(R u43 Z1748 43),Z2511⟩,⟨⟨(R u6 Z638 6),Z3641,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1307,(R u6 Z1912 6),Z2703⟩,⟨⟨(R u65 Z830 65),Z3933,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1431,(R u57 (R u43 Z2076 43) 57),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2836,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3957,Z878,Z878⟩,Z1490,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1001,Z4036,Z1001,Z1001⟩,(R u96 Z1634 96),(R Z2377 u112 112)⟩,⟨⟨Z529,Z3441,Z529,Z529⟩,⟨(R u71 Z1153 71),Z4137,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,Z2606⟩,⟨⟨Z686,Z3813,Z686,Z686⟩,(R (R Z1347 u59 59) u155 155),Z1958,Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z3977,Z907,Z907⟩,Z1516,(R (R Z2270 u107 107) u112 112)⟩,⟨⟨(R u65 Z399 65),(R u123 Z3254 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,Z1695,Z2396⟩,⟨⟨Z574,Z3501,Z574,Z574⟩,⟨Z1202,Z4160,Z1202,Z1202⟩,Z1842,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z723 71),Z3899,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1389,(R u71 Z1999 71),Z2771⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2901,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z947,Z3998,Z947,Z947⟩,Z1553,Z2311⟩,⟨⟨Z451,Z3319,Z451,Z451⟩,⟨(R u6 Z1074 6),Z4076,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z612,Z3602,Z612,Z612⟩,Z1274,Z1881,Z2689⟩,⟨⟨Z792,Z3917,Z792,Z792⟩,(R u96 Z1414 96),Z2038,Z2793⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u123 Z3083 123) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z4016,Z980,Z980⟩,Z1573,Z2339⟩,⟨⟨(R u43 Z484 43),Z3376,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨(R u7 Z1118 7),Z4109,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u43 Z1754 43),Z2551⟩,⟨⟨(R u6 Z647 6),Z3651,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1920 6),Z2712⟩,⟨⟨Z849,Z3937,Z849,Z849⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2083 57),Z2813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469306 ok2469306)
