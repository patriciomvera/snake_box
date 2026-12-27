import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2460611 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754603065534) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 12214902838) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 119311441748119)) (node (node (lf 647175) (lf 3162395) (lf 647175) (lf 647175)) (node (lf 31339370061861) (lf 14228267092) (lf 31339370061861) (lf 31339370061861)) (lf 12819341473) (lf 1144036915261587614)) (node (node (lf 117108525703317) (lf 3162431) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 963883583311200390) (lf 16040878251)) (node (node (lf 50031738740763) (lf 3506535) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782356) (lf 1712209) (lf 132507192107185))) (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 16644087928) (lf 15235113123) (lf 15235113123)) (lf 11658617006051033448476) (lf 136354006221012)) (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (node (lf 792726454291169416) (lf 17046839422) (lf 792726454291169416) (lf 792726454291169416)) (lf 4765294659) (lf 15504007331)) (node (node (lf 84023517438318590189256710) (lf 3424585) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688745) (lf 119861129461846) (lf 62125695688745) (lf 62125695688745)) (lf 1486237360290627659) (lf 13429734148748914294828)) (node (node (lf 981886983952621714) (lf 3457393) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772698647) (lf 6107603027) (lf 811091))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 774711505958748292) (lf 12214919222) (lf 774711505958748292) (lf 774711505958748292)) (lf 139100905971885) (lf 122610245066955)) (node (node (lf 3422773267) (lf 3260715) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 15235375299) (lf 1612349146651181126)) (node (node (lf 7896026205551422750854) (lf 3490133) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 16912449636) (lf 3691421747) (lf 3691421747)) (lf 7315529805) (lf 69826438291535)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 855784546461073558) (lf 14698569923) (lf 17181909224))) (node (node (node (lf 630813) (lf 3358995) (lf 630813) (lf 630813)) (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819325087) (lf 1135028616763703500)) (node (node (lf 29139004465171) (lf 3473719) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 126455917625396) (lf 11879686315) (lf 11879686315)) (lf 954875284410613892) (lf 1071983720075411622)) (node (node (lf 88520954929301) (lf 3440993) (lf 88520954929301) (lf 88520954929301)) (lf 12550824099) (lf 7449747535) (lf 17114718415)) (node (node (lf 10671579287) (lf 3539327) (lf 10671579287) (lf 10671579287)) (lf 34638710399027) (lf 121510330671253) (lf 140754468831420)))) (node (node (node (node (lf 286739) (lf 140203706269886) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 14228168788) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 122609976631495)) (node (node (lf 9961593105864873607174) (lf 3440925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920724719606218145828) (lf 14630920282) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248542881) (lf 23622975520)) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 131953878499386) (lf 11879702699) (lf 11879702699)) (lf 5436399685) (lf 130857723248810)) (node (node (lf 102815008792731) (lf 3244397) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 7583965263) (lf 141303419347177))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 29139809902627) (lf 17046741118) (lf 29139809902627) (lf 29139809902627)) (lf 12685107357) (lf 1794139)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 1044931881915957384) (lf 102264782405656) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5033746499) (lf 59930162520101)) (node (node (lf 118207768879251) (lf 3162443) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124826914660876304) (lf 136353804124246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 13758980291) (lf 16175177901)) (node (node (lf 4093878299) (lf 3391859) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835947558) (lf 5839151171) (lf 1859795))) (node (node (node (lf 1122313) (lf 3178765) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 14228185172) (lf 1368103) (lf 1368103)) (lf 34638576148527) (lf 8191345281055680184474)) (node (node (lf 10403094675) (lf 3211569) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 11275108392) (lf 837765199746654370) (lf 837765199746654370)) (lf 6778560579) (lf 13208364209366475784230)) (node (node (lf 31337759301653) (lf 3424599) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959873587) (lf 138553901154406) (lf 3959873587) (lf 3959873587)) (lf 14832738507) (lf 16175194343)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 46734814781461) (lf 2072701))) (node (node (node (lf 1417361) (lf 3277077) (lf 1417361) (lf 1417361)) (node (lf 127005338443943) (lf 17046757502) (lf 127005338443943) (lf 127005338443943)) (lf 17114325175) (lf 1135028616360984732)) (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 139650057355316) (lf 11879686309) (lf 11879686309)) (lf 6912794691) (lf 136905372803241)) (node (node (lf 88520954912905) (lf 3195235) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286643) (lf 12322920481182758551622) (lf 9372026984762097385646)) (node (node (lf 14966579351) (lf 1106053) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 972894631594852500) (lf 2089087)))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 14630821978) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 999917878962176150)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 10920724719606218129416) (lf 15436226662) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 17248428193) (lf 6913040483)) (node (node (lf 30238247673875) (lf 3227973) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (lf 180325276237892) (lf 1941613)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 103366241173668) (lf 925777) (lf 141303419314385))) (node (node (node (lf 1220741) (lf 3293443) (lf 1220741) (lf 1220741)) (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 1558295504352788506)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 10201366552) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 1603340847750594596)) (node (node (lf 100615985488019) (lf 3342667) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 126458467762266) (lf 132503030849705) (lf 132503030849705)) (lf 14698537163) (lf 139104396091565)) (node (node (lf 10478020867438799962132) (lf 3539315) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11437260579116744491030) (lf 102157552558725185994768402) (lf 2039929))) (node (node (node (lf 756683911430455428) (lf 3293453) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 56628003282983) (lf 14630838362) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 999919527894007962)) (node (node (lf 12013723795) (lf 3391797) (lf 12013723795) (lf 12013723795)) (node (lf 7315234859) (lf 138549740404776) (lf 7315234859) (lf 7315234859)) (lf 5704884293) (lf 131407277777063)) (node (node (lf 18143619751945) (lf 3359067) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840787) (lf 139654083887216) (lf 3959840787) (lf 3959840787)) (lf 15906513101) (lf 140203907735783)) (node (node (lf 2080595991) (lf 3506557) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 1531270608053633044) (lf 208915598770236))) (node (node (node (lf 1679493) (lf 3277079) (lf 1679493) (lf 1679493)) (node (lf 127005875298467) (lf 11275477032) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 140202699612367)) (node (node (lf 83418980840616371454885892) (lf 3391803) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 119858981978166) (lf 15906218149) (lf 15906218149)) (lf 56630151012419) (lf 136355549880488)) (node (node (lf 7969714099905612644488) (lf 3424613) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 16040730831) (lf 62129722499121)) (node (node (lf 2214846493) (lf 1187973) (lf 2214846493) (lf 2214846493)) (lf 11584825526706189451290) (lf 47834326425623) (lf 210015244632126)))) (node (node (node (node (lf 1335431) (lf 17249050873) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 136903762043093)) (node (node (lf 1695903) (lf 3391779) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 16644186232) (lf 97318121808009) (lf 97318121808009)) (lf 1153025970829394080) (lf 6913024035)) (node (node (lf 47832447000599) (lf 3227975) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (lf 180325276237832) (lf 68727060930637)) (node (node (lf 120409073868947) (lf 3342703) (lf 120409073868947) (lf 120409073868947)) (lf 103366241058964) (lf 131955422773392) (lf 8892402629997261095088))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 11275395112) (lf 95119098552483) (lf 95119098552483)) (lf 12685058205) (lf 122610379350171)) (node (node (lf 5570207763) (lf 3522857) (lf 5570207763) (lf 5570207763)) (node (lf 11745468587) (lf 138548666662936) (lf 11745468587) (lf 11745468587)) (lf 13624729795) (lf 1892455)) (node (node (lf 6715326495144419672198) (lf 3375445) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686381) (lf 139652607492186) (lf 16174686381) (lf 16174686381)) (lf 5436448843) (lf 62129856897103)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 104465887019174) (lf 14295916691) (lf 25233924152))) (node (node (node (lf 237573) (lf 3244303) (lf 237573) (lf 237573)) (node (lf 56628540203047) (lf 15436144742) (lf 56628540203047) (lf 56628540203047)) (lf 11732696719070832476190) (lf 139103053766861)) (node (node (lf 7748434236364146507923) (lf 3522869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 97926681115943859833552900) (lf 1071984270166999238)) (node (node (lf 10330428900450345598996) (lf 3539291) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170899) (lf 8707854109071898132676) (lf 140203907735727)) (node (node (lf 10805829787) (lf 3408255) (lf 10805829787) (lf 10805829787)) (lf 11511308765289750364184) (lf 121510330785941) (lf 141304224653501))) (node (node (node (lf 918828892453732484) (lf 3424537) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322024707295297670) (lf 12215001142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 1144036915530088654)) (node (node (lf 99516339626131) (lf 3178813) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (lf 118211393151171) (lf 15906660555)) (node (node (lf 972865490711117960) (lf 3359079) (lf 972865490711117960) (lf 972865490711117960)) (lf 31339638464533) (lf 14966972615) (lf 1657386792661942320)) (node (node (lf 10805829789) (lf 11275378728) (lf 10805829789) (lf 10805829789)) (lf 103916399648939) (lf 1540278906820018198) (lf 141304358887615))))) (node (node (node (node (node (lf 286725) (lf 140754602934462) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 12482723845) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 122610110881991)) (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 14362001425) (lf 26940786647049) (lf 26940786647049)) (lf 17248542909) (lf 2883664)) (node (node (lf 117110136316053) (lf 3277119) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 119859250413626) (lf 4228243495) (lf 4228243495)) (lf 1035941177349128326) (lf 16040681643)) (node (node (lf 50031738707987) (lf 3539303) (lf 50031738707987) (lf 50031738707987)) (lf 11363446580124630417428) (lf 5436465229) (lf 141303419363561))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 16912449541) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658900734477227884572) (lf 119311374647448)) (node (node (lf 270353) (lf 3227941) (lf 270353) (lf 270353)) (node (lf 1044931881915957412) (lf 92369177608216) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5033730115) (lf 1859779)) (node (node (lf 84023517546404981246148614) (lf 3457353) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62125695672361) (lf 14362116182) (lf 62125695672361) (lf 62125695672361)) (lf 1486237360156401730) (lf 13429788193594314162220)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 34638307680279) (lf 5704933443) (lf 811059))) (node (node (node (lf 1237127) (lf 3178761) (lf 1237127) (lf 1237127)) (node (lf 810740302977712260) (lf 12482723847) (lf 810740302977712260) (lf 810740302977712260)) (lf 139100905971869) (lf 122610245001371)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 11745452195) (lf 116559507521576) (lf 11745452195) (lf 11745452195)) (lf 8338874188302428700867) (lf 1612349146651181094)) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 17046683748) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 69826438291503)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 31339772813353) (lf 14698569875) (lf 17181909208))) (node (node (node (lf 630829) (lf 3178773) (lf 630829) (lf 630829)) (node (lf 100616656707747) (lf 16912449543) (lf 100616656707747) (lf 100616656707747)) (lf 17114325179) (lf 995415378645057692)) (node (node (lf 46732801122323) (lf 3506487) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 131953475846196) (lf 11611234469) (lf 11611234469)) (lf 116561924366468) (lf 136905372803303)) (node (node (lf 119307280507029) (lf 3473761) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 5302214727) (lf 17114718383)) (node (node (lf 12819095707) (lf 57349) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 990910679573217476) (lf 140754468700348)))) (node (node (node (node (lf 548883) (lf 141304359002361) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 14362001413) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 118211661586583)) (node (node (lf 1302673) (lf 3522845) (lf 1302673) (lf 1302673)) (node (lf 10920688686960707141640) (lf 819217) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12685025441) (lf 23622975520)) (node (node (lf 7822230220957683957892) (lf 3391811) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 4765294601) (lf 130857723052202)) (node (node (lf 120407194837147) (lf 3309933) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 663629) (lf 132507057856721))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 55528088969251) (lf 139271) (lf 55528088969251) (lf 55528088969251)) (lf 16980091067) (lf 190221619183690)) (node (node (lf 1319057) (lf 3260711) (lf 1319057) (lf 1319057)) (node (lf 1044931881915941000) (lf 116558433779736) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 5570617411) (lf 55531981545509)) (node (node (lf 100615985504407) (lf 3195211) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 138552827412566) (lf 97318524526761) (lf 97318524526761)) (lf 14698520779) (lf 16980484301)) (node (node (lf 2214830101) (lf 3424627) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835947542) (lf 5839151123) (lf 1859763))) (node (node (node (lf 2751668233) (lf 3195149) (lf 2751668233) (lf 2751668233)) (node (lf 30239321546787) (lf 14362001415) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148511) (lf 999920078253867162)) (node (node (lf 12013707411) (lf 3244337) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 126455112319016) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 128108608643271)) (node (node (lf 18143619768329) (lf 3473751) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405347) (lf 139653412798566) (lf 3691405347) (lf 3691405347)) (lf 15906480331) (lf 17114734831)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 66524279136297) (lf 186922681647172) (lf 25502392428))) (node (node (node (lf 1679505) (lf 3162391) (lf 1679505) (lf 1679505)) (node (lf 127005875314855) (lf 10200743953) (lf 127005875314855) (lf 127005875314855)) (lf 17114325167) (lf 122610245099727)) (node (node (lf 46732801187861) (lf 3277113) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 102266795671606) (lf 12685025453) (lf 12685025453)) (lf 5839118407) (lf 136355549880550)) (node (node (lf 119307817394325) (lf 3228003) (lf 119307817394325) (lf 119307817394325)) (lf 31339638579237) (lf 14027448523) (lf 1974385)) (node (node (lf 14966841503) (lf 139269) (lf 14966841503) (lf 14966841503)) (lf 32439015923739) (lf 990909030104334484) (lf 25636626542)))) (node (node (node (node (lf 1335429) (lf 17249067257) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 819205) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 972895731106496662)) (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 16107044881) (lf 97318121824421) (lf 97318121824421)) (lf 104466222547104) (lf 6778806339)) (node (node (lf 47830433718291) (lf 3342661) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (lf 1477224662940811272) (lf 68727060930661)) (node (node (lf 102815008776339) (lf 3244399) (lf 102815008776339) (lf 102815008776339)) (lf 103366241173652) (lf 132505178595533) (lf 141303419314353))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 10200743943) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 1558295504352788506)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 1342097980676988962) (lf 126454038577176) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13356277955) (lf 1603336999258325028)) (node (node (lf 118208171532435) (lf 3359055) (lf 118208171532435) (lf 118208171532435)) (node (lf 16174686383) (lf 131956025983066) (lf 16174686383) (lf 16174686383)) (lf 14698504387) (lf 1135039063399170220)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 100617327796375) (lf 14430150867) (lf 3080313))) (node (node (node (lf 237585) (lf 3326221) (lf 237585) (lf 237585)) (node (lf 56628540153895) (lf 819207) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 121510733455565)) (node (node (lf 14161207443) (lf 3424565) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 139649252048936) (lf 3288703013) (lf 3288703013)) (lf 6778626117) (lf 128108608413863)) (node (node (lf 31338296188949) (lf 3391835) (lf 31338296188949) (lf 31338296188949)) (node (lf 12282405043) (lf 138555109113976) (lf 12282405043) (lf 12282405043)) (lf 14832738501) (lf 132507192058063)) (node (node (lf 4228112411) (lf 3539325) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 186922681532436) (lf 208915598770236))) (node (node (node (lf 1417373) (lf 3293463) (lf 1417373) (lf 1417373)) (node (lf 127005875364007) (lf 12080021521) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 140202699612319)) (node (node (lf 86321931657363) (lf 3440955) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906349229) (lf 12214632502) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 16040960227)) (node (node (lf 972865490711134356) (lf 3457381) (lf 972865490711134356) (lf 972865490711134356)) (lf 29140480991253) (lf 13893198023) (lf 1657386792662171728)) (node (node (lf 2214846489) (lf 10200743941) (lf 2214846489) (lf 2214846489)) (lf 11584834533905444192282) (lf 188022327492678) (lf 210015244632126)))) (node (node (node (node (lf 1597575) (lf 17249050865) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 16107044869) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 119311441764505)) (node (node (lf 1695919) (lf 3424547) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 16912449553) (lf 128104984289445) (lf 128104984289445)) (lf 140750240481440) (lf 13060754226330580041762)) (node (node (lf 47832446984211) (lf 3260743) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (lf 180325276221448) (lf 68727060930605)) (node (node (lf 837756402579759250) (lf 3375473) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 131955422757008) (lf 9445818464107209818288))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 12080021511) (lf 99517145063587) (lf 99517145063587)) (lf 16980091061) (lf 121510733439179)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 139648178307096) (lf 102815948431523) (lf 102815948431523)) (lf 14161600707) (lf 61029808365639)) (node (node (lf 7895918115861830975622) (lf 3391829) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686377) (lf 15435874404) (lf 16174686377) (lf 16174686377)) (lf 5167996997) (lf 62129856897071)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 104465887019158) (lf 14698602707) (lf 25233924152))) (node (node (node (lf 368645) (lf 3260687) (lf 368645) (lf 368645)) (node (lf 88858040197222780681601030) (lf 16107044871) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11732696719070564040734) (lf 139103053766813)) (node (node (lf 1220629) (lf 3359031) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 117659824472116) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 1071984270166999206)) (node (node (lf 10330428896601853558792) (lf 3318163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550856883) (lf 1695823) (lf 17114718439)) (node (node (lf 10805829783) (lf 3441023) (lf 10805829783) (lf 10805829783)) (lf 11511308765289750265880) (lf 121510599237829) (lf 141304224522429))) (node (node (node (lf 253969) (lf 3473689) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 12482723857) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 1004422578034032798)) (node (node (lf 117108525670547) (lf 3195197) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 138550679928886) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 15906660523)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (lf 33538661720085) (lf 16040714439) (lf 1657386792527724592)) (node (node (lf 10805829785) (lf 12080021509) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 188022327394326) (lf 141304358756543))))) (node (node (node (node (node (lf 548869) (lf 1153061708313116862) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 12483338298) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 122610110881943)) (node (node (lf 647199) (lf 3244315) (lf 647199) (lf 647199)) (node (lf 31338833158153) (lf 14362484822) (lf 31338833158153) (lf 31338833158153)) (lf 12819243169) (lf 23622975520)) (node (node (lf 117110136348821) (lf 3309887) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 12483067962) (lf 7449468967) (lf 7449468967)) (lf 1035945575395639430) (lf 15235375275)) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 663631) (lf 132507192074449))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 16912523388) (lf 1351717) (lf 1351717)) (lf 12685107381) (lf 136354006220952)) (node (node (lf 401425) (lf 3162407) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 98966247473176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 1859747)) (node (node (lf 84023517546408279781031942) (lf 3490121) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11215841098488869093392) (lf 126458199326806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 113813212455107) (lf 16980517101)) (node (node (lf 2214830107) (lf 3506545) (lf 2214830107) (lf 2214830107)) (lf 30239992635415) (lf 5704933395) (lf 679987))) (node (node (node (lf 1368199) (lf 3211529) (lf 1368199) (lf 1368199)) (node (lf 810742502000967812) (lf 12483354682) (lf 810742502000967812) (lf 810742502000967812)) (lf 9298010295745849426076) (lf 120410684874907)) (node (node (lf 82814444134824463330082835) (lf 3457325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12550791339) (lf 117659019165736) (lf 12550791339) (lf 12550791339)) (lf 1613893) (lf 1612345298024710182)) (node (node (lf 18143619768341) (lf 3359063) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 131956831289446) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 13503521126143398363182)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 31339772813337) (lf 8043744303020015894674) (lf 16712007896))) (node (node (node (lf 9887797121271134814212) (lf 3195157) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 16912539772) (lf 127004935774371) (lf 127004935774371)) (lf 12819292335) (lf 1135028616763703452)) (node (node (lf 29139004497941) (lf 3522871) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 136351522422836) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 132506789404841)) (node (node (lf 119307817394327) (lf 3490145) (lf 119307817394327) (lf 119307817394327)) (lf 6863008549520194945170) (lf 7449731147) (lf 140203773452495)) (node (node (lf 14966579355) (lf 1105925) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 8117540287063797563540) (lf 139104060407996)))) (node (node (node (node (lf 548899) (lf 141304359002353) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 14362386518) (lf 6644129827) (lf 6644129827)) (lf 846779546229620890) (lf 122609976533143)) (node (node (lf 1433745) (lf 3440927) (lf 1433745) (lf 1433745)) (node (lf 10920724715757726105608) (lf 1187940) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17248526513) (lf 23622975520)) (node (node (lf 7822230220957885309060) (lf 3457347) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 138550948364346) (lf 12819243183) (lf 12819243183)) (lf 5436399625) (lf 129757540335786)) (node (node (lf 102814874558611) (lf 3342701) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 7583965261) (lf 132507057856689))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 55528894275619) (lf 1187847) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 190221619183642)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 117657945423896) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 59930162274341)) (node (node (lf 118208171548823) (lf 3244363) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702701) (lf 139652339056726) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 16980484269)) (node (node (lf 4093911069) (lf 3473779) (lf 4093911069) (lf 4093911069)) (lf 11437233557518980268054) (lf 6107586627) (lf 1728691))) (node (node (node (lf 79790579942186610048679940) (lf 3244301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 14362402902) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705591) (lf 999920078253801626)) (node (node (lf 14161191059) (lf 3309873) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 131952670539816) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 128108608643239)) (node (node (lf 31338296188951) (lf 3490135) (lf 31338296188951) (lf 31338296188951)) (node (lf 3691405331) (lf 136355548954736) (lf 3691405331) (lf 3691405331)) (lf 14027432133) (lf 16175194319)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 186922681647124) (lf 208915598770236))) (node (node (node (lf 1286277) (lf 3211543) (lf 1286277) (lf 1286277)) (node (lf 100617059360931) (lf 10201735192) (lf 100617059360931) (lf 100617059360931)) (lf 17114325151) (lf 140202699612375)) (node (node (lf 83417800140907063963435012) (lf 3309881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 116560447045686) (lf 15906250925) (lf 15906250925)) (lf 6912860231) (lf 131957033582760)) (node (node (lf 119307280490633) (lf 3375461) (lf 119307280490633) (lf 119307280490633)) (lf 31339638579221) (lf 14027448519) (lf 62129856946257)) (node (node (lf 8191210140627843104918) (lf 1187845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 210015244632126)))) (node (node (node (node (lf 1597573) (lf 17249067249) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1089636) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 999917878962077846)) (node (node (lf 1695879) (lf 3293473) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 16107315312) (lf 128104447402149) (lf 128104447402149)) (lf 140750240579760) (lf 6778806307)) (node (node (lf 30238650343447) (lf 3162439) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 14227898452) (lf 16040452267) (lf 16040452267)) (lf 1477224662940811272) (lf 62129722662989)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 99517749035156) (lf 114912791199888) (lf 9445818464107210014928))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 122610379350227)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 1342104577880981547) (lf 131951596797976) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 13624713411) (lf 13134568224772871192612)) (node (node (lf 118209782145171) (lf 3162451) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879686313) (lf 136354072559706) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 1957999)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 105015642742935) (lf 14698586323) (lf 25233924152))) (node (node (node (lf 368657) (lf 3162383) (lf 368657) (lf 368657)) (node (lf 56628003266595) (lf 1106020) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672799) (lf 139103053766869)) (node (node (lf 12013756563) (lf 3473717) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 100067638165556) (lf 4094042157) (lf 4094042157)) (lf 6778691653) (lf 131407143526599)) (node (node (lf 31338296188937) (lf 3440987) (lf 31338296188937) (lf 31338296188937)) (node (lf 12550840499) (lf 139654620758136) (lf 12550840499) (lf 12550840499)) (lf 15906480325) (lf 132507192058031)) (node (node (lf 4228112407) (lf 3359103) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 121510599237843) (lf 208915598770236))) (node (node (node (lf 1679517) (lf 3375385) (lf 1679517) (lf 1679517)) (node (lf 6715398561535624495238) (lf 12080783412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866543) (lf 140202699579599)) (node (node (lf 99516071190675) (lf 3506491) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 126456051843126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 16040960203)) (node (node (lf 972861642219094152) (lf 3506533) (lf 972861642219094152) (lf 972861642219094152)) (lf 33538930286629) (lf 14966972619) (lf 1657386792662171696)) (node (node (lf 2214830105) (lf 10201636888) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 1540278906820018198) (lf 210015244632126)))) (node (node (node (node (lf 1335443) (lf 17249018097) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 16107217008) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 136903762043033)) (node (node (lf 927837191354318982) (lf 3457315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447385737) (lf 16912621692) (lf 128104447385737) (lf 128104447385737)) (lf 140750106263712) (lf 1892579)) (node (node (lf 47832447049751) (lf 3375433) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 3408241) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930791) (lf 1728595) (lf 9445818464106941382832))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 12080701492) (lf 99517413499043) (lf 99517413499043)) (lf 16980091053) (lf 121510733439131)) (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (node (lf 11611234467) (lf 98967321215016) (lf 11611234467) (lf 11611234467)) (lf 15235342531) (lf 56631493189671)) (node (node (lf 7896026202252887867526) (lf 3424597) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855234388183685070992) (lf 16107044964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 69826572574799)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 100617260679318) (lf 14430134467) (lf 141303956185305))) (node (node (node (lf 630789) (lf 3293455) (lf 630789) (lf 630789)) (node (lf 88859811084653856798556166) (lf 16107233392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819325111) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3408183) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 112163408068740) (lf 8781695141208057757862)) (node (node (lf 10330428900450345598984) (lf 3375457) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12282388643) (lf 5436465227) (lf 16040911055)) (node (node (lf 12819112095) (lf 3473791) (lf 12819112095) (lf 12819112095)) (lf 11511308765289616048152) (lf 121510599237781) (lf 139104127525053))) (node (node (node (lf 385041) (lf 3490073) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 12483436602) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 1144036915530088606)) (node (node (lf 117110136283283) (lf 3277117) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 139650191573046) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 15906463915)) (node (node (lf 50029859676187) (lf 3424615) (lf 50029859676187) (lf 50029859676187)) (lf 93089501971846011145191444) (lf 16040845519) (lf 132507192107241)) (node (node (lf 10805813401) (lf 12080685108) (lf 10805813401) (lf 10805813401)) (lf 103916399583387) (lf 1540278906820018198) (lf 140203773386943))))) (node (node (node (node (node (lf 548871) (lf 1153061708313116862) (lf 548871) (lf 548871)) (node (lf 3422855203) (lf 14227767301) (lf 3422855203) (lf 3422855203)) (lf 855787295844221098) (lf 119311441649815)) (node (node (lf 647215) (lf 3277083) (lf 647215) (lf 647215)) (node (lf 89462576903014139050622984) (lf 14630469649) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248542897) (lf 2883616)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 1035945575865442438) (lf 130857723248842)) (node (node (lf 10404368998033204142098) (lf 3195245) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608667668) (lf 7583965263) (lf 132507192074417))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 24741763391523) (lf 17046683653) (lf 24741763391523) (lf 24741763391523)) (lf 12685107373) (lf 136354006204568)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 1044928033423917192) (lf 100065759117336) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 6644342851) (lf 59930162520133)) (node (node (lf 100615582834835) (lf 3539273) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914795126800) (lf 131955757547606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13893214411) (lf 16175177933)) (node (node (lf 1946378261) (lf 3359091) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 6107619411) (lf 203416228479026))) (node (node (node (lf 1630343) (lf 3227913) (lf 1630343) (lf 1630343)) (node (lf 810742502202318980) (lf 14227767303) (lf 810742502202318980) (lf 810742502202318980)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 10134659219) (lf 3178801) (lf 10134659219) (lf 10134659219)) (node (lf 12550758563) (lf 119858042454056) (lf 12550758563) (lf 12550758563)) (lf 5704818755) (lf 1612349146650951718)) (node (node (lf 13745439023113) (lf 3408215) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187603) (lf 136354877866086) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 13503584177088541343790)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136309) (lf 1744981) (lf 140754200363224))) (node (node (node (lf 1286289) (lf 3227925) (lf 1286289) (lf 1286289)) (node (lf 100617059377319) (lf 17046683655) (lf 100617059377319) (lf 100617059377319)) (lf 12819292319) (lf 1135028616763637916)) (node (node (lf 46731190542357) (lf 3178809) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 138550545711156) (lf 15906218155) (lf 15906218155)) (lf 5839052867) (lf 136904835915945)) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 7449731143) (lf 140203773452463)) (node (node (lf 12819095703) (lf 1089543) (lf 12819095703) (lf 12819095703)) (lf 33539064422427) (lf 990910679573217428) (lf 1153060608667254972)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067261) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 14630469637) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855786745484361882) (lf 999917878962176198)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 10920724719606218145800) (lf 15435874321) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 17248526497) (lf 1859683)) (node (node (lf 1237015) (lf 3178821) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 139650460008506) (lf 16040468655) (lf 16040468655)) (lf 5436383241) (lf 130857051963562)) (node (node (lf 120407060603027) (lf 3162479) (lf 120407060603027) (lf 120407060603027)) (lf 846776247694688404) (lf 7583965261) (lf 132507057660081))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 1105937) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 190221619118106)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 32438613270563) (lf 119856968712216) (lf 32438613270563) (lf 32438613270563)) (lf 6644392003) (lf 1603340847750594628)) (node (node (lf 118209782161559) (lf 3260747) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702697) (lf 14630551642) (lf 11879702697) (lf 11879702697)) (lf 13893198019) (lf 139104396091597)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 11437260579666835849238) (lf 6107586579) (lf 15168323762))) (node (node (node (lf 684626317392527492) (lf 3260685) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239724216359) (lf 14630469639) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705583) (lf 990912328639266970)) (node (node (lf 10403111059) (lf 3375413) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 136350717116456) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 131407277777095)) (node (node (lf 31337759301641) (lf 3539287) (lf 31337759301641) (lf 31337759301641)) (node (lf 3959840803) (lf 138554572243056) (lf 3959840803) (lf 3959840803)) (lf 14832771277) (lf 16175194287)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 1531270608053633044) (lf 25502392380))) (node (node (node (lf 1417349) (lf 3227927) (lf 1417349) (lf 1417349)) (node (lf 127005338427555) (lf 11274616849) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 122610245099679)) (node (node (lf 83418980732527781374738436) (lf 3359035) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 117659958689846) (lf 12684992677) (lf 12684992677)) (lf 6912925767) (lf 136355080093864)) (node (node (lf 720660063086346376) (lf 3391845) (lf 720660063086346376) (lf 720660063086346376)) (lf 33538661834789) (lf 14966989007) (lf 62129856946225)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 11584834534455804051482) (lf 1761367) (lf 25636626494)))) (node (node (node (node (lf 1204359) (lf 141304224751857) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 15435874309) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 999917328870719638)) (node (node (lf 1433759) (lf 3359011) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 16643981329) (lf 128104984289447) (lf 128104984289447)) (lf 140750240579744) (lf 6913024067)) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 126458065109076) (lf 12819226791) (lf 12819226791)) (lf 180324605132808) (lf 62129722662957)) (node (node (lf 120409073901723) (lf 3309935) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 1080978823360118928) (lf 9445818464107210014896))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 11274616839) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685058221) (lf 122610379350219)) (node (node (lf 3422724115) (lf 3506473) (lf 3422724115) (lf 3422724115)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 15235326147) (lf 1603340847750348836)) (node (node (lf 118209782210711) (lf 3277139) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030833321) (lf 138553095848026) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 69826572574823)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 855784546461073558) (lf 14295916739) (lf 25233924152))) (node (node (node (lf 630801) (lf 3211535) (lf 630801) (lf 630801)) (node (lf 56628540137507) (lf 15435874311) (lf 56628540137507) (lf 56628540137507)) (lf 11732412989545260630046) (lf 121510733455517)) (node (node (lf 14161240211) (lf 3506485) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 131407143297191)) (node (node (lf 10330320810210796666888) (lf 3490139) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12148170915) (lf 139654889193596) (lf 12148170915) (lf 12148170915)) (lf 15906611405) (lf 140203907735759)) (node (node (lf 10551816850933027127318) (lf 3383707) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 11511025036863824265240) (lf 119311307530389) (lf 141304224653533))) (node (node (node (lf 1679533) (lf 3408153) (lf 1679533) (lf 1679533)) (node (lf 8486285992611741450374) (lf 12214255633) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866527) (lf 140202699579551)) (node (node (lf 117108257235091) (lf 3522875) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 16040960171)) (node (node (lf 972865490711134344) (lf 3539301) (lf 972865490711134344) (lf 972865490711134344)) (lf 33538930286613) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 10625473221738958618640) (lf 11274616837) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 188022327492630) (lf 141304358887647)))) (node (node (node (node (lf 1597587) (lf 1157564759124410608) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 16643981317) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 136903762026649)) (node (node (lf 1187857) (lf 3522851) (lf 1187857) (lf 1187857)) (node (lf 128104984289417) (lf 17046683665) (lf 128104984289417) (lf 128104984289417)) (lf 1597507) (lf 15504007363)) (node (node (lf 84022336846697872777953286) (lf 3408201) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (lf 1486230763086635074) (lf 68726792429613)) (node (node (lf 981886983952629915) (lf 3441009) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638441930775) (lf 5839167571) (lf 9445818463007429755056))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 12214255623) (lf 99517413531813) (lf 99517413531813)) (lf 16980091037) (lf 121510733373595)) (node (node (lf 5570224147) (lf 3244331) (lf 5570224147) (lf 5570224147)) (node (lf 12550774955) (lf 100066832859176) (lf 12550774955) (lf 12550774955)) (lf 14161633475) (lf 61029808136231)) (node (node (lf 7896026205551489900678) (lf 3473749) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466419) (lf 16643981412) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 69826572574767)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 104465886920854) (lf 14430134419) (lf 140754200363224))) (node (node (node (lf 368669) (lf 3326223) (lf 368669) (lf 368669)) (node (lf 88859811120682653817520134) (lf 16643981319) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12819325103) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3424567) (lf 46730922074131) (lf 46730922074131)) (node (lf 90673421238059478307651620) (lf 12080414772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 116561454579844) (lf 1044962122311188646)) (node (node (lf 10330428900450345582600) (lf 3408225) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12282388627) (lf 5436465223) (lf 16040911023)) (node (node (lf 14966595743) (lf 3506559) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 119311307415701) (lf 140754468831452))) (node (node (node (lf 647185) (lf 3522841) (lf 647185) (lf 647185)) (node (lf 31338833174565) (lf 14227767313) (lf 31338833174565) (lf 31338833174565)) (lf 12819341489) (lf 1144036915530023070)) (node (node (lf 99516339658901) (lf 3309885) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 16040878283)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782372) (lf 8781650092566125297862) (lf 141303419363565)) (node (node (lf 725166411895472272) (lf 12214255621) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276715) (lf 119311441748167) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2460611 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f04409881d144e286c628c5910e6e146c3f68c451239313e5e088d487d70fac28b4c4d8fda312e4da8c4593ae275235ec2490d7a311450b8a1318931a4461f4c45805a009c3dc89bd1076248c28b84e50dbe1a3c62346bd93ee00b40138c45142e1ee44de883b1246145c35e8c47987e284a622c02d004e1b9450d87b9137a20ec4918c438b22146a620cbf9136930fe016802b0d6630f65ec87b8987726e461cc9bb133d30de3368616986b13b43604c338d221aca618c923134626f2499c9e5004a246e1af835d0045148e4d988a885631d2436d4087856209240a681d1021e01644f5802b004e00044f18087023227fc2918a1f12360a4445788b1108220dc4ea88d11862280c0c2835b1266220c1e0855b104e111c2398857144e022418287ec98633014612cc2f13f530361a18382923709244ff8c2305f230144fd805913d600044f1891b0112215c4138883030a0d0c6098c2507da302642088ee9237156c48d493386b61afc1e0491b93da27941df846708ca0272291c14d0056009c2918c088d7f27b44f2847108de0272291c2f9010e04644ff814d03a2043c02c89eb000600044f185230112215c42c88271056220c45487bb030e09844da8841128a269c4ea85a7049217cc35f86bd0fd6289c23483c1067e1e9a291c1d11236148c2b4c841136a1ee2291c2f903a2017402d805913d600140008933128a30a40c38881110e208c41788c7125e0c9c39c85230ad1246e17c8059000600044f18261114e209c44187bb030e26d42d38841128a25442f985630c5522ae388837d901e1f7a043c2b1049205340e8810f00b200ac013800113c60df44ff812510da21bc4388827105620bc44188591156246c0c28087143e30144fd8c2f11a220dc4588c0d052130be1a18c2d805600a41c14c0d849230144fd834313d6278c17c8089182630944208c0d1847111c1df4c13863e07bc20884171446206424e4c0d863e07bc47789d5185a0fb2043c9eb13c6021c1288c130111302614888c187ce22d2043c02d0056009c002800313c6098404382f909ee0a4428b83a5924a22da1bec2b1029a07441d283a704a6093c60488c1143e016c4f5802d004e00144f18c0d063e07bc015802917fe247448f8841106e23bc4ea88d1185e0fb41be8a0313f6308c212849c985f0c7c0f78c2d88221274611c813103a289c50d8c1b8e7a1fb2460c1d1029a093c12988c1123327ac0168027000a278c0448859105624643dd84f7137e306628b8925907a2492460c14d18250fae49183e7907626f43dc42b184920bfc4608c1904a627fc0e882b107ce0fac0a6810f005600a40138291116220dc4688c22983323040e882ff00b6000c4f18c19183530764a489bb13b530660a681191811305e40e87c0981327ac016802b004e00144f18291116e20f44928bff0a2e022427b885913662462460c1d105fe0ac41f383eb04920534087805b00b227ac001800113c623040c38c0913fe30645058c1d184a21044a28c290112305c42b4c2b89de145a614c5a7184f13d42f94c25805600a44678c2386fa308660289fa983f1ee450f4c1d85fe016c00189e31837098460b88a698330bfc02d80030002278c2f7812510da305e41388bd056530260e882ff0232094c6044c158b42173a609c7bb137a20ec4918bfe982300ac014837d181f1ee45ebcbd711a1302602d89eb005a009c00289e318123036044885510b2208c41588c7123213dc28b8921107225841938c0b8b221a0a604cbff124220e44b085850d052ffe016802717fd301e21d849c91830bfc02d8003110e20bc46082b2980b0d4c1de4c03901e300621d87e097ff145c2af851a8563016c02c8003000206141588887132a23025fec343082e0dfa5fdc3410786094c1c186c5119e2fe64eb897897ef13543594bf58d221ac25f9c1c50cce15242ab870c97e310dc03c4bdf8a922f7a5f7c5b30c3218425f3c57b17cd2fb6163870e97d7099437386de97d31d243874be7863602725f2c8110ffd2f8e350802297c3152c3274bdf8a961f7a5eec7ad07f6192a5edc757101a1ffa5ecc96f17af272c4db4bd5823a046c5ba4bd391c22f464d1897e979f036c2e64bcd81a21eba5e5c4770cee20225e4c40903d6192a5e3c1990c952f162308408978726f43578bc1907625ca5dfc11907552ef626a85ca9777094c1d44bb9823203a42fb85cd176f2e9c4a24bb58aae1c1a5d9c80f0fc52ec638087ae975f203c3f04bad8dee1fdc3f04bab8d3a1eba5d4c0e30b992e9e4208938974b21044a285f2970f003c11a8b869747170c2e080229743196403c4b9f886a2dfa5cec36106c6008a5cdc7090e1e0bcc2a580789733118c2034b978ec61d8404e4b9590ae2e4e0328b91904e212a410c821001d2e3e35185330e192e3635186a500452e2e0758b89801e2e1e0328821138621225c2c9b51707275c46d4b8192f21b025bfc72d0e5601e25bec5310ce2191a5bdc355084a10225b1c7ab16c52de622687ec96ef14b42614b7584ae09645b9c00f011220944e2885696e3215c0444b6f8f962db641c89cc96d7269c4eb89b496d312dc25a870696cf16f42df802296cb04bc3094b6384d61b7a5b0c7ad0b6e16e4081802316bf08ec1ca4b5d820617a22b4c4f50b1215a25adc19b002201e25acc031019206d40cd808b00f1) (ReplayFast.packedGroup 6 0x27343e74c7d93da279440c849709361f0421e830b052e0cf4371827687c327fc1f08c7d19a2280a63eccdb14450f860bd83e119ae27ec63e833f0686280c670c42b0811337e3a5880087c301644f5802b005200044f1880f10361edc5138a1b136a26dc420883713aa23443f787eb060e1cf404488571942209c4fd888307060e1c1f0818499bb17cc2b387ea99b700ac65089fb181e2ff266cc73d0fd5335e21d849699ab0cec24d4cd388621022668c35b0775333e01680291989333628b89f709de332e1358a1699931d843ff4cc7937a2f443614cc58b3e173a644c83b116931e63358c118a6219425cbc4db0bc50a1e1438447141605340e8810f00b200b40158029004e00044f18c89172e27fc0928ca110da0eec4fd8827067e1eb41c1888311a2235c0c38837107a247c4a08c15140e18646088612972f111c043814d03a205ec087805913d600ac01480270002278c1d18c79142e2e5c513844d08a6280c0c28b7b110627ec413838310ae233c4688089108220dc4ea88b1195632f4661c28d13ed32ae40e87eb0e7a286a5cbc1ef172e283c6558cc1902632f637387c098f3111c0bd805913d600ac014800113c631e4513844d08a6280c0c28883104e215c044874116f627ec1c188cf197721044ea87ea98f307bc4098b97141e31e4655c9f7102600ac01387c30c320a3450388b9182a20fc4a14c7983de126c19d8a1b18f2284a644c287088e05340e8810f00b200ac014800113c6287c64489ff024a328443689fb104e220c0c283e918f532261d18a1f005600a46448a1f088e07bc0bd8cbb088e05ec65e8caa997f19743ef4cbb944e113465d4cbd87c632ee5bd8a02972f27b44f2866d03da2e5c4044caf83de32ae6578497087632aa648cc910f7132e64db8cb593962722657c80f19571edc5118c91936e314e41b89c90f9d0a1e5058c91143e021c0a681d1021e016400089e318a627fc092886b10da21bc41188271056231c4418859030a0a1c0c34c8f8c321f125b1ccab191d0a1e0158029004e2d8c4fb8cb5142e32bc65b8a2713da27944f5802b004e00944f18c05194209cc138846716ce02742ad84ff0112184c30c8a07182a24e449d8841106e275445887f505fa0a1a65bc81308d20eec1df87ad04e6097a65ac9f70286016c4f5802b0052009c35c8c8f144e32cc4fd83430706233c4688841106e275445887f5050e1cdc3a18326996727940128353180a328418b8277003a08441c883950872120c0848cb18c321f0a657c9fb06860e0c656c8d1106e22c41464c8f83de2794409846907760efc24d835d061609da5b1cc8f142e24ce13586e7077a24cc27e8b62991f27ac015802913c632ac5138cad13f60d0c1c188cf108227543fa8741191d32b64f689e513d600944f18c051942099c131846716ce02742ad80890e861fd44ea8841127230545038bef0c3215e43094c15805a00a460a4cab83de204c23483bf09360a5c3e04ca98c321efa629cc5313ee32a41d487a3005a00ac013828d116220dc4b786b3142532a6015802711b62104653c8af051932960158027051931662d9861298a700b4014802718a6285c37387c50f821864503881d18b2286a639c93b106e247c28d4c6990261f02629cc690f46314c3748a1318e6286a651c46316f531a60168029075231a446d86191082281c49c85d2993f25bc361883712f531a6509869118d13246043814d021e324464f89fe99430d4c1dd4c9f993e0cfc1dd8469192e289a64fcc97144e11a41dd835318fa27ea64ec9f7193700ac01388c191820a3264cc66f0c2d325e3db8c95936a324e42089d50fdd32466108c478f46311a610c3a9100f15a446d46bd8676127212fc9ed13ca097c33a86770139097e4f689e50c2e13fc36b809d08da201a043c14d03a2043c04386bd0232097a454cc0f06fd0ede3a587fe84bf27fc2f789f7049207bc0a1802b0052097c50f8c05077a0efc4fd833f06b6111c50188a9070e234441b891f18420edc50b4c298a661942610c02d004e1b9c5b18c1189ca145a454c9ed004a104420b8a2310321f0c3f087e3093a155c19a80790cbe188a1dbc05913d600ac01480030002278c1c388cf108223bc4a283ed05fe096c45388a9104e20ac4418859030e30a4044425f84be27fc1248059000600044f184470606096c4538827110606141f483e3182227ec1a983b684bf27fc1248059000600044f18c211922097c4538827180a220c4fd83430309324661087a50f7226d442089d5128a309c19f805913d600044f18c05078227ec1a18a03030a11cc4418a27104e1fb442b8c8f8e86022246cc83f11b1308663e8c20991b0cec1544c8b990e24ea644cc7b13f5321e41b8c85936e1eda641c43d00f1320662587b698ff1fbc5134c7d805600a463dc7b9136e316e4e588d107051af6505808713ee09240a686bd143e316c37486e71426286c50b8c798d2231ca63bc5cf18eb20f44a04c73805a00ac013859118e3146c48f8c6f906e31b64b786b298d720643e14c69805a00ac01386b312da25bc4208837134e247c3d385170b3a13943094c678d6631962e78c6392e6268c49f4c618706317e4a08c5d92ce235a62dc14313da27940168029004e009402782a90676286c3e28619140e31662c8851b0ba6315e48f8c55939624ea629c02d004e)) (q (ReplayFast.packedGroup 6 0x32ce3e087c30c32281c0a1802d0052009c2e9893b106e247c28d859114361ba437189f719660f244ff4cf79436284c2c88d4119ee146a612cc250c32342e503802d005220746858a1a99f724ec4e5895e98a300b40138c50984b00b4014881d1436309450385d3127620dc4af8686984b00b401385b30c2613942c885170d1634244904b639416043c6a48d510c32281c5b184471aaa24ec4a08837107a235c67d89ff1a3e32846128a029aab00b401485d2996f234449d83830f4a173a5b1c619140e3564513802d005235542e9893b106e33ec4ff8cb716c533ee3e083e1923e22c4016802b004e0f8467d4d598c32281c01680290ba6355e64989389aab00b4014802702be21dc6a9c8371276174a6a8cd490f85353e1c188d71a9b20f44a085d29a9712cc2814d49941600b40148d4b0c32281c40e8d491435352e505810f005a00a440c881d1446286c2898a070ba624f441c89cd0f961c4c5094513903a286c01680270b66184c27285910a26248441c89610d0535262c88d489a8b00b401485911a8a281c6a4c5d31a8f24ec41b895f0d0535162c8802d004e16cc30984e50a26324c48e4d4386820e0a69fc4310fc930360cc840e917310ec3f1483f907e22e2459c7410fd5209e4dd88b2810f31144b6405d99b60e1a002c087021e001408c89ff00ba287c69f8447104e30326a0c02d005630ca69fcc0d07a627ec6508d3d88d2289c69dcc950f6534ce3978cf29a4311a4650405d810e001408c89ff021e34842238ca113f6347c1dd83bf14060cfc69d83e300ba0f3c69689f7108225e46994d3b805600a440c8a23082e336c1c24d2b96da234a690c005023227fc043810f1a4234ac513881308d234b465083bf108227ec4bc83cf1a6627da60ccd3309de30644c04d2b821e021c002811913fe34846958c931a5934e63e08cbd0dd2285c50d8a1309de34de39b8d358d221b02699c24904d6285c5098d3189de34be34886c49a5b24743b889fb079e33944fb477192da2474457802d0056009c60282490f8233944fb828b1856285c3718a131436146c3b886b6985700b40138c2a99cb00b40138ce49a572074694ca1b0fde2754420895d1a4f16443454d25999e281a691c6910e6e1b0a690c0270052057c43d883b116a248c60f89fb00ba21dc41b88d10056347c50183e50705347e22e8cd0999b09ac36d4c1f805a00ac0138c0504920a34666482b86b611cc204405999ea22c2002c08703a2043c00089e3183e0e6c092886f10562164002805913da27944f589e3181a0f541e989f713f6301413582671942285c2348467144e02742ad80890e86346a68ec57b0f39346e3f68d1993aa345e4208cf1936a1eca639c67511071d943ff4059888e0164413c3d318e50166000805903a2278c1cd812510da209c441818507c6111c043810f00ba31ce65089fa981b00a40138cf0926730344fd400580b2074400089e3183e0e6c092886d104e220c0c381851416021c087802d004e287c002844707c632844fd805d079e27dc4998a171a2e1f043e186e90c32286c503859118e6305268bc813103a289c50d87371a2b1a1c689c7eb1a0f31144ae405d805600a4013815f070e32ac43b4005943e01640e8800113c6307c1cd812510da209c441818710de20ac42c892b1416021c01680291a0e1f0c30c8a070b42174c49c893b108220dc4a8895f00ba00143158d118d0a343e2ae851e9a1b0c5c04e4d0b8ba6164449e868d1a1320e44b04d0793d6278c409881d144e286c343895d108227543f8873d0e7e022267ec9410f9e20f44e84ba7974e2752675c6e30f7d31c627286c0983f282c04381d10052009c4ff8c1f073e0e9c6388cfd19d5341643e8d03907a26fc3db4d018d1633fe2b087ea99fb00b40158029004e057c43d883b116a248c3e08cfb851a27dc28d86e919d131c6014802718e233ae6788a1e9957272c4684c7180b227ac01480270002278c4098a2708a611340c28883104e215c0448cab13aa210443a815e983f021c014802719d631c41d0815f10f621f441d883d124626fc60f87c107c300b401383e119f3146c674c591143531c6675808702f600b4015802719d20f241e689f7143e1f0465e86e9142e284c50d85910d2231c267bc91f19eb272c4b74ce98052009c0af88751082236c1d48341069227ec5018ce91946289a679c73100f133ae043810f0052009c6758a271026287c1e68cf18f6e057c677c9bf19db259c43e4ceb805a00a467483cd143e206440e8a23143633ac50385d3127224ec49e8841106e20e44ea895f139a1fb4346876d0f9533ae01680270c3216cc30984e50fde30644ef4ce98052009c0af8c9310e9338641c89b89103270c44043e18dc61ba450b825313ed0a1e4e28882810f0744087814d010e0a1c08c83e098fb0d6c67043e193fe07bc1f0844708d211745138a03192e287c63e8a230fde275442088af119e24744b68cc319cf00b40158027051a27dc672c51709de32f450b4cc388ba280c40e8a1b0056009c5fe89fb180a330c015826b142e284c671c71317e931f6015802918fa27ec1a18ce307050e961d2851a99c7324c4674c7d90321f04012843b06a630141c8849d04220a54174824087c327fc015802907c2287c65083bb077e27ec19f835b06ba280c63e8a23082e0e0c66dc8d31072) (ReplayFast.packedGroup 6 0x32744ff8d630f521eb42dc85b7072a0e4c0118d450422289c3a886da993b00040878353077a09241358c9c9ac72eac1aa8a031ac220545134d61889a1fba6a2c7ef089a10945014d25800a27cc505861b140e00043db8cf9936e20dc49d8d54988731544db451380021edc4db89b9106e20e449d8961005a00a467b800513e6043c0818173074f07bc343405d8d3a1b62000ca1f0a26017450f8001021e00b40158029004e33e440c8813103a288c5138a1b074e27fc68f8a030686105c1c288d1106e247c62143a787860e9c4fb4d0b8f96304e62289c6824718743e2400193f6287c00289f3021e27b44f2802519f21ef40008d0b13fe32846028c13091201440bb4001943e01744fd8cf9000a00044f18d0b02460f6443589c311cd342e40e8a1b1026289c3de800513e6043c4f689e5004a0e9c6854cf9800a27cc3e2861d141620746a28a1a80bb287c02e851299d321044bc86c48a2700144f98513141600b401387c10f8633e449d893f106e20ec48f897319d2146a67cc61f1a4932de3a58be48a2700144f983e18c3a1f0a02eca1f00ba144c4fd800513e6043c40c881d1446286c6a2802d0056009c3e283e10b2227fc28d8d1f123e280c41b88d117f9316e4e687ca8d7f272c458405d943e144c4fd800513e6043c505861d0d7e281c015802918b6288c6aa894100ba20f420b88d714060e0c68f8d6098b71afc5038c5b106e247c0168027102e33e262dc02d005600a465b43e1805600a41a08c5b07c11afe016802b0052009c2d98bef0c2613942bc8517123e20dc46883830d7e35861a089fe99d3307c67446bf805600a41c18c2f067e280c35f83ba9abf275c4b6405d805600a402e4d5d8fde2d8e60e85f2923326ec4a445138a2624643e1800513e61f04087861f140e2d8c6aa4d5b976e17ca612c9d712892466289800513e6043c4f689e5004a207450d8d450f8a30944ff89191a1701440bb817503de040c6854d458c3e281c6678c9f8b22351a5b1c93b127e20dc41d83e116c627fa48cc6e71426285c6a08cf507c1144e505800513e618743e187c5021e204c40e8a271436351422385131942281c4ff8d55127620dc1f043a78dce24645098a17074e1a4439b8c9f1a8135665fc896c983f1b8c477c8ef142d24663738a13142e350439b89730fda20ec4ee477183de05da002c10f0ee2287c002811913fe307c1ea83d313ee27ec48c8c049aa3022422b8d3990b626544814c1f800a04644ff8771143e043c60f8a270f6e11a465089fb005600a44db883711a20e0c19f83ba91f7271447d4c1f8f6e26dc41b88d11a72307c4fd4d398f6e26d442089d51a0b339c6504caf8e4a1f7a60cc4ef0d8100160878771143e001460c89ff07a6321e64388d1183f30bc68f8a0298331dc450f83d310fb00ac014834118f500163b88a1f000a27fc08789fb06a60ef443e83d513ee24661358a170f6626dc41b896f11df3504509487d8ee2287c00289ff021e27ec6508469144e111c64b425f90d6270c4474005821e1dc450f89fb022a21f40028d39144e009c01483cd1a0a057c0f781430f6e26d44db89bd108220dc41d88ef1276248c6aa8a0704be30642238497082232ba12fca0b0b66248c0f789ed13ca009450b8ce51436246402789f706761b9424d82a908d6097a48cc92317fe326c1278918983307bc1e68c19183e33944fb8a1b0d7a104421283ef140534e64fd887d004e00a43b88a1f079a34140af81ef0f6e26d442089d50fde111c2268a03084a125a43ec771143e27ec505887d1446203c40d843b144e286c1e687b713ca00944da884113aa1fbc3f58447089a1cdc5018a1706aa101c34e82c71a5b2d9c3d7487d8ee2287c1e687b7137a20ec491887d144e20546728a1a9a530cbc2494ce5805a009c6214ca586aa311e2128390983f0f346234c1984a6326a43ec9fb0fd2009c0148771143e0f343db89bf107a21f40af81ef137a20ec45a89b5108227543e4881f0fde111c1d3844d1406109442f8ca513ed217e19d8492906b022441a885e96c722d44918c1e8ee32d8c08c89ff021e1dc40a68c191a5227ec1e789f718db00b40158ce5197a247c50b8a13106e1a446364d29821e2d8c08c89ff0ee2053460c8d2d108227546508469144e339e22387ee9987105c1f74c19805600a460c89fb1032207468f8a231436280c1a18417070a32ce468883712be349a60ccca1088e204c40e8d29144d304e01680270dce306450b493392f221ee4eb891c8ee3009c014810f16c604644ff80051966347c501887b02be1dc44fd8d1f14060d0c0158029004e0e0c46788d1108220dc47788b1123e339c672824913ee0efc148844718260fba3b8cb63023227fc08780051966009c0158ca1180a1dc422384690492210451389791a7227dc661828c90f700ac014887710f620dc41d88d1116a248c60f89329a93169c3164cf78ba6281a661cc93115d32ce4ff88191026347c5118a27140632cc4fd8ca1180a111c12487ef13aa210445788cf12da330a659c02b0686105c5fe88cf11a6210441c88ef13aa27341f783f10fd61f3422382ad0e6a1c441dd8ca78f561c22612c813144e00ac0138ca1180a0d4c223848304921fbc1c889d5052a210465389f696c7282c0878b63029a309401680270f8232cc4fd83cf13ee32f43748cf7142d))) (q (q (ReplayFast.packedGroup 6 0x25746054e4b81d20e0a724c6911c8f094c3614e458752390e4ed88df9376237a720c9db1c7f26ec4be4e3d84660dfc6278bf69c7736543dc4e31815602a41e98e309c731cd43834e37952238d634e87069c671c943f04e3194da38ae0978176980f02b40558c069c2b01ac03386688c43023c045868100d6019c31086689c1f06ac34346218116023c33d86371c2a383c3108a81015602a40458a3100ce27c4715801d06ae0d7408581411c5f05bc3114e2b90162a145468e2b0eb638b670e8a909c571eac046806910021c3c1ff82c89c5313bc2c885f31c4f25144d2c84112ba1a0a41ec9411bbe20f44d24e25929a259c4714e0f9c1e2eac5488a81150a38745464e21928e272c4d44e1f84a629c270ec59f09de13542f98bb70b952f8e51889f10d3e2f8a70ace1f15022a1470e8a991c2a167c047808b0d0238845368d9d0f6e26d44db8841106e251449d8e091be229e40748d2114e9367605680ab079a3672711c7dd0931388605580a902ed387e047808b00d6019c340880f0cd1342668489b89c3b023c045806b00ce1f0c340880b0cd1386e20887ce9ab7356c6f84e19928a21044ae86869c2b38545404e178eb6200270ac10f150a167c2fb8945108224e42e58e1389aa2a32708c3d50f71383e03580670c6a198a706cc251369382e045806701ae0672704c1190bed381e2fb8d039a062532702c06713e203340854df59bea0e026c5c08f011a01a440087ff0fc21f7c70283f50592087c1108d8b0e0d3816047806b0e161c2431b84c10a69380e05780ad0e963806392879a9bff1cd43cc4dfd88220dfa6fdc59f0b9537e639a86c09bef02b40548d789beb30944674df38b86066a6f8c59f0b9937be6bd86b09b4f02b405483cd1b4d37b65ec86b096d71e9c5b587b89bd709c43704de980d6019c2ee86629bcf20343f04de586920eaa5b6cb6d12e1378e1a983909bc316443b94ddf8b221dea6eec0ad01520aaa6edc4ef0d89376605680a904d60a826ebc4d30d5d375626484e70a2d374e2d488209ba302ac054808b1462040c1ca816f06b20d4c0a04dcf8e221f926e6c2530d89372e2d185a5171137261ab83590045371e51689ed013e037c0738b88987330e443c4dc58c3213545404825938a20925cacb950111370e169877a9b8304642fc4dbf82320eb26dec4ef170316443b9899b13ae2e026ddc341075536e62cf8a849b6f02b405583c71b3936d60728380998b03a46624db384921b0a6d8c34314f936be42480649b5b0f4c3db4dab96de26e26d4c4630931369e154826b14f136962cf8da381d217326d0c4d50d5d208e63286ae9043208c4104d9f89de17ca6cecd9314f1366e208849c9b331ecc0748d959b2a26fa6cbc9d11b2b31d42e64d9388d2126a6c8c4d50d5e363e63185ca98f316ec63c4d8d81121d1442e895b132d362e3d784bf1ae618ec3ef4929938624a26c4c4b50a8e13826c3c211072936162da864a997f206c6c28c830e5e32fa6c2c7e30fc2197c6994d838d221d245a34d818f9e271c42089d516f135fe06881389af309ac1544c83887e320a6b9cbdf0a69321e27f8c869adb154c2704d6b8eaa1e7267bcba10e621cbc41d807917ff10fc3f14ba18fbe1f8421e883a93d70f3c025815e93c72cb430c8b1e916b16ec32886470c2e033c32d819a9077196c5d0451388d2200a02dc10f0002144c4fb805b07a227ec1e589ff1a42289c6508447192a1ecc00043e788760e4a02dc00107ce20ec505851313ee016c4f5802b004e000c4f188b512460a341488c2b17fe339417c8327118e208c42a88a501120474130483b80021ecc00289f3021e00b40148027136e26f441b883b1276248c28b84e518b233da35fc6bf11a1316630d8c589acf1d2436c4cf984920a325b0c7350fd5144e5b08a0b0a260004016802b004e359c3d98a17136e26f441b883b12de248c28d858119ca286c19d86e51af21e7a5b0c00513e62d8430d8a0719f2000263fcd53136d2d86000810f16c227ec6b583c713fe35cc63f86129ad72d844fd8001021e21f46b589ff1ae6184a5b0c001021e00b40148b611ada281a679c1bf0aae33ca5b0c00513e6043c4f689e5004a040c5b081730bce17a40df855300f208fc21b83989afb0cec24a4d7b97b21eca6bcc7110d6e284a6bbc23f1aeb0cd41554d7393ca00943d68b671ae3098c1de45138002144c5038cf999f21eca6b6cc7f0c2616746b4c5cf1a7b24ec41b8c9d936e1eca63fc4e51ad1144e2898001000a27cc0878c9d0a2600040878d6d141631fc4fd83c71ace27fc50b826b077e111c69e4ccb99c21eca63fcd6d141600040878c7f13fe30146b38cca98ff00043d98513073e26d44de8841107627544918ce51436205463f4d6f9346248a6b3cd67185535b6087800513e6186c2d986131ad713940008d69805a009c28b8d67924620ec6b2c9bd0f6532764fb83cb07a227fc4fd83531942040c2418392990f1d4c36c45138002144c4fd887d13fe043c6434c9b8966178a61fc3551755144e64e8001005a009c3dd89bd1076248c2898c2b0a2e339450b84e514361e0c3728a1313ee30fc64d868f1a4b092437045139a4a144a6b1cc8b199d351613883bc993b144c000800513e627940128d250f6e26d44db89bd108220dc41d89d51276248c6678a070206339450d8c2b142e) (ReplayFast.packedGroup 6 0x38045b08aa09cb31d2472f4e379542169c046806913e228c454a85910d0625844af89651376272c4b3894912a6277c70485f30c561fac53c84ef0a3a1cd4548869d1c6e1ebc3878b9d1cb13ba630c8a8510161ffc39a875b152213bc2f9894b1c47268c4bf86c10d222a326cece23154229b42ea86211df62a54774880f1b3a1eea774c9bd137226d477489a31376275c542892312c2236c30b8eeb0b221394407868d0a32200c0a584471dce118c7638a789df7388c5508621101a0eda774c9b513ae25142d38e091dd1388e66580af015a02ac4b089db18161fac3f78a950e6a111c40d8e229de312a428f4807821e201c5508ef1145a027c0a1861b150a169c2fb8947128a25344e589d712ce254c4ae89df0c5a1a1c34187ef0fd606940e58cff060e3be6044885b132a224c0fb4ef1900e2a840878a6d1de22a142d385f7128a25344eb8967136a277c77c8efb15313bf639a879a9df702b405587ef088e206424d4ef9815a02ac3f78dad088e29d421d84929de32a8430c8ef10fb602b4055881b152a3bde605896512ce277c77ac7ef088e124a778caa1153229b47788ef3980e29d2778c0af015a02ac6d68e5313722a544dd89db0fd61fbc39a84471c47388c3cd4ee59a0e1a1a771c44d06921fbc72183aa900f18847718a7d1dca186454c8eeb100d3bbe4b0868c900f043c773880f14f2200c1a48447100d3bb668487ba9dd73a34774cee714f1369e1ea8da714e13b9e40785129dcb2a142d3810f0bee25144eb895d181639b454a4e99815a02ac74c4ee38c42118c5d8cbb11005201e40383aa9dc326fc3468ed592ce259275ec08b1462040c07e81389c17118c5d8c8131daa18844048ebd080e10247708e0b17613b8631e8edf83323b4c3d74edd99721f5275eca99101e3af276dc10f07553b663d68533171e10143284ebd86aa29d41ad8a79078e28c44f88b9d0f5a18840358067153a199c29986510f6a10144db8b8f106f20dc3888ebc9dab1884518806b00ce27c43ed8ed50f5a2e741fd8c290ccd3b563ed862100d6019c33486670b6a3b5276bc2c7081d3b5640487af1da606643288703081d3b4e51889f117193b2e05580a90c3e240a73ec10f0bf520be2d38e088c4339f44178a950c422a7476887cf08223b2a768c9c9106e3b3e4af8c0a9b27204c05680ab1b253b3670d84929d9702b405584930ff61272764ce5315293b0e20b87ce908316d43d7482f9cfa20543108e7d105e21045424ebb815e02b475d4d31984a2572420ca9d015e02b40558ec314f2126c24e87fd08221e743cd87110fa2271c4e48841106e25e44db87b315321b8c3748a91151a29c41298d309d8f379453e4ec5815a02ac03480671d8a118c222849c9d8b02b4055849a9d8711a466f4ec18e221d2c3cd4ebf906e3af64e487ca9d771d2c3ce4621905e1884047808b0caa19ea73ec82f1cab023c0458680905f20bc72a8e7d153a3a5c5504eb98e6e1faa75bc7b50e2636aa75ac411192120e64ea89db108220e44e3897d0f961c4c54a86e90dc629c45488ea38d223732744cbf9138d20be4178e551cfa18842d9808f011619fc31b86391d463a2454c4eb38ee62754758c9d713353a2653c881d1d113abe75787ca9d132a545508a9d1d621f2c4e3884113aa1fbc7448447089a2dec53e4eb1952a3abe3898a8c9d5b1da43834eab86aa1022754c4090f561c1a751c621105e29e47468e551cfa2a745508ea30f6d3a3605580a9078e0f3453a8a6d0c36240e0818178905f39545508e7d153a18842d980ad015628c44f8882f0f9e1044249845d14fa105c53a835307263a343d7482f873628b405680ab013e28c4034806713e2271c4e48841106e27544af87eb0fde1a0c3438307088e33fc0e784930112216c417890308ae0f7c222835319423a443d74ea798261f3a752c7cb18261faa751c0ad015626d44db8841106e27544e487ef0f9e3a862238e9f8822124a74ecdab0f693a6e20b8c909d2f02b40558e97138e21044ea87ef1d33111c24d4e97815a02ac6cd87ce9d2b1cdc749cd190fd53a4609a8b8c9d1f0e4c746c0fd17193a2e22e8a7c9d1302b4055806900ce1fac3f787350e6e111c54884930d3a1c3c22283f90f5d3a1e34387cf1d0b32d44af4e83815602a47154e7d8c42023c04586550cfd39be3738a709cab39bc54a806700d619b433386211cfa39525f1c02317c60d743d74e818eda1a0a73fc447075139f64058cb09cf7022c518806b13e204e400f80c709ba17a273cc35b080d39de38887e09ceb111c4004df989ca37e2734c0db1cd139ce39a88009ce303f41cb4e6f80ce01ac33686671cdb20347014e6b825e3162734c4c50bd1357e1198bf492df357c46d462180d6019c310896f0cda198a4b7ce1515022a844b78a951cc61c9405780ad10361e6c39a874915221fac4ea884112da26d43d98a990dd21f845388a8d087613543488a751ccf08cc3594e658e02103a731c725015e02b440d879e9cc302bc056879d0fae1e6272fc0af015a205c72ec6e30f3925be550806b00ce198c31b896f150138de046806900421a8c38787af06b60b224b7cc0b12ba257c420883713aa24ec4b78a8d09aa172c3d087eb0d5e1cd439b87111c6d396e34e8a909cb30d741644e578e221aba72aca991ca7302c728cd090f65393e4ea88411c9b)) (q (ReplayFast.packedGroup 6 0x397c7574edb9d121f2a757c06713e228c404785031a9612f42f48f21020d397e3738a8d14e21644389804b0f9614644e68be39376248245aca8517c61ecc54e8eaf154226dc4e589c90f9e10443e58711137226ec4ed88b5100e16ec033806b0cd2397c53a8ec314fa0d6c22e8edf0811397e05680ab011a01a44f88a3106a6124c1c9844701fa1fb439a8b8d1c4522d67578aa1153a22d454a8e5f1db61edc05780ad015626dc4dc89cb137627244ed87cb0f9e1c44208879b0e6a248c3f64edb9e8e29e272fca79153a3d1c72f88b50f6e2a544db89cb13921f2c38888070b76023403489f114623ca43c1869d1c453a362238eda9cbf29e47a38a9d1cbe1ed44db89cb13921f3c20884471d193a3e0d686869d1b02b405584929cbf397c0878eaf15422a7440385bb0c42023403489f11462023c30b87b7136e26e44e589bb0a0627244ed84bd0f961fb4730c7110e6a388a72fca791d5e2a8454e88070b760234034806713e228c403586691d1a1ed44db89b9136a272c4dd89d71392276c46d87cb0f9e1fb41d5871108221cd419f834114ea3a3c7114d1b81fa0e4a5f1ca8517c622d454a8eaf15423d5440d8aa11c02346a472c90911c9388e3d787070e1214cc10f8f0e8dab201c2dd808d00d227c451884fd0daa1ebc5ce87250e921c2410f82c897c7201c54288b5152a16ec3108be30c2e388c27e891b0f5e1b5636586d51cc1388e40385bb0c4228c40478503097a3d625f1ca85116a2a5409a812f14da3d3c2728be310362a447008e5f1c461eda7b0cbd10d812f8e40385bb17c53d3e54288070b76188409a808b13e228c45c68f4e9d8f043c30b4eaf916a2a543a58621116a2a54705c8150ffd22d640388b50caa2a74638c7b3136e272c4e48eae9247111c24c48b5916a201c70a8e0b12461ecc4da89d711b61eac2dd8621011a022c4f88a31171a31c423e819908561944382840c98e328c434e86a3100e16ec310808f18e2140c30b4c7194f218840878ec6916b201c70a8e0b14f2248c3d989b91376276c4de89a312fe3d6c347862101163d84550880917621cd434e86ff152231c445a4f619eba1fb27afc705081d3d7639b8e5a9eb71eac40389f11462111c7ad8aa1089a29f4215840903322e327adc4470c42203c4014f55888e29e405680ab089a3d467aa8a7c9247201c2dd89230f5e188440385bb0c2e043c7058a791c2a02b4055833f0f6626d44eb88db1ea20d5453a83c70756111c7aac42b09252ec63108bb09ea329e42dd8617021e03440458f510a6622d27a8c33f13e228c45ce802314fa0d5c53a83c70756113474c880f15413a4604580671c2703540cd492389ca2a043d989bd1346248c7094e0b900e38542dd86211c161ecc4de89a312fe3a447a88f550b763d6625c86511ea61eba7a8c621100e16ec70a8e0b0f6626f44d1897f1d2216ec7a84f5781d2174a7aac91b0f5d3a464f88a311eaa3a4430b4f558d1e2a4427286c10e6e3b9c5504e0b900e16ec3108e0b025e185c27e8bab123727c4518891a9ea7022c033835b06be066a705ce0b0f62189a7a8c08b13e228c47a7c7af1e9b16ec30b813506b60d7445a853300453cc62dd87ae9c631a443898da09c17201c2dd862113e228c47988e0b0c2204d47188a7506a63cfa718c5bb0c2204d454e89f1146238c43da89b7139627247618a7d171a3d2e1ad87ae9e9309241dc4f418e6a1c225f1c9f1146213f45f14ec98e6a1dca705cf31153a201c3108f411c162a443d985bb0c1e13f453c89b7136a272c4eb89c911b61a7476483c71e8629d27a2c4d50ba53b2634e810f14f227c451887cf08223d0c53a8ec3068229f41d58b9d088e101c76482c70252008a7a1c9f1146237243d74e0b94f23d040878f31153a201c2dd86210c1e3d0c5508f470f6a26d47a289d70e6a236c40487ff088e0eac1a48e0b14f93d1e033806b1d1a19a27a2c4e51c47388c4de4f43815a02ac39b87b3136e26e44e589bb1392276c3e78ea10fd93d0640385bb0c421842798c621100e16ec32a8a810f6626f44d189230c1e1394709c5911c261442764c08b146204e46bf80cf08113b1e40788031bd2111c2318ec6900f201c54c8f311d913cfe5c687ae9e7b08cc1c14f3b901a1d443ff4f3989de3cde2f986c11e672f444a545698ad225e2798cf311e653cd662587ea9e63206c7984f33900e2a647988f331c062a82799ce011d25201e4038f330f85380605780ad1c013cce40c8f3180ce01ac3334f2f8e263bb2796cccb13993cae0b88a6c9e5302bc05687111e4f1d243cc4f2584ca1b6a791c04b051938e63888e389e430d4c3d74f1f9d1a38c453c4f1d8e6a1fb278dc44707713c6640d8a949e2f268c4d04f1589de3c4e2c885109e230d543d74f0f973a0b22621c7b31886172a786c5a71c513c2e1ac87ae98bb16cc3074941928231741c04f0989de34d2783c73709de3c165b187ea9e0738941d54f01803a00842e24eff970624e277dc3ab17aa0ea242cc85901113bce3a588049ddb36ac3d94eeb89de17e2774c53b0a3d397e1e98ef29bd336dc7794d9d8eb61ffa403ca89015602a4033806b0cc6199c6f4880702de367272cceed1815380639a8e009c6f32043f54d9d900e17543108a6d1b3a2a6430c8a850b4e3ba471b8e59102e02bc0568a9109de17cc4a6896713be) (q (ReplayFast.packedGroup 6 0x276c39b89bb129225f42fb87a10d853ac63b98eb112f13f6614b849a9faf204c7eb4945928a2d9c5884f3f8a5e130a5b3ca4906b60ee468f81351412098c5b38f3e9faf2004401857d03d202724bfc5a7162525161ad83b904d62c5c1248d1f021e1ecc4de89b51346275c4bf894509de1b143d085f89fab149c2978079004610a40c684089fa71f3465a899c9fa309247e7c10f077d3f362078407036e2e6a7e5c7110e1124564e189149f931d6c58b4fc7903a204c58c8b1f0fd61fbc39b8447162e3f1613583b89f870d2422683ee9f8309c41e04fbf8b6a19543f18d851f7b191c17981b717be01e27ddc1e703d62fba7dbc4ef1f6e1eca7dcc7b71f6f38342fd4fb5939a258474787ce9f6711543f74fb19d662de27d7c5010ada15ec3cc4fad8cbe197403c4fab8d16157c2f94fa989060ee27d3c7b518821b127d2c395072207040844fa388ce3e8609583ba9f3f15442ca4d918d2236427cec81119bd3e6e37487c0935326a43d34f998a121a0a686c0451a19380e392874b1c06379a7cbc75908ea20027cac031006a17a27c9caff16063e362d08bbc9c07380c40887ff100219d433b8f8c9f230d0c1a08aea9f1f16cc30c85e69f1b11ac21e843f08fe02744f48d3300f21f7c7c5c54f0f35380e4088e029f1311ec33b88029f0f08cc7be8d5e9f0b298404e4f8383ce185a7c0c1b70c9d016602c828c9eff270c42a4f7d989e0dfa7bdc6c11ab21aba7bcc031038234ca710c7a71c4217ca7bbc031006a17aa7b4c6d5153a18f45468f69152a1c4c54e8f759dda2a627b9c46310113da65488f69154218847b8c7511c153da636a8a9d0c7a2a64546809f13da1ecc4db89b9139626ec4e4896113b61f3c3e586830d0e1fac3f781ad05ba1c4c38e8cff060e212603287451092263e4e1898e9a2f022408f885b132a21c2403cd1712891b5640386550c7a1b547b48a989edf0d0c1bf4de9901e37a27b6c5cb1ed7318c3594f69951a2a047b3c59f1ecb13546214f6388e60f027b0c40103353d6e79985f29db313542888e2d98ae172a4b2c80b0ffd18f640389650caa2a0454686d50c7a38b25d8c9cd0fa525964b28a950c421b5431e8bb09d2f20743cf4bb1953a2a34548869109de2ec4360897d1376276c3f58cb715412ec639a8be51542207474b49658c7a2a443108ed90e6e2ec44b24f5984921b1276cc6d50c7a2a442778ed915193b6e6c98aa09db32a74389863d15221a4476d86c09cc724844dd8e5f92c2302a5d8c81315412e8e20887d292cb1cd439b87ff154124ee31d87ae8c7b18844b28e5f100e1a744b2893b0f5a27c45188ba30c7618f476c8a7d17622a847318a951c9e35843f78a79088e3d4e13883b89db30b1c38687dd081924ee40389650caa2ec434e86d50c421ebc49d85330ca23a4476c87d70f8124ee5468a810b3e1a742f78a31011e140426a86d90b961d2449d4dc993e228c46e4496597621a7440386d50c42019c0358a9d0cd216d43d78f530d3a17bc046806913e228c404785010db21d243ad8a9512ca2a827a9c69d00d201ac29986511d22101476c8be90e6539863ad8ede92cb302c4af89651396259c4e489df0f9639843f54e238e26388a49ec9bb12793d3620287ae9c4713542e58b6f96de24f25d8ca8d0dc62a545d88a9d0e2601a403587330d3a201c046806713e228c42c886690b6a388c39a8f478ee63bfe75f899c97632a3437186d5100e1954540859f09aa172c49dc93b1396257c5d84e5f901636725d8cc0b152925ce63186ae916b1f2c43dcb6d0d6120e64dd89708dab201c310808b13e228c454285bb116a2a6441c8f470c3a1b5430b887b0f5e3d346bf487b8c42201c54285bb107222d454c86d50c2e1eac347810f1e8e18745368655150227c45188b8d026a031c5468a791b8a3d6c43d8bf7044a25cc53a834101d20f141d58eff0ba525ce41c843b072d21ee4b989a3127e174c07483e714e91b56518808f0daa12f434e85028dab20e44038a850b76188404689f11462023c3d786d50ca23a442008405173a2ec427e870f171e1c943b446d58c42201c54285bb107222d454c87af1cbe29e47a380ad01560234045806913e228c404784b90a062e7436a8a7d10f6388c3ee87d71b3a11f424c487b952a1644518808f0972140c27287350eb62a845468b791b8a275443d851090f326ec43c4e5f9ea6397c48d4f47916a2a6463588389cf73d844ee4e5f8972194270ac23317f520e641c88b515322a14033806b0c3219a241cce5f116a2a6403480671072385473d84451e8e3d3c5504f559026200a7a7c8130f853d1e05680ab011a022c3f48f4388fa124a73dc8070c422a142dd860f015a02ac4f88a31173a12e432883fb0802124a70ac8071cbe188454285bb0c2238544f88a311cf604a479f4ceb903a33aa73dc5bb1cf6184241cc8071c2a22d454c8621150a16ec3088e5f011628c476581391afe033c41c8aa10f5e194437f8edf90261ffa41cc5bb0c22033c53c8839088e113476f8a7c907316ec3078a7910723c3e40e87c29dbf103c3d787050ca120e654e84e51dbe1fb43e2883915193b7e54a85bb0e6e3d7454884fd1e853abe3d285cc9cbf2a7454288b51532201c2dd862100ce01ac334861917de397c3074e678d22399a72fc6190f86207454a87c51d0629b427281350b76) (ReplayFast.packedGroup 6 0xc4083410980620422085c03102150cf6056833c809f010402741ff815607fa5f3c04717cd04e602181388277010c09d413f808604fa09ec043027909d602282748283010c0a0410d80620432123c033048d09e6022827884ef011413b44e1806a138226ec03509b9138e01a84e2848b00cc122424180660902121c03304853f1e0558fc69b1300d46c449b986b63f124d0c81b1341035e27f86e080bb26e406b805d1979268621589450939035e06b89b892fb07f424e40d781ae01747cd49718afa15bc3ce45718f2e15c43cf40d7962e2c6402e8b1520161a4406b8463163e1cdc22387ed13b627744dd89a312e225f44d086af1a6e14243b9504f888e1fb281fc2491841017602e89b996361ecc4dc89bb13b640fa826c5310d3a1d74383503f81ae118c6738b1e929316742f9405d81ae118c58f881d1632206458e903f0dce2924540845f08c202742238b150e26164482389bb1292017475987ec80bb1cd402e84e50ae613fc2bc869d16221c3c3838403057e1ccc2f985570b4e1934589503f81ae40fc58d846320972c7c824c4471a75411e4ed87eea08b14c42bf50438b76183a81fcb1701ae118c58f8447103a206458c8b1d0e6e1fb44ee89a3134240fc58a5041878a2efa81fc7370e26378281ec7eb1a0f341c3454edd9dba1eda81dc1bf0cc540e637e864e91a726ec46950378366125a81acfd51b193f864cb87449d9b06e42044cf383ca10224e4c5a7162125163f08cf30fc52346393872900f1215e5bf87e090970afc20340d781ae2c6c7668857128a2bb453f8a07148e2a0450487b3136e26e44e589bb139223444b089db1fc22c6419d849509361044212842b0852109c0f78ad9163a01e41a083c710960dfc3e6853705b63ecc7f387ed1a0240aa7bfcf7f011140c629387069d9b2c7c06b8b1b128a2bb47668ad9078e1ed44dc89bb12c2215c81887111fc22c6419d849b03de1d2c81a879aa063035c58d894515da3b3456c83c70f6a26e44dd8961137a268c4d088572062337c58c50318b22377c770c31f16ce126a766c0d71636215c2128495092e0cec0f78b19171b164477087b291b71e642c0868290af035c58d8fe11632205458f87b3137226ec4ed87eb128a2bb406b8b1b1fc22c6440a8b1f10362c743d989b71396272419d8735171a2b6442581ef1d99212e3d989b7139627247f389b513ae236c1a083c71faa26e44dd89db1f66258453f8a07148e34040448857138a212c3e59031162940d62c0868ca067146428d84a109b140c638e871f00c93f9e20f87ce9fab0c1c18283a8971b0cec5248a81141210941aa885f0f961c446538fe716f60afc16382c503f602747ea8707171a03241c9502f8d3a1b82816c0e5083e0e02815c453172940a618f8ffe90a301944ad8850a04f169c2f950258f421aba810c4ef203f1b0480dc7a10be53f8606b8e5316353f7e313861092f31e5c2a8879c81af035c4bc87c09a5b164480f4b9d9342268c4b14b8183be126a4bcca091502035c8128b1d1a5a2c4437386e9162a2c5c58c84ef17022c7c69b897b12f2272c4eb89c913363f825c0c4ef0d2228245409025163a1c4c4008735170127564bc89d71336378206bc813103a2c7c58c859101ae1fac4d2c9a513a9035e4098b1f1a5a2c4440e8b19128a2bb413d8a4914121cd439f87370e7a2c5c373869d0db21b6c272824904d209947ef8ad91fc62aac5ce80d69fc70d0408c83c5075a38942fd4b9d90322c745408a09082210a45cd83f90f5e16742f989218f9e215665a894681af1a7440e8b190b22292453f8a07148e2a0450480d70286139434e84fb0972027438381c903f61c44044849310aa0c7c4e1877b1086267c02689bb1242146206bcb9d0046102406b87ae9fbf10941aa83930f5e12ec7f14d2da0423f7c5408a091a5a40848128b1d162a164480d502588561f843f18495092e0bb42ab81bf00f13f4e7e98772a04334b4409881d10322c7c58c90211639407680e8778a043164481050238e262c52810cb150e26407e3b9901d9976266a80dc7131e8d34b65408a090e6a34b480d8b190dd20cec3cb84950f3a10a4213855100f1406e39a8801163e1cdc65e8b169a5b1cd45248a091026207458f8b190e6e2c5c373869d0db21b6c27e8265173a34b2763cec70759406625586c0a02f1a4458a5015908a2096412800ea0270c945c8c06517222322653cca7080d24464d98910a0230bec17c83a8a01f1044203500d8822036c1c0500b8e221c4c58e900988561f82803c9bb129217da802c0cd0f5d400e27285faa003084c1224fff83de124a7f1cb9d1fc6008a7fec4e50db13fee3888ff29ff3089412482a29fef30747044ff598261f327f9c9cb13921f327f8c2e3080d3fbe3ad88089fdb1cd4404405d8e6a01727f5c2570d321b0a69cc7390e76022469c84589fd30b1c2034fe788123f1c2494fe586aa101a7f1c0c908113f8639b87130eea1f3418f8fdd882212527ebc66d10113f1e0ec81b303fd2d9e0f7868a928b2d9c588835b1a3e251458d8a8114920ee41338fd7163e09ac58b8249021e3f1c7ee8fdf9f362c627eec35b1a3e043c1dc824904d62c5c4a28b1b150229241338fd7163e2d9c5888fc7162a348c4bd89cb13921f0458a835b07720a5c24a841108562c747edc7130f993f1e40e8fc71632))))) (q (q (q (ReplayFast.packedGroup 6 0x113c3d990c1936e26fc62a890d126a3b542e6862d0c561a4c34a8683016a15745b950bd87a22b6456e85a10f663a4c4db89b5137e31544868c25188a3b5431687ef0302113c85e50b78f6e26dc4da89bf18aa32ac4868c25188a3b543f787eb08a2113c85e8343185e42dc5648ac314de28dc5628ac70b4e17cc31585f7126a159c2e585cd094602cc85fc69516e542f656c8a3b14e62b7456d85a10be61734343862d0bee159c0d580b5028a2dc443280eca16f1edc4da8c450fde113c22887eb137e3b5461289b7121a0d0c85b8a5315162c8c59785a70be624d431585670d0612bc29c90bb96e242e6495851ea16f1edc4db8cab068626fc76a823306fe104485ac3a7092d42ce2d385f6a1631edc857d0af07960f4456a50af957a0f1c55f50ad87c618b2855c349075142a615c870aa14f17a42598612a14b19d433b801aa1470b1c7e650a1943e297c54b8b4d156e1a1c34181f503e6427e2c785891729427608284390725426e08c85faa133426455f83d5154d42661e683cb1545425e1ea804b05214256047808b0cfd424e0ef81fea12309bc370508f95f22c2c6b08b54a11b0b1c4688708a11723443835089813615d4843c70f13860b22842c5790aea130a841c0470086184a840caa91ac22a9a83fc56f0b3141f60f2819aa0f7025c33f50798b22012c28c4ea396862b4c5a58ea315f941de33c857d0cfe025c0f487690d9e184a83ac57d0ed241ce04b8680a0e300cc01883948cfb1a941ab87ae8cf319f404c8678a0df02540488680a0db1e0c3c48706a0d716dc35187aea0d307a409d506783d20502832c69f0db1418e1c9839906ae0902028c0a900a141860288178a0bf288454c8078a0bb04042f381c70b72068282dc01100260d9282ccaaf02322bc282bc021043e14d438750558d461a940115053a0a2199c2f150518bd2070c2f1500186b216e43d74a318c42194c5184c7d826a0eea534c33d05da0b843844a65896a136c51c4a2f803a0d645174a619d861f2c3898ade94bb1bc436d4a59882e1c4c51a8d2b0f9929561b28043008a0efa528c64f1472293603a819a949300cc0188398948b011c02286e0948324d43628a3d8be20eb251cc70713861cca51ac23317f928c631b8657138601e2517c0fd13d30e541c982ef048127960e68f7e93af16d4299852b0c6e272e26e85e2938b14cc26149c38e0e0b9c38749bb8e121c1c3d78533043e0d7c4b349b384622fd2011ca1d004526b650689ac935728244d549a9940226a24d3ca25134d268e51089a2932b28a44ca498793fa261a4b5c9f512d525a650c896892cf28544b3495b93f2256a4abca0512ad254e50889529363117463e409d93e202724a8c9f112a125364f7894c808300bc020403793ce00da483c025120d26be019900080a300bc028404f805e013a026c0a10072013204ec9e90139006e00d809c8033006404e4017802e0272011ca5d004526b652680229357292401149a99482008a4d3ca650045268e5308022932b29a40114987947a008a4b5ca35004525a652c802292cf2954011495b9472008a4abca450045254e528802292a328c4011494d945e008a049c093004502460488022808f011c0114045808a008a020c041004500de01b8022920f27940114095812a008a021c043004501964838064801f241c007408992b60222418c95b106122564ad889490e7256c439484f932a213a419c995106520b64ca882c925f265449748979366225a414c9b31051228e4d988a290df26cc43748679366219a423c9b3108d1a6e4e2869a926f27144c3492b938a24aa45ec9c5117921964e28864911b270c44649019386240245dc9c3117522964e188a490d7270c435489d93762272430c9bb10c124d64e589a89117272c445488993962222486c9cb12a523c64e588f09137275c44d485b93ae216a062c9d7018924264eb895090bb242442e41b1921206c247bc90911ed21fe484887e9217259c4ab48c592ce2532258c9a309610b7e4d182de841f268c10747a793621e9a44fc9af0f4d22764d587a69137269c3d34899935a1e9a34dc9690d35225e4b5869a8b6324dc2d8488d926a16c2258c90d0961222e48584b085bf231416f420f913a083a444c899041d218644d820e90bb227c107485b912e083a0ebc88d03ad06c644581b090a722240d840c590c20312044c85d0111213e42d808880cb214c032484d909a0192419c84f00c9003e419800e906320c4007482d905a003a414c829001d2fb63528bec9a731cdc69c48b58e2622d27bdc6911ef52f5601d8bd496eb00f45ba4945815625127d7c0471f5d33de40d8cf69f4f1a447d34d8786ba361a6c5c80b1b153f061ae8fc099a70d54669487d878e21f2090c03b02410c9e052832697d31a745f44329814a0ca20fbc0a303ed03be01480ee81e300a40784325814a0c9211bc02b046d049601d8124823f00ec08f425d807a097212dc03d04b5098601e826089ef00fc27b44d9805a13625f5c6a117d50136013804c81db00a4076500185c64002805c8192011301e40c8c069f3f02bc7cf4e838c3a3a0a6a5c0471a9537de3738df69adb00d46b64d7f808635fa2ccc0af0b31140602385008a0b011c2824507808e141a281c0470a05137e01a84de80a30104028459b815e166a2cac0af0b29165e0578596820f) (ReplayFast.packedGroup 6 0x26dc49a8fc90ffd358e6b18b29158a282c5418a4b16422b6c1e882330b42434a6b1c59f1ac63d945724d638b3e358c86bca0f149e2a1c5638b3504660f44869c7b721d226da6b1c3430b3e358c56790d31136227c4ae89b5118a242c34387b71b5a17dc31683c704bd434e6b190d70ffd358e2cf8d6321a53cee79d8b151682284c5298adf16462cbc4b283430b3e43ac62a890d126a17342e5862b095e038c29d91030be630944ae86830aba436a881c5cb0a76173407184af14a6284c2b190daa1d7167c1a1894712be17cc34190eb113624e428450eb8d06157c5298a13095a142449c89090c5a18ac0c1853921b7436c34c90e2a1b71d6c59d45098a12172a79dc44721b62b0c5898b1115b22c742d3834312ca3f2444d893512ba23742348aed07860ea41298b171e76439e6058b189f931a447e450dba1ce2cac5908adb12ca16841a18bbd1272226c34890daa1cf111c2cf90eb141e293c5438ac715ba2cdc119834312ca43b444d87a71272233c2e58469099e2bc41e190e7049623941d450ed8d221d6c59850eb8b3e43ac573896521da440c49a83491dce2b52881ca3b13f6167c4a3895f0be61a0c2af8bbd127231d4484862d0c56060c25485392206227a876c6910eb62b82875c59f0f620d0c8698ad112ca435c44f8c752179435e348875b159542f62cf8bbc9f273e4c87590d70fde276c49e8ce121da444488985a7177a2b0c85e8b1aa2272ca485e8ac4a2232cfc85e8ac8a21f0d0c49a50ed958e2cd485ed0bd0f6d43ae8758b1f162a2b0c5038a4716262c4456c87ef0466169c1a189db13b220e448c889d121a1a4c34a862d0c56060c414892d220e17ca875d0eb16462cb459087ef216f168485b50eb8b3e43ac59c90ed165d43ae2cf90eb16861fbc886c9db13be24f448c910b9daa44262e58f990be543ae2cf90eb15d243b685b87eea1d71ec487587ef21a62b4a875c59f216f43dc4ed503ba16e200c81d8f93961e2c1458090eb18aa3e4a875caff1606168453d8a43128e257c4ec85f30bee1a0c34387ef0fd6157c0e68307109e221c778862d12aa24f47c94ef1839a02ec0d281848beb05fc0c0894712be1a0c34385390aba07dc12f888f0bea24a4778503ba0762ba456c8adf15ba168487690eaa2070d3c87150eb95b22b6c2d08a731476440a81dc34321d62c7c58a8ac316222c741198b130b4e291c53f8a07207633d448689350d261a54316862b0302060c4128829125a441c2f988c513be1fbc3f5844f0aca2dc2883c5630a3e134c29e86b6a1df1f7c3f1843f16fd40ee58985a714122a044a389d90be617dc6b084e5021e40ec57650eba1d62b245298a8b16862c8c59785a721de315448685cb1be218b431580e901c6060488388c5184a277c4ae87ef089e4342883c5f30bee158c284868312ba31143f78d61220b113c68b50ef8b4e2a2c52988b1128e257c4ec85f70d0e1fbc6b0810f03de07342278af321a2126c1e7814b077e0c7c124828ea1d743ac2d090ef15a643b45628a3714de1684881c94712be27642fb86870fde073422790d10286188c3e1510186ba09da87fcd6121fb24d44ec50ef8f62434c877503b87761eac3d6835d06be295487d8c830fc640ec24b50fb97be130c2aa85530fbd43c638887dea1cf0d0c1c190e71edd434e2d090f1128e257c2f985f70d061a1c00081cd21a60f0c1e7825f21f318b44aa90f7927a2ef212fc1cd02fe060c0fb825f023d434e053803f0466168487b86930d2a2ef449c894312122364316862b1ede05fc0c1853921a543de05382330b420d0c44e889f0f4e255463a88d90c5a18ac6f88f6f02fe14e4074841321eb07dc879c833112543c62d090ec925f07dc28f892f112543be11985a1141a2cb45958a851506292c876895f13b21fbc228844f21a20f3c86550ed98aa2ef2875cb210b3e1f0426a90eb128e257c2f984ef16621b8c6058b32a1d731542e550e986863154655893507063dbc349869521cf03ac0718413104236bc872c4d70b95438e28f90e1905224b286fc9b721bb1a4449a4d6386860f4411987b71ac6310c4db89b5137e135c2678c55195624d46128ed51be20dfc34a85f30d0603ac0718413007e029c5c450b7900642da86dc75b164942de85b90d6a17f1a4c85f50d9946629ac8688aaea1af2d545a18a2714ce2a7c5698b0f165a2c7c59c8ae90466169c3d983d1068626dc6218c551956243449a84d7099e17341bf862d0d2a02d40d390d388262e2285bd0b71636287c5108a99159e297c54b8b3f166a2c2c5a98b2915ca16841a190d313b627644ef893d113a243476a85cd0d261a543168687016a069c07488210302435644781f6a1a70d0c2d082330fde1fac228844f21960f3c868896112be24f448c889d121a17342f986930d2a18b405a856716e543462d086830d0e33fc427889303ee06940d590cf8c5a173449e8954a1971fbc865896112be234c866c90d215a3dba865c7ef089e11441a186830d0e33fc0f78b71092e24ac2088c831ede14dc46789091136432631590c78d26147a85bd0b715fe290c53d8b03160216843d98e93136e26d44df8c55121a30946228ed50b9a18b431585f70fde1a0c34381ab016a07440c2855d060e43161438b70a16f42dc85e8ac915862af45628ac70686169c68c90c3946e27dc53787ef08a2)) (q (ReplayFast.packedGroup 6 0xf8c3f087110c5a1e8435846bf8d7e2c7459b8b5322ce1fbc8658d0ea2cf16844ed893d1b46343e1f08ab88d7f343c35f51258e6e2de288ecc4f07051afe1a186bf16262cd43e1861d155e2cbc86dc3cf1a9f03a411984d51a9d1afe3f7844f08a21afc58d8a5f152e168486590d112c224f42e590d989aa2cfa73bc6130c2213f427c867f012e09da35fc7ef089e11441a186bf0b4239dc88e90cb8b420d0c1e780e91b4624e44a1890911b218b41f183809cef08cc3e1861d18c2436487b896098c30f3c3b7c0e918c2368a35fca811412281c53f8a470f86187455583cf00962c543f784470fd608cc86587a10ede258434381ef0936125c18f841105221afc7b7476f846620e441386b30d620a44269876f21b5343e4ef8ed513b224344ed893d068639dc58d8a1f14be2cd42d0889d1b4618b4315817f0306060459f84af0d2a20940078891126207dc34485391a1d39de73b8b13224a2cba8afc5a30b4a2082892c9db127a44943d08da307c22aba892c23313b6448e41c8bf69cef276c49e8e77162a16846d1911d8f8618745584e7793b624f473b83cf0f8618747c68aaa9cef08cc4ed88d31ede104473b89db11a63dbc209841506860e0c61689df1daa27643d086950d261f0c30e90d3224603a488e5123a1a6291c55580dd10521a0c2c5884ca23b28cc8744e7793b620e473b86b0a1b7234c4138f6f082a104c89250c386862b0c56390db159e346456485a12185436e5638ac30b4228dc4fb8a6f0686436c49c8909188a226c316862b0fde1fac0c18181095e113c2b2885915921a5441450db8f8618742e680e915452a265449122a19b16bc4144a89a1b617d488e915f151208cc1e883430f6a26dc655837f137e3b5467689b5188a26f464485b30fde35842238451089e0f8c8668b3722d6459a8b6c6b316e2150c5c9516b87a20d0c1bf84110c362ae484b831f074e12628b3c90d1cd21e8431650cd84660f44655837f08220e0c2d985ef22ce186c86990cd0096425c06e828d063e00f424c81ef1a02057442c886f024945a632f8b7ea2cf32ac1c180db19ea17a42628e770d6d459667a82330d22357c39b86b30a86434c8b1c72300ca26328b0c4a109ed457e8af8cb116a5457e658912ea2bb2a3c52b8b94a1b7436c5ab4e6999ea32ac3598e690705456e2d9861b22b304bc30851578b5a24d28aac1f70d19454e128824d16e545462c0879aa29f186c2f1514d9ca62d3a8a5c58b0d0545260f78498a28f04bc1dd5145882608bc1bf51438b5e16b40c08b72a21b167c8864cfb99f6172a5d2cba51369450676a8682a27f1cdc89ecd13181544ee0e28662a27330743f54e4d984a393289bc3c3177544d622683aaa25b24d4890c9d90fd5446e2bd8500912f382457b46bb87a21fbc22784510fd61e843db89b5137e309476a85f30bee434c01f84ad0d76159c87588590452225a6fec9351939358e2b685948beb19e41ef8d630bea2a265a08a1514232a3481d45f58cf20f7c6b185f514222cdc5738b5316562b445ab85a7189608cc6fe4a11942228348964a11a2422a2488d8a10a26711442278b94a2370d0c2d3889b136a446c3d98acea2631eac1dd511b8686169c44d89b5225e312e1e887b69513436c6258a1194222a2481d4c4b9896446a6fec9b7136a26fc655890d184a311476a85f30bee43ac3f74c4ba25e0f443db8c4b1bf944be5108a99207537f63f7844704661e841a1913119562434897903b015602b454c849907a237f2897c7ef14420f443db89b5225e26fa898c7ef08a21fac34887a1128e257c2f990d30ace3f82897cc251daa17cc87585f68beb17d45068b2b225b2a1481d512b828a1a1a892c28d224a0a422fac5f522532844544903b166d449e077882d10d1449617c911997220c9a88ac6e30f81441e1a490fc8beb169c3d885f5088e441c5738ad116ae0d0c1199118a20f448422385a70686445488d90db0466111c3d891070fdd17d62fa912395ce448653a89fd2075447e0c18b888beb17d488ecad1223727e488bca71207517d61a185a70f6208cc2fa911716ae44663f789db220e227288bc3430b4e445c88ac93513b2445288bc2330f62441c88ac7ef21b5441e34a86930b4e276c4ec8839123224342f985f70c5a18ac01f8001030643868709106a227187c3e150cd94da27d481d45f58686169c866889b113e24d44ae88cf118a242c2fb82330686169c316862b0d0e0f8c1c28f6f028a0f0c2fa510390ce2132875c1d521a600fc22787eb0ace213c449862d0d0e05fc88150cd8466169c34890eb16921f0c3e0861f0dc62ae45a78591079e012c7708cab21993b86458895f1dc20a42888c31f03de126a875c6950d2608cc1a185a70b8e43ac655890d0c5a05fc0c183e3070a3dbc01483cf0f8603bc30f886314662082885c5910a31440e1f181f7079e3dba875c6910b4e251c4af89d90be617dc0ea90d30d06157c7f090db94522a8481d4fe1807e113c3f5808918163f82869c0a701461a2a81dd0ef0cbe19747e4cb7f1f27320c3f04d63a076111c7c98d6315fe2c145818b0d0b423f247b28b0a9f932c0457f89650eb638745834f3b9512006c00b801912a5358e79d8d63162a2cfc5648adf16460f442cf87b7136e26d44df8c55184a442a6b1cd6315862c4c5888ad91636169c1a183d10f6e) (q (ReplayFast.packedGroup 6 0x46760fb8686a0bf2a5c54c8a21143e0d0c35f8d0f1ede0e0c6d7841101d214dc55b8497092a07f482f82ed1741466e8c985c90fdd46661568708a32f13542e587a117ed465617e83050511172659f8a9714be2a645108a1f0686276c4ec883911a6430c2e48382a32700ac1198229045e2cfc3db89b7136a26fc6558c451daa1afc5458a53192e11442279177230b1edc4db8c5523091ad625389348b931e842e486b50e222e828c2cf7f10b236bc265917b105143a66558cf5068608cc8b390e8a2f716940718e3a8997168c26585caa2f3223c7bf917799fe1a0a74cd17920c245dc31e8e990fbe1fbc388918b13b608cc41c918ca2ef0d0c830917b079e45dc8ca918b232625b44ba8c25188a31d476a87ef08a2113c8c2859f199e17cc869889b007e159c256869516e220948c8c4d501c6173a8c2d185232146563f087df087a20ec8c08a150b3e135470e85cb232a31547678a1ca2ef08cc8c59176a32346045bf4e8394f229b47418a84a2f70f0c1e791910fd6276c4ee883911a6246478b917b0fc610448cb838501b6466405480ab14f229b40b78e83021e45bc54251998e22464c50a8cf71bc22cf28cbc3cf04660de449e8df122fd45ee3f589db10720f3c8c8917b232644348bf51938e2246328bdc63d230a08cc8bd51918fc21f7c21e863d10760044009801513ea0f844d69187a21a1faa8bcd06122f241848c8918b230e18f474c87e30fde10444ed88d31edd461e83091910e22461c3f184111ede23545e0918ca30f41848c891930fde111c3ee91870b3e125c24a81ef05da1a1c41d895f004a279c4f790c2a30f1fbc22387c1230e1f0a8a2c415082645128caccf7222a28628c9c711230a0d0c4ed89d913be20e44698ed5185a1ac43d090d321d2279c5bf519186861f843ef8411087a18f47b7883b11aa233c46b8c89184a311476a87ef1ac2111c500868703de126c18f828904920efc0878a1522de460a8c7c69d0e11463626a86b6a2f308cc8bc918b942a2a348c28b7ea3071f843ef9183087a235c41d8c75141a1f0c30e89f5231303a47a25187a30a1f7424b849505da1e3419e883b012e283430e81fea30b196c5ff51838fc21f7c208843d0c7a0e0441d80e9230328341f089f4a2ff2ac41f08b22a2fb072c343517b942a2dfa8bcc7df0c7a45de3f087df087a285441d5175a1a645ce87a868686431dd43b98321213d45c635282bd0e1145be2cf85f6a2db167c44e506193f229c454446bf86861054075838082a3001c0a886bf20c22d5a28ac735212e012c17e828d16e209245c986e109a6162c2728514a2d7077c24c51658036005c022514596e202245c989970e8a1c542c7877b063e452434451179a4a0a32830cb1d15a241845a050f9850e22f415983f1016a061a863c58b2183012c28d506196a616d41e887b7136a31146b08afb0fd61cd43f78447136e32ac86b89bf1daa288c1ef9061082210548b28b490d3a1ebc1ae835f134e14cc4e1870f0592395618484948d7f1afc72a50b78e2a163c3b94a1184661a446af874322d91afe35f8a1107a244ba508c6bf0caa1f8c208912f20c216d432a8f77142141861198fc9981e3dba7dfc711098a1ada770c2330d6d1afe32a85b51eee445a0a8c0070d7e2d5c5a08b1d15a205441e79113157105465688b1d04660d0c0a887ef1ac2111c57d91131572012c770838311aa235c6448ced051a3f440ad4ee1963a32c459591131572012c3e087ef08a2111c1198a231536298c06e8fbf08223dbc46a8cab191235bc770828d1baa33fc2c89153169e1b8c5a44fbf892e12540f7831f052222dc7deced50d0d05465688b1d04660d0c4ed89df104e234c76a8f6f0706104434380db15a22a740f781511572187c830415183de054424e831f05211afe1ef86bf154217d458f46bf8d7e39527c0c7e30fbe3ef43254e5594122a04544d0ef0cb2196c7e446bf86860f7c2fa8cb10caa1f8c2088e551b0a3a640bd87ef0d7e0fba2fac6550fc61f7c17985b51eee3efc2fa81c100f22f7c32780c920f917d617985b50caa3ddc2f5855509ba01e425a8f80800f17d4544800715d22b644fd8a3b14e62b7485b8ae515be16843d989b7136a2434622862d0fde060422783e9218142de56c8add15be16845398a3b216e173449c8c55121231144af862d0c561fbc3f586830302159422783e90a7220d444d8931218d42de2d09145216e1fbc1f490f8a28b16845398a3b13f645143f787eb08a2113c3e1861d154a037c26a85cb1272242444d862b0d261a542b28b72a28b16844ed89d913be24f444e890d1daa172c34986950c5a18ac34184d70306157487149e18d2e1a645b946bf91ee2782003ca890bea001c5138a67153e2b4c58f8b390b421afc5aa83d10f6e26dc5a190c3846643a235fcb1f15a62a7c5338a2707c22aec1e785a106861dbc6d18229045e24e462a89091136257c316862b0d0605fc0c184af0a722e22003ca890bea430c00386bea1af0f44687c3432289001e86183d11a1e1edc4db89b5137e311476a8007165e0f443db89b7195633d43d883430466435c8b3c38301031e842e486b2800f1fbc227845121a6243462a85a12196434431585cb0b9a1a1c00380810a7603ac4974d0fa1860f445898b1d0f6e26dc4da8cf51956243462287ef162a0f441198f6f0822) (ReplayFast.packedGroup 6 0x234c6048f6f070203740c383f1059f081416782b2a3ef13ac2c291f50fd6276c4698be312320e0428c81470bf547d639e8741159a1b8c56551df8c36477a8f9c56723db17ec2f980bf023d479665a8ec29c1f04940038e0f23ca47b41e791d7089e114422387c907be1f0c30f8a6b23c547c61c291eb01dd47b670783cf23d947be5b687cca3db29fc8eb844f08a2111c3e483df23c547ae05985ab0bed47a65c9917716e1479e09783bb0f5628c28f2c00707be049470783d1079e2a5c52f844f08a2111c3e491e39d86271c4e88c451daa46b28f0c1f70b0a1a2a8efc12f077631641df835d06be178c25980449c1f474422684471c1e028c05080a514fe29dc8898a6b21a6258443c882702ba3f441474e0f888e18a48ea8879104e383c8e7803b007200f40ae81ef09360c7c14751cf882e0d0c4698381205a3dbc1148d0f1d86271c4e88c09188a3b548e751cd84520aca707c8d3082e0d0c1c086291d86274476a91d71c1e47328eec6190c3e2ab28e6cec313a23b544e38c451812113c2289177082e234c7b7822906860e0468791cca3b700a4013800502b5052e0a58290a3b315142ca51d7948e444c51951d5939a3b0a8e8cec3139a33848e887b7152d474676189cd11a6274476a89c7188a302467091d0a3a704bc0ba51d1882e0d0c1c08e0f0f6e105c7b7822906860e04687862914be473e22784510686105c8bb91cda1f22dc28e5c8d719da056a106c44f08a208327dcc03f00763ee452f51c98b5602ec2fb420d8f6e26dc6558d0f172608328bec009001a16c2106c9db12c222441068b7088b7303c86b420d99fe4552092c6290686001c20b8125144e299c54f8ad31d8627344e389d1127a24646048ed5238e0f0c1e883cf16aa2aec1f08b2d0b3e37ec6f885c9113a129c075845b07de0fb41068829110a45f40c3445b88b63eae0e7868688b737c407585c90b3e0d0c22d830107e2061c442888110de223c08f81f70bf21424346445b88b6241444a808903ee3eaa8e3cec3139a3384469893d153e299c5138343082e1edc7b786bf1a1e0e045aa822901c603a455d83e1165a167c6fd889d094e20842688dae824b001c09291c59d86470e64989c6a38303ac1c251bb8b7618748ac4ba9845246a22e4c5a51751049600381250b9144262b385f296c72d8c4594125889e11342288629082e3b0c4e689c713a224f443c88d3123230246228ed52376442451b89f714de1ec41a191771efe2dc442c88e7050e21bc1ed80e91b460e142e98df10b4a46a4092820507e2061c0fa868d0a1e055a884ca3713ee29bc227845106863dbc35f838101c603a46229109045a08d40a851bf8e3e1c745c451bba3760f3c76189d11daa273448c893d107244241199196a21345fc2cf9108a37b14242f951bb9d86274476a89c7188a273448c88d3127a113c2288343082e30b47b786bf1a1e0e0411480e301d246ec2cf85f721a600ec0a851bba3760f845258a8302a146ee5358a3302a117262e48acf23733cb476151b785660fc22e4c44f08a2111c3e483df1d86271c4e88c451daa17241e883cf236b297c54b91ad8d0e1fac34181ef0ac2125c24d8f7f05d6223c22281a303ed172676189d11daa271c62289cd19c2234c49e844f08a20d0c20b8f6f0d7e343c61683810452038c3db8a5f152e05468bb91ac800f001c0a885c8a367427c34151b195c61cdc57051af89aa145a888c69117ed17262e48ae689973dfc5b884cb235238ea265c0e701be36bc26588249d331a5434988248b9329d44fe8a8882a305442e48ad116ae3a6455c90c3222146a62d185a5104944460748343079e46a41c088d719da233c62288d519121fbc22383cf009627ac8888290a353430c1e780e906860e0c46b8ced119e311446a8c89082246a43f751ad9efe216441484cb1b5d46ae0f7831f093946a6223844d15f6125424b831f03de0a247e88158a34f1b6c8a2c21905913a665688e9907860f445a9914502862a6c531834307c2469c595859f168208cc1c280e32352251c4ec85f30bee13ac3f7910588a244128d4ccf518aa465a8a2cad11d320f445a983770822288c54d8a6306860f84595859f168213542e78939127e31546128c4511363c5c4af85f30bee1fbc3f5869109d60754223844f22893a665688e99218708cc5a04e999d32430c7b74e999d322d4c8d3c8d718ea233c6228c2502862a6c53183e11656167c3f785f31ac217dc3f58451089e2d042b39190a1872b4474c90c316a5467e4ec87eea18710441f08b2b218644343f750c387c22cac2cf8a231536298c223844d092a125c57d831f0f8605941df8b410492430c45882889d332a6c3db89b71956298c0a186bf137e3b544da8c45233d17260a880070b923a628d2c59f1659464e4a08df0a0c3226c4b686b09d332a845148a888b9341842e48e9907a2464a8d1c5bb234209c430b866b22c9468613884ff22c9464e54c8a211511464642c886f2322047a874c4d50b9d172674c834320c2464c2e487b7136e26f44da89bf195632246228ed50d7e0e0c07490e91516294c8cfcc97233711442279179a2f24672874c343195630b482f90e9007200f4146505f8142029414845c9a336111c228844f153228848c985c90fd6417c39e8cf71699417e8c98b3f152e297c7bf905f11aa235c5e08c75232d)))) (q (q (ReplayFast.packedGroup 6 0xfc222dc7ef089e11441e882df08b6312c4db89bf19563b5461791790d0e1a0c53181f71036224452d858f172534266848c4a88b70f443db8bd70d7d0b7e1e8845a824b2ae440d8ab4800f04940038ae905be2b6455e8e51234e276c4ec89df1c7e3b54900521588321f3416883eca41b11442278b70a40332d453989fb0f9e1f2c20c841b240232c456d86870d0607cc2a08b9314e628ec3e08c0b0b0a2b8c5b886e315be2b8434884ef04a21b12900d1131549469e092800715d2469c72851cf99fe159c28c51a794e628ec4fd8abd239e2a948d389cd13a220e476a87ef0fd611442278adf22ee1a1c3418b71011207d42c58c0b132e2e4c3a291e38e3e26ca89ac3492269473e16f911315b139460928e5113b633843d98ae49ca30494572800715d229cc51d89fb157a39441ea87b7238726dc4df8ce1196a46b676a8fb5217f1fbc22784510f9e1f2c3419177083215045ca4e5195ca3cb45728a73147627ec3e787cb0832106c3f78451089e39448e34c2184a63082257c9cd138e2424316862b03060fa42b290bf11390f6620c87ce85bf2af416f89db13b220e449e8cb50f9e1f2c20c841b24190b7e55e84af07b246b44e689cf13a23b543f79177127a29cc51d89fb088e11442278b7123c61a1c20c8adf03de054c118871f0936173418f91a9055e0b7a8d6d1c315ca469e8d387ee87b3470c57284af14e627ec55283d915aa46b44ed89d913be24f448c8cb51daa1f3c3e5841908360f8456d859f1bf617dc3438543023a43d28d6c4af23860f646b08ad487b32b9453989fb073646b43f789d9196a1f3c3e5841908360f648e78b9311d146b63e483df088e114422791a7138e27446228ed52359470e2578abd07aa34ec796844f08a229cc51d89fb0f9e1f2c20c841b199625844ed91c6895f12bc572920123862af42578ae524021f3c3e5841908361fbc4ed8839127a48364fd8a73147646d456f520994ea005c00d8019130d480655e87c907be111c228844f234e27344e389d1107224f46228ed5235a478c56f8231232d478e34381f5147629cc8bb8b7113f6475e8a58b92a35b29cc51d91aca34f113c228844714e628ec4fd83df0f9e1f2c208841908361c4424b849503de473c5c98b710d0e257462287eb11661cd439e8ae115c61b8c34e870906720ccc8d351cf8e3a2b7a257c7b7136e26d44df8cb5188a3b543e787cb22ee106420d84af0fdd471e8bb8f7f23d2223c2a09154a36b465c26a871d0456372c2e544af94e628ec4fd8451089e2dc45c981518a821a0a092c007024a054456984af163e48249008ad2925f302c5a844af9d86274476a89c71212273449e8b390686471c2d083cf113a18ac316817f030212bc341855d125d054609283df000e1f240a891b514de28dc56391c51d86111c228844f139a271c4e8893d1232311476a91cf1586475c567911315461f0c30c8687158a053485951d7946e29bc1e991aca39f16846d191aca36b001c8e28151079e049400391b50b8e473c8eb8ec313a23b544e38c45089e114422387c907be434c8d651cf82a20f441e78007089e114422383df0f92297c54b91e29cef16cc09783bf07760d741af8e7714a946d62278451088e0f7c3e48ec3139a271c4e88909188a3b548da87eb239e29fc52391aca39f24f422883430b422274315862d0aca12bc0bf892f8b961a1c341853f125d46d65278a87235905460928343000e105c0a88a6f13ee28dc56391c51d86114422789cd138e2744469891919c224246228ed51ede0e043f587b7159e46d456191130f862a8c30c8687158a051485951b58b42038c44e862b041205220a8c125000e47149038151236a113c2288343082e30b47b78d0f070208a48e78ec3139a271c4e889191212311476a920d205a03748698687241e051401f85fb1962292a906cec313a23b544e38c450b8e475c86ad0d322ee1a1c7bf81ab21a9473e5278a8723aa444c8e78aaea36b113c22884470686105c3e483df241a3b0c4e689c713a2234c6708909188a3b546168f6f1a1e0e0411487b714be2a5c8da9213a05a037490752118b6617a2907d1770d062dc45c988250a7216b4315520d9d362cd20a8d1c502a23b0c4e688d3146a2c52905cb170e6e2c620a8c343082e3b0c4e689c713a2234c4848c451daa30b47b786bf1a1e0e0411480e302a216843f5862b113a159425792031457147c49880651456003a901c5390d0505460718ec313a23b544e38c45139a24f42278451149e2a1c0a841498aca12bc5b94125824a05245698b1f240648261e883cf16aa444c55d520791b2274c761520583a202ec0c3520382922b4c00392019d8627344698a35168547fe2c284eb0a3147f60ea81cf02b90c0618082b2981f303c1c04149800e05248e251fb8032256a8fcc019134521f643e89fea3ef47944ec5103a20603ba707c3d11d3505260928629000e11442278e0f158646e456787c10f86444c30c8aa3158a47dc0a48fe703ea47d67de89d0829328dc53791f50112265c5b889f70686105c76189cd138e27444698919188a3b543f5914b172605241c28235159105260a481530bf61a2c27785910e8947d6275858523ea1fac4ed8be3123214640a785faa3ef28dc5378343082e47dc4278089110e230c8fc902da05a234c7da51f98686105c76189cd138e) (ReplayFast.packedGroup 6 0x26f46b78c8905be288c54d8a630fd61fbc228869d168208cc02591cf0a290f8e0258516824b1fac39a87ef089e11442238d61055e001c1ef812514de28dc55f881b159a1cf439b884f1596224c34e83e3154647348ad9199158a2b1c3d985a70fde11444db8e51121a07dc0d2862ca39b27e48e691d79f7219e28e6c69d13f229c42da865519321ebc1af835d12b646ce84485330d023f860f2864e87c7001c40d8acd0fd61cdc565869d1ac22afc537873507be36b41f19199158e46cc2d98fe1158946ce3f5873715961a746b08abf14de1cd43d7835f06ba256c7f08ac5076713f430b83b30dc13f864df8ed5136a30943f787eb0e7a1cdc22885a71fc217ca8ccc5b50caa191c6c287af0a6603541ae895a87c71a7440d83e30cf216cc3d7835f06ba256c617c4fd094f1bc436c43e38d3a16d43d7835f06ba256c106c5330e1e270c164827314b9049615787ef088e358400383df07a208341f181250f6a26dc4df8cab1daa30bc86b84a70cf246648cec9e7146628fc7dcc61b1ced129e1e887b5136e32ac86b8c2f137e3b543f784471ac216d432a8f77233228cc51f91df1f71049600382af041a0f8c3f784471ac20f7c09291a3094e19e42d9861b1f2a39da253c5b5094d450e1ae90eb8d4a1eba253c7ef239a0f4422784511ac2312c4db89b5137e32ac6128ed521a2434c2538539909e224c8ce44a7a3461fac2ad85671a0207dc447886b23da485c33790ea87c70f443f7844f1b5a0b7c4db89bd137e32ac4868d6f1daa30bc6da90d323664734253921f23ae48345c986830a7218ac31783e3228608a47b751d78fd6012c8e744a78b6a35843f791a31b5a26fc76a90d307a226dc6558db5185e0b7c3f584a70cde19ac87591a7a3ae4832875c7351166206c54a8b450d3a1ebc1af835d004613f400d86bb84e61b82253c6551b5a26fc76a89b5184a26dc65583d10fde1fac1a19217094e159c68085fb028a0e041c1841104661f943928b3c894f19542da8dad137e3b5486983d1136e32ac6da8c2f137a35bc16f8143241a2e4c312858b0bc61314860420d87a21fbc1578343000e08348d39223094e487c3db85a7136e26d44df8935195624346128ed50d7617cc2fb823321d5488e6b083d124461ed44db89bf19563b5461790d72333434c8cc5223946628fc8ad8fb8a34f0f443f7844f0fd636b416f89b7137a26fc6558c891ade3b546178db521a646cc02591cf2296469a910c26d0771487e40d8b32a3670f446d689b7195636d461789bf1daa26f46b782df0fde442c869844f08a246ca106c5b50caa191c6c2820d028648642f5921d896a486e2a384dca43306d40648106a42f206c593420d87a20834479d1790f6d08361e888f31f7208343da89b7137e32ac76a8c2f21ae46627dccfb9149508361e887ef094e3ee43db89b7137e33846558ed5185e43448a5820ca1a31fbc227845106864342479c3d10fde0d0c1ef85ef094e1ed44db89bf19563b5461790d711e6186c8698a33233148060da85eaa2c3012c28c91610a35473640d8a5aa21700fc01c910aa34f2e4c464920d064e00f414751a390362bda5c2c2530f6a2e1485548f38b6a19547bb85e71b0a036c0da80c903360e04045841116fe1f9234dc0ef0705129e226881b094d132e8e683f0894f049457b915b164d116e8c880090d350abe1a1800711e61fbc3f58451089e0abc5688a6f146e2b1c5678ac30b42206c566873d241a24ac6cc84a6855f1fbc227845108b60f3c26587ef21960aba22dc45b163a2c6c1e8881b16321ed44db89bf19563b5486b8a4714fe281c8ccc7ef089e11443f5873d109e224c1a18d0921a3435420a838088b71fbc22784510fd60d0c22d8b53166a297c54b881b169a1cf49068ee99256129e2d090d112c2257c49e889d121a172c31584a71dd1116e625845b22f326fc76a90d29ca331844df4d0983ee427c3454c619daa349a5d4c4e50a3123ce314800707be23cc6b0908f157e2bb453b8ba908b523ce3148343000e23cc3f78451089e2ea45688a6f13ee28dc5678ac307a636b4074881b136e26fc5668cab1daa1afc1c086830826427a5d4c7ef089e11441e782af09972c745038a7f148e2c6c6d682df103626dc4df8b1919563b546da91b2855f0f3c3f7844f08a21fac1a180e91a12132c5a98a1f14be206c5a6873d241a0a1c5d48413045e343c63088cf0b4a46a460482af07e2017c0c34ba994be287c1e780e9028642845d4896089970f3c0748d091b5a132c4df8ed522ed36d61a184151b69342605380a301421a340af887912c12ea649e88d31b462ea41c144cb81d20f3c1a18dad05be26dc4df8c55195633b461783830452132c01d803902b523ce1cd800707be34245688a6f14e227e451b8ac315461fbc3f5844708a2113c39a881b159a1cf439b8f7f1596223c34e8c9911e62b1449e89190b3e172488285f69a13001c3f787eb08a2113c39a8d09163a2a045048a7f148e2c6c1e8881b16321cf439b87b51efe2c5c670888f0d3a23ca684ce51152e34248694e518fd61cd43f7844f08a2111c1cd83df08b62d4c5108a9914be2adc40d8b4d0e7a1cdc7bf8b47111e1a74479893d123217248828c9922de2ca264cc5bb025e0eec1df8fc106be09cc52a91a309fa3262479c34311e6258434381f7034610540d28b7f2332)) (q (ReplayFast.packedGroup 6 0x1c29c84171d8627344e389d111a6302476a90d3099512be00381250016116c29c881d07be296c50d8a93143a2ad4599861f238a3b0c2238451089a113c4e38af7188a39dc3f58b270b4e12bc59e4539903a14e4528cc0b1d0a3b0a512cec313173a14341453986860f3c816841714b6286c5498b33238a3b0c228844f139a271c4e888d31212311476a838117fa343c06e8229241d116e09280070016116c8fb85389227029c84f486593161c8229cc81d07be1fbc6b087eb088e14e401f89e7145a00ec01c8a3314b628fc39b8a571932292c2c885190bf61db6612891c8a7335843f784470fd616d440e83df12261cf439b876d23ba3a0c7ca8ec3139a271c4e888d318123b5429c8a6b14ee2a3c64c8a828a73113c22884170997483445e85390d0e017c1a181ab034a132c1c2476d9ac2207448987ef0fd61cf439b876d1232234c39a844f08a2219430f87bd14d62acc427869d10e21b644ddc4e523d9219620b89bb10ca3b447f349bb9516434c3898ff312bd219620b8343241a21942e389bb046647c24ddcaf30f8a16d43768c0b0d3a257c7fd89ba8edb1fac39e87ef089e114420b8961139a3f9c3e6876d21a63be434549138fd61cd43f784471ac216d450e8af7156a244c593915b23ce477a489cab50c3e16d420b834300a2475441c88d312322cf4119838501b605d42f4810f098a17dc47ac7a10d65116e00591f7079e0494003881d0016116c52d8a5914a5116e092800b000e2074314845a8ee317ec4a58d6f2215116e1e787ef0fd6116c52c873d23aa21e446991db15160f3c5fe82291a1e105c1a18381089e1144816920d213e43e48a088f488b70f3c8ea88d3146a2cf2005c125000e002c40c8ad080170494003800b10322c7440e8b4f08b62cdc727881d169e2a6c531877088b720745a78e4f08b514562cf85f2895b164439b877288b720745a78a9d1446289454d8a6306860f7c3f78d610fd6111c228844f15f61cf439b8b711692145455c8c991656167c6058961127a246444e916f0be64414256845a8ee30d0c3f787eb08a2113c865873d1dd22dc228ac5910fd61cf49068e5f11a62f8c86884d12181002e5288e51166e2894092800707be20745a789131572187c00589db13be234c48c8ed500a216443b88b2b0a2a2bec1e190c31f711dc62d385f70d16043c3b84fb995720d0c1c180db1fc1002e0928a511ca2001c59b8913157220745a78a23144a2a6c53185c707be35843f78afb088e3ee459585a70016052c6058d0992122572489c81d169e393c1e7881d169e288c54d8a630b8e1fbc3f58451089e1cd439e8737106a48345a4869d1226012c2c890a121a223546448d6f0a32342481950d1879e36d46878b92a143452c4b08be32182134c5a0508f8d2222727f0cb6702f134262728233222d2946092800714a239443f789df1daa3422728c1251032001a528c007024a29444ef8ed51032342640e8c0b169d294622683df0b6a1fac39a8a510ca618f432b8655144a2bec03c881d169e1cdc5a4869d0f5e270c1af835d0a66269a528c7eb0e6a16d440e8819169e2bec39b8b490d3a1ebc1af835d134e14cc5288cb39fc2191a117c81915f5049609291f71a122b3c0928cb3079e105c76189cd138e27444698c091daa1fbc2278451152e297c1a190d522ee1a1c1c2920d1efe08a411788bd111e07dc0d291b699672a5c52f8a1f159e105c1a18cb3166a47147618451089e27344e389d111a624246228ed517fa0e04687822924264352684d1b9024932ce8e891c49897162428f4c2f81d637c24acc5c306be1eba47bc5912181145630d812f1f7212240bb43b38d0e1a0c0e681f70b1e43ca16fced518150abe2bc867e824b04944ed8ce1055e2b446258b52855f001c0928d191036277c76a8c0b169908362268bbe829705fc3164125855e171c00383df0fde1fac2238735024a2b3c5a98a1f14422a6452f8a97211e206c5a68737168e1a740a58ab7041a2cd47dc8b290b4e0ecc005c7ef08a2113c3f5873d109e224c0fb85a7241a24ac4328d6106860b7c6598063082608bc1c280ef0016060c8f5851f128e243431943b38686068c20a817f16fe18b43848959055a23dc1f842df8b4e1144227884f112634244b0895f1232243431685f703064412106c69d0b6a195464c82df0f5e0d7c1ae91b31489052e1ef908f0fd6001c40d8b4d0e6e2d1c34e8a21159e1cd410682df166a052c2d987af06be0d741d98a4482970f3c5a68b290b4e30bc28a822f0646343c46a88cf19663224612814b0bed30be0fa8cb31b69145659485a702861fbc52f8a970fd62d3439e920d143e113c228909f172642844b0895f17c62434315853b21810b7e34e85b50caa1ebc323835f06ba14cc522420d8d3a206c10686790b661ebc1af835d185e2912106c69d0b6a1ebc1af835d041a2912092cd61055e001c0928ad1103e2bec16f8ab91ca2456c28a8b2a9ca32ae46b08afb15a228943f7844707be475c55c8d6115f62a7451287eb0e6a1fbc22385b50a2a2cac09791df0776195c31b87ab211514561e88a9b14c61fbc22784510fd635843db89b7136a26fc6558c251daa434434381f7111e21ac8f98f7e85bf049456883d11b5a26dc6558db5137e3b5416f8a231536298c3f78515169222cc8d3451587a236b44db8cab1b6a) (q (ReplayFast.packedGroup 6 0x16ac34884ef13de279c01285fd257e25844e689db1f6a1a1c8a587cb0fd61fbc0f9871f060e2e5295fc9ef13ce009448c8e3f0bf64af6362811722a54aee65b86710ce6027495bc759205711ac4004b5b941a1eb400a801300223ddc5048b5b134e40ac50a8013002200541a989870b3e4acc95b895b046613547b685cb0d2224fc50c8bc10dc63b8495cc71300454ade00a801300221ba47118022a5670d6c5028013002200541a9802f00661f04409881d1452008c8e6926b24a6286286ac4d7099e2e22815ca010f5a3ddc5048011002600545ad89a7141a279c8158813103a28a401190d50f961c4c50a50d58b3e27344e389d1127a24646228ed51be238247d987eb0e7e4352815ca0d0f5a3ddc5048011002600545ad89a7205610443e789cd21ef167c87b52b189aa2852955c89b138d4aa63b1809ca05728045068031005e005400980111492261c1b2902b1452118c401880120ce15f45dc89f502de12540fd830f013940ae5068a01002600441b38365177227d4815814103b6118424b4bb98b3e2ee2815c59f13de279c018802f004a05bc0f7868712c2257c4ae893d123232d462285cb0be61f3c3e58fe70fde3ecc26884eb05ba40aa5adcb5b10324aa25adc7ad1eee20643e1862310321f7c38892ab06b61eb47bb8a09002a28342cf87ab13e201bc0368071255a2d6c958864b256628546c892b71432140404e875f0d754ade04d80131b22286495ac75d210d4ace00880150026254c28e862b12aa43de87b8a14a5631eb433c8681255f15d432752ad806200bc0fd812b02dd4aae3d68f7710164aac77384690f8620042be8623255a04ac0b2809d061e126a956c031005e0efc0b7831903f60272955c80b25531f8c953c013002210ec2158364a54b1d8c40052a38f5a18647ca52a1a0b64a7e21d8a48a53b27c400a8013002204641d588e3118a38248b785a7135617d44a9529b8eb6286294cc2530d2e0eb408d8828a52f040c1c952958bf24a4e79986c4926724cc28c529189e613d45b9528f8882110c03c528d91ca1e9a945c5f50caa1f8c3ef8433086a155403c52898b42368a943c1910c9d4a1620482e5081d4a0e1a086911abe094c4b68bf917061b0c1d683a903aa34e2940c77318761ed293fc68f0f52491c357527d99ea267293dc83911a649e635892778f460dfa93ac473080d48a626a85a124521aba5c3c22d170d49ce2f786c504920ee41de847b027549c66918f1b8fda092478d4d678d3a359a937c41d0e3e1f32936c695068a24d2935c73724d3498c3f552678d5e49965e089cf0f95498e3898d0aa4c32324192525f9706226c1d583a90d2e044408a8b74a4bb105c62fc38118be173292dc81307c149660f08138a4af0eac18183aca4ab16a427385f8a4a709ac153525181ba0d1c1c04bf1a13a2fc2843c7ab210d493e00c801b0085493601880350bd9492e30985791a9549262bd8d4aa48f13142f15245814e028428d4f058b4218b25ebc0e91b5a2f5c1c04e078e7a13ac7824c2d8b3e381a000c029004e000461691cb13e5490e389877aa4831c4c3b9486590a2219291fc9c7121218aa91ec7b50b3e2e9291dcc811ac148e663a889ea46f167c561523589661372919d23116e143a62cf80e921d148c674c889aa45f12e42b98500a45b2464810522b98be173a914cbc11131489e78b8772a44b00e401e8a5304660a32257c0a7095d488e22792218e7e1fb290fd05f04662a2a4ddc86f1375485e74c8934a42700fc01d85f8a41f0a448fbc28d05f20c9a8e0c343082a47028fac4d70e2a3b828e6c007222e20748e651f3a36647c68eb8daf23cf1c643e551d788361f3a8eac35d2441474672787eea39f1364488884ca39b39448508ae31da229828dbc9611f6a452c6d751b3883246b638d87cca33b246449e916f028a37c28cdc68323333a143e55117a142394488b8ae8a2830bf4182828ea24f10643e6511795ca29cc51d89fb0f6626dc4da89bf19c232d462291aca20b0a3c14682d3064d43e64cc8744a14339440038ae7103239448508ae6a1e702cc71d50d184a642aa865c699049a1b0a861d21d0bc5428657280071036427e7298ae29fc3192c90c85ea9ca3001c0058fe11ca140b626a8b1e9ff73a143464fe19fc22b4a7f9d1f51d853f867078b55103a29445a84e518016001c5ab88191ca13ee627785109dd31db42884e7b8b42172a728c00b16ae001c40d8e509cef139c29c4e5fa3d6449a728c00b1a572d5422dce5316a10a160ea80c4824b1c643b9400b850a0494003881d00162944566428580160494003845b238a20741424c9995ee2ad459991bb164d132e6958380850b32647288ec313a23b5472f8ec313a23b5486989c7188a1fac1a18417139a234c2658be3127a439c8cd80eb070a0a1411491cf0b9a46a49064e519d86274476a89c7188a27347288e5f9816296a728c4170686234c1c0844f08a2435264cc44f08a2105c1a183cf205a3b0c4e689c713a2234c6048909188a3b542658bfd0702343c3f5822901d2037453f8a4716321cf4906920f21f117f63a084ed1cf622ca29cc5a90be5132e014802b070912be052877888b7002c8fb8007024a002c22d853907be1fbc6b08447095e00fc01d8a4f233a292c76185a7139a24642fe44af895e1fac39e87ef089e1144092800b08b6) (ReplayFast.packedGroup 6 0x26f44da89bf196a32246228ed50f961f3c761871105ba104420f895706b62854500871d078e2e4c969844707fe3d043f652d393de279c00a80130022125418f833b12b608cc8bb8fb30512093c5b852d1802600540088a4920b628a43fe89a30f6626d44df8c451daa1fbc343844703de126c24b833b0856001c502505b9492337c231846920b54a8e017803325454b3e00a801300221ff43d989a29bdb08cc6f687b4a59b07ac0f2840aa597079c0b74a49802a004c00887fd13462924208843b134e314e6298c9ca5470cec155522b9d4e358241ed16f14191ff63fe883d13fa0d541a98a0514024b2c40e922b088e1134514880110061d643ab8677013948ae965883d13fa0d4c5008355140a1ff49518a09002a004c00887c10f863e6c371861d12b628544b4896b079248aa965c83d13fa2924208801500260044011843b134e3b443e752c589aa16445bc8fb113b61c5c41c8e3f113a1acc7f592bba2be228411b522b8096135477ec69104a642ac46e88e119ea32246b78bd10d5e0a3c28d86c30e220c7c2c08efca3eb2f8c28d4ffb846627bc4f3802523ea4b145fb4d4d8d261a54410483d8022004c00a883d134e20646a687c09ccf08cc7334d4d942a004400980150ffa4a8c50485ef09aa46040748d4d079e27e437480230b22174c49f8c551ade257c28d81550d1935363fe92a3141217bc8c080e909aa00440098015107a269c19f89f100da01c46a68e67046627e437389690d221abc38887df2306198a733c4d517ee0e0c3d0922a9beb005400980110dc61ba44b48e6712b535366a68974907b4b2c6fa883d0ffa4a8c504833f006200bc00a80130022285496692bb01d227d40bc81ef103a008c38985911ff61f2a966c7fd2546282450a8df5107a17bc19f918101d24aea7becf7d1dc14b2e6fa883d0ffa4a8c504833f002a004c008861d12d603a495d8a14a593200433b867508d6027295dc0150026004426a85d3127e250c5e088d9070608cc4fc86e90dce008c71889689beb4aec41e87fd002a004c00887c31bea27d48e98a01078627e492d881d0dce28a47b0cf61004537d66fa8a14a3a700c401791d29beb00540098011079e27e4409881d0dce28a46fa8022a57720f43fe92a31412005400980110c3a25ac1e283cf135227e41ad86e90dce281450a802312d2105c7188b6d0f9d20f63fe92a314120d9c00a80130022285441e87c50f8218744b584d5078a03a44d485d306b6207449e8a0500462734530483d942a1ff49518a0909aa20f446b8c752576174a963c7a10b9d4aee3fe92a325762822962c6930d2a2e2241ec7fd2546282441e92bb81d2048c4fa483d942a1ff49518a0909aa0cfc0178015002600440198383046627e4155831f0676008c2e987131079472e8e58382a1771b6436f875f04e93d8650a8df5a4d625a25adc59f01d237d470447fd802a004c0088f61134e31ac50687fd1452004400980151ec2269c5ad8a090b3e4b1401192c71432302c4b089190be6139485d92baa58f0054009801100462824714c59f1c514b165048817254f1f0485dd0f714292d6e3fe8a29141a004400980151ec2269c5ad86550c3e254c4b585a7254e42ec4b48d9f128e2464486896113b618ac28e87ab18161fac50e873525871c9438350bb8b4e27bc4f380150026004495d86e30dce2854011895b0b22302c703804b12c2257c4ae8be31232243462290c11baa17dc31587ef0fd6134c08b830721754aee3d58015002600443e086d9102e1cd489e8022a54f004400a80131ec2269c03685010a0a026404d85730af607fc953835b210d4a9e3d58819197a4a9c3e0849d0dc629a2954c4d519f6302a87bc59f002a004c0088e1d09aa28642e586e318aa3b3c0114b6789aa08cc7b647fd941a1ff41ad8a0116b6004400980151ec2269c95d8355130e202c19f87c316ce25a487b86550c3e254c4b585a709de367c1e28119129e23941d58447142a200434887351e6d43de03680710cc619c43398639013a11d4400842b062a102a5b3c011002600547b089a710161f0c3e08a0d16b64aec3fe835b20ce28041aa8987067e00c401786e30dce008c4ad85912552282431190f702de25845b352a98786202c00a80130022195430f895312d6169c08c8e09129e23941d592a1888e385a3fec011002600547b089a710161ff4400875b0022004c00a8f61134e202c3fe88010e6a283495d8969254219cc4a985a709de28543488f36a543005400880131ec2269c95d880b0ffa20042be92a88ffb004400980151ec2269c95d81eb0ffa027423c92a08ffb1ff43d5801321114b063b0809ca577202c401846308d24a8276fc7730e6a3b7a959c4631ea93d865068b5b00da01c43e486670f5a19a47ca80150022004c30f896b257628547b0896909de1a4401780332566280484d894b17a21b141248253054e27e27b0cf6114524b0439a87eb13be3b54605874914394b0650687ad0f5601b400a801300221b6c36c824909ca140404c85790ae619440cd835506b6261c7f18a009ec31eb43d5806d002a00443ad86d90a020264338857310123d8432852bb942a005400980110f7a4aec37192c0a577285400a801300224aec37492c180464afe3899199a332302a95dca15002a004400989690d2213bc19f895b0dda4aec5148e210b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc1c1837f01d603a420e8fb30f96471c229919ea64f00540098011263e008c992c7130f9546fe0098011002a00cc00392e5144232944c38a0109aa46fc4fc931f00461c4c35793238f42388a8dfc4d5068227bc4f38025078608cc5fb8e671dc21a5434980eb01c646fa990c4cb0f994c7e37492a2a5cb001c3fe803100664b944fe8425072d4c7613a86daa63709d437053198e221f2a98bc71d0f9546b620e91aca62b115408a83aaa62338342fc52e5a62212145148a01078e0d044f789e7004a1edc4db89b5137e32d46228b831daa1f3c3e58fe71f6645dc20e8a150e3a4b92988ca01000e00540098011134e10ac9888a1d1c67206c7195311878e3962984c03500624c0632a92c18b6a17aa958c7ef21ef18b4223817b081135f6211883311f9331e40d8d7c800f28042428a05198e001c00a80130022268c87b89a6a54f139c5b950f78026004400a929f130e0f1c91d8a289aa726dc26a8d52906326d40a4cc451ac1001e0088013002a331c4d38a05090a28a45008819253e261c0038831078a43dc4d6814913564a7630c8f958b663e520a4c3c5089a0d244f789e7004a16846d1876f127231145c1890911361fd41d5862b04123f5408a8111029120c60088013002a331c4d3881913ea4604418908f8c3e4a9c5044007940200440098015198e269c94f8987103228141a489f112a617d45048007078a0f0c8c089f90b3e32f44b484ef1c421a4450a40078022004c00a8cc7134e20645008485145227c44a985f514124a7c4c38a05089a0d2400380e92302167c8e687ef197a276c50a908f12d1462e3488e20a1ef28142268349253920c6018802f00220f840bc82ff82ea07ec0a040079032004c008801512a628a417f89f52302167c00388dd18aa1732003ca2910324a7c2268349005e00cc1d583a9021e0924984883109160a8400348318b3e20643f08df11272309444d8d9f0be61a3c8c58a1909ca43dc36f42ff8026004400a929f130e254c22683490ffa4b0417f8da312722e0c44d83ab0d1e046479889ac85ff0d241c0841307061afc17f88dd18aa4ac217fc5a50b460d244f789e7004a0eac1d4820322be20b44188daf110e230c26892050ba624e460483f305fe0b3a960c8d718ea4ac695885d2998f12145148a051402113400a801300224bfc8e28986890b28043fe806f0062005400980110066331c9608485134e4c04231846b08da0b2404e931126270e544fe531180220054009867112a619d450685a70aea28141a4841721121c2c3478711113a2ec2981ce1b08114c060088013002a12144d38a01198e419c4d19301260620549885303998e2002964c8e50759419e4098800890b331c40788012582004466392c920ce280498993011442004c00a929f130e0f144fa9309101e4c0c4fc8cbd005e00cc2358279090a0a82989ca01198e4b049648a0d0022419c407801500264a7c4c38341262a268c989859d1002111c235846d013a19c42e2931712d604647818e08a62f00c401784810fc617540ba4481806200bc240816ea62b004c0088015253e261c1a092c9141a203c03680711002111c231846b08da0274338929d13ea444c984866309021f8a964c80f25914c4e50092c1198e004c0088015253e261c1a0880f0ffa1ebc400868f08d611b404e86750ce228344a985a716d54b0666392c1140149762d0925ca5831ffc0098011002a4bfc4c3881313464c043da89b7196a4b0440452f7823a17da960c0150026004440789a708c63b0c5024cc7998e4bfc4fe529b906623f42104cc79402005400980112582331c97b89a308da0f1c94d89ad0cee200c4078815134e4c460118eb714294c3e2818616a53728049608cc725354c363398802a5374bdc39a929b002a004c00889a3078e1ee4985c9b5184a26f45e89020a5ef11b400a80130022204c401867703d2077c506930912d638244a5894f17a2239408c88130e6a0054009801125fe261c1a083c5075a4c2c4fc8cbd12d2285497b8c18a617094c94d5309806200bc0b7525d81d2497297fc7fd20e1331e500873525824bfc2368097002a004c0088803102a008c3ad896904f2331c50a52ff802a004c00886730cee4bfa663c7a1002a004c008880f1026269c4d18cc713f24c244c383c71d6d4c263fe8031005e00cc1c7848d05414b063b192c0998f094c1e58cc70f694c1e23193058856101a980c7fd078e4c02981c7fd07864c0683889fca5ff254c2d38a0ca59f109420347fda59e26fc76a8015002600443fe52fd821e20f6097883ca5f711443f74bd787a62f5a808d0110ef14be60d78df0a5ef1a4494d47fd8ffa4bd66058022a5e71fbc51452f187f20b22977c269065e0c72976cec3134d4bae3b3809ca5d3105c76e52e784ce11941df52df8f6626dc62a8df0a5b73cb43e64a4985be26fa3fec0150026004452487fd1036269a3fec015002600443fe89a30f664b6c51489b7136a26fc6708cb5188a3b543e787cb05ba285438e92dea5cb2e4c971cb7125c3114c7ea87eca5bf45dc3f587ef25bb27bc4f38025060e3ed47a0cf410d0d4b6e40a8a48a5b30b1438452d78e4a269a96accb525a21f2a969c7111d394b4662a89350d4e172a82dc1f50d193d060e78b949493005400980110ffa268c3d589ef004a29244c3905b14524b444d387b3136e) (ReplayFast.packedGroup 6 0x27f650a82331dc21acc61987110d1e28643a48d670db6139412485110512160418f879891fb09ec2408a150f7626dc4868cab19ea00540098011004627f44d592ff130e08cc5d187110e2a1c4c38b89a7261223f4956c4c90d261aca47ec011002a004c4a989a7130e23f49568383070e1e940d4862ca55b001c0368015002600440d780e51ede27d44ab92ad033a26c247ec011002600544c389ef004a36bc41988fd26b64d641bf535b93ce00941a3834510414d660088013002a269c208842326af1f8440791cc974700540098011142a008c24087bb136e33d44fe89ab25fe261c11989b5184a26f46448f1719561ff44f780250d6e1ac426484d30d1e1e8c1bf8383035e1ebc2d98a0d174636bc16a82910a1e1dea5d1ca15046632ac67a86b10f460e0c34a89e7004a47ac41049fd890228543dd89b7196a315467a87fd006200540098011006613549ab8ee113fa4a7c1c78ba3134d4d5e50a84d5002a004c00887130e2e269c94f898704662fdc3d085cf01c603ac7fd535584920a9a9a8c84300994bf6406880289030054009801109024d444b44481802a004c008848113564bf44d192ff130e0f444fc80070ffa3f1468c934ea6a300540098011090226ac97e89a325fe261c1e989f507a227e450a802f00661a443d989bd137e2f4476a93550c364d44506833b09de3d64150535580220054009848113564bf44d192ff130e0f4c4fa8031005e0e9c0bc5351942a1a4435c802f0066186c3758a0d09de3d6415352fd802a004c00892ff130e20f44b583cf13f249ce9a6931f12d2008c50a929d141a1a4441e80130022005400387fd09de4bf44d3930912a6169c79b85f30e6e252c5148bd124e54bf695f8a14a4e3285400a80130022206440989a724d628a201ac0350f8520f6889861f006b206401a4481890227344e3891919c231143d98a21107a4d3c00a801300224d444fc934d26ae25a2838d359000d20f60098011002a12044e68ce10f66288497f8987000e271c6228e3f142a1ff44b583cf13f24d3498f935512d2008c9388a288903285400387fd002a004c008848114424bfc4c3907112f6276441e8a2925fa25ac1e789f9269a4c7c4b4802324e31cdc93852fd907a28a483889d9128e339c97e53598c3a474a97ec0070ffa4bf41dd5357942a1a4400387fd07760ee4087812f049228342cf84ef252920f683889470902288400387fd08d20eec087883d26ab001c3fe846907720eec40980130022005497f898700da25ac1e789f918d20a5c99bc49b03b607fa8c0c01323024cda838c0130022005497f8987142a41c44ad823318aa33d48cb8a14a0e312048388a20a6a720643e053518ffa001c1dd810f0026004400a92ff130e0f3c41e89f4a65b00bc01982a7049228540038015002600440118d23265941c650a80150022004c9a689690d22315467a87fd09aa2fdc838898706f2174a9a6c007005e00cc929c6e724a512063d989b7269a27d44da8c450902004c008801500661ff4018838f130e0f444fc8c55269e4d443d2836d0b994d3e00392f3888e11a49794481a69a27d400a801300224d3c4c383d113f2386c4d3842b140a0d0c9a88007005e00cc23f8481076a0a829a8ca15000e1ff400a801300223f141dd8969025e1a44506859f12694d3e20880150026004494f87cf134d4d363fe8031002a004c008803307a627f494f838f1c36269a9a5c59f0bf14d262088fdaa68f191c9a2c57d0e0d4d0e3b0867110114d060e787eea67f1d6c37050f784ee0c6487b533d825e347a99dc31704ed4ce60b281fea66f0c6413b46418c8214d299ac5f914194cce12483c0a6632054997c46910014cb62348a28a6570d342d28934a653148c46552c789aa4b1c6d052eb823245ba972c431072d4b762d085cca49b1a7436e52118b221de28dfc61b242146063b292eaa1ef0c44384508f858a1c3a7bbc2c508ea103a7b0c4eb0be536967068d9e94031a4c41449738dce1f124a0c4cf10511756162840e890b03a44a08da4800f001c0088013002a12144d392e51442206450087c3085620643f1900b0026004400a8033194a261c3fe806d00e217544d691810c32282433180e90b761ebc3478711142a13544b985d28bab10ac40c8013002200540198ca5130e175484789f48bab0d043fe8015002600441e28119177226ac98489530b4e17dc4a3894f11ca0eac48690f6890b004c0088015000e4b945108a01090a28a43fe87c9237e26ac01a86190c3e28344b581190baa3ddc2ce85b50bee254c4a38919196a24344ed87cf08224ac22eac013002200540198ca5130e1f2401a861f12d60f1430c8a0d02320d042ea8f61249a256c9948961139a276c8a591770f9e1fbc3f5841d25b94ca6025811913de279c012887911be2f8c48c815b262a0eb492b91ff0bee495405c824b16e54936017801500260044019931f054e008c8e3c249238e302a7b0c7fd002a004c00887bd0f5e1a3c92689f9263e32f47b0524d802a004c008924d264e25a2926c015002600443718a15004608cc45a403580da00d401880710bd249342da8666a64f094c2778fe2a37f46fc50a51c7875a2e0c4ae51bf8026004400a8033000e4b945108ca5130e12145148a01068227bc4f38025237e25b44ba8977178233d46228ed511b2273c993895b0786)) (q (ReplayFast.packedGroup 6 0x8c4de8f170dd6164476486e0a22f37d43d68e670bc642862aa84dca0e320644d14ffb89ba17aa7cac389020d399e0038df512a245a26face67134637d472980229f27001c3d68f949ccf399c4a8865d000e20647c94e678fbe399c3f24fd985ca4bc27cac6192105399e003843b090610ac52a4df5800e254465f4d8f8e6a1b82510c007008a010c6028a2098cb0b8c1644a15800e2852510ca21101e20644d189a9132a31944ab8d7390621eca632ca21101e265440c89a308760d5465283931a32001c048895113fa1f940e18ce7000e0d546698407033a0b8c41d4ba39ac2255a5c3c43b037e1f8a514c1bb0931288621d89fd0fc128760df81fe94130f1c1a088a893fb001c4a88b7f08861c94011871113fa001c504895116fe28662218a0d83860e4a504c0071412268c4a88b7f08861c94011871106aa28344fec7e3101e27f250ac7350e6e29144b44a0d800e0cfc4b3895116fe1cb404980950fae197c41d89ab12a635cc2d090870f661cd44db8e93126a2654348875b12d12826003895116fe110c4b3872d0e22024c04a8a0910161f8c32f883b038626ac4a98d7307260cfc1aa90870eb625a434892289413001c4a88b7f0e4a008c38889fd800e110c4ca8091008a010c04989fd1346301440c87e3037e070c24b8393140b0d5423e49fd800e011402187b313fa30144d449fd800e011402389b7136a33d462289fd12ae2de439a8737205e25a24fec35512ce329484e8225231a26aa4fcc4d7099e2e1a36ec69d0e921b7241ec69113ce20f44fa89f8907b2fd44d9883c93f3454c5b8828905ae2e4a4fac251232a1b0a4f7c1170bed279e118883d84562e223fec45d13711e4e003804500860cfc1a0834313523d8c4ab469b845a0d141c1450b88d20efa240c0e900650e3e09b83ba870f1ba43e3409da40e2ff2038c69d0ebe4b62037c80d100101b60f0813a806b1b94666403389aa319404e403189de409a017c66f0c21009609b83c0802b107c072838680271fa48e64011a4d6008a003c481142a00540098011006a268c3dd89b718aa009450484d5000e37ec5064007804a282400a8013002200d44d18007005e474c4b58a1509aa12043dd89b718aa005400980110062269c94f8f57130d00c665a8c55142a1ff40188015002600440198e1b1e8a0e3c0748986805f009401a80070ffa00bc1dd812f0c4d00be2408015002600444d187bb136a31149a74025890200bc00a8013002200d44d187bb137e3b544da8c45136e32d4003802525e63e5400a8011002601bc97f80070ffa01b41dd83b9026e18140ff80710a16269c984819d1362302c5028a1d2142206c7ec450b8f92386c24b84930f26207a038c0070ffa20f41dc406f9746001a012c481002a004c008803513461eec4da8c45000e1ff4012810f00dd009603880150026004401a89a3141a4bfc4c384810f7626fc76a89b5184a26dc6558cb519c249540a185c7090228544f789e7002a004c01280112166254c98489a724de3f9c2fb91b7229620cc3d285ab104221a4116869a80e300540098011006a268c50684810f7626d461289b7196a001c3fe89f500e2043c09d83b503c2142c4d89303134d20f64018809102a1b44375450b8026004400a92ff130e281400a8013002242cc4a9930925d901c600a8013002200d44d184810f7626d462280070ffa01be97983ba806b00bc24080070ffa0054009801125fe261c03889ab253a20f401a87bd0a1627d40378d1f077628142348e5080df001c0378013002204ec1da809703b609dc24d86e3067927d600387fd002227c61dc83bd11fb119c09d450b802a004c008927280e328540098011002a4bfc4c384d500e2256c2858d8f142a135400a8013002237d404e8ee1004603ac07187171ff501c650a84d50b8e004c008801525fe261c4f8806d00e24d3498f896900461a44938859111fa38c435789a70e22402c50283430fbe198c8c1859f09de3b6247eca1509aa004c008801525fe261c4ba8c75124a144427789ad20e23d5c4b5409d8466399c3d18bf6805f00bc5108c170139142e50a80130022005497f89870f4a167c6a789ad20e227d204ec011002600549a989a7000e4bfc4c38a150a16256c240802314b2255c68f845d00de027450c87fd077209cc19e88fd021e1c4c11987c5116a1f2c34787a1139a1b6448c84e50c0e4cd247ec735142a004c00880150a16001c3fe83bb077223f451489f9103249a44d349f980da1f1c24d81db267123f6409918103b6126a285c015002600449a6931f12d2008c04ed2710f8100be2408a15000e1ff401780150026004401987bb137a2f4428589f9054e099c13592a3049225a40118d231f4e1a449968a2909de1b0c1dd89ad0e6a04dc04e86751011142e3fe803100664c4c47e8481142a1eec4da8c25137a35bc64489b7195632d467a80150026004411992ad13fa135426989ab0a162fd43588a1926b249bc96b935a8a17285411983670e22004400a8013142a13544d5827b000e1ff49ad8969222e0ee41248fa70a160a3288bc7b1000e1174234911714094d6e00380150e921a746b386db04920a24146831f00963ebc5d189f4a6b3285400389ef13ce0054009802500221e843d186950d220dfc1c18a19035e359c6d784e51042037405989f50bf226b45d1c61b23a5) (q (ReplayFast.packedGroup 6 0x1464124804b234229c2086c06706ce036c540810d09aa18746dc85cea70b1a745468f0f152a1f0c5488813154249ac9c25387896e13827aecf5d0fd54e1640c8a9ca70706647af864ea7030664327527d8b2213543b9927d0d5d4dfe65d896c9d8302bc0568ec0a6ef13549335371896e13726d4c0ad015636a2923c4b72141488649a88dd177d3cf61a083431d1629e264dc5a721fa1fba5e6c0d31799179605580a901164dda273c35b20d61ebc2dc8950840f114c9104171a6e2043c05580a902e204640bb8a6c82e34dc427385f10b5216ac3d287a10b3a081c5488c9b151a1ecc4da8c451ed226dc67a8c55137a35bc612817115021fbc3f5830703aa32ac046808b011e29e49bf9209248e158439e8511152a131437285e514e2036c79e5247945a027c4f68b7110b22094437822d23da1acc1e984c50d36036c2f244e7840e2a4454687b3136a31144db924726e230943f787eb060e1cd40ea8cab145a027c046808b13da023c7b085f316e2216427284e7246229e49bf86e1241209ac9368a7110520f4411980b3068e0e0a918ca2d13da046c1d19230a6ff1ecc4da8c4526e24df63f78f2b888e043c6504171821e02ac054859f09aa173c79580db14ea05c453681191a0a29e2923c2071cb5326e1038a910d3a081c5489371021e491c3db89b5188a26dc62a85ef011e2a347b490bd15021fac39a86d90a0216dc64d4f2b815602a42cf85cf01b603a4795537b84921b7a923c0ab0152491a9bbc17902ee031c0a05373900e17da9b8c20700d62a347b487b31e6a26dc4da873519ea30942fb916f0b3a1e8454085e3098a137472b8b689e7b0f4479e524782ee369c5364207951a081c36a8f411539081e05580a9040e29b47db810f02ed2d660ea8858840f2a343d989b5184a1fa42f7808b011e1a049bb937126e6491c0a187b3136a31144db8cf519c21a44516809f011a022c4f6808f0d5e1acc38882db040e3cec5ac8a9d0fd63ed438e88b30fde1d0c5c98b7126f307547db4b5980d201ac3f28d8516b210c490c42078f6626d46128c45136e1a44516809f13da169c3f790b31d2624d42f98307022e044c1039290a6ef2a049bac59f1b3d4dce2f393718f6626d46128c45145a027c4f6859d0b7216dc4a485f712a2045c08982010fde3a4c18392909e8328b404f89ed0f6626dc4da89bf19c232d46228ed51f6a1f2c3f588b30fde1c7c38e87431e814dbe08185e6a6db1acc3d18382a6d72a749358a94a6d313bc7d3536788ba0e4c0da8b7aa6cb0cec3cb5363887e2dfa7f2c4311fc928f63d28a3ca4372da490d5361877a4cec1dd535f803e04229aec2c70e194d3e1ca839103824d3a9adc35507224d66216842f00f14d3e1798078a69b0c1c8b7859f03aa17cc2b38d8ca67f0d841b189a8a6730bec91052bd97f2309480f85f30bf61d043d085a90b564af280fcbf9184a407a99ac90b13bd4cb62d986190bc54c7e2ab81c500f143362d690cca6270d5494b530988661f82981c7e30fbe10d4699444396fe110c3f152ff8dca4bce13486daa5e31c746eb52ed882e107422b89011b5d4b5e8a586830d0e16140d68b94a55f19dc951c46d10054a7e407929d8ece40aa947ca790032005c00d89a8a517206c19d879ea5070d6434e8357148a0d4c1aa90870a9612e436c86e104ea49ce3728732a4e300b401586b6a4d34cac1a588288d531aa493b4d25889a2de41d487351a49495607e81050339493e2da92af1b0948a653680190036005c4b5518b8682462a903c58f0d0527c63d689f0a3bf070408350d193aa0ea41d5825302322aca4eacb2521a22c02320c249151a1b9c54886e9152a27543de86e900d201ac39986e7011a023c4b2880108d209e4010821b0d4a086438786410f5d275638886910e6a27528e9c395019a3a424eac9d50d85468605680a90541460e2088447015a02a4215846914fa29e47c88f6f07520894119918184920a845384539894214e2003c00725152fc60038bf0a2d3001c9475165800e493a42bc00710ad40ee003903a9f03001c7c05117800e477a544c00715112e860038ba0a1df001c8d050a3800e4592846c00721dd422e003908ca107001c8514093800e024a837c00720dd41c6003908a9463001c5184091800e0242021c007008529560038a54812b001c04a4045800e01127e6c0072105011e0038046948b001c5224945800e25124d0c00713413eb60038fac9f4b001c7e648d1800e2342748c0071f4934ce0038d32997f001c65f4c83800e320a67bc00719ed20ee003883a80f3001c03c4b9b800e2e6a5bfc00716fd2e7e0038b9e8c4312e4310808b011e1eb43d584fd0cf6193c74883fb080a41c454e87e30fee1c3a838c7ab20e21c44386507197d2466454a4ffb838a06e42054f958f5a17ac88981069d930f0c9414e678f564cfa6face671f2a1f8c83880071cce1eb46fa90a10bd6011402387ab1d921b7c4b489670e2201043d989b719ea2fd41128ffb020a261c6af82a712b53fee0038df512a22dfa7cac0070f5a399c6fa90a10bd625447fd4ec9a22e399c6fa87ad1d92187c3de90a11f2a1f8a7fdc1c116fd3b2673391690fc637d438889511ff63b227cac5eb03823e527fdc7ad0e5e3de47fd4ec9800e268c3d58045008e3b228b4c007134637d438887ab008a011c3c48ec98f66) (ReplayFast.packedGroup 6 0x66c79e86491c42169c79d4e1f9522023453c82791fc6468470f5041868241029e3d36b0f85272e00f85b913954f1600f8106a6d7206440e936aa1e339043f94e019c022a448788a9d1e521f2c4e68839127a1354812d0250b9543c67008a91103232f460387e9015a02ac24e842b239a29f2700d3c7152a4f1454e88191c021a4431e90f124f94f1e047808d01164f1454e8c072412206434887e9015a02ac24d849d1e7a1044215847d07363e6c53882331c7a2fdc1e7896d1d06167c44d53c59c0249ac54a881d015a02ac24d849d088e10449e1cea70fd9380634880af015a1cd439b8e01152a2a7440e879b0e224dda9e0c61f19d5215642a87caa77f135c62153bd8a821a329ddc6910d854ee61a983b8a76f0d6c7984f298e262a543718f28a76b084412053b38e2e36ba700c737152a205c70053b185560aa41088244a75f022c03393af003a0b1c0cd53af811a01a44a8819905914eb625c85029d7b18f405680a9011a01a4035932d0b6618647c784dd004212cc3098ebd0f8a0914933c6e724cd38965df8e2521354eae06d8381020629d29d4ca2d013e35429d3c7690e114e9608687aea7471fbc0ea85f6a743167c621539f89a2172a9cec0ab0152019c0bc8177018e042a880c3bb22020efa9cdc62b0f9614749ccc7110e0d4e5e06d816ea72b1d243ce4e5d815e02b43a88e5c9d171b8c6b34df78fd202b40558df7239a3a2c24d53938b821eba9c8c4530fd933766128c4519b92f1e2e18bc6a71f1d0c3f64dc78f421a4c34a8dc70b9d4e36112828ca46314cc3235191917229d27aec59f184a17dc6228a2d013e27b43f587ef0e7e1cf40ea8b711d3248c4089919089cf043439a8709058e139a638c4d5212904367ae8aa1151a043454c87b3136a2e0c4db8cab18e22a7436a808d0116023c6f4880f0fbe1f8c45c86f31e8248227aec10d15321ecc4da8c4518e22a7436a8f5d152a206c657538b872a031c748538583e61a1a9c1c4bd0a0522ae36a88aaa6ff206c45c50958f662f643594f41a3062002638cc711e821ae47b44f4195222a340868a991e821ecc55089b7196a42543e551b58332103284ac713152a20547604ed390ce03b26eec713152931c6546810d15321ecc4db8c5519ea1a8c35289510f561ea43478ddd18e20e5411286b3098a17ac5fb8a8098e331c43d4808d0116023c06d80c901fa192c54092dd1e753776546810d15321a7454887b3137a2f4464489b7195633d44e086a30d4a25440588c710f561ea4347808d011601a40479209048a377438e871f1da629c413b83d1146a08cc35989f5098a3dd442e84a1099e1b1454082530bd629e406383bc90bb27b404f884d145a217412688289eeb32d47f3485d945a027c4f6884d1b5e20a445d8345056a2172769ca9112a21ea434780ad0152023404782a1049209e428186c509de2a1409a86169bbb04347ba4c71821a2a646ee8aa118e21eac3d4808b011e1ecc4da8c450fde111c35286a312a21a0484a8605226229e46b0938314f931c66388a95021a2a646ee8aa102e22a143d4868f015e02b4054808d011e3b4c4db89b519ea31143f58735236a178c5408a8d1b422fdc38882250f321a7435286a30a061bbc4a88613026a499e13c82a0a36b01ac9b84ed3821a3a5e3d98a989c63169c6d2cda50f6537760868a990f6626dc65a931918e22a5405780ad0e9620543cd4c71821a31c454c4db98b42310a5fdc71324cd043654693850c7a1eac347808d0116023c035810d152a1a745488e310c3236e454280db09de1a94351895101fa031c9048ddd1d2e1ba4538936104662fec53c4ddd811e02340458e3100d618f49c28db90d4a1a8c4a880fd2412032434e8a910c322a1427793710f521be46ee864f12da3cec61290269d2f02bc05687990e6a1d2c3608aa11d132f444ee87ea9c632a040868a951c624e143de868f015e02b474b8e890f353a5e0868a951c621ba453893850f7a135434e8a910c7a1a3c516809f13da1cd43a5877d15421f7c54e93770e3e1fac70e937f13b62a1449e861d0ba646d40738a6c9c63043454a868f015e02b471887991d131c443929377153938c60868a95015e02b43798e96821b18f43d4806b021a29d49b88e31150217ac07e8ed29c6338c454e87130d1e4dda718c10d180e29d2086d3850c7a1a3c05680a900d20d9c086869d0d4a3a2454882450c32371454086af0d6638c43888233153a29c43ef87bd05553a265428a91021a0d9c3478a2d013e01a44f6806b0d4a1a8c122895101624dc42778ddd27162a7438992f119c61abc6af8235045a1324538882923422134124841f0d8a3a243ea538b8c7a4e2640c87de9bbb2a4427786a50d4625440348367048a4e1431e87ab0f521a3c04687110d5e357c26a8a71150246842f5824904f2031c3628ddd07762f44320844713ba1fbc5504e5b8fbe2a72086c06b0c7a4e140868db9150225d449284d5271229b430e8a850b2214442778e5aa71301ac31e810d1b722a0426a8975124a31d44b68bf906ce0234045808f01d2173c2cf85a1150a3cec2c8851121821394538869d15221ea404680690d4a1a8c4a882452342092413c8d23026a30dc5504db98f524dc42f5410d92ea249463a896d17f20d9c9c2868f00d21a743528a91048a043430c861f150a29b427785910d8a)))) (q (q (ReplayFast.packedGroup 6 0x1e94252837f07060b7407280dd10b91aa650289b5188a26dc65a808f011a022c27392090d522d646e78ec31539373e05680ab0fde1fac22387371e32126a5acca05136a31143548a9116b2358453c4b5985022a6450289b5188a1aa45ac92fb011e023404584e724120d0c0b88a6d07a626dc6558cf5145a02b4054809f00d227b46bc8dd90dca08941228a9507064ab4100922301ba2dca5acc0ad015222cc6b087eb152229e439e8d790dca2a52354ca05137e3b544da8c4514fa45dc1408a99011e023404584e7241205c453683d3140a26dc65a8dcf153a49bc7f3827b137e3b5467689b5170631144de8bd1195628b404f89ed0f961c744288b93115a380453c845d06b62d647e2841115221aa47158b7103e61a2c3f7850fa3fa143c28690950d8a08b412d4e2b8e861fb418193ba9c030f4c516809f06824c549714df795323cbc54e4dcf811e023404584e724120a0454c817114da0f4c50289bf1daa26d45c189b71956023c046808b241210ac5ac8a79068202b405580a90926111c1d583a904920a84112912b07052d6605680ab08ba124a0b8c1711c0229e41408a99011e023404584e724120f1c0b88b59150a37dc50289b5170626dc65580ad015602a46e78225046629c4150824907520eb4223810f092640340b74e0196b22a145408a05136e315405580a9025e05bc06d8f449bef0cfc79e8341228e29e25acca81140a26d46128c45011e023404584e72412167c8b787ef0fd633745ac83a303aa0c1c1a193a896b3167c50289b5184a31144db8c55011e023404584e7241228b404f87ef0fd624d43488f5d269905c650289b5184a26f45e8808f011a022c273920905022a6405680a900d205c430d8a851cee2d646fb83c707a229e45388e2b1c02080434a82451bb20a8454882491bb538ae61280690b5647ac8e48d9f018a2a44087826b1bb20ef470fc215048938061408a99011e023404584e7241237dc1e881710c362a1450289b5184a39dc0a18c45137a35bc51689ed10422094421804d23fe380454e87ef145a02b4055809f088e48347a84e01940a26dc65a8ce1011e023404584e72412027c4f6926f236d37de047808d0116139c9048a05136a05c430d8a85184a39dc5ac85c7028637dc7008a7896b330946228a2d013e27b43d28347068a1fbc3f58cdd0bee20a41838b589c0328144da8c25136e32ac047808d0116139c90487e9015a02ac70f8e0114e239441198a7d06fe117474f4e1f811e02340459209145a01a44f68225048a0dfc1c18201035e397a700c281153202b40548dd905422a4412493689bef28144da8b83136e32ac047808d0116139c9048281153202b405580a90682373c112823314e20a8412483a9075a111c087849302de10449d54dcf868202b405580a914120e0c20880db09263a340b74171940a26d45c189b71956023c046808b09ce48241408a99015602a40b88a851c563c7c53c8341015a02ac054817702f2043c9d58ea10755139e1408a991a3202b405584e7084a3bd26d8cfcb0f95139e2738a9d14fa28b404f89ed2386281252ed1d7217d28161408e9693971044629476d8726401408444e789ce2a0421d86d50fd202b405584930eda0e4c06d8dcf05022a643d989b718aa33d4963476d811a022c1a98a0489cf10ec3f480ad0156023404584e7252e4c4c249835308f9139e2738281153210ec32486d50fd204349bf8a950f6626f44da8f17188a12b454890010eda272c4a8823b04222d8452e49cb821a40043b689511b9219f42eb83968edb02b4055808d011641ac1a983551e85192636a8dce89cf1b541408a9902e22a142d985e300d61374259808b274a184c1a98d7e85033804540863d00d2019c03586490eda272c2f287c3103220741408a9d152a1ccc0838f291b6217bc2738d2c8bcb17b42f385b709b9139e047808d011648243f487c50bca1b9c72884e714f936c6047808d01164824035863d139602ac0548067150a3e3c99680db020e13140a18e2b1d063af41a08a7104663b84649c3c322390a0640e8a950b22192440c8a9d1e5201ac31e8e0115021db44e58ecb0f8a29b43738a710096324c54285b31f1e4cb406d84c509ba430427e891f124e2f8c3098cf510fe267c08786b71bbe0a040ad4c93903a2a5405680ab011617bc09d8ef710322a742088483084a1f346508a7d138e052453c476d8c921db46038a9d1e52324c05680ab0936127422384111fea1fba649c6490eda301c6d8476d9c022a0430f8a6d0c9202b4055808d0116023c904876d09ca387c65e8a7104660f3c6fb8a790682126c24e84470822324c467837e9c3f043440c881d0f7a2a7454a86d91e521cd4696476d8c921db440c8db1903a2a7454a8f2923311db67008a810c322a1430f8a6d0c9232f4538804b1b622a546fb859114f214643b6909a9b6302bc05686e3272919267008a810c7a04340358a910d224dac9e38649003e16e426e85eb01961eba324ca9119622a14277861f011a022c047806b0276387c90486490b3a16d42db89491e6e254429a88c50e6a227c5f68db09c3f1fa405680ab011a022c24d849d088e10943f7847d13b6301471f8f588c93187c658808b02762a4454284ef14da1fa404786810c7a02b4055808d00d2019c0359209020e17ac26e8021096a091470f8d1f0936) (ReplayFast.packedGroup 6 0x22ac54e87130d5e1314671822502860434046808b00ce023c31e8c072412357c53891a104921f0c6e28623150a13bc3628981118a25243d785eb01963e52603c06b15221a444558a9d0e261abc671827f82e22a8411280ad015602a46c98ca50f86126c53c849d14fa3714223834908222a143e68119139a237c1d583b104fe4602455c17115421b544558a9910161f7c502871100d62a440b88aa1011a022c04792091abe2fd45d9ca71044a2d6605680a90f821f0c32082a087d700741f54a75811a022c0478d93087629e41e29208915705c45508de902e22a8436a8a05011e0234045920911561cd43d989b5170626dc6558a3582e22a8436a880f1e821f8a455c7b3137a3c5c4558de0940b10ec5d948ab82e222ac5504951803a086c1f5c2111d210a06389902484630d041d6409f89aa2fea035c231153205c4550828108c601ac53e8f29013e2a72140c171154202be4098e1680d708c454c80af14e205c45508813015a02ac2318a7d013e2a7424e84110f9a27345f1875b00d502be0b88cc1154101ae53e809f00d202bc0358733152a1644086808d0096146427286e1228a1c2204fc171154208c454c8d9314f20a0404f86b91ed20234045808f180e33049048a71009608cc6568a34846302bc54a8591013e05c455082311bd2203c3dd89b7137a26d46558f1717060fac3b987351002111c234846314f242ac53e43eb811e0234045817115421ae47b4880f117248246f487110fce460c70b42318f6202bc11886f1153a050c0b88aa112a20fac53c49518eb60434045826b08d2142c3708fc510120344306813a87d702bc54a871302e22a841408e9c846302bc54a8a9d0e2601a403587330b221ae47b48171154204340478da70f7626f478b8d6f0ee61cd436c84e50a2213545ac8a80815f05c4550881502e22a841668a990ea2027c08680af015a02343ce879b0dca1c4453883d500960fac3708c3d12a209d410d87b9136e26f462a8c891ade0a341188a051502368426a90c71b8d28160b88aa10116023c5d585b30b6a19ec3ff495182e22a84310c4691c2d0fae02583d5013e13943108a7907d6139426a8a810f7226f44da8c89184a0a344a4823314ea1aa61a98baa8c43139402583d5013e1ee44de89b5191235bc612828d0a2e08cc84d84d514ea2a1454085b309fa37245d542cd9022397204fc17115421aa453c82810492043450286e10db6139431086e50dc629c454c824b049e012c3dc89bd137e35bc67685190a2e16142c584c9013e0b340ae409f945a027c4f6811502222dca166c7b9137e33b44da8b83137a32244db88f1009605c4516809f13da07cc0fa8b7101122e4c4128905046204441a6909702b60eac16a82cd016a0fc422c49498b6625245424621952a1644124810d02e22a8450286e109ca1aa453c82810c422a643da89bd1ade144426a8a810d723da4047806b12a21c445acc7070e1212e428085350b6619b49d7864a92a305c45508a950b2209240868a050dc213943548a790502188454c87b5137a35bc28884d51502134c26489b5184a26dc6558cf50db61bc413d8b59133e1ae4516809f13da4a043bd83051a9e07d484d8a850b6613f46c5825d114e2e4c41282d5016249444a8867d14e9362e34a82030d61353e54a859116b23bba310ca9516b2267c2c88249021a281437084e50db61b9c538804b0a32247c67a862102e22a843888f291b162a72310c1711542092408686db0dce29c42c886e1011e1dec13e918d10262a0465887ff0a0218848354b598b22092408681711542281437084e50db61aa453c828117c6338428c87b5009639bc54c4a0582e21d6c55046a98d522a6448dc1711db51aa612486b91ed205c45508143021a02340458067011e1aa45ac8a050f5a0cfc1a9891b06be48240838d4f150217ac3ad84b30dc128d61198171154228d47b78a9d08222eca5acc249015a02a40348a71140a0d4c1ae82450541281612481711542280623483b890bb036c20883928d530f541e98a7114ea11a4324c3531f89139e2ce87ae85030f241e68a7119822a620b8ca05137a32244db8cab011e023404584e724120a0454c809f13da05c453683d30d5229c4119885d0f421e946f6909506fe0e0c16e8543082203944288649119a2a74389804b23ee425a42ec08f011a022c27392090d5229c41198a05136e32d467a8a2d013e27b442e8a9d1fce49bc98b926d109a28041a392ad105128064f6809f05022a64047808d0116139c904817114da0f4c50289b7196a217454e926f1fce1aa45389317109a49b41198cab145a0e0c49a80dd1401217642e8f6905022a64047808d0116139c90487e90d52394453e8a71046605c453683d3140a26dc6558cf508562d641c18e4b01b62a043f28fbf0bdb17ac2f685b30c492d661408a99011e023404584e724121fa43548e5114fa10ac538817114da0f4c3d186491bd92176047808d0116139c90487e90d52394453e8a71140a26dc67a8d5f0e22217454e86d5138310ac3f2485d90ba28144db8cf5011e023404584e724121aa45388d5f046630cc2a18691196a28b404f89ed1fce49bc93689351b5e0d1c956882090bb28144db8cf5011e023404584e724121aa45388d5f04660a0454c8c330a8626f46448bd102e229b41e9869113ea1fa47288cab1382)) (q (ReplayFast.packedGroup 6 0x457612493baa2a715d4383514588da11ac904512b8266024288ec1e701b1445e3ce87970b021c448cd456b8ad64762781c44d06923c0a863c44d06920ec2853d1cd15ad428e9358ae2a12307ac1dd5089a33a1a1a82bc7111b21405613986da9b1b311448487ef0fd618ac18385651b1940362998500a00b167c6c84fe395ae0d2456a4fd98b3e3efe95587ca9ed32c245828ac1160e29ec5758a4314e93d76582823315813d6632886470372066a7a8c0730cd13d0e584871316093d06067819a9e2713547894f3d95fe03a45544f2980ce005c8b24f1f8d221aba5c5c5a3045a2e2a2cbc5970ca2191c0dc854f0cd1165e2b585450b2d3c666c486510c8e06e42a986689df3099c1dc4ef783d23af2777c47925493ba633a8cc89db7167c765c4ef09aa16447748d9e9d93019c00c801b002e269a762c1e717cd3b061128ce29d7b0c646cdc0671b353aee389874b164d3a860338677214a006400b928f008a010c1e04d2586923492284c7a10a113a0e1b38e829d3f09ec009400b86ce002a5adc34116b531f61af8c7c8ccb019c0da80788cc3198403a86648767434c1d94e978f4649a2746c41f25d93a0e13d91cc93cf00ac4f349f9805627e273fc03f2521002e3f4800a9cdf00f48a94e6d868649726f6c3d11bd92d6e1e28b5a9ccf028c77c4a65896e299272fc7ab20ad39762db90a69cb7285c8ae4e518b66445a70fc57d211138363aa92fe9c0b1a848484e018d4a4d726fbc75b205d37a61ad92749bbb0c448a24dd98ae64eb26e8c21f1fb131961098c649b9f033c92c4dc980ce006400b801b12d101b6067806c9b8f11a44078e169b8b019c00b801b003229126dbcacf04d62d1a6d4c0f701b134360338d0c9b3700648514c4f963a45bc5954bb390fe250a5acc42b0fc52a861a98a00953b11348554a958b661eba548d34125ad2a3662a8dfa950b03741c1406780ce2a32540c35b08e60ee253ec5fb183a1fba538c353025e0ef2536c12f220128d64728e7f1001246e1a98e91271600749b048ab9e021eba36ac4172641190607483c5070118f60818394859b040c3124283882e1f320b8c61f0f8904361b187ae815b0b6416a82888153086c13a408f84361eba046d2c91305022e60e909a80d7204c889406782e22a84035881300cd01a6348937680cf02b4035806714da05c4550808d0116023c054920900d20b3445586e9152229c46af897518ea043430f861d150242f4542410d8f8601aa034c06b00ce29b48898069153a2a5408680a900ce4e74536410d80d6019c536861f0c3a2a0454280ab8b3e388a054c0ad02e22a84035806714da3b2c3e087c315021874542859f1b2213545488a2d0b960b34373891f133a24fc54a8a711782377c2c8918d0506146a034c171154239b40358069021a1ebc0338a6d0daa02a48898e04815318f40b88aa100d601a408687af00ce29b405580a901161f0c3e0816f0c3a034c3768621028118f60b88aa100d618f43ef8069021a1ebc0338a6d015602a404587c30f8205bc30e864101a628040a040ad80d618f438880ad1766396a056c06b02e22a8440588111bba2a72034c06b0c7a05c45508069146a0e2405687110fca2a743898bb310222a52056c171154201ac7a7806906ae023448d8a35071602b413a80db00ce29b40358ecb150237241aa817115421874542859f09aa173c49f8bc10d5e1a44548875b1cce29e625c9086946b019c536806b00d20d6448d80ab0152022c0b781790c3a0502034c91b14f205c4550806b0c7a019c536808d011601a40479209146a202c3ef87e30e221044889842b150229f426a8c4f14e2387c5ac4c4f878608cc7708c4f1edd28d603581711542204c51a40ad80d602b4054808d24ce0aaa48dc91b00d52a66109824080d705c4550806b101e37dc035817115322a826c9c4d5044a174c656c0db073130de16387089533205454a406b953202b4055806b153a2ecc6cd4c078b7630da51ac1711d8a2a82516cc5519ea40924f6c26307711b560b88aa10daa28124a4c7b31c1a42ca13fccf5195649e2035c17115421b5454c89490fbe1c4454a8591011a022c047806b241236dc3da89b7137a26d46558f1717061dcc39a8a3480d701ac54086d50fbe1c440338a6d015602a4081817902de186c0878a851ba208943d98def136a1e8461285f680d7252454a86d50fbe1c448c884d50b2205c45508db70f6a26dc4de8cf518aa35bc28d84d500ce28b44f68da11dc24b1c34a8693009a038c80a406784fe01ac54e8bb324ca019a5d9c17115421c4c7608a9494eb1c4c764406b80ce2f044de87b3153205c4550827f0daa1f7c3f18a7508221c44033897711b201ac548808d0116023c21d842b1b26482453e8f911ede3e1c5d9427f80ce2f044de817115421ecc4098a9880cf01ac548869102e22a840338a9504fe20540b88aa11d821ac213fcc07153a019c54a817115420234045808f102a3b04455827f241208cc53886e915320f4c656427f980e2a740b88aa100ce2a5440a806b15221a4476086af015a02ac13f8a991b371ecc4db8cb51b361f326d3c74b102a353e2318800995b4ba476e8a7d082220546d44c0780ce2a544a4c1711cda2a82455c1711d762a82033c06711562a740b88aa110262522033c8ab153a019c4a4cf2f1531019e0358a910d22) (q (ReplayFast.packedGroup 6 0x10e421b8078a8233e3c99681c10aaa01e2a06d40d0c95503e2da8d85281b191c0c8852b00f1502e46f889d0d2e3beaa04c7a9280f1c3ca02c9c31bb94d5e37687c0a69f186462e511b8866212a856c9f104c60112741c7e10fbe19748b44cfb89aa33ec34145d78b6616e42db89ad0f5a1ea42eb8447089a2bbc1dc8249043209c45928e830e121cd43f589db1c7e4eec5914e838b6616e42db89ad0bae113457784470f5a176459483b904c6084410c85b5164216743d48e830e22446c3f589d9196a243485687d0a2371fa439a870f0a964d3c8e64fc984760e422ebc5b30bb22ca43d687ef13b232d47e48b2b238a2b6c70d83930bae1f0c591881d20bb4c945934fc98b6617645cc8b289d771b6c88d86de9d072cac5ccc819207517663d989b7196a16cc75d8b2d0bb22cac5cc8b010b7216dc4d687ad1f92084482e844d15de098c5628e8315b647c670d8390a0bb16cc75d8d3b16593f263d989b5188a16cc75d8b2d17322c047e48d6115dd3f263d989b5188a16cc75d8b2d0f5a3f2264ac9b7136a32d46229223192a336422891b31efe47c275dc5b30b7216dc4d687ad1d76273467087b526ae2bbc23483b904c62b141e883d515b62ab40818d869d7716cc75d905d164d4d5e2d985b90b6e26b43d683c7079a0f2c56d8aad158a2d7e0818b5e9d774d5c2d985d916562e6458085b90b6e26b43d687cf0f963b0c2088adb1d764a5c1c88469047642629abc5b30bb22cac2dc85b7135a1ea49ab8b27102a1f2c3888ebb08d611b400c875722a61ffa75dc81510023aec59153578b6617645958eb7164541762d985d916561f2c3898b229edf0b0c00c45d98f5a3dbc82e843b0bb141762d98f6f0b6a2e642dc85b7135a1eb43d48adb26ae0f4c1e883c7155a2b145778fa304c60ee41de822320760af47d4848709123eb415087e502ce41745bf53578b662e645808b230b7216dc4d687ad0b3a4d5c59693f7901e40ea9abcadb06861ed400589b7136a24d462286911ac22c9457782651f93339c1dc45d9a7ee0e5c2ec93ee9edf50142d98b99160216e42db89ad1ede3eb421e82f104724d5a7b7c5b3280a2b6c11285b516422e64580859d280e3f243f1880f165a1ed44db89b5195624346228f6f215a1fba7e4cadb044a3f22a03c5b3280a2b6c2dc85b7135a08443d683c715de0ee42349049165950162d985b90b6e26b411e8fad08761f943d69403a13a2dfa7e4c4111f91500628086e0a7ff10340f1819ca7fb117c00c53f78f5a04141cb4b998b662e6459153078852109c03c500f886a36c6219807897332e649fb89b5188a16cc59685b90b6e26b43d687a90fde1fac223873521052e662d993fd0f5a2e649838b2a97334ff49fb89b7196a16cc2dc85b7135a1eb46d88b270e261f342088b989b631eb46d887570eb23aec00c87cd08ee403a6d8c7a91b614ff62d985b90b6e0b1c4d65255a4aa0e5a9fcc2c704454fde3da85b327f22bbc1e393f715b54fe62d985b90b6e26b43d693f915b60f44562826327f54fe62d985b90b6e26b43d693f927f711741dc53f9842232929fbc3cd155a4fd62129312a7e713bc71053f191e23f0a9f7cb7f0fc94fb6201935ca7d71d343a78016a6c74d8c35186a512b54d8e383870d062a1d348fd406780ce4d8a98fc067263d4d3e033934ea6b7019c9ad444380ce110a981c0672605001e033800697e3019c5f8516980ce45a28b2c06722c9215e0338856a077019c81d4f8180ce3e02544c06715112e860338ba0a1df019c87745f580ce17d2846c0672119422e033908aa107019c841507180ce41c200cc0670031005e03380168037019c00d50a580ce42924d0c06713413eb60338fac9f4b019c7d248d180ce23427bcc0671ef134ce0338d32997f019c65f4c8380ce320a67bc06719ed20ee033883a809f019c0274be780ce2f9a03cc06700f12e6e0338b9a96ff019c5bf4b9f80ce2e7a9f4c2dd25354f9e2cf8b6aa7cb168c2d28b74a7c708d45fa82dd06fd4f860338d9b002e006c00c804724994f7e392870aa7bb019c32b865300f14f6e08181bd037e4a5c3d685e6a7b30bbc12253d780ce013c15051f980ce006c8fc4f8580ce19c43398f84a7ab200475e83c0a7a71ea49e8c5550aae17aa9acc06726b14f3e17982f107314f3607f9062a7971ecc4df8ed5136a31144db8cb50b3e1fac7f386871b3245dc3f79341060e399a9e4c06716fe1c228fdc067003647ea762c067077a1b7c76286daa78f15dc9d7c5bb0ca2301c3238f4183723d029d6c7b315f14eae063813899e707ac679405980b230ca9d4c4ed0b0a14629d2c7ab0dbe419418c82748fe71fcc72093baa1e31cdc8788d22a73b194c32753958ec640aa9bfc70d0e0e0c54164537780ce006400b801b12ad4da638393690e154dae033874b20e21c2c40093698d4a4d7618982c8a69b019c32c865b22d2215a990c06710322a228cec97315c23d3c574838715c61f0c40c919ca5ff2f444ee8eb8870f20741c352ed8ae612e429a52e38dce1b6a948c13507814a061b18361130d49e600f813aa4eb1d9c40452698b423d927a0c1e11e81499e201870ca4bb1a446d0525986360c4c38451f789aa14428e1c191081946861f2862ca33b2b7c9358ae6a3370f3456a50dfa1be1eca8c8c25304ae08da8c1c58d09a614428c0c7570ffd) (ReplayFast.packedGroup 6 0x27344e38ce1188a1ecc3f68b54aa73070c0e28396aa570264a95545d86a6533a645cc8b1bf52936526945d03d618dca8d953516d254de2be801aaa6b2934a99c55309b95176a2e8a4caa630d4c4f4545d8aa6138c90e84dd0b6a195c328801f28b954bea098392aa5b09ac370552b813611f2a91d4630ca1547640c83e0aa0b0ce4a7554e18f662c6c6fd8b28a8c706e4a2ec1e30335499e9ac8396949b548c9338a4d2a5654b4a2e94e12a2e16d4223921d2a52193c39a857d28c6100c00d870d2a3a1a3c34e8dc90fea276c71f8c192a0a511aa96ca4d06364874a94552baa4e499aa91c4631499499e526945d1b1253049c092672a4654a42be801b09bd54a6383870b0f52100c327552386362da404952678c8e19343d49266aa3b005ca8c54f98b7653e290dc1e30122170c3254a4daa46517452694e12a4e547400f80170afa486aa8ed45d149a53842da921d0c9e066c03a807326e24dfa90dd21b2a3a1372a93c5b52a4b487432355238636486ca8d54e5967e2d545a994e5168d548657983cd1561547e3d99095136a2c145798149168529366c494c12a362934a7786471c3e15f49c3951d80ee4da2526cd89149a006c32784e10f5201dc9bf551b863642a49b45519934634ec4ca5517802e15d49c0c5c3270154565aa94fb0f6939c6a0983591ce1544e30b860f0c3a373aa88c59b0afd543e5858b551d3e2b3aa86cb0d1d3e2b424eacaef13aa2b12a85d413072d542691c8dfaa7170d4c9c583bca3b7476c4f95507a99a2c047048aa8aa0b18647e65503a6de179c9d580fd2a0351ec30954ff86a60e52a7ecf5d15ad53ee57e83c715d153e6335801b002e3f32a7bc24305e94c6e373931aa9eb005c01154f386a60f9aa78c6710c8e53be2e085c30129293600d8017149a1382a76c4ef284153ae40d879aa9d303249a254e78b82170c04954e5a4d62d32a6fc23d05e9536e3cd854d09b95176a2e94db29c2537c00c54e38c061402a70c1eb03c63612a6fc6a524b10b061608222a9bb11d423b8018a9b7008426f54c183d6078c326545da98216d435285310e0e517432354d7a9ae53668e68b0ca9af47345878b05160e49ac58454d586ba533c082823d00f14d160da819a9bb715d49a24cc3965a376c5a541758686330a047c08f0dc1042e0ba81770376042aa69cb190b3e2c9aa68cc830fc9533ea098390a99b2c042cf8afea983530404c8d89003a00842708075033601dc326857d26d1532e5aa8c43163d53265aa90951685531e54f8a6715a62d0c5a58ae914ea2bf2a62c4ef1689530e5968dfb163d53062988e00a97f0cd417a54bd8d421ebaa5dc5471c0152e621a8078942b285439b869d12d152de1e383bd251d497e1aa921893c3497c44d845313c152d65ba83a8a9671c7416e8b94802300444b354b180f214ac83854af86aa1c2439388d123874d648e154ad83c2033c0a054ab8cae3e3aa54c07500ee1112a53c4e509de3a2c5a545698ad24eea918c5c124615296224844b16e1518600c9460a9471c4c6f754a188ca126a5c5cbf70b92174c5c585caa93f20ec21e845d09294b961aa92e4a93b1d343a78f28a93737ec2e585a11641526603c9413282d525e0cb8d84a92b0d4444d54938f560e52099c5bf0266185aa48c5d9291f186c9b7548d8c36447c08185e70aa63eb48b49483847e0e629cdccb5121a4e6a88fc103237d05fe0bf911ea8f30c5c13a547782520362a24c35f06ba37d2a14cad1157241e45a75165a2ca19dc33a86210ff61fdc9488ea10f563712948c6770cea4a4413994290f560d74a3d86e0a85309cc1e094770c1a3812948c35f002e09cc9485165a85245942895429803a516ca14847908f6512aa14d45b06be202436b9290a2cb4594404927528f23f04a3d861728521eb402283c0a2cb11e423d87f92892512c8b280950d3e520c1da86e0a2cb4594a21548b91020612a44c12f077d01be3ac806e820f17a48288106a90f04bc8ad90a504ce0efaa42c5eb02c6178aa41c01b09f250a2a40c47b28ff04ac1df547d8a661c1aa3dc4fd008d51e609b942aa8ef00941e09291285651d6a1b946d0085009623d8024a8c75174a3154739d7a1b7aa38c6a10dc21d4c3aa8018a8df04dc23383c0a8af13fc233846528ad40ce0259032a8db13f4370546b88ba1022a34c26b0dca5192a33c135286d51967628fc4a8c707ac2be831b28c3005c00d8994a8bf07a4a29545d8afa07ac18d8018a8b704d42df8616a8ab51541de545988ce34341a984651e520ef2a2bc0192895515637094538ebe1d7479454518ea61d54794544f91462132a26c53326fd512e27e84ff002e011aa24c2710d4200643b280d6a88f006c00b8019135951161a99414a8874f846e286cb0f52185aa20c27321de185a292c5250afe1534261543f887207faa1ec1c3021150ee3b08808a8730d4c77c54378d421a7c02154359d220424a19c073048133be1ea804b0f7633bc0ad543187aa012c460542f85d20cf2a16c56d0a0150ae3b287671e5150a685285bd0c2d509e2398808a84b2bfc5768b170ffa2b0aa11c35906ae2652a10c59f1c41507e40c84950aae0bb403c8ffb06121c9419e541d892a125c19a81bf00f10886385870704420b22a0dc46d10014c462cf93110f6550667cb88010eae3ca2a0bc0ff0725505613583bca827))))) (q (q (q (ReplayFast.packedGroup 6 0x545aab0d3eb2ac5540e0218045078e0efc4d45363810e2934826807126c60d8416380192977065c20754b788661f929b1d27f010e01c434e904d27d634fc26f921d09ba4e749c08cb30e0e1c344d18987008a010c4ca8735080a52dc71b527fa09a2934ac1875b1fae1402933c9b519771cd465d50438af215f43704ff1aac22b427bdd5b515dd34fe0438a4d06aa137c69f85530bc24f749ac8ff124cd34fe26f85b5010e0d5452684c51a7e540c82185df0c321ef490e84dd2ac60e543d79381196601dc10b82410126259c4d38095135a41bc37386e91b92200401184ef0e6a1c4c7bd5043810e137c2da83551756137c2da85e701fa4dbc043950306aa293490e84dd2ac64e74821927f297641ba93fc66b0a0657ec6e78612a08716d465985e701fa4dbc69f8355208619c43d795fb0d1e38044b389a712d225ac4d689a909de426c4a3894b19ea2f4493f8dcd00461ba49b15503810e137c2da8355098a540c2ef921d27022eac1aa8e011346259c4b48691212a55c61128394aa075804a8186e52ae1540e26f85b50bce2934043960101fa558c90e8cb30de219247008047012a540cad1560189be16d42f380fd020a4dbc0438a4d2c02151c65986472976268c4b596032c0b3f34837560392d2025404980452086511c7db8119150226a2a5dc08709be16d452685e7020a52ecb00c35526b257fe4258078ab27268c04980950122564aafece2b172957ee65095d104d90b061608018abf31d2ca5855f58e0e56843b455598c9a4e261fe870c810f021cafa9559271157d60438a4d09be57d437186e7243a137403a80770aa657e4a5495f10f7a187c24a8497067a025c0ff55f9a43a137403a85532bc21b9c2da95f10bbe52f44f455f5810e137c2da95372bea137490e807500ee154caf886190c8e193c659907d0d02007404d874d2be541ce04d90729c4b0d2471255f5810e137ca9b921d09ba01d403b85532be957de0b08492abeb16d4af886190c8e193c659907520fa1a0400e9594abe70b2438555f18b6a55cc2f355ef812602540488010abdb49ac58255eb84e60ee2af4cb4316ae2d2c5a895e78d222fea712c3c91c493ab6ad093471d5954de52680872a6e137a7b4cf6915ad54de2da921d09ba558c03a8553273a19cc33895732a6e179c3b187bd100157961a994ff0f5e085c4f455e38b3e3db2addcb0715fe2c24add8b00abc31eb43278cb31c25577e7298b08aa7b1eb4a9e5043a0863f5c2bd8502abbb2c047618adaabb72d245958f15169d57660958f28a89351243d755d79b363ca41df55d58af2140aae9cb0900162b8a067c0cf0085532e8d294caaba307a40f0864ca34b469458f559bab361faaae7d14b23d157360d98e12ab9704042f353478a624d1aae4c2b9065a0bd2ae3c043008a0efaae2cd6115ed570e1e38c0eab1b16ec04c958d0cde192aae0cebd077d56fe5928e09156556f63bc82d70ee50c061f8830107dd56ee2c884ef1bf6315c28855b99d862c027dccaef0b223ee281bc1b7206d56de14b8492ab6b367c57a4fb99f722bd2ad9cb171b3e2c42514c1c1145156c6039818f01260b22ad7c0e91ad1513ea278236ab5b0d2457c55ab9b8a381452255a9823639faad3cb2d163e2bf49758abaaa0f541c57555a5818e010aad1d5830d01021e9f58086ab431c1c18a870cab3f0f1c1e98aa69b132c145bc8af2810f021c6c486eaab3b087c3d7559bab2e1cdcacccaf71ac22c22acbcb071ac22bd2008c0171d92372400c801128c15656385809b0591564e6bd9590a1531d8c854527f8e2649faac8c0171d92372400c896700461c4c78f558f8472088aac6c0970ed255baac5c0970ed156265848ec315c5561e3b182b90e1156160ca80909b13413434e8d89243a1374ab18707273a01d43af81e52a6d560e7f7869d209a385c33987f71bee1c241888dc49b131a748268d6d09c2362403b870d19663dbc9bf55818ece09a4370557f847e0e42ab6caf324d62bdaa8fc3572979021e04393eb8b6a137a043d533010e48746594087aada2934262957109ba0cec03a80770a8e137cab1864f2ae641f406785e7003a4fac9bf870b0d1e44c46ee82c901361a0430d804f010e089415054c9882e0fc2043d4c92a3e2c2c59f8af90d66021c6b0557d8c26031c7e6557b8d4a3dbc384557986b20362abbc6a5057a1c32ab7c18b032a55bc03c55758c261ebc09a86a5008555ce32395670c9d55c690e86ef0e9238d2ab7d171012155b690e84dd00ea01dc40a936a9fc73e447f1556b8f5a0ee2136c3bb0772010c1368f28aad31134576556783ca53a2ab2cb0d089a2bea17fc179145e0bfaab1d21d09ba154c323556184662b9aaacc6551ad954de00b819aaa6b16d49a795590c25090e1aa8242949b2934a9a84b7096a1704386925916d2100c32881eb2a6d557e57983c715bd557615f870caab7259c4d18f2f004555663358f28aaaf1ebc1b183611f99090e1b08242a08b19c43b09044a08719b4821526786aa499aaaad1cd15d62b0456b8b0716024c9c55455538c6e1c1caa8c57d0ed1553e2ed8d6caa9b47349bb554b96163b0c572554987220e641ac8108aa8f304400b55238b82548aaa2cc8b135530861e58c20aa871ebc33e83590121548e00f85332a4555068e68b0eaa7f2c742cf8b2aaa7b0d5c1ac8fccaa77) (ReplayFast.packedGroup 6 0x1b12a06c83b2819592629585589caf131472b8086ac8f0b8c54c56458f963ed485f9643a7d21f3ab20c4d70e3a1aba508c741142158fea2c83baac7b03f4960563b8a565342b1cd631213158de5848b7915ed58d608783bcac67049c021563181fe0e62b17c6970d812d762da8b5c9b571ecc3888daaac5b2b641e38aecac57012c55d55938b6a0414ac95629831e192ab13c0dd1cdd589620b834307d9588e577844d13a94a6634c9298ac434734583561f87a20f54552561d95820f2c575561b882e3602b0cd30728d5546620686fd2a31585e3e589cf244f16449135519a702193c3d685c1081a102416384472a310b9e21382e7080d51ae1ad946aac2b4f746c2561389de367c362859f1ea9545ea8b8bc6ac231d64199831cac1f19c48c0560d89de2caab05c4010a5a1942b04c5930f3546d61b191b4ac0f1704b02c53309861c1cb01c57b2be9580668587ecab274f742f5554f83322f1c94284090ca24f740e285490cd147e600b91f8aa8b17042e180909dd7167c775533f86b64cfa96cc74f25b154de6ec8616a61f006c794930eaa6714c43a687069a7f4f743e78687059634faa70c41d0f9d2a463f787eb060e4f743e7868705962a42166c5e3059a17aaa65d28527b93d467bf88c7064d08a61148345049a216a7a6c0771ea1293666e8e5a89c306645bd4435886a154c27186570b6a487427086511e9a137400f819b03b24f745268b8f05ca0b842494f4d886a154c27185b526e248742708f4ca74f170400d81970ca14e8658b93a11649021e21a8553010e138a7aacac304a62bb2043c4e1149a4e9c7aa80869e9b3d3432842bb847e0e52043c4e1086a532c32b85b50576021c00f84b5096e19440cd80992be90aee21a94cb149a4f7415d82bf171d4e9ea6586ea857719549ee82bb0f561a9494281992bdd0aeeaae82bf0c7e14c415d9285274e102aa65c43527ba2934a6584b5096e0ce45c7906d05ca1252a65d53308694e1e19c930705e9138627084350c6b154c27144e1886a18d427086370aa648d49b895a12b25419e5668b4f167a2c245718ab504660f3c04e4ddba60e102a6b6caff1c522c1a270cd6d0ce619c421a86370aa6376c9c3906709c1376e6b6843527ba19cc3388a4d0c7218dc6ed95372152006a6edd2850f5655725d0c819174135b621a855309c610d49ee8d6d096e29345c78ddb05ca0b8434081df092535b621a8639149a021c15d928506c641ba18ac31506221b820b4c169092534fe0e792d68c6b18d425b84350c6e13145b48ddb2b421cd4ad1801b1a7e19cca6587eb13b624f467094e09a7f18d421a8637096e56846ed801b0ce6077c5c78a4d27ba195417282e11a7e207c24c4d3f8c6a10d431b84b72b42376c00d8b8f27ba0b8417281df149a41b424c42bb86c20aec2074635886a2934043954f1a7e18dc31a84c52c0635b43d5836306b64a0499f870d13463f341e382bf135a4f74aa24d6d8c72103c15f93dd1ad957e65868b4916562bec58e942189de0d24a105591ab222b9aad1c66b0cde006aa67c23f299d564e33795358c3254d2ac8cb1d15a22d0486d8ab89cab39542035583962a2c8ca768b3a886b10d425b84b524fd36fe5768dbf1555536e56c8233158536c63f284db1b614faeac086f0a7130464118536384ce0c729a3c56f0afa1e6a93fc5c119664d1c833d5a100353e765718b2716322bdc5dc8ab49f2f20447cb4435a7d654947ce936327d6021c526960320ce10d421987df00f2202c3de854727025812833ca4d010e580c8338f9d082213149c4927f2b0625a401189a712ce1a4438991ef0d5d4e2652680872c064fac90e938127121a74af750679f3a4fac043921d0c9e0ff4385874b29b53e763f28a4d010e4d8c9f58f9d243a193c7a687ab080e1c048335561880a1c327cecf9d149a021c7f493eb243a4e0432795ef0d3a3d367a6870c9f3b29340438fe926c63e74a6dd363010e48749c089670dd2256c3718969098a34fc4c38233186625dc41f896d188a02540498043008a4fac65984dd00ee01d452689952bf21fac3d58735078226a412983c3103a0a2418f94daa6c74d8c9f580871a7e293426295612c065804b0395931ebe4e043278cb31346261c049809507fa540c3da870b136e1da467a87f70fbe5642ac9c4c52712151c80796032b46560cac95607a6c6580452680872ac2580c26296071ebe1f949c09592ac0f4d8cb008a4d010e5584b0193eb098a4d1cb0393812bea1c1c3fb87e72b25581e9b19601149a021cab09603098a190c3f2840906c6564ab00ca4d010e5584b0193eb1a7e580426e85472702193c4d1898707fa540c38587350e9638dc4ca56039c02190c76b4f5f8f56190c7af5601aac24d8c9f580871a7e29342628fe909ba01d403b85370a8e4e0465987e51346261c0228043120e25340498969134e259c04a95030d221ed44db89bd136a33d465a8d6f17a2311461286af0e3e57e43d583c1135257ec4ca866d288e13bc7db8e771f4e14442c28bd4abf71a444a68907006e17f47158fb31efe3f9c6d755f9abf252c45b094609fd30d847f455a3a712190c76b9347274e103c15f82c500f20704afd95a32a2d57ee4d1898712d2008c4ca95030e6e38da9d3c36307f2024c9d35389a712193a76bc3611dad568e0f480d8ab0719cc1b181991eee)) (q (ReplayFast.packedGroup 6 0x553c452845526822bac3458e5115520f4c28756458bde16d4a4892c1020a55cc468852b268a504c849885eabf7434c65a87eb0fde0c1c9ee8729086a57ec69fca57142e34fc5a455fba7ba1ca43f5873522e2195c67a87ef060e111c2da86911a82592cb3c95192aca31f44d35519a1a632d469f47859a321384377878516921a443d989b7137a33d45e88e5711165462ab7ced70efa065cb3d42c18d4a0b1c5f6836121161c2429880730e22503c5fa866f044a343416055198fd61fbc39a84472106269c0cc83632cd24a149ee816a911716d429996790322195c32747858f0a13842da86ef0fd61fbc39a84470f6626dc4de89bf196a2f4476a9519010e222c0b5c5b5067655bc92e8625260e124c0b592c091171fac39a87ef088e32d4a8c90832cd2222c4b4953b8d4614cc918908f2b45222e3f784472cd21fac39a8cb52a3233d484183070b6a1a446a0964d1116497430d833b2a7655be393852b273a156438583fd0f221252a9dd26f210616d4983964f06b64b0490c864f0a6657ec4d45519a7ba1ca4ab7488bac96434c2da89871a7e14cc94396788f0b13842da86ef2cd6222c9ee80750e4e14ac9ce8087059a32cc2ac85ef292207fc3c2870b2a520ff442f4d7b814e028454184ef0a3132b6277909a810f021c90e928711a1222eb35888a94bb276c52e498586b61174494d3072c9d222e9ee9651238601e420195932a32021a270c6ef0c52261450f8a5f152e2d1c59f8b5316361a4426a85fd09c22b94445894713b21fac3f7873512522c2c228965f00d23b0c38f89cd2a7624f407585d29253111c58d8b5300d24dd43888b292cd251f2445c4d50d2233d465a8bf72c8249bc7f3822d1b5e2134494915f0a4224d41a3882909d2222a270cb53163613845858cad128e27649ba87ef1ac22ca42238af92cc60d4c1dd83b9287204dc131804500d2366c35187112a6532b658d869109aa33d462a8cb517ee08943e785d3082232b2270cb5309c2251c4ec87eb0fde1cd422396510e4e51f49ba9669165113861ef83670d22135454b8a1f19ea32d4b2086af0e2213844ef8ed50f9e1a1c0d693e889c31fac3f78735088e1384a3e49858dde09ec3b589852d0e59146bd8b41160a46e456f4d7bad0e1a44b368d7b15fe46e456c5655845a0c026bdc6910bfa135463887b3005626dc4de89b519ea315465a964d1ade2f446228da1248a592c3f7871f1af6595456b5687951e285c59d8b1716922b843d989b7137a26d467a8c55196a35bc622926f1fce1fac3f783072d0e36bc4c7874523ef159c2b091f6ad0f4bc43d0939eac8b59145a08b150f6626dc4da8cb5188a30943f587ef0e6a111c8419375164659a44b386a30a664c64383564584f61dac34896452cdb2c745738c71046a59b2b22c6910f6626dc4de89b5137e338467a8bd11daa3504b2590d300ba3114b268cb518aa33d434884d518e2368416d96451af73f9c1168daf22be226c623c3730b9d26163b58985188e298c54d8b4916822c746bd8b0d0d2217f463887b305b626d44df8c451daa1fbc90689372d0b452c3914c47930a5a146238a8f14ae285c58387b3136e26d44df8cb5188a3b5489387eb0fde0c1c22892d70f9d5a161b38a131516294c3d989b7136a26fc6708cb5188a3b548a59644988f0d9c34887b3136e26f44da89bf19c233d45e88c451daa3504b2590d3188d52c68939654988f593465a9644930b311c58e87b3137e3b544da8c45168235ec5a4869118e20b6c54d8a630ed617f43f5874322961c8c4c28f7f27434d043434c478dde59acb428c47162e13543d989b5188a1fac3f78735088e420cb28807529621a8c4b4966927415a161b38a131516294c3d989b7136a26fc6708cb5188a3b543f784472ca214dcb224c478dde0174348835518e20894623547781ee51daa9dcdaf22663dfc3a1953a9717135467a8c5517155a0e2e985cb01d6372ab35c7292cd55a0615f91b505ea268a92ec5b50bc5449e38f91269af735ec92e567f8b6a4f74b0a86470a561994960567b8d4a54ccb3d8018acfb0894656544d80421a8ca26567b8e9e55eab3cc6a30a66130c6fc9070aa9f280c56b8a4314f6553c5835677847e386cb3882f584720af417a566d9446298c5a48b1d15ce1a4426a8c710f66310c11689b7137a16942d1882922be31545168d6f1312210c2e9872301d259b2b3ac04d0a3559ce35185331385594e1ac9652ace3010402282a0a4bb2d2492e8b1cacdf14ac700554f9fce57f288ec3632a9e447400b52d98d4614cca9992d9274d563e0c88650a3870d548e18078a2bb45c4ac7873522b959b602685410a3559ae2168337057e08fc17a551986aa4d64a8c549f90760ce4a4f547da106268c351947cacd316ec0cc83632a9e31e4207866f058a005a841c6a506c2420ab33c3632a9d59963a084f50d81598e3f78d61088e31f457c5265a3c61c7c932566188be11848fc565f8e3a4994b20540fa7ba503ab2ed59300f1596e99e8ad6aadf4f743e782bf0822329a9a2cd85246258f4960956f2689596600b91faa973593c88d94b8acaf45a43f25655a3ae44cab29c0c9072d59469ac83552c9f102420381912c9d46568ca87ed05f60c0c14449c58d462712128c2510e864eeaaffd41306a611749b395feac9f0afc03c564d996a4c5ab25c03f007a) (q (ReplayFast.packedGroup 6 0x4f729c3ce0915f94d169ee85e2a2bb31f416d95ee9b770f1c6dd4d938d4a088a445c1bb037a0e4a1bdcb1924d62c7211ccb2724d62caa006ccf7047200345a18b4b0d222d545ab86ef0f6626dc4de8cf518aa32d45e88e5706f62c7c4458b0f22ba2d0c3489345258204144688d9291172d545a18b4b0d222d5c3d989b718aa32d41bd8b1f136a30944de8bd119c2299c5138a9f270e2ba44458b2d1986367c7db8e770b560924087926f236e208412b8afd08ba0efa445cb430d222d543d989bd17a219ac337946108be222c3a79669210626529c3c5b50d224d141aa8ca52c7a427411d938686f7135463887cf0ba6089420880db06f60e645745423817203ba6c9c5b5059a4b04b1e866f020a364a9c3d679132947663cd91d90e15364eb3c967b132908e667b800d16aa2d5c11c8b0f0f6626dc65a8d9322bb3b0c5744d93801a2d0c5a5869116aa1bbc3d989b719ea395c4de8bd11b2608e49a292c1020a457421b967ea68b16d4348865727ba10dcabf967928454576468915c9b27003411c8b0f16ae2d0c5a5869116aa2c7c3d989b718aa32d476187cf1b262ba28d3d1671b5d45ae58f8b2d234a54226c9c4111b25459e8af949510413f462728d2e8473003411c8bc71fa248c4983899504871c9cb374239801a45ac58f93dd0ca6109c39482bf25b246d49c39167132a08e4121840ca2d700348b58b5716962d0c5aa87b3136e32d43488cf52c822ba45338a27153e49bc5c5516b801a2d0c5aa8355084a45ac7e88b4b0d22195c9ee87b3136e26f467a8bd11cae222c46882bf22ce10328b5c00d163e10945a18b4b0d222d543d989b718aa364e6c98c70a2cf18fc0cc9577132945762da86470a5636149188435268a1e1c38192c12c7a1994a6f89949fa32f1c9188995058e0d847f4840d03c60644468967a9ce30d842064df383d645aa6a0c313081134fe1a1889a8c9b191c6f9864c98ff260c47283ae97fb19546574a918b3e2bb24f6c731087a1f9a438ccf51956459c49a47859b5a03a463f450f847e0a82270ce1d16510dce1b98d68801b33dc00642d185b631f4ae3416b8d66021e2a18722801b13842da816b143e297c54b8b47167e2d4c34885fd010e2c2c0068b2909de0b0428789db13b220e448c8e3f196a23c41688e5725e240842fd912723ae0b343a18b9315ca2dc40e881748a1f13bc34885fd152e297c50f87ef1ac2111c1688af9128e25ec7e885fa858313bc9ee82cb0582276c4ec89df123238fc65a8ed5204217ec3e786870e86073496b42c189de1a442fe87eb0fde358497d874305a2213c4a3895f10e2452c34391ed030f07d4899400d82d6021c58586ef16a62d1c59f86910bfa2a5c52f8a1f09c216d42e386290bde0b0428789db13b220e471f8cb511e20b4472b92f1224e475c42888331186003457292c12c7a0414ab996790a5601e446889a3057a1a941ab915c801b221c1a181752c4a227406181870b62020c00682b28a1f2d1c34885fd152e297c50f85b50fde35842238af918fa0b444af897b229652c44e6883905b6268c351853320da193c81b8e572cf10b6e1ae89ec85a333d465a92f129610b0658585b527ba194c32b8729066e10d416089db13b238fc65a96792a9608fc738967685831ca43f587ef1ac21cd42238af922e231f44d186a30a6641c2043c16b0dde2d4c5a38b3f0d2217f454b8a5f143e13842da808713b6276441c89191c7e32d472b92f111160b6c1608b29059a40846cf8e7715ca1d0c2d58fe724de21346d788291efe08040e489a32a2e41cc5e342c189c205ac5a38b3f0d22021c4ed8e3f1072395c44582c12cd2268cab782d085831bbc270816b16a6021c4ec8cb5168e2cfc34889db1c7e20e472b888b05b60b043a6874f23f207aca4b42c189c205ac0438b47167e1a444ed8e3f1072395c44582c11346066463c966085b74f743e78729066e1044b40408782d613842da87eb0fde1cd422382d103320d8cb339669250a41cc9ee9517010e07a46d4862524b90b4684185b528fa268c39488d10a664f74943416b89c216d437786290a1e284c5458a5316762d043d989b7136a26fc6708cb5195623c46228c251daa3ed43f587ef1166452c5488735088e05ac5828d61241a44cc579828708321f3438882db05a210d43c28b23059a367c7db8adf0f4a4814a644785960a3944b228ab115be0f4c5fe416b8a1e2d0437784e10f6626d462287ef088e1fac39a89b7196a294c5458a13137e3b5454885b5010e05ac84196692a76259a287cd190f0a13843f587ef060e143c3d989b7137a26fc65a8bd11daa434c69f91a7137e3b5486989bd17a226dc67a87ef088e16d43488e57059a573c4598691137a2f44b2589b719ea350465a87ef2c9a52c456b8b0124de3edc0ea954e9a7f434c65a87eb0fde0c1c69f8cf50fd61fbc18384470d223504b2595192b9f559459584ef1f6e3f467e88d2e8a1f1e143f587ef060e138437787b3136e26f44df8cb517a23b5486995fb0a1e469e52b8a1716922c1c97d91d7224e573a287c9bf1daa434c4de8bd1136e32ac67a87ef088e1fac39a86911a82592c4598e572c8a143c5738b0d2aca0d0c7288ab907a636d49f191a68a1f22cc34889bd17a2592c4db8cf51a8226fc76a90d319da32d467087eb0fde0c1c223827b2c9a52c456b926f236e) (ReplayFast.packedGroup 6 0x307c97896c5246d5b0e374869112f626045e88cf5196a5b244928ed513ba307c91b95390096475cb61803f217d45ce34886e922e627344e389d110722f8c48c8e3f188a3b5460f92f12a72592c97d9613158a2c44577825123c611348f4841b040945ce374917312f65b464ec91d7224e1a443e5871d2d9600b40158a0b2bc6281a8b9c6910dd233d4b648c1f25e245cc91b56cf9ac25b367208dcca2e7475c89391732d8948de91b8ac4ad8b5b2c4ef8ed513b6246446f86912d8a1a1cb0981cd15de094c86356cba5f65b146b08abead8b1a44b2582512d8a13bc2768a83172945ce8eb898117a2249476a89dd2a724bec8b956c998aa24d41a48bbd15d954ce37487c306a65b0431187a90b8617047d1850504da14c43a695330f1615fa136c35328b209b2b5dc5bb2d761842b63d69d196e1ba4a4991cd140629ec5608aff14862b5ca7e92650d22597c26a8b8b17ee3db42fe895f12f6276441c87a50d0e09443f78fb521b6073c73354938b7619f4b6096c71bb2194432381b91e9a2344120944d26fe011c0649492ad8f16ec33e8f190c2e544c4e28f410c9656942958f4d0cd2071483156c5ac9637343608a770e822e52b61d1d70a32145c05384d5148e42fa52ed69d196e1ba43b58a1314a62a2c58291cd2d864dac4a38919196a258452e56c3ad3a17bc2dd8ac9160a2a2c529917f00965b04579844d0692094c1e490ab11ba238447188df196a23c46448d6f1daa276c90a828f27524e147a882fd1b115b0633e83532bca1ebc9b086a32b495afe5808e899d12306277ec04b089a0f2477e56bd803e04e2ab4d56915fd5aee3078dd91e813e062da86551f015ae65ea8d2ead6f0f0c5724f418c8e3d0432856b582320f241d656b388d62022abbc46d101118ee41d863b0e5a55dab58d2312d5f561432549f981d627e2b56c46b08da47e28b6d16d16515aae32a893a9df72c5c5238a7f16223bec576419b8132007c296819b0ca15aa65768ad51b462a9a544c80f15115a9e56f869115c15a9611f8de2a78f15ec9e356a385c62e3ab50c53113855a7e2348808ad3b085c375569ba6ee372400d8019288e005c94789ab12ce0d242cf869111355a662988a38ad2f07740f38176a573005c00c92b912cd5a5611d8398ad272d14b48d32516755846a69961115ed2ed62958bb4ad1f11ac2368ec8ad1b0cd4249568b80ea155c32656898eb211ac402567b88ee0244b33c5c32ccd594e904841726ed58e66c292c103c653a2984c83b0e624c22a4ac53129293bce236846b2c1e47e210bc217001a2054b1c8ef31f0a003440a96518eb22002b1cc217001a11b423591f9234f2054b0743ef91a254ca102c6910f9e273441c9641138e302449e84d517ee01a42e585d30e3e1e942d183ef07da069c10291a6ac230d2449a53d586b64f52520c9b5170626f45e889b70796094c1a48a40ab270d2449a85a917aa3edaa9ccd7b151d4f56239941927a9549e00c801b12cd532e31c94caa99b2dd4362536b96762c549ba8b22a4ff2c1c58094cd1b3d47ee23c8800a05719b41dbc1e703c654dc3284217801a1d2c10b83b70f121c946d3800d22e21c443ff867120563b249bb92091e5a0a0a8e1c4752106024a5c2d527127716d432594e90bd50ede006874b0dde24ec40a833b0f362e141db86710b292e1603a807726d52a66351853324fd24ee6d3800c8f231a943848707043e24ea10bc00d0e96085c2da87910f12234439487270cae0b948e19247243a137438780212a711e4600682170e9610d437782e5102a45c454c93dd0f224daa54cc2e5047e10dc35e8399020607fa172c0732b25085e006874b05ca1e243c688d10e521c9ca9487b3136a30948b88439042e1af424a81bb08d60e6411d960f002e006cb294217aca21d2c8b88b85276a090410b8a990e1e14c400c846b2c212e1621c917126622004b079639088e11ac00b91fb26ee37245c2928eaca3118cb28567182f20a741cc5653a88e37249ba89aaaa734d7440055298cda1ffa172c00d0e9654e440a91712cf61bbc19d879b05ca01d42ca94ef16f90b963a5881522e2369c9b5843705ca07fc35e536ba6d601e28b8c46d0ce620124e2c5c113890b963a59171047e0cdcb2995330e121c1cac382e50a6654a4b3856538d46524c07a9670aa53170cb2980170ce6192a3c8c4350e9601e429596492a521e444005539801a5a243a58f4d102a5a2cb4681c5037e1af4a9c87090e0e18dc402935d08da59eab46cf4d26d619a2b45c463100a18e45bd5689901a4d32b43c47729ba006c00b89aaad0304a4021536b8a564daaa9cc7ab0d4a0904a9c567f97a23c5c39d93bb05f21dd2b3cc3b322dd57ee15f95fb171e26524fcc0e313f159de38a9682acdb19542da87e30fbe10c48b485550a9655cc96056618d225982b35cb7f0cb62e7c3f156638a5655cab30cbf513f21abab22c59f2241589656b83d3155157ee15f91b4ab9f196480787e0aadf20ec3eb83350929553e188821904f144868879120aa93390469b553b83320252175c2ef05d60a82a8cc6911bdd545e2bb8768aa130e443d694df88760e441cc835708761f943958b7f0e5a470c07c95730a6628828e1c1912072470aa4bc43b0caa20ec32d823f2a914d369a688b8801b003437554959386503aa3bc5b503320d8ca3b547da79e)))) (q (q (ReplayFast.packedGroup 6 0x36243d08c1885833f8c34882c10e2649ac5138a9f15d22cb457e828309de273448c8e3f113a306466185a90e722f542fd42c196a22bdc57182c1082e35846c289d902f64fc27cac8af1f2a2cf45a18b23270640ae3f592ff245a276a7cad69d026622bc376827b05ca1a447128f9527ba0b2c160871324d62fec5308a2714ce2ba459684c9139a273c1a188b50b22227478b967f045a1dec2d5882524c10b065938b511436296c54982c09f2b16d46c28b851966119c0c5819503c248741dd85e30f7a3e52099c133205622bcb6b81332d3a5afc45781332bda5a72acac5132d3924ee00b896682675654a99813312755656aca963ca8171a44935809f163d326658c8b3d19322b8cac484d501d2273449e85d2927722bcb4e96d9127536262778af31516294c5098d8913b6381ca0556d98b76192c3238dd92a2558f691888af2db224eca2dd2310b76191c3d78dd90d4a185ca2d8042ab2b54ccb1e8132ab172d3c39b8b56a7072cf439b8b428f230264ac54133ad3a0b944578f4d12765aec3de81330f213d0635285bb1e82185c9c1857b2b2904ce6c0944d0d4a57bcb5d861d2db614c46ec8549026601e450e8011038a0cbc24e56dbad7618742dd8f410ca2185c0dc8fc727061114a9584968f235aec30e804f1b0251342dd87af0f2257bc9bf80d12a6d1e4610f82150f22086c386857705420c3c3b456d986ba0d7caf7563daa6622bc7a6893b0b763604a26915d08ce119498785311e824da42bd86169b03155c399493badae31fc5a88b1f168602ac59642e5915e3604a9996db05770aec2da963c85775a742da867d20560b9415d96d901220114020893b27ba08fc17583990bba3d3ab6dd5331b0253a62da88af29d258f690e9563086a191c26d87330bc24f3aa74d69d145e16d445782e52db253a415dd63d06b203f415d93dcadb327140cd8506a9eb36245a154e98cfa57ba962c353012e119c13b83b8a3570064a7a493392661b02816c7111d4938f671f891920422c426c0ce3d1b022c74a99827b16821a444578b4f20562d5c39b8a6314462c341b394e915f60d249624d819c7a40ac4578e25205a2cf45a187372d3a54cc4578b3d20562d0ca7496bb15e636243de8d8113ba277c2c884111e2e3b543bc91ab0d1940ae2dd969d2d761ef440187ff20563ba418d930eabd356944f4502dad3a54cc4578e251c7a5aec30e94e92db249ac81695e8adb31a445a88a1b14b62a4c58c8af7156a1354034844d0692597c102871f0fde104420d89db13be59f46d7893d11be3b548af85d30d0e095c0a283b0a9d316ec33e88af06a61ebc35195ef28b604d46ec8503180a194404c829529d253faa05c9191c7e502c2fc83a10d8d38967128b0e9c7b22bc71e96d796822c74b6acb2b2da7167c7658b4ead9f204c40187ff0ec25a3ab65c10f0492301457d4e3d9c7a22bcb4e96cb2b772bfc58284d52b755b2ea4995ed2d7f204c40187ff08d611b43b09527802e549aaf6c81310061ffc235846d0ec2005c00c944700364ae480289aaa927524c5a155e39026200c3ff846b08da1d849bb5533915e1bb2289c8130a25524e3488b51163e469459687131fb21f2c1a489cd15fa20e449e8ce30b9a45ae11280db29fd38f64578c7e9c4b57b45844c7f93062cf458a8e29164529767049678930708e470e837a915f5a743748051196e22bc5838acb1696260c2da8a2f239a5b0457a82ff2b2e11341a48ab313b60f2446f90d0930722bcb4e8cb713062c1cb4e86e92399260e457969d0dd2524c58b969d196e2d2c59d84d5164a37ec49c881d2a663114acb48afad3a32dc3748051115e2c3c52e85b5145e2cb42779541165a2b4cb608afd05fe3a8c1a482531576260c1e4811925912976b4e8cb7115e2d0c58f84d50d222d5c58786e915a629745748343082e08cc86d8e3d2bc62aec1e18b2d23762bf252ed69d196e22bc58f8b4309aa1a4458786e9103a524ca998afd069245aa457d69d196e1ba44578b0d14ba16d45178b2b09de2d043488ad1239a5b04b678afa94bb22bcb4e8b410d222c3465b86e9239a5a74374881d292654ccafc42ff8206187c17f48afad3a297451785b5196e1ba440e88af160a2b2459184ef239a5b048898af31562113471248afad3a29744578a2f8c325aea457c6912d3a207452e86e90ed628bc5018a7b16022b0452196bf0e8631fc56b94fd115e444c5544f339cd225ea457c4ef0d22012c1e792bd12da271c45792f123c63f9c88c829098ff13bc56085b52d82444c5758aa917e33734799909a945f5a7440e8a5d0b6a32dc37491cd2d82444c5178ac514162bbc556844d1dfa0f2426989d511ba238446f8cf5196a2f444ed91e323ae5b2a517ca2f09de2fc455f8aa30117022c6b04bf189de1a44b698bf1089a094c6e68119079231fa5f8c5b513fe29dc51f82c1246236145c2864713523f1c0f1852b06ae2fc424b56d389de5b3c55356d1918a227ab64c89b12da2fdab63c4d51df959f626a96c5067e226c4b6893917ee59f42e756c589aa0e4c1c880db044a319ab11c21100892976b4e881d14ba5a7465b86e92d8e45ccb1191ccad8713bc6ae5623ad3a2974b6391732a66307a8b9cb011c3a2bfa60fc6910dd245ccb618c1f139a237c48c9613158a2bbc1e49622983f1ba4b6886e90d22475c8938cf52d92) (ReplayFast.packedGroup 6 0x5b7c9ca9376adbf19c433996dd10265b7cb70d395288d5b7e990859f10265a24b4788010e6a3ce2b6ec8132b734e54b5f4b5b96b645caa76c6710ce65b3c9bb4b5b86ce33dc40e834316b65b74adc96dd0ce219ccb6794ed288d5b7640e96db239a0cec37489710d0207aca0556db8ce219ccb6796be96b70d9c5ad96d6ab735b6c5968b2b2b7228948e689c70b020cec3748c4516c21e72b6dc34329d94e1e9c38abaadaf20747cd91cc96b719c433996cf288e48a4b5f8b5b251e11a4aeb4b5b96b6105c67b8ec8ad9f11acb6556bf802e006cb5f56cb90225942b5fc01913555a7600f802106c95a262cf93f0ac8b16a42798e209a7f061c5a38d3f2a531a4459f4d3f830e2c6c69f8b0aa81707ec24d4d3f9652167c5a38a97143e4fc45a98d3f12da24e4a94910f12f62cfcb1e940aa2432d5439b9120ac7b4394ae68b932adf03ac2e6540b8b3e297c54b894713b2502c613956f16e1573638b823517e955be911873b16aa1b0c773825915f154a6594859f27e22d4c67b8b4c93e316ec4f852ff803a4bfaa7cc66f29f14a4623c92908fbb1f7480553cd88724f32a08d31f28214d9e217936698e71d6ca94869d1c2e31cc3ff86771a1a1b846e283130e1e49642a592eca96b0eac08e811b296942fe86990bea5af434c96b4321895e0c8277dca071df544760cc911c99f7167c67d4b6389ea2d8a97fc35f25fd510e98f956e9ea302947a852bb80564aea72ac45f1ca9004600d8010a5231d9c948408f8d42023aa0fcf2928851f763ee941e9d4319d475053cd80e64f3274fc3671d3d314634c8c50a573006c95c521b83d6486aa46c5b329194e9601093a4a75f19b49d746d586861b528e1c7632385143e19a850e84531a6411455b1832256c2a82c7312a0953261a194c8aa47548c91855bf86ae3f22a08c2f3282137ae3508deaa92317bca484da98b7236a29cec5b527394d9e1a99366970f12245c350ef84e643ba845c6a5211527b640d89ecab2b2054b44525d8caa4972a71c57929c556360ec95cca5030d54940531f85e64c7aa2dcb931b5e2dc46288820a81727644a392fb22de2d5408e8ee715f14fc61a192ab1d85314639d82550d85061e990818697171cdc348927d0e2a1c5c26a87ed18a2276c4ec8be3248a442c5c54897a9a62c9c44b8ab4a45b56fc57a4ecb963e2d445a18b2d16964694765479fa45a2d0a2b8c79f0ae216521dbc7ff1006583c3ac83b6a6ab0aac153832f04f14c8e70d95e29c7b1cdc3f58e3d13b5374e2d58dd2a37746cc6aa91d72cf138f639b8e3c9adb35b458450d1a1a22a8a8aec225073142f6ad09594a09f06fc0f64fd98b3e3d061e784809b971ab41c24c998d22237447088df126a2f444ed85a90b5659946978fb316e931fe112935485032c5456c8b1914b22b0a0c3c18710260a021dbc5bb076e4c3a140c1330f81061e0c393f10501165e85e8b24813f4c8c04f4187a7e23d04a6b8187161a288c5318a9b163a2d045ab8b4f2b162b9c34883431826326455c80e90b2e2bec1e28b7913b627644ee88d3113a21c478b869b1b6a08d485b8dca8b2f2c749f88b0d182616ec5a78b5716822a6c5318a2324fa3c642cb87110e2e1c5463f92310c8e59248ae85312b1a11947644c7f9e9a2e2ca2689d9209e4572609cb572c8a2caa0c3d3f11e8231fc64c818716a2502c5a14187a7e238941bd81871fb21cdc530926b182653d27eccfe315c62bdc55a9589082e0f1407484ca993304cc0914187a7e20dec2f78e250c520e6c8dd8c990e6e2984a0589cd139e271c4e88a1314a62a2c5588adf127a3c5c6228ed50b2203a43f685d322ee1a34ade84d1030d31fe7128c7f163e2d445a18b2d15d21c4c34883431fb13d069f88f412c7a2c3458e8b4116ae2cac5a7958b0d22167c3f589db123238fc44e8c4f1a460d24b654f419e825b641a9945a9e8316ec33e93f11e9a3604a2695ef06b21ebc7a085490cd2504c506563da7e23894b10cc7f29250dee1bd8b1493e30d4c2e185c113e2588c7484f959f2a5882af6c0c9036a04222c5c58b1729578e19f87a5179e0e4aacacc650e1954ce34884d5208145ce8b98b04a9d32bbc70e8af29f2b47347ca8b04a7e304cc60b4e2f9c5e1f0a97fc13526c148b65748ad321b62aea820d2390b953e5634891cd214e2bfc56094fd1552135486d87a51ed93cae5748ad3234a2d9a76fc4d51ed904ce09993212d39362693e8b1e945f167cb6148afac92595a15dc2530fe504ce6c4969d02662d244578b45160e2cec38982bb15c20a0c4e78f170b223b7a15dc8af145e362415d86ec9b1322bc0998b49168a2c1c59d87131b122b8476882829b1328bca74953297a708ec7484a2f826622bc140cb49162e2d1459d9693139a20e449e84d505010b965a48b172d2627344e38919188a2d2c59287ef1e5645ba160c3c3079e2a9a099d69d026628bcb4e82c105ca5b3a175c5050afd0b9616082e52d7e5a72172cbd32d3a04cc16088af0dda0b94af18691102601ac40187ff009e11b439a8b85143a4f745308335139a127471f8db305d52f4e09982c105ca22bc59e959515c62bdcb4e8b27102601ac40187ff156a111c39a904117a63c22160c8af058236165a78b4116ae2cac69bc4ef25fe34da160c2e51f2a3f8c4578e2502660b0459e8af316862c8c9c1844d25fe)) (q (ReplayFast.packedGroup 6 0x49941e1825310e23bee458897b13b20a249dd82511f661d047a842398b2e2c8c5968b25264208e2722c49d08c2287264cce450fd9132e26587ce951f48e46d145978f620b942cb8a8f06aa32942128c9908c64e4cb23840699332a3c3d882e506aa10941c980db0b2e207464c8b17169637c49f88c55088e257c85a4c99951e1ec41728355084a329464c805d162a2b0c58f96470d22101c223845d0fde2bb44ed84ef1c7e373264cca8f0f620b942cb8355084a0e4c06d8ca5048646ec6f89647048224e420387292bf631146734a8f8b2e20743d882e5151e3c1cb67960f1f2e372470e9526951f165c67b876b230e326452b8a8f162e2b8459d8b4b16922bd42cf834125aa23744a3895f13b245bc8bb87eb1f661fbc1cf90349933165c8c38cf70f620b94886805d15b22c5458e8ac3163e2bb41a083c30d22291c53f8a072c8a13bc2fe8c991b9a3bec4bd8bd11c7e115467a89dd1f6a478c50887eaa21b165c8c391bb1c3a167c5098a5315162b7c5798b4315920d041e18b63221a1fac7d9874310b24dacac1894f11ca4a628ddc81d1f35461e3d882e506b6117449487272cde0eec981881d1f361f0c60982770126049c31150ff96864e0c3f54ecbadaa2d022cbc7b105ca4c842cb881308c642047bb8f9721fe4c2470e96be8b2f4c841bd94211d96461c59d8b450e261f2c4e6893d0b2d461e8dd8737230d50861bd8b492da62d029f8c7ef174e37c29d3c53129de193a4a0c93d113a172c1a6834b12814e4e4088f9aa6fb11cc16d424386aa1a94163937d295e1d3400c8197081a090c9ac4d5b8b3e356a9bec74f058a52ba177d64704820bbc8da437b86f62c5a5f0c7331b022f82756c5c10a663ab4b0295a12aa63c62991c6732cf526569c08994a28b3ddc9a19145288d4c3631f840aa6133ddc9a191451b913d8e6cd801b1e524a3c99f8f62a6070d6c1dc52ab89e658ba83cc4ef20f13e5e339847710053c1e7cb88112c1e3c1c98696bea54b07d4343522b99ea3154b1e51c3901659acae787dea2e711dc8a250ffa10224ee49d91452a4e3dde87f836303323dda8a2c1971dae448249dc47529ba11dc00d893aa243025c339967b220f14cc9d350ff8ec60b148e186a3211314cc38750818ce24d0c298876117da53bca7886511e9a3604201870a9e0f11d4b434ef386824aaa6d9cf4d1b0135b640b93092605313e3f787eb088e1cd48414c138d464e4a4fcc9f906fd2d6e298958f07dd28beab68afa93070474ad444e18d224512172c2e516362d1c2708b3e906f205441b960f1f0a5ab4b284837902a3bcc40142e596b6061c17287a10f464c8441b8983162e2c945a48c13169628bc96a8b3a945f251c4ec916f26fa565a4c1cb5b05ca4c843488b4116b60b9441b8a2f0d222c144c18f07292528be5ad82e5106e260c348868f030e20745828a2f06a63e6c3e18623279a3e8c1f78680945f2d6c17289830d221e845918af316861134b6149838d22061c3388673102656e40c386710ce635b440996e11c522cf241bc18715c22b5c56d8ad9264638a457142e5830e20dc58b8b2515c2167c9908c131696260c1728353103a3e6c3e18623279a3e8ca10868093072c1c57a91072b2d20de84488372b764c848908837130628bc5ab958b0fd6276c48c8e3f189e043c6d98c04945f4c84b10437b86f62c7a4c1d3212242260c5958b1d16ae55945174983a24220dc9908983165a365e11c8b229307448441b93212926260c1bd8af30b3e307e1a490fe906f45cc40e9121030e365c34094ed030e44846cb86810afa15bc40e932121022cb45958aef1646358460f89d9106e1e52840d2a50b3e4514a744d97a54a20748909321030e07ac0f481df1942125c24d84111b2e2cb4595922b15dd365eafc833b0b3e4204028816f0f9e036c6cb5387927a1732840c59f0f9e27344e389d1127a24646228ed51be245bc9c38687028a4202952c81d22424c840c38b1f254a1a049f894ed8f863e6c31193cd28435b043d483eea7e32c7cab487ef13b62464ad98187162a2c7458f95690fde276c71f88df15da0d245888c1f12e23d541d885f10d894a96588881d03d607a40ef8ca1093655a419d87ef13b6246471f9612a243061c33886732242204cb6e96e11c5246ee70e8b3ca243061c33986712db653b489096cf288e5084947514586924fca844c18715ae2b6c9918ae3228a2ba439b87eb13b627644ef8cb51daa4c8448c893d15b22b9c84491baa28b061c3388673102645149529208a6474c8c8e686e912e14c8e33886732d9e48228decc55196a4c8c49a5121a2423ca46cd8c04a24311e4b654f9f84924ee25adcb5b168e54a45ad8b0b16362ca42cf8b47237a3e7c67b9121169946f65448b290b3e3e7e9f88b529e0f1a443d08b231e0e2cf25adcb5b26423e7c5928b17160e1e845a48a251d86273449e891923793e7e3489321160a1a445a0936b1c7b105c4904971903a0cec4b8868103d62e026b6d6cf2a4d34fe3ce8f9f0f2d2d6e69f8b5b14ae2c5c50b8b25160e167c1a18c131696443c44e889f12be27644e68c752ade4c8485f8b48982719c43398dc910264e525adcd3f06ce2d6cb6f8c13165a2c9c39b87eb13b232d4aee93211655304e5ad8d6d1c7a5b7c5ad93212d12562c6094e3dadbe2d6c58c8e3d163d5b7e40986730ce2) (q (ReplayFast.packedGroup 6 0x130423093fc89834c8426085c10b8616ec04895f88983061c990826f0cd2065c0cc8403098248c46d98b8e8cd3061c990826f0ca2192c2a485331b6619a492c81c3223a0244260c4c1297135b62e085c328e530a6aa98d0d17ce1b6a086c5c3021909be9db8d6d2cce061c371869d04de1d4c36c84fb2b0509be0c386e318520d843a4826e985335b40c386e3185151ce02280470dbd30a6b3383b728e61d244688dc5148a0644a738c28a76f061cb0996672c0a52ec2dd958f013213fc30786170c3a4edc09c558f830e584ca5d85bb2cce061cae78db30c8e48c437a9083098152ee0c396052b1e56e4a5d4b7789f62ddaa5dd58f030e584cb3383b71b6652eab09c7dd2bdf206465e558f830e5814ac795eeac0b1a740c355efabde57745e383b72bf31704a5c8186abdf192c0cb95dd178e061c91894b8abbb20645ac55cfacce16ec1db80712b77006c00c84c0ab7341341778db2ab532b7c1a08af2ab232c7c5748ad315763d045a1558f978e1d749189583a1060252a39d667076e01c400d8019008e51caaacc7a117f552ee038801b297151cea3995aaa9731404ad5875f00325afca238ec92a4e02ac011426f8db609bc10c94bb27c12f765ee82ef8cb2403c41d865b16fe0afc1774bdd97ba1eb4a5c872b0a5655643f24bdd8f5e50345ee872d0fc955b658a85151645554e36f8ebd0db1544e2bb85730db153b636d857b0dbd5276277918aa6ab1cd49e152d9a93a234438552bba1022ae28dacd41236a0d8404950fd868243f2606c36318193f665958b1d16822b9c5688fd9157147661788244a3872c145838b0f161249ac586512183761272548ca9115dd365e6cb8b248c830d04320508195662ad49358ab09f2b2bf45178af4876f08e40cb96671dae024211cc0970132441a0c3c239002219b40c38811076d3ab62318802830f08e4008866d030e470c8408239002219b40c391c31d5a16ec7bb930e9d5b02648b94b8b8132448202cca612b11004611c8059030e19bc33585bb25b2004440e91bb07c23e5433e8f0f0c060aec5c587ab06b2024c29989c51f2e56825c5cc13171627a215dc2bb2d7d2e2e3a78333012603e4468909323b20c4c24d42bba6ee4a3ca30965924523724b63952680234c8496c823900b2061c337866b0b760dec0088b8b0cfa4d5475687af25761a3c4f480db057653b48c387cf0f96389420d84192a2654de5a887131685544eacd8a2f183e276c4ef893d1c7e3b546aa85d32c96434c2a18daf22be095c7cc86c485772d245ab8ad115f62d04ac5956505753ab63d583591d5a57ba95dc32f04f619f41b38c130f5e57bc34792bb29da1f3c3e584110e220e4c1c880f9047e424c03c84930a560c6c9b452bb96922d5c5868a6315f62d045a7958b2aca566c60f927d0fe6276c38b825710724aec888535597164c8411c8059030e19ac30e93550f563ab4a9e4b8ba6424b6402c8b8b21472b845748ae721462b7a5c5c37b171653b48c38ec31c4953b64e389d1188a3b54acd892e97172d245ab8b41169e55945c553558b76304c3d785030d4a4d52a6ec0e907094b66990823900b2061c337866b0b764b6440e91bb07c25b04121937724120d0ca214243866611941215443ad7e5964914920921b6549a96cc01108ca31f48ea95ef18261a8c756c5331d5a36ccaf0926580ea423e03987329b130c643874ba19426294c5458b948983011c021861680b34c845d094dd047216ec260881d1b12423c93290eb07c226ac4ad896712d226a44b58e4504a60f2426a804b194a089402c52658cde19acb34845f002d39164d5895b12ce26a44b59493130d362611c85bb1c8a43ac6c44e458b7653b26c4c2391c8a14ac393926525b2011a260d321047216ec1bd84c10cd619bc6c444c1a64208e42dd90eb0981391611c85bb28865b625d0c2391742391421295bf2376544c2604e45aa263912a94cae715f60d045738afb1572392e1e28e4aaa2708e48dd866f0cd62e8402e85bb1b1343ac008845f058a59a4af786a30a662e3c38787110e6a36245a58ea516913626a898ea516a22d0c3488d88aa272d045a7869124f9391611c8ba129ba5b647a685bb21d6391402784c10dd248e2260c2390b763c64a6e96d91b661304af794edacd20664230845f18f24c3a260c4c12c0d510e33481910ca254dc29980429c8b08e42dd90eb1742537430e94af0c223c6409480432db213046d99606974320645d0842b16b20f8441d9443066a3912a6ec45d06b608e49818c7d0b763d2c10e8c130b2d1f7640c87dd16b13c1e0978f07228d44465a49111168152be37481229a833504206508f8d4614ccad1874f211d130626084bd24c9524e1a090daa8432c7455c959115ce2d0456893f18f4a3d029aacfcd261b04a43095309826e3ca2932c5bb2a261942875c36121d548e61229354a16b16ec30786111bb242d28c3d693169145165878b1f15d20d0c3cf510d86b611bc77c50b59b9e194281ac5bb0c1e37643234be185e62f826b8c12f1ae13e5e2aa84e29e0f34341de4597808601141de42efa61a557211cc7b105ca165c11c846323864512121c49b092a06f40ff42398b2e1ec417282391e0e2b6c652824323760bbc4d6964704821ca45c74f078b2e2cb411c8cf716561dac5928b230d222c44525918715de0d048dd8ac50466) (ReplayFast.packedGroup 6 0x279434550a9a3660a0c426871312221362810c6972c8917d6296866d04de19cc33885f50e96085c40a933117c234fc9478dc9288e0cec27787b32cb226f41298bd11a5e549a2fac66d04de19cc33893230f6626f44da8d6f17a230949c095390bea332400b80191e52511c8108907004634842778fb71b3e39dc39c928f0f4216ac08e94cc98571c4485445f58cda14b49918f770bea45343b193810f6626dc65a826f0b6a30ac16693dd0c6e1f2c15c87110e1530ae3d989bf1daa13146158fb998162c9a615c7b3137a35bca9c8c2b1f6e4acc0878d211f714e069c085f5229a1ecc4db8cb500b2577a9f5cc0b16114e0633986711eee118c664801700324824a818e5900454c8e1378e5316894ace3d989b5184a26f45e88d6f09de3edc73b8d9f0a22407c05f811d0f421584a664fb99f722bda93ac2571ba537fe2c08dfea4bb118c8efc81510053e064078f80a20f040c1cc4bd98f662f6478f4be18eb220541998d3e866f0cdc15582f10f312f2e5708417169117d640785f484df09bc3368fef1796548c2da910697971d6c34e866d17c252545e5941e9eb32d045738ded15a109be7ac85b504de3fbca919107aac63fbcb1c875b1fde1a749ee96a124ea41f62368dc484df1d6c34e9107253a19c433993810d3a1d6c51891071eb214b42da925d0a02477c00f853304de193c03a907ca4bb4facaa951df8a0212cc8ef925c916b2d3459f88b516a549d62359274a53b205494e51df8b6a538c25984b92ae64c02883c6710ce637125bbc69f16ee006a837c3611be90cb6213832d09253e4e0fd84929eb316d45d5875b0d3a43ac7bb83631716291466491069e670d74a5e4eb188f22022664c6710ce6006a5c5c5b50ce21d8429894950ca21a8ca9d495b97163ddc2da895b24121a8c33887612929261e34883411b9a08cc799495b9eee4c8c4c392090332256a1b2c01f00420d94835432b85720cac18e4c1981ee17a25aec61f0b6a4dbc081947d0c3e2d7421a87c4982348743858bf1a43a491c387496ba48e10d2003c00724b9220e2da86552cda1f8c00391df0bd514b640995470a5a4a7444189698036005c6cd801920dd220e33888828a5b204c608852d2a8e204c9ca80168a5b14b45f8954700d6204c35286a320aa4e54023809512d625a4a9a95b9288e26a42778e4d213514b640995470a5a4e5400c8c118ce23322296c5b50f5e551c409852d01aa4e5400b895b8ce23042296d5470b6a256c33880950a5a4acc7ac495b8b6a1ebc5f8954700d6204cadc903b272a006c6e48ec91f26008c4d695c11b3601044ad952725721a442c88c190e6a20042318365210e143c295921d2cb930667588c18ab834a3c035922900363e4c4d68119067e0f2412983ad11c6231404684ef0f423702adcd5471026144c234866d100241a4ae04bf1aa8e01ac40985b52c1e5b3c8dd80192cb23ca400d80172452011ca9a89ad263a37245f887af067e259cac78691011a26a2ac7c469220102362778253079204640468dcca63b1b8c98e4bf18d1e5b3c00b801b00321a743a58dc9266213bc5f889a8aa8f204c33992a2a5e71d7c979546584d65192aa2d5130972554aa1acf9708694f86a1a89e8a76f1d7c3875397961242ac57b419b8ca2191c0dc819a92cb061c08689650ce611dc7f7531d8ea24f827ecc81308c6385a4b2c10d030e2594336867127023f6498e53818042006428087671c094c760868965030e19c47bb801b236b366c837c0471bed3f667bb80169e33006c731c69d28e52596086818717c2563c0c3869d1cc6061c0868be112ca1d6c6e24965821a061c3b294ef012a2ddc4b28f189cc7061c0868be10b860664aa34be188ea49d2086c1870d3a04324b8cbdf27010436086818717c21b8c731819703d625c476b8d6c92e30434731818717c21b8c337897103d6065c04b8f4b0e923b5c98e4e63830e2f84371881d021a52e4aa986810c061f1a5f0c10d17c2065c0f58ed72a8a04345f081eb032e3b5c0c396130cde398c3d78363236a41ba731c10d17c219bc0c381eb2c26065c5bd81df03d202649cb84e50a0212e46598f4d1b021c1c39a8e631fb14e5e0868be10cde3d2c0f581971dae061cb0981e9012e1b6436f873504ea01749cb809106c6036467980db082255b47538b2d276e2d42ab6cb4f16564ede64f8df0a72f14cc9db84c29d4f3a9c3f54fd980a2560cab68b1d16563f649cb8d5a9cc70174ac1956d169e2d047318f12aadb1fac4ed89d9123232d49fe93252ad9560e5a8911d96ae4afc5a14be1821a061c5f085c10b8616ec837911d0d012f86990810d030e2f84ac1958fa23a0062ac1c187021a4c84ac18be12b1e3714764801b002e1cd495c96170045563e9908be10dce410c7a58274ab0752e4aa9868109fa180caab54bba34a5642548caef152217caa5cc5790afa1b629fecb2729a617ca8dac533196636cc38384350d9e27125f0c0710ebe0b1438786430a662f848da53b78c6a32ca6dfc30f06161b6a5adcdbf16211ca615f87290e1113061b094bc84df29142998a38821b061c34e8b5b021a061c371826f223a13025adc10d04de061c37193b729de2d6a9dbc18709831184614410d830e1a742608187021a4476298875d17d919a62bb85731bd5043613784c129de04343d7960b012913060c3869d04de))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d41d84145832a2a24235866d0ec63ddc17b929d0d3a190c52f8a9716522c6c5a68b53135a0e6c13986bb09ca29744e689d1127a246476a8df126961a0c34380b3039a05142c48d1694bb552c1a9956b175526b60ca8b1b0cda2ca42cf8a5f05ee2be44d6894712be45bc70486830d0e04742c48e671f6a06ac9c349ad9eee19b434e87630ce232d43e587110e12561c188944d0a0237da4c9c59f136e26d44df8ce1196a309476a8fb523662972321d29d0cda190c7298b268c8726b434e87630c861aec27288070a29190e3d989ad0b3e1a7494e8a890ec63ddc17b86730ce226dc4de89b5137e315465a8cab1e2e32246128ed5199e14548b7921309ca38146fb958129ce092418887090e1e1c4429986432b5629843e5916f021e167c5a78afb15a2382408e8ab916b6264c5734b5b8b3e484cab790d712260c8434591091ccd29866678b09161a2bacb0e8ac10f9a1a0c08e92f9015a244a4d6c69d253a0654544846b0cda1d8c7bb8b1116322c7457f87b3136e26d44df8ce1196a2e0c6128ed51f6a46cc4d682730d7627962728fcf0bf526b60ca8f7715fe19b45888a070d3a1d8c339867115da0d244ad84e51c0a37dcac094e704920c4456187090e1e0f2c38885330c862d6c1d692e92b56043c56c899381ea55e24adc5fb21360eca222c82913250bce0e68d16837b125424d930728260bcc0de8444922326dc4df8cb51daa1f343458411229122d60e681451ccd211e1a48e20906f164458c480594e6487c537433186624d8a37fcc33168117d65958ab915ce2bec1e9938884cf099c500453fab3e466c552452d84f20a8a288cb4f15c6105c584442d97962c1a1f8c1f31225069629f8682832b14b40ca8837034909be23587631009069642381c90a5a06545a6859104de2d1c37f8b0b152e297c50f85f5167e1a4421693dd0caa0b2c5a9871317f622d43e58f4709a6271c4e887350e721cec6048ed52d3e2dc457c88bd17261a341a482cf083606941f8442d84de14b40ca8b47167e1a444238099169a164437f8b0b0bea16d491886472152558c59482cd09de2b941a1842d0e6a1bd46de8f090e2625ec4c08b531956249498087e50a22036c2088dca885b17d42da842d0c95211e2968195167e2d3437f85f513ca4afc5a946ff832a17d4296940f1eee26b4959819ba2e647e20cac1950e9617d4404846d033510b60f18808833706548d38195033609bc29682170bea1d2c5c286570ca623442ca88150f29066e2fa925c832b17d413785b51856256c216819b2d7619f430d8a610f6626f45e886ff108e0264854819527ba09e45c587350f6626dc65a87cf137a2f446b78f17009e171c7c0841b0f96244459e8af70d22143c7238acc92230b2c2578f2f0e32284c558884d0a1e1644488903315912e2e2368fd6908f17d413785b52d76211c98746ff8bea09bc2da867d0dfe5aec30d804f17160264854819527ba2bec13c968f0a1e3f5c5688b410e6a39225c5c5f504de16d433e86ff2d76211c7644a618bea09bc2da867d0dfe2d145c58b48908f2df463c86570ca61774709952e8dff16d432a96b113c9066e4ad842d04de30ac0cd884714c206547b48ce4832b17d42da969f06a6450c835954301221bfc0ca86509ed31ecc4de8d6f2a7226d46128bd1136e394c5938a5b14362c24a628b3d15ee34bc34883492b26094c12b89352752426c6e9935099cb09bc4238b4517173cbc59d4a618f6626dc65a92b90f95211e29685f512b610b41378a61033630ac2da8b491d92288c54d8a6316562d3c0e4859109de1ecc4de89bf1ade2f448228ed52bb6146439a87390e761314b4f88591efe0b3457d884727ba1a341658b410d22460c6e68daf03ea0132530c5b50caa48c4ab182cc885b256c2fa940f085a01dc1aa84632c9d26b63b0853117da2e2a4adcc2b0bea09bc2da895b135a3394b5d861b14c21cd43b0930f1ee61ecc4db89bd196a32ac78b8bd11fc23da2854d2310c96140c0f08c069fc31cd402c8f809fa716d47f04f81961216447a187729ed307245738a231536298c5a78b0d15720f4c6da8b410b2256f490886910ad242dc36082f91b5e13b47bf4a6199ca09bc4ad85f52d76186c02789ad026630ac2da969f1fae1ffc2368487261e1ecc5be8c790a6226dc4de9463275e32d46b7801d09ca09e41549067285229847b44ce592b626b41378f810e6a3f4c3d989bd208a1ecc4de8bd10e6a171c98587b3137a35bca9c89b7196a56243d989b7196a475c4de8bd11ade3c5c2c88ce50ee61c4c38c8b2315be13bc95590a90a214c2e39a8b011e122c12822cbd116563c245a04fd384de256c4d68f810e6a3dce5a28b0716922f2c2c88f731fa53e064ad819b135a17d461587b3136e32d4abb93771d92482495c8282833717d413785b516fa14c40cd86530a0a166c8224f738e262cea4d6c5f51f01256e61585f504de16d4a0792b308c6109c1db96671fd22e2c4ad8dc900363d8c1e38f73261e26b43db873526154ace32a872d296d30ae2fa8be18ec65aca4f2c5b50caa5494b5545f58ce209bc29685f51f0a27945a6821717c1279629685f50b2209bc5a38f851eee2c2c3368b2909de0bdc9fb8b53152e297c50f85b513ca144452884c515ca0b349ee8637185646624f2c91f123a35bc65a8c25203e258c8f985fb0e72) (ReplayFast.packedGroup 6 0x2dfc65084bf088e1c1c3ad91df8fde2d427cfc3531f3e187c8dacb191c3a2d148d5c69d234f1b9ca324f9f8b4e1f0c4b9880b168a53145a891a70d22252cb618bd1088e3e7c36251a786a600c45a290b3021e50528cdc6290c3e2c6426a949aa2d745ac2e74d899bba36228c1c1e90cf545ce15482a7066a09128b8d06d1635459e3d587ad09854536407846d092d452607a8a20a1bf556c4d34c418f66310469750b78b7a184a33dc67b015e1a02854c5570cc541f635184c2a0db40cc2e650458f662d4a819c5a10b3e2c82806c269065e0aa27f0cb3321662c9a7ebc8150d793f3e04d8097065e0aa468684929f43504ca4180789f0b1da48434f819b2e2cb27bbc01f02813dce2aa937e950b0f4c1a38a849713089485e868f0d6502de05b81af17113da669885f69e8f041430f93db02f13b2e2d08b389d6310ec40c87e09cc304a4a3a4e5f92e6061a6e2c35507264d6c08282f100f1339610182f905a60974994832498571eaca964c0d843e1eac72f87090a961c3a36acb0b0daa2b923fcc7f70ff207b2603c54900f12f86b51944c976b09249264b7d839e07341d54a89963e13545a14a61a1b22c6a4fcc01b23550656239880282eb1d648fd40af832a02bc0ba8e61030d0a061408afe935b12e42804503963a2c6441b8f4683370f142654175815e05d4281819b278e1ffc40a8fd7151216ec0ca853116fa3d346c093689327264c58e467196923b0c570450382ea16ec54480af135a0a0c8b9867108da477c28181950c4e5aea281d1730b7606540968c072152140c49dcf4d1b025132338c0af135a05d42dd828308da3fba172c67116110a0e00b95ba82eb02bc0ca819b02ea0b943ad869d0ffe0a0c04c8531209a5a8449d968b15121cca141c19b015e06540ba82e50d3a26b4141425598aa32ac4fc85ca82eb09549a1846902e924ee298869d17d25a848368ddd0db505d612a80af0ec21ffc544881502ea06540cd8a8904aa02bc49d87610ffe20548a685310f6626dc65a918714c2167c60687cb18563b0c9cc8adf0d1e46f2530c19513272c547978b18927702bc0cd8a8904aa14c43b080990d3a41347b8968b2d31190e7f592ab1ba62e12141cfef0eb641f212aca89033606544d680af0c8624ec23491df10121cd40ba87b3136e33d465a89bd1e2e2f448c3828314c226fc76a89b5184a31549558ccf181a33247658dfb23ae434c76187cf0f96106495c8543172636bc0e48b7104aa2b7c650810f1dd5095634893bb04aa459a141ca0714fe291c58e8aff2d7e2c5458c91d703924eec85b91b30e26338c6c582830642513a321c195033626b45da864308da5a6c6784643832a066c5448bb5015e477c3d989b7196a461c3218b2b160230ac5914643976a065454480af0336477c3d989b7196a461c62a8643199e30345f08c2b167a264c5794c2b8d223cbcb084be19512453239dc73b17c130365868b051e5e2c22321c9ad032a281c53f8a4716222c7457f8aed2d7e2c5c58a834903921a443d989b7137a26d44df8cb5126a2f445c18c251daa475c60686c50d8617c439a83b122e2112440a8643163130362d585a904b2095c5ba8dd31cfe426c44786c103ee15843454bdd8692437a5dac9ad015e3fbc3ad869d20f9268e10c827492773fbc3ad869d08f6371211cc253051d066e4d680af032a24ec11c819b0ec214c45f694ef29e219447a68191033201e45da89a2847330348fc823908ee2f746154bb58d462ed249dc46319ca02bcb3383b7135a4d0c404801b00321d2c0118ec91e5e24ea606c7611d621ffa5eec1971dae2f740488701181933960578ce49d6314c45f694ef29e250343eb82bf0e15392657783c715b5384e57b83c715c5372e5c28dae9b7b1a844f44ce5901e3ab2664c4f50a2930ae23b880897c309649dd4bcb86a63e825c5c03f00764d2c5254b8590422d6e08d85f694c300fc01d93111495297626a8d68935b02bc5f0498389ca3c4a339cf1315bd19c657f8f13160919b63b18eb0842f170c34e870927921f5cb1440af832a19c433980af1992366c00b8019008e085c6fb8186842f02bc33886731f0a085c6e4866d288e0654b5f87b3136a30949ba4217815e19c433980191992005c8da41459b3637da057c145032a061c10b80ae922300ec68b48b58d3a1b9c9794217832a061c34e87630ce219b418b83131bee403438741759656085c59341459eee19b40ca814505ca2a24235876302ea2cac10b8911164d085e7978b2282eb05d47bb866d032a05141728a8908d61d8c45a88150666085c4bc81bd0f2d22d617b914d0f66157e2cf89b7136a26fc6708c55184a3b547da8df10a2a45bc90986830d0e157c45a495b8b3e26dc4da8935184a1a6428a898322dd05d67bb866d032a05141728a8908d60bdc3148a0714fe291c5888b17163a2bfc4ad8b190f66190c4db89bd136a33845768cb511e22f446128fb523e622044d684f51efe05d42fb87a11ba6297456c943915862c5411594a294bb06547bb8aff1d862c720bac10f240a0754690817515b126b65238a070be617ec3d08dd3021e1b14973824d1585256e0ca8f7715122c740a2866d05ca11ac3b18911902a0ccc10b87970f3a1c442c089110f65190e1a487b3136e26d44df8ce1196a2e0c6128ed51f6a46cc8f9895b09ea3dfc08e844b0bee)) (q (ReplayFast.packedGroup 6 0x26dc65a87ab22a2571c52a8f5b251e06441778fe71f6640e2177c01b0032005c4d382ef27dd45466468ce728c13d6e00b8019003648247228953050647e464694610f6e26fc76a89b5188a26dc65a80372b8e29549478f5b1d923f9c7d987ef22ee1a1c2298e66a07326fc76a89b5188a006400d8017006e1fac3f783071e313d6e20587ad0f560bbc81c87e49c8b0a0c8fc8c8d28c21edc4da8c450036006400b80370c521fbc33f87eb088e0c1cae3928f1f6635844ab8e451eb6269c2159139998e28540114f5b937e3b544da8c45136e32d47f38f19a2ee398e73386869c8b0a0c8fc87b7136a31147d987ef0fd60c1c39a89bf1daa30944db8c550032006c00b894d120e00dc944882f254a26aca23941f1b9222cc74a914b1efe27e46d78cbf1d9210746484c8d850647e464687b29c4f006c00c80170f260d249048ca312ad32360578f3b136e315400d8019002e32344d585a10b961354a934c8d937e3b5400d8019002e4bd419d8815137e3b544db8cb50e9640ec76487cb0d061c448a846dd8dca1b724b4c69d2b551b1e3728d668b2f3d6c36342bba27242ca141c283288e006400b801b0576008c2cb8dc912d240aca3049698032005c00d82bb0046165c6e485910506511c0578f3b1c4e00c22cbc96928c2006400d80170576008c50a87eb0032005c00d82bb1c9e008a141c019002e006c15d8023008e366ca9189ab191a1874914859105064a3c2cb8e630dce259c722965909aa4f848608355123a37dc4ab8c451ac25182731cc8d0b2e1ef4141928f0032005c00d82bb0c3a48a4a9189ab1b92061c79d85a112ce13546c885cb0e224ae44a189a711b21f84208843b0c8248222cbc0190036005ca9189ab0576008c2cb81871e7616849a98ec91c46549a2cbc01700323c62141cf291b363014646861d0032006c00b95230b2e0efc3d6833f050611a433f81871cc61b9ca214c8d9e9e006c00b80191f9a16ec0238f290cfe185215dcd9b0036006400b8041191a5964a92928f05764c746e48253015e3cec4b39281288e13bc6978981118a00c2940c2bb263a372400d8019002e259c3489525251e02bc79d95231356168426a90411eda1e4c1a48225241232944ab42bb9b36006c00c801700823234b2c881d2a4a4a3c99392092686259ca96944707c2548c15d928127c154b66e4869104a6006c00c801709de34bc4c088c50062254c0c39113245202343d28dc0991b1ba46465327a64e54b4a9394470032006c00b89ab008e3874a9d552d8032006c00b9327135654b40868f3b0b4259641b380411e52259c7a092290c3a042a993c81d222648a400b80190036548ca2396592a4a4a3c02393272a773a2c6e4552d86ce5532a92d1bb1e52366c1df84691a3e3014aa655238c3216cc7e654f18e223c7aa77c26d1351485e08d83a3242d539e03982bf279152ce8a58fb523d1346600b80190036253448380371a321fbc7d984530f6626dc4df8ce1196a3b547da87cb0f9e45dca5954e3a8a6422285ac579216953362f485531f1d39ee9a58e7b166d245e2d083e1197a1ae42f792a915622b242c8804b181625844af8be3121a430428c862b09a2131c2b184f72172245aa5bc0e70b99526e1a993b9194209c49c052a98b424aa2a33c5b317554c3e1a983571afe51ec9874f4790323d1aa32c6e706a65114a339464a92b2c4c9e0c4d5166e55647114987903a187c1f093c1070e2cb45a58ad309de261c5a1499595322652a3ec0af15e22ccc3a59330a8eb2a1c0578a9ea8c732d462a85a10f9e1f2c2e582dd035e150c032898d18aa16842e5854309aa1c82a14c0b51e0947ee8fd9078a0571cdc8154f478b66187c7a38b5d223e4dbca06c5530ccd4f6e842867ea78f13742a985e6976349ec5d853b380e6199a9d7c4111d4d4e264178ab0951b2a344a3538792aa27344ed862b0c5a42fc991538193d2031c9f053638aea460a9adc7a90b82170ca3982651d754d465f190c0a34b1fbc60e8514a0674694057897f92fe40cc5885059a0b22c829a5c4d5168136fe08481c30fcd25fe819897e9ad736fc6b553438dc6305a3e8c7ef13b6276448c8cb50be61f44595532996ae562c3f553238f961f3c29e931183524fa2987c1e90c1d4c2e93a93aaa0df403c8378408a5f3206465852b3aafe01e2925c6190b66492c5f75275813207a46a5cd4b269d041e2d985e9020e031c00f925d97de57543094df9938a37e4b394c198c3e16e460c51898fc21f8c3968fac9cbf397c6658b54a2471c549d94e5f95122c7c5a1893d224608cc56985cb163e46942d08b391cbe18748c48abaa24724f45a18b1f1512448c3d085caa43f00c459c5213825e042a8fdc91d184a00c2837c36320dd46d6119871324f53e7e27484ed16e5051e1a0896d12ee2e0c41f88d904620a340a3838291571eb42de96230721171640c8b4e823f0d4c08f91b503a30d4c94b91130c3e18f43e282951f51047e1a9811f003a00840e892972226040c1ca96231f51074635283530bde18a4455411f8b8a2d3c1a9839b0286169c50d8a5b13d2036c08180f51632165c6f8849f12722424315862d1be224fc5e08939184a356c8b791c90ac6074408f886d12563a64b20851e8b8b31ac7cf83530bde18a430f919b163224e46228e1d168a1a743d78f0113d203d407f81630b8a) (ReplayFast.packedGroup 6 0x27e6ab9925f0c9d26ae7d989a992a64b5a4d3c5a11f7d25a63f78c1d2165002611680090d360dfc0d7910292cf3774387495b8cee19d40064957807600f41188a3e92a71fac18387ee929b1b9c005490788c61f7223dc47b002d1e4e2aa85e28883206422046dd8bc6179c2aa866489430afc7d644498caa0432220c4310fc60d545068856875f0d54218931307220e4c4b280ff01ea0bbc171807910321f842ab87e285df0d5421882ee869b164467d42efa7fe3f92152c10516fd09b662289092561051675d84bb0dbd02de4059356808f204c9ca8ee900374abc141401988821f8200bc0b728c2006400d8017008e00340a28dc8816f0a0c8fc87b3136a31145b080b6834b0e0c1bf81af05ba35f205bc017003600640068dc9008e25a201bc1a50b95003614191f9001a596400b801b003200dc4d38a2124120f443dc89b5188a02dca3087eb0032006c00b8037134e02dca30828323f21cdc4fc8cf7197e3cec4d5926912cd00de05b9461001a596414191f90036006400b87b3136a2e0c01b8957069a53bc113c3cb04a62a7201bc28323f202dca3087b3136a31143f780190036005c7948d9b05de02dca30828323f20034b2c87b3136a31143f587430032006c00b826d1356253448383cb006e30b41d1895a806f0a0c8fc80b728c20034b2c87b3136a311445987eb0e86006c00c8017129a00dc22a8b7104a60f2c74a82a510de09b44d58b83137a32244db8907075e4cac22487a523520eb4090804b28620a3c1138f5088930a0c8fc800d2cb21ecc4db80190036005c4d58253137a2f443628907006e24d42748e96875f26ac48380370f421e8c34c8697075a43cc41442ef85de26a21a6d209001a596400d8019002e3a7c4ab42a5850647e405b94610f6626d462287ef016e518400d8019002e253401b84472b8e4a3c2298455089109b614191f9001a596405b94610f6626d45c18c45137a2f4400d8019002e2534483803704da0f2c12988b3054a1e8c1a08349069a0d2c723920912ae1d0c9fa9229094220a442c8455022a0eba250c26d054a0a0c8fc800d2cb2094c3d989bd17a21e8c27486c4854b0a0c8fc800d2cb202dca3087b3136a311413688b307960a945c189b70036006400b894d120e00dc49a8c211f661a6434b8453094221644149447001a596414191f90f66006c00b8019136a2e0c12983cb075a011c794811118b248a2250cfb325321126459885884db006c00b80191352003405b94611e52366c136920905de002c4ab42ef88ba4cfc1e042a5816e0a0c00b801900360a94a2385a90b5647e4a30800d2cb21ecc4da8c45116626f45e887a1129a241c17787ee888b32848e642ef89de3edc36281d51cdd0a9614191f9016e518400696590f6626d462289bf1daa33b44db8cf519c2006400d8017008e253448380371e523164914804b07aa1fac3f7874323fa52cc8f19526816f0a0c8fc801b0032005c0578f3b054a1ee44db80b70b4226ac9fb8ec921be369c17742a5801a596414191f91e52006c00c8d9b002e0a9205bc28323f2359400d8019002e0a0c8fc89670d22112476489350f26482467a87e9001a596448380371e5232245e880b71866338c2228d211351111634883cb04a6391c1a6834b13ea34bc2b384a1088a1d1a05bc01b0032005c4b38691015e3cec2248ec9126a33d4006965923c632d462a894d120e00dc112822b016e26ac36e801b002e00641a489570f26482419f80af1c4e109492a46dd9ec60bba05bd2dd2c82172c26786ad016e1f4a224ccab19ea006c00c801712ce0a0c8fc800d2cb2112490483d10f2608cc6af837f0e2210445d744498036006400b8a2085df006c00c801705de26a414191f90f6626dc65a8f290f9e3484b2942ef8036005c00c8957050647e43d989bf1daa26d45c189b7196a0034b2c8907006e0f2c12990ab089611243e7841925ad0a961e5850b135101063488b6a801b006c00c8017001a259c14191f9191a51845108ec90f6626d46228ba31a324a3a006c28323f2006c00c8017241200343d983c7136a26a46228ba2801b4824177800d050647e43db89b5188a32343f59460801b0a0c8fc8c8d28c21edc4da8b83188a2e8c94783411faa006c00b80191c8a26dc4a9931519563384023894d0082241c01b8d9b142a27e419d86dd19ee37240068ec90e820a947bf822506fe10748db4a15991a518400c801b002e2852177d209050647e43db89b5188a2e8c9478341002e006400d89b7195601047948d9b24520bbc208837f0702089406d82a1091605ba5d1cc8d28c2006c00c801719ce571a177c0190036005c5d189a705de48247228953050647e464694610f6e26d462280411b363d6c663913916f2255c20384092b6240e441d807916fe45cc21a85992c9144e664694610032005c00d91391eb7111c64694610506325c8fc4ba3850647e464694610f6e26d46228ce7191a518414191f90f6e26d4622801b0032005cae3928f1eb62e8a81cc33505c60a827adc0190036005cae3928f05de48247228953191a51841418041080e593c15f85370a563d6c34e800d24713d6e14191f90036006400b87b7136a31147d989b7196a3f9c4df8ed5129a241c01b8e9d0f9e1c4420e870723d21cd49c842ef802e006400d92091c8a254c14191f9191a51843db89b5188a))) (q (q (ReplayFast.packedGroup 6 0x1b6ca76816f0e6a1d6c37b8c1b002e57440f381e1081637240c587eb1a16559214ac6d9052a1b826bacb4d1c462cfa686c69d19a64edc00b4baf89265a545d7839299a74d741898bb788c2005a5d7c4470d3a0d54af0935d0e1e1cd43ad818a91fb2d5458f8a89188511f65a98e9316ad062e6e487eb2c02140c4ed893d1cf5025621d809503161cac5bf872d03fa03fca4c83992d2a53cc1aa8359012223f440787d7038e2ebc24993ed03c611f40d08533276d2ebe197829b05322fc40f0816e91fb127424b832f05360a649658bf0854309a414b8f93002d085ea3d86e1175e34320d9c29b0939062e3d5869f0d4245241f34095831657bc04981b3012a10ec10b839907265a54a798355117202442ab94971f4206fc24e8497065e0a6c2238bf1229a0a846ba4217812a024ca1e8442836706cc13594450c92515c60d8135286e1d7437041b3abde024c0c582170c4e06ca10bc0950876024c2218557287a0e641c996951f421eaca3d81bf0dbe0a4c24e418b86b20f9c07c8b7e818f2aec1e68afc812b57bc049818b0c4e031c04a81b3003a007c1ac85bf07ce1ebc365957c836710ec0d98217072208ec048947b216d085e3d683572a0106ce21d813903ce076c249829b07221eb4987409588760d4ca228de3183604d411d8095286e16f43d740c78366511432494f3018e23f20d9c80f2bde024c0c5843b042e2edc1cc8393052a1eac1aa8d7503661ecc4da8c45184a1fac3f795070e6a113437084e515212ede06d95ed176d085e0c587d7101e10eca84823b052a085c4fec5c30b82024210bc7d719a6191c29986fd0dea085c4fe4cd3a0e61a743d7904306b2005c048853319652ede6698ab715f22ca48b88b35176e20ba669c97f03661ecc4db89b518aa31143f7844719a61734ab44a4595ee0f3455a418b83161f5c21d869d16fe291407c8e4507221ebc11d85bd13f939165bf87d7148a06ec07c80db0d3a4bcc40d880f2bde10ec04987110f5a0d5c1aa835313fa51ec5f886d90e6a1bd426184c5175e124c18f8e45133e276c74b87752c6d3a5e3ba8b509c8b24f466585d316352ebe0f58f82948b1a749798b7f08760e641c9969506aa0d644fe947b17e21b7c0fc82931489062e3eb880f2bde10ec049869d16fe4bcc5d7839907265a54a79835506b227f45f881f9038e078c0c584931aea0a4c0d986db1abb1cd47494baf812657bc34e92f316fe203c3eb81b501f206ec5d787ad06ae0d541a9838b13fa04f4a6f86791aea06cc5f8904903d92fc634e80172a8a4ad25d7cb7f037603e40da869d012657bc407843b07221ebc11d8d6d13fa12ec36c86df0dee09ac149840d092635d422382a19a7606ce55d8afd165a2c7c1e681191859024e0d982a50e56024a111c5a71ab9024e0d982a50aaa155c722871117e2104421280930042099411d86a10c7a088c74b86f725c61ebc2da85b3215a013c150848d08fe385c5d74e978dca0cec1514e4581fa16e42f54c1ba8b219225d7cd750f6626dc4da8cb5188a30943e68a231536298c5a78b4115f62cdc5958b572aca306c5d74bf183660e4c1c880fd0476024e5f880918122024a713c9db1ac137265a88d9ba3322d5a5f8c1b30b6e1a7c3d742a5a13a504c95941b397e2366c6e482a5036537262aa84dd0dca49cc53281b30da2040c027850e9b371b9c1ac83570f5a1eac6cd80770a96155c2f581030716013c6e48df522ce550c049c0950126005a6fac6d30d9e0a8419792829b930d641ab87ad0f5637d4261947b0599366ea0986e70dca0d641ab81b3020a040c5bf8079009e0cd428782690da601148b3852f002e366c40f846d1fde424c2494d9b893a07740de4d7596aa2adc59a8af916162ca42d38ff71ac12fc60d9838b06ae04145bf810301fa1a74a398d9b17e235d26e2c6f50db1366e2aa8d7580f2013c6ba4bf18d3a4bcc3d680770a964a0c26186d7009e0a9a0d9c69d0366366c9798bf127a235f26cdc7ad0b7216dc1ca823b28e535f69e7952f0e661d249414bf183664f3c34e8b7f00ce1cac7d683e707325a546e287ad06b237d463285eb09662fc436f875d05263af40fc8a45838e078c24941b3a79e35f40d98a4527ee2dfc033872b1f5a53cc1cc81c71b8a0a6c24981e308f929166be86e5279e1a746c08733148a15543ae85eb002e40043d685b7072a08ec0484d7d8dca4f3c34e809b0ebe09a46be8d810e6615542f585b70b6650026bed3cf0d3a1cac7d683e70f5a1b8491a85ea83671b943738d7d002e1d745228b7f00ce2e1c1f381b32d2a3aac1ac8df50a5e421a522c6e5279e1a746c08733250615541ca85eb047616e42db8a449afb4f3c0fc81fb16fe3e846c085550bd935966b28b550f661c9438889b7196a1f2c5ab4d659aca1b943a493649acb206c5ab8c8d0e223bb45aa4d199512530a646c6e5067631e62a287490d3a1e646b186d88a8b1d2434e87270f3215143834c218316193a4f1c26b0dca0ac2008c5ef103a00444f187c280232bf41a48b4b0b8e004460ecb390b4254cc5a147558eaa1d4c00b43ef98f214c433585bb0c8e06e43ae869d209a270c1f78b7f1b012ebe7d985a70fde42cc4a9921716e12e8e34e8753102a36746d38575208650145f442b18d3a0ac2510c69d20e128565a98ea716a92836170833c896f12dc01080771ee5) (ReplayFast.packedGroup 6 0xe361c68dbea20710ec69987310f1a448483150f38e4a3ac286fc7df22761f8285bce711e9542d61ab8359012142b639a93c881f303e4048508fabda0e4a826c3cf02ba056c0f99626a07315f433d4ff786aa0d649bf84b501213f9624b849d061a0cf27ddc6e702453dce9a889609d770d8c0484d1d8a0250b468e433784d61b947e2941503ce3b14a2894370d42493409a8127285a013c19b8245054d269e01086a11d7525be3a6874f002d1e061e187808f8f20942668b928f030d046af896f17751dfe1aa840c885f1d2c3a4872511a21bd43a7874d002e1c9c21781dd0f021dfc24e477d86924a34855442f8efe1df439a8711263e53042338411088e3dcc2178439260e1f1c4d38fbb0c3e3e6caaa442f96ae2cdc5a08b4915f61fd434889d91fca24d41a48341161a10bc5734fe58b4e16845958ca916393dce208844728263dcc3e68b5716a62bec5738f83878e38da7b9c9cd138e338462287ed2a29269e9e18b4315d22d2c57e8b39163e1a441a089a69ec71ea47adc7090aee1c3206bc75d01ad3ca63d485bd0b763c2e384870f0a9614d2764c5730e1d3a5e1aa8ca5084a591c1c984070526103422e845f002e03240da95ed1b9e06742d986190c260fbc85a4e718b7e16f40484e618aa617a22eac46f0ba9392e08081c50bcd3916532967327ba4cb26fad13f167921764b0895f127a32d496e885d0f9d372633095dd12ca0f7c6e2c1691b72302c8a590d314362d3c6b6893d139a3ed4b2187ca9b7316844b0895f127a32d44868e7b1f1a30549cf87cb0f9e18b454593109afb52545974d75968a4aa459d4d6d9f1a2cf25d6cbad2599307678094bc8fe319dc00b466192ca1984215900b1032155ca0e8cbd0cc6111c23181bf093a0c7c19d8d6d0fe22ce459987370fde277478b92108fe301746ba89650cc2110440c8cbd2016155c215941d088e118c22e8663037e127419d8d6d0fe2276c3f78afd15d20d0460e47f1927a4a245748ae32362393c3f84d7580ba16844b286610882206465e900b0aae10aca0e844708c6117433181bf093a0cec6b68d75156a2a945538abb0e6e0d043f889db113a1a445584d7580ba25943308819197a402c2ab842b283a111c231845d0cc606fc24e833b1ada0f846ba89db1afa38745a193830fe935f63f78b2c9aeb168422089191ef635d46be937515b535f62d08341113935d6348936a9adb2d2c8e88b4485cf102417381b900f1334e21595dd201620643ee872b283903ee07d809097a74c1c2044bc78682392a5e1d231178e02425b7d32916912a4648c893d12fe41b4ad9488b911607fa4b3c2c71ce123f63a1844f0fd91f4691f87ca8edb1a5c8ab46d788da11ac00645c3802e09d4821455585e20902281d4b92aa511f63d691d284d31a743ad89671bed062eb1b8b508213062c37382692b7e11f4084869d0a964bb46e24109831609a4adf86e70f8a1a7404981090aaa140c3d683590122130c27e86228a0701d434e876c8213062c13488b5012a024c6be810907220bc4399410986b2423c084447d8dce1f0440988b50d3a0254049810d1ada3c2c3d7809117e214cc6598557287a35f2134c6e703161a7404a80930e2210e4a09931f084a152c13495e10f5e170c5e98d6c84d31b9c3e084830c921094208881304d22d4459c8b1f25522d0a134c26908fa1f344e689d1127a3b549f58d6115e22bcc28185a115d9140e3418bbd106d11f65a78b41166e0d369548b1c84d3276c4ec893d196a1f3473d8b1c83171a7404a80930e224994022841128264c7c212854b03161b9c3e081231026120c324826912fe0d3439a86d909ca37243e895650f9a27344e38be3123231141728d6115210d36281847d0dae2d3c1a68b408daf1f3475389cd127a346223ecb2d1d4e2caa134c6e70d3a57849ad87ae83170114a09854b084a4c7c2088093012a499438882692bc2062a197d27114250a863d08d6883171c440c582a108fa0cbc3e69573139a167449e8ce10b9e1ecc530447d96a62d049a58e450f661e845e142a18e22062c06d832f16a62d043d989b719ea0a82197c71103161f344e6883919c21ecc59f82a1aae24632134c411031609a43d989b7196a1f3459b934b1b7109a65a98b350b4235d20c5cb1b25b62c72022c18b01ea0114adf809082d32cbca4a8b32808b01140c584bb02d20e2c5d54169808a13ec25c84bb09fa062c04a80930e2205a439a875b0ebe1b3c36b8017054e0a8c0b683350f8a3604659897f08fa3a9447e4169808a062c34e82690db60e4425c84fb00421a7404a83550e1e270c8438cd31bea0cbc0b44269808a12e4010826907220d548434045831603d40498f970d3a0a843ae82950dc20994022852f22ce0e42150c0950d3a2dbc36c86e10dce09a414b82a1002e07ec236881f093939165a98b1d269635a25b7c18b012602547cb87110e6a1bd43af80170d3a2dbc1c887ad22ce550a5b7c0f501b61a7411d838b01221ebc2ce85bd0a0655b45b785cc85271184203418b8d3a0e640c581fb05260a54686c75d175f1d7c00b4293831607ec04a92651f42152c9e7829301361d74941839285275a5434e80171a1a1d7c1978269116a4edc1628495103e02bc7f7819f0cf651ec2df8e612af1062e04a92651f42152c1cc93cf1b02024c34e8711175e0cbc14d82930532)) (q (ReplayFast.packedGroup 6 0x2ef48798817063200043cb86e3162a2c5c56c869115fe0d0c3c383e127e62c423c3c319177a2bfc8798b150f2e1ba4a6d8ad90dc62c5c5618a7f140e205c3e180010ed62aac3c391390c451e1e1e7804b06861a44887889b116225ec4b688cf052209443598d0f1b6a0c9c2698b908c0f21e40ae44858686227a199c4ef2526367a18cd0f30f2e1b8c18c8001102e1e1c303951d0666402c7f18f2b090a54cc57046078f0e43cc18c80010f2e1b8c374838d0c0e3f8c82b900a8c0f1e5c37486e3000243cc1c687870d22181a3c3d0f3063228d2303c00121e60c6482084d514690e361c68b3a89370eec1dc9069003a09da18cc8170f2e0ccc3ef87c30b8e2ff437186e906320f8412190df17be153c4f691010c0a04dc3038017143a15fc3c3849a93db1e5c40b833308ce25bc70143338e5e1e34641894509390c665fe85c713da205c3e187970c460c6419981651c5e380c397878d19061272717c81722921e5c37487dd092e126c641878d17be0882199c3190b8e2ff43cb86e30dd2205c71787df21be380c2a79101066653aa717c8170f86171c3118d3303fa1e5c3c685c70dd2014440b8e2f1ef21272701c5c717fa205c3f087df21be11fc7c54319902e1f0c3cb85c70c461b8c37483190e9a241a18cc31b063245240b283be920f005c095846722010e365708acb1e822aca000cbfd120e25fca8e838d0b4200043cb8bfd120e25fc70186e30dd2205c8b8844122ad0e363cb8bfd120e3b2c3748817071a536c21d91030fc10e3648387970dd21b8c5fe900500023d545768a071d2225fc40b83e119be0f24025828d1162458c3928eb1228900065fe8907102e25fc1f08cdf0f2e1ba4748804b0dc640147658e0319ae1e943d892ff04860e348a289ed079e000411990d114fe2c4c2d785ad22c622c448f89d9226e0a349d487ab06b60d747378aff059211443fa873522ff1c94384516397fa241c53f87970dd23a447658233079e1b8c80287a50f421dac3e48cf51956357c359837f0706134c16e80e522c544de1e7804b10ee22c448f828d27520924b1a904ca1a31e9486d50059662168458b4ecb965e168458a4e91958e16845614cdf9556168455749ed80ee01cc33189ec871b53cc1a99103071a3a425f2c1171cdd29b63d287a10b4e2b1c5578af1011a2cc2483c8172075238e57785a715e1122e59685a71671121640b903b102e1e5c3718a35120e2ef453688e30dd2122c242908c94db1e045368b2d171738745a54a6d889a2f923c0d569163d122e1a0848b158644dc58b448b86824b441a0891f128e54e466f8b8b07862eec4ea83a90756285c97b8f610be6093c125811b254d12163cb86e90dc62ff451a8907177a1c9447188171d96437c2a78a6d0f02113424283c3158a401456544859c6610441a087970dd2014437189d5075612148c9810f01b643440b7848b03f625bca754bbd8e4a402a471ca350f2e1b8c46e88e318aa23145de95b299bf2b146cf8aca920f1e5c37489072d9e337c23680170eae2f6c2b785752a0a1c949b44cdf902e337a51acbfd0f2e1b8c374881715be56a45648af31676094c1e1917f1686380c65f8b2312fe2c5427793750b2e253c39a8a34a2ff1e5c3718b3b0dd22b241e1825322fe0ea4223844d0fba2c128bfc7970dc62cec5fe8b2f102e23744718c55118a00c48bf903b25122c525fec7970dc6205c5fe8186a2e34544578515796722cbc5638aaf16062c4c57896c7166145465978ac715ba2abca498b12a28b2b742d08ad889032b5c57f8b0509022b0289cce032289036606c809097cb2b5c5808b05293a2c1a5dac4e517691e0656c95690f011d6600b867b0eb22f923c0cb17162a1e045614f2ba9d22bd2765cb071b222bfa098cb0f06862ba2021c13100851e7e3cf8b1e99af3b2c58f4a6d96862c7c5a586911e551e5e40b87c086170c6418587968d03204c6a7443186aa10c4972840d019206d417743fd900611b400b4243812e090a179c3530776335c0ed888a80df2af41e98aa3078e42bc8a882f3158e0ff456091cd102a11a40378ac502ea4594536406f88d217bc12f8ad11dce01bc89c425f8b4e3fcc76189cd138e246448490b304be18b21fed0af08ba2af41e98aa306b6451c56282f3158e347c087894885e72af41e98aa3215e02bc8e68ac106b61174179812707750bce05790af157a4734560845d22a245c4179946b032223448ab42f3a2e202bc56990af157a4734560845d07a62a8c1ad9147078e1044983842b15a20bcc96d852b0e2216d405786470c9e32cc340857d07fa1c2a439c7eb0fde254c9a08457120a21cc44a808903ee159c7da891923d90bce5628a6f146e2b0c91b87cf139a271c4e8893d1232311466e8ed50b9245bc4a982f30d0d45c655e80af239a2b04857835b08ba45448b88ad107a62a8c8a38ac515a628dc8e9865327962b0a8e9d0af015e47344c28ac085cf155c98f82e6a2e3206ca4f51579fd22a64a8151519ca62b3219ec35b09260cf41708406867b0d6c19e8309080d452619994a0a277226c4b6893917ee0de61bc85cea2734cc43a8875723064402791cac329b63c8a105c699126a082c362512189aa2aaa7fbc3571fed0fc634383f10d0542a63f190a90fc13e267748eef1f12005a781c11907923c0c7044c1d843630726dfce411c8d) (q (ReplayFast.packedGroup 6 0xebe49c8c55127a311466e895f1f6a3ecc4a98e62800f042c18e8cbd159a444ca698b1916a22c9c66d8b3d09aa402c1d780070e222b8c5998d6d1aaf318c7704cdb9612113434e9321166635b449c8c45184a24243fa85f30c561cd4272851d280e1b8218ec10b164e02bc59985a710260c745a7929f26a631ac59e919b12723094484862b0a3a1d942f984e517cd1d9623488010da21d94a4095d698fb0d04119906097cf1a743ad93951bee1c3c36c821926350c76409862102162c9c0358813167a02bc59987c90b4e050c5498a5b14362bdc18e894712be42cc9fe92f70d0e046c65e87c3159a3e648cd893f127a39dc8a58bc11f6a279c0fb86b31a9a223a455c463092d0c7658c8b33169e2a4c50d8c5528c641b2085c10b18e6204c085c61d11561f0c4b980511e8e206458c861d115625cc028836716a2042c10b8af7063a2f9c2268dc5021a2c2218ec61d12e6048c3e1861302ee13fc36984fd0d9e54f418e4be7963222ac30e897302462cf426a8051021616fc3e18b51025a355c6b685d31666036c0bc848f20c60e641c982e329c654f2455c21715c63eec566861d00a231ac5a8810b2ba622ac5f384c18c3a1f142df802f28ee1304aab947b0c2654d418a94e297cf187408587c50b7e2cf4119821715ee0f0c5a7834117ce0e0c06d8f8f237e05e42a981bf0ccd2f9e46989cd0f961c44aab84fd0f0d24be66d837e91572d440058af7167a0d0458c810d1666168426a892f0d2a41022dfc64d0d964c32085ce710b7e1eb43d4810b025a182ca2986e1042208641c688ab072a07045cd410b8b6618747dd80510f861f142df87ad021605dc5f38c7d0c2a13fc367831d891e12240fd84910722005cb23831c98fb16ec3d481df2086496c33f4be78b7e123c4554217825e085c3d68d451ce1085e30e915916ca13fc30681eb042e1eac783460d98fa183210bc61d16ca13fc8ac81eb1e0e2f9c1ae835f042d368ea2b84670dbe140c1da9440985310e4249460da8f618347e0482383d630a2157cb1916a20abc55a8db901d21b9c5a28187167a1a4459984d52512168463a8823090a1c44584900b1b462d3a157cb191bea2ccc2d0861d167a0d9c6b6893918ea3eec5a286911136121419f834116122bdc8a381cb16ca456423882ae9beb061c01783ef116a005a6dcc36716322d4455a80e926a62d3c0278da31666061c0868b090a2256241a189cd0996234c1e294dd15ee08949294da394b6286c944893918aa24f4622895f139a1a1c3e781f3083a26a26a3d2891631346e8f786b69a271eac68d864c9a1f35e4243864897fb269c8b942458dce091250ec61f12e500be2dd861d025a00ba4b8c6e71e66013c122d2531af20ba4122494d8f560c661ab83189107127424a81dd1439193634f86a1012118062cc907f01321932224c4fd20c9001e057844912ca001c3f1861f201e25c4441438d8396003c2d985bb1ce21674a8e925b071a18044a68beb8aba2c7a4a6cbeb16322b645618b1d15da2c541e19325129a0a025f5c16904024734497494d938e3114627492f9b8a24bc5a78a1b14b62bdc5668d6d167a0d041e189391286315449e8233188a23644af89cd06fe49bc4d5492f981625844af895d127a32d44868c45182a172cab785c91cf6479c8d6862b0fd6131c39e8a2a8c0316ec2d9800f1f760dec6ba8b30871b003ca8e925b0b66072c30e859d0d720e347ca837b0aba46741a084808abb2d445ab8e2316851206a998df4871b003c35c86ed0245072e0078e710f5a072c6b88050839718742d985bf2425003e02385b3001e2c7c2ce8e710b760e342408b3915764a2462a895f125d003e2ce8e710b7616cc023838d0902003c58c81cb0e6a1cdc58b8b130b3a1ea4873895f121a18ac28e8bed28122bfc4a686da8397344c873400f8b3a39c42dd85b3008e0e34240800f155e16ec59985910b3a351c6d1400f8b3a39c42dd85b3008e0e3424086010402072c5198a6b13e62ad4605859112c2257c4b1893d121a3c5cab785cb0b9218ac26384d1001d072e07492891272250c62a8c45121221fc4af862b0c5a434c3418687181615740e58a5b159a0f3c025815b239a254c8628ef08c0316cc2ce87a9177a24e462289090c5614742ff8d750c0237d22ffce7117d617fc4b946019aea364471c87ea890308045398a3b13f62b8c5528add15b22ba42c88c0b12c2257c4b1893d121a3c5c2e585cd0c56131c26880e701be003e0078821126236bcade873d0a3d0e3678786012376011c2d9859d071a347c85391cd15fe2aa45608f4116090e362d98001237650842ce80472b2216ec8b8838d14e628ec4fd8aa515b22b7c8e68f8d1b7224f49529386871b46ec2d98001284216740239591071a12041608ac1157e28d622691c4871b46ec2d9859d1e1e17fc51a8e8b071928d68dd85b3008e39c42ce8a3513b624f441396a9177a2aac7aa8b15078a3c8a5decda30b962e468908ab0946b313cac84481a84228d420b848115510e361c68b16946b3f8c85391cd1e7a132a43ccab910f22c724f6c7ad0f52469a467d2bb157521e65738ad11e822d0240bc6752301009601287f78ec21d8c00b46098b7e16f43d486090cee1fdcad547979dd2005a3c3c60f0c2607a483b91530cfd0d665598da315c10c661a9835928f642ea000c8172076) (ReplayFast.packedGroup 6 0x1e2134c69d138609a2219c43b012a1f821dbca050aae1f821c6c0ff29e50c36186942e855f26d42af8c4512a5097e0818a051d064f3c7d64127800e2d340a18a9314b6286c0938b45298a0aba093caf7000e2d342f781430f66049c4da8b51184a02bc2348b331fc2409c08784e50a16347c6908fc1077609cc5848ae30f561eb41af8a5504be2d3c4078ee70eca43ec2818c8303f64532093c007169a1ecc4da8c45184a0e3408781271d2617ec326873509ca129a1c6cd1f1a0a574a196c10f169a1ecc74989b50e6a30948018c2a863b0bfc00385ef02862a4c50d80af1666169c9fb8b4f065a0e344db89b5137e338418e8cb5121a309476a87cb0f9e18b47f0868705ba3bc444091b6871b1ecc5a6432d815e2ccc0a18af70ffa11a4584864904be2b8a18ec5a7136e26d44df8ce1196a309476a8fb50f9e4bdc8a58687083243d217fd4c5000e2d345a281431526296c50d82af8f6626d46128031166602bc5a88d9f1cee17ec3d085ab0bfa1ecc4de89b517a2311436287ef12a62f54091c1d51a2d001e0a18007023e048c30e8b27168a2c640c38b3309de409c4a38c551bf61344263891912c2252c5e8890d1ab6168452d8a1b1e0a082c0d380b51042223c157808523c10abe48685a11e0a18ac10580b521c5048e6358007023e061c5998b4505fe251c0918031164d048e157812285ff3154003811f030e2ccc58c8b4f0b422a4c50d831c855f3d3c5a78007023e061c5998b19168a0bfc1c68b27025e347c5848b51030e2ccc58c8b4f0b422d145498a1b167a1bb46b684810d22597c26a806904f60abc49e834f1eda1c7c7da944e85ff2bdc5a88007023e061c5998b19169e16845498a1b05fe2c2422687ef13b6276449e831c85ff0bfc196438d9526286c1b1c4ef0a2a356ca318946865b2bdc571834116a2001c08f818716662c642d0848116890c76a3185cc85ff0f7c003811f030e2c641b38dc4853f040432b85e683a3014417f819f9e8e0f82094c10329fd047e30f8007168a01ac5a88b9902e21bb408f8075020207f42f281790cae071414f8b332ce2124c22387ef13b624640188b27071a04a48df90550659050690e8362823f001c376806b16a22d1459e86910c3e047c08193f51f422c240e88af7183e1674730936e823f2b8c08f8141033e2ccc2da87af20aa25ac60c419f95c62cf40038b45033e2c9c2d3949c833f001c1c6812920aa1eba094c129249630620a0c0070c3e01ac571811f033e1eb43d58141063a178c196d21d065a0d8e53290a10e0d0cb683b92490c1d0c7633385490aae1c1cb0187868283001c30f806b15c6047c0cf8b4f16a20c745848511028211349aa431d8f5a1eac30f90eb06c63f34299831d206a179c2f1864f2b46492c26d866508020584196431d9c8a1cd429993dd205a55720cfc7ad16a22d1459e8691164e3a24a4e87350b4e2ccc0a090eb06c60c7404841418f5604cc4eb8a312bc1047e5a780070dda01ac5a88b45167a1a4430f814315ee050408f835d06b60d7c0118b09033e2c9c744825f0e6a2ccc18eca652ce64d120cfc35b06ba1bb4035861f025e45645b292e729f241dc53c411f95ee047c3d741418b3a16cc2dc85b7164e0244b61844705b5047e82a8fa31832049c6d4896b1a3e067a086c2531df5042e8c48433173e3eb43ef4007800e047c1db8140800f042c18e810d18aa257c49c893d000e2d44593814314b62c64a6985c5184a45bc6228fb50fde254c66e868703aa399a1dbc819000d04361db810b164e043408fcae302162c9c50e8b5d00a22ccc59e811f05fd0ede003881919b6050630f81410f521a7c3268c1901ee4f1a0a0c61f167a2874028831d16a22d3c1b395d3159a042c59386b91526296c50d8141076e257c4ae8873196a31140418085262e49bc7f388490fd50ede59e831d16a21ae48a586871c0607bc1db4873846625844af895d1072246465a8c45255a1acc98b926f1fce1f3c3f789530f421a546d78b851d190ede59e823302162c9c0bc817701b6043c2fb859d0f421e947a586b319262bda0a0c61f167a28740288b4f063a2d4400583672ba6042c59386b902862a4c52d84c509a63064701889112be276434387ef03de21cc22381770736043c0a081e9076e3f82448c1430d72042c593831d16a22874566861f167a134c70184c51832014400583672ba6171c5498a5b143632d4655926f1fce36bc5c98901131e2244717868712ba31143f587ef12a637d422b874506820f0c7b080091ba538be0a181ef03ee05dc0e481cd028217dc2ce8f4a9beb020c6fa4e039526296c50d8947123232d44b089db1f6a49bc3f589531b5e47a44c78df5810a1d1266dc10b164e043658c8dfb09aa2cf2003c31d16a2042c5938a931436001c1cd911316322cf426a8cdb169e04345718db99bf624e462a893d188a257c4e687ef12a6452c3e78fab1d19043618e8cdb169e001c59e9113163213540858b2716a2296c50d8dfb023e24e462a893d166631144af89cd1f6a043485f8b0899b7001c59e810b164e336c08f934d1665336e65e8acd02162cf48898b1909aa2c9ca698a5b14362b8c1199321166637ec7b68939127e1a4c34a8c2512122f042fb85150c563c1405d90e0800f2bdc18e8b5102162c9c0a191131632534c59e800709aa2d3c58c8a5b1bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc19c888b0939353e40a87511a9d415682a81e10039415606781e1003d40d66d79123046a1ada142cc450fde254c7bf81d30509401676283b8a00713543d090951b4208cc11a822d22be210c6d785410ba6146c074804ca0032b5c5fd8b0b15d63f8cae14cb98f6632e47f34fe1845a1aca7e6c6e5067615ac3cc4fab8d2233d465a893506df338c1b787cc841f0ad41074d318dae256c4014c9fa8ca25c25fdcc9f1f562bfc58284d501e22c243d085a117f634c264fcfab15fe2c1426a85cb01e2327c58440f1a68603c22afc69d0abd3f0637182b09f7728740e84fab9f5603c49a1903b1f153eae078934310323e2e5868ecb13a23b549f5490386a6287430f9113252e014424789029ef30d4c1dc8c0503ce49e2791c35304e23c8a799c3531e661ebc34f80909e470ee46028efb83ce04ea70cc67d0121356630f93c49a633de45864ca9a16a1eba442c1352495055e698803081e32c1c582888501e2055c40980af16061a443e186191602169c79c8735265d055e575815701e202bc5818885160a01ac8dd8aa916123d3c30c8b01105e251c9fb8cb5264a2c324a0ce190061055e583888501e2055c584806b1552204c56080af160647ec3768ca91601055e5828ac102ae3eaa0a3c1471abd055e0578b030d22169c6f78f3904a61cd49988aea81e33bec5808b0f01e22bac5838b050d22280c53d84ef0bfa055c48c8e3f0bf639dcb5c4157961e2c1c4a08001161a2c1477d8b010d223a243a185fd09de03c45758a0314f6290c4b089db1f6a452c7d991bb16e22b045c98dcd1ab2478a078cefb16022c144a08001161a2c1c58788850b8e1a445018a7b148620748dd911315822aa4121804b09de3a242fe92bd0e8625b443a891d25e2478c6ea8be513b63ed48db87ef109a3dfc22381cf10ce072408b91fd2202055c1e79279027602c40784be5923238fc2f985fb1a5e02fc5f24efb92822214712c6191e1d25065838e25161a2e64442c18716063c8c5878aff110a2bac7c58b070b422c1434884d5227e3db45848225103a3e6c48d94fc910b061c5818f23161e3e2c5828aff15520e6c58385a10d22280c53d8a43110a3ecc45989532b3621640008941161a25844e68fb51df64e1c7f18a8e910b16844ed89d913be2504486932b1daa221478292a5270a06127c5cf2315fe3e2c5834f23960a2c1c7918b0915fe3b6c7d5c04716013c8e582818716062bfc40884d50b422c1c6c885cb0e2224e46128909196e1d2c400862b24fe1474a8d8f229f172c1470e8b010c3a31ac5868f0f1c493de69908b029ea700c45804e63845a398c9364f418caa534279ecb7f2c7522be6228fb28c03595c45780750a561802795c52926fd3bee2d08367140629ec3e787cb0e3a4fa40d781a9219d335619d881508d2348477d8cd503b650fa791c6750cee4dda77dc46909293bc6b2695fc9d973d0c3e54ebb856a2222746cc5528c64b72737c34701c60e0a731c7a10f4a21c23e3ce990d621abc11687c69c8b1a7c35095a49c73186433d4e2f8d9a09c4701c19d0f5d37be34883329b8b16445a74da9ac96516a0a3c3c9028d21262f7884897e300845f84995815e26526b8c0af2bf5356e05796069a7b03f4aba4d1786ba3d4a682d0b52bd124061cd91648b7b16f448042698eb609a2106c349041927e63d689f882134d0c0844cef8b764d6a66dc35d1ae1324e738957c853f16d414f4b7786a6505a510c749144117062e08b7693e316d44f845d586b6175260cc353228d18ee3ad8e348b7318ec4fe435f815e43b20cec5b706bd03f61ae819c812303f4048418d831a02420c9c193012104d609a809081e703cc04840f781ee024207ac0f5012106660cc809081ab035404840cb81960242068c0d101210336066809086bf16e404840c9819202420cec35f0121034e0698090816302c4048401f803e06720d0c01f034104f600f813c803b00740ce4139803a04e209dc01d027517fe10b94650bfe25c25eacab919de2b42336c09b012e19ec33644ad895a2ce25e6cb3316722cc48158b20970b2b740058b0294ab001c55a44ad966612b45984a318e6a3a924c4cb4f12b344fc5a44901a14a183a448c813272a1ffc401876108da0a0a447c57b0e1d21ce5e6813c9093367c916483b808e1e1e3118f4e8ecb400483580908ccb3114acd464d96ae2c3457d8b2b15a23c0c55c430d893a0c3424b45e5862a4eda2e2d0991d39157e4ac91430121129e6058ab4831f063c04842ef9a161fba091c59f19b9021e1b08eba8047048c5718023067e10ec1c88225169a1e8c3f287111bde2cf2011c33f02462b8c21d8391044a0f9c3e48b4d0f46296c50d84a716120d241a8834f15ee0bbc32e8fad01fa53541658023167a127c4148def212a262404342ef96320cfc0918ae307ce036c1778b4c894f036c5a682b716320bbe69e8eae856f070c7d6865501fa0b8c1774123969a1e9419f8a9314b60d0c1a0834716122bdc215845d13624c140bd84a7101e2d442af85c505c20adc24981ef03b23f1c00b8143228e156c593868712c2257448c8c450bee254c09187ee8b8b1e9441d8fad16662c647828955127a33842e6836d0f6d157e1a18b0906822bdc4d8817b08562d343d287e50e5626145998ccb12aa18b2253c45d08562d643f084818aae125c24a81bf05da) (ReplayFast.packedGroup 6 0x55042fd8b390b3a43ac7a5835b121e043c35185dd1f5d03c60788b5690ef2d0c3e48f0f01e303c45a8455d8aba1fc443b49878b6e179c2f1810116fe36c243bcb510aba1e7e5cc911c8b7f2654aae93dc8abb00441b1c4c1103a44541b144c1963e2cb45a8859119f62d0a253cb4b030e487a1b1c00116ae1dac58f8b2d153e289c5a5818706c62ce208fd1cd17f503c63898d9a802300440788b1f023e444c10b8171033f2074376411f8022047ca8e8b56823f014400880f1163e067c5748ad315fa0f0c2d9861d0f92047c0b889870b7e2d445a1871314b22fec260955709fa585c9a78c590e6a07a453293da823f014400880f1163e067c5748ad315fa0f0c2d991cd298e261c08f40f195a62d0c2e380f116ae129c5a581870d222ce466b8b671f1a2ba449e89cd0f9e1044b3e44a78b8e03c45ab84a719ae4d0c2ae44a792ca0c645fd8ae91d86397c4e640f1aa3a00465698abb218a2c7c008800126422d4459c859116862a247c68c5721810046862801106ce129c57e83410f3d004625390c5163e2ba486f8cd710ee207488a8b431696004434880f1084a59f243bd0c515d2437c66b8bea894f431454484a68c1b4fc486d44a7a18a2d5c58f8ad31576012c30688772242129c5745121879e03a40ad85d3021e24f468f89cd1d862fea253d0c516ae2c7c86f8b3919ae129c2e5881d222a24fc5a18b4b12362f0489050df8632061a306cc55196a174c06d80e90c1a2ba2862c6190f863c3c40c9582a12316cc30c934f0c2607a486f47d38e221f4a306c60d0f9d41d607b85e69e672bf45968f330f4202363d2808c9e672cb457e811909de094c6e09295129e1e8c4728f3288fb0d4c791847ca0e7078c00e4fd386aa1d941638b9b12cd21061ad88409f0b1c2438685770a693dce203847108de005a5c3c3411135045e08b811316e5077640c843b092a12740ee8b8703fd2a3654685149c472cac5888e2316453d7e04883929e672cb4b5a8afc9d2316cc30c8f8f218a17a26d2c45d2c2533e667a8c5522d61aca5e4c5a7078a0d049104b919f5a4c7c176888285e70d4c179913908ce222a4c2c96d12ea2f046228ed5139e1fbc8a594b08df320bc57d458b9e665792288c5110ac3243c32989848a2302bc2da86f90caa4f7432982cb1722157c07e8b450a22533cb604511969e2c245a88a551526286c52d8ae30a2228947f98ea70ac207cc0fa87430b152e465a780af16a241acb3983530e6a144475346f98b6a450c00386f920d61a8c91885332bc2387c65989f9295619ea37cc5b501fa1ebc5c886f92ae64b049e984dc97232e4407e85b52286001c99685eb2ae60244ad285311fa6424433d4b918b6a157c8a180af243a1374ab1888500ee41d483995f2921f0d6c609890e9353562c5a4490f8b6a3d2c8a18bc303321754327924f002e486c7af44d989b21f2430c816889b3186430e84a71722186426c8b51159a2c64025890f127a209c96e90d101b643b4a7f8411044a1f3c4e389d1188a3b543f78687088e054c67c93b8921f25844e689db0f9e1f2c16e89a889b3186430e84a70bde136458f8cd709a21354605896112be24f45f18cb5121a1f3c3e582dd179113662c8868312c2257c4ae893d17c632d44868c450f9e1f2c99282dd0e322f242d68e910b421fac26c87370e7a243c48a916097931044016862d0c5606a42518bc914fe473a5e4c59125124b7406d90ed14e62af4032804b126214642b1851e9403036c30644a7894e2aac41b8ac31ee6439a47bd1f512c1129e2d085cb127224fc62a893d188a35bc4af89cd094e1f3c3e582dd13522b4c47b8b5093534e146058a5b143626a218cc69d1e6242d418c853309fa50d48b3460d882243b2196c4cf0d650c7618e8d410c96193c2ba8016863b065c5e44127800e2d340938b271cd604bc8ad84e50af241dc83494890c1a2b8c1248b451bb20c7456683d11f4e2cf218ece6b22b615e483b914701fa0d74306812f1a3e4b9ca438f84824f001c5a6831d166602bc5a8812705fe09ac82483bf065a0ee2093c39b024d0c761cd8127000e2d342d38da5168a09ac500831d16a2412419683be9403169c66589db1b4a2d141358fc51402111c8ef513988760c341c84e419d72390469148419082259289bc73d1c6d44861128c32a2071a7433e8764a1f727c45d550f3823213949bd90c6a1db0d4c1c950e38e2e1ac22c1c5830d0543868e6896517f543465998a5525122b8a365c6cb21a1437e9d596bd09ba17a2868c4fd1951433e5ab8b4316962a24af34c778d3a555a289c1c1081511f63d789e908fa0334a19935e890b1a4426a8c7709090b061608aa507922b52009c01317f5126e371881d0486563c28993310afa460a245c353165a2d2c9dc8ca10936092413b8211021e329494a8133091527be2d389eea18b154c9b843058d8a0c1436047f1903a444a05ec9b7136a26fc65a8c251daa1f3c16e80bc839b19d43f840bd921a169c2fb8e8f0d0e434c49a862d039a02f46d783e52915006eb67881700353ebe0cc80d8806b1b9401a833b20fe1a7c7d750a59bd604d41da869f0dc141fe372826b2499390e337866b002d08361068e431ac111fea09847f2c11227e820889f09aa23149b5507788ca119c00b506986a658fa832d4591831418658e83e11c3a2caa82bc81d06a6)) (q (ReplayFast.packedGroup 6 0x29cc48f892723ca20fc53d823914ee11749818ba104920a2a11cc07b00fa015403f805300ae057c72d80a501420f0c11c401b80f601f402a807f00a6015c0af8e5b09ce29dc129881d174212bc34883550712006c53d83e11c4a2a7c53596c714fd12be03d807d00aa01fc029805702be396c5d0869109ce29dc12984af0711139e03d807d00aa01fc029805702be396c1a98ba10d2212bc5418d7b071213bc48e8249184a39f460244af9c4a29fc0c390d310ba2a1a1c4ca831af613bc674891c82c70d546f193b9042209dc04d83111ee5057e1c48a9b02be12bc54b80a1014e1ecc4de8f171ade2ea434e8d670db2058c54944af814a029c9a18a9321a6258c78b877b0e262a2a1c6d03720a90a2e11980a501420a2a1c4c15f07124d4c54b43898d3a09ec47983d507960f445358a7714e60e341a994f308762dfc9f787af02060e442dc96470cc61524386415f82be12bc54b415f8712057c34e827b07aa0f2c1e88a6b14ee29cc21d94f3279a0d4c1c88b7f1f46591c5158b890d9e4f22257c38902be1a7437184af14e611042738a7706a61ebc2218c1313e216d42dc934d09be18045bf87d916ed110e21d8b991d622064a7990a90386110a273c27b079229ac9e68b7f1d6112be1c4815f00aa015c03d807d00fe014c5d080a707860f3c53b8a6b042e2e645418cfb14fd0e2602a805700f601f403f80531742029454d81e7152e1b8c54987131dfd079e8bc87b282bf35c454b86e31526015402b807b00fa01fc0298ba104f6057c40288b7104e24944cf924509aa29fc2738b991535057e6b88a970dc62a4c02a805700f601f403f80531742029405080a702be092414788b7104e24944cf924509aa29fc5cc92431535057e6b88a970dc62a4c34e80a1014e057c45b8827124a267c28c84e51789058e39a84ae82bf35c454b86e31526015402b807b00fa01fc0298ba104f6417c112816314ee079c1c4822502be0e5a1c4c6e315260e246b7896321a5139e05280a724850e261aa8a7b0d3a028405392450a321ab427286e11bee004439a8fb083cf1b8c549869d0142029c0f387ad216a0e2427392450a32131426a84e5138a29fc37084c30bd617a437a87030f7a3a0c5f944e78822247c65a843b1fb62a6a0f3c2250dc62a4c1ca815f844a058c34e80a50142028c05380db03ce491428c84d50d5a139453f86e103a21cd453587771872057a0f3c0db0142028c48f892718aa21fc0af8a6b020629fc26a84e682c7028405180a706a6378c9dc8c0503ce0e540878b8909ca1464493887f02ba29ac0b18fa90f8535c63da89bd19121ec413d80a501420a3c12487b9137a35bc378869d0142029c3a48ba90dc1335e34e84fd0dc2183ca2f861289cf139c2e74bc59b1e12ba5c4c69d28a928ae34e86d104e209cc07a80170a5e1c1a4cad339064924a65999027164d214e59b9027165518c62f584c5171116fe0088d2a8a5b1a44a51438183f2071a1b1c2f52b9214b20aad0b5054903160aa86a30d4a06641b180c5273a4f749838d7086c71a8c35281990f561c142959307081905560aa892906c614ac2989307178a005a1b1ce010b7d055604383610a6616fa078c0e909090316700899480232d0c0088b991b6203c2008cdb116a20314008897318d6433a0a7c103252e4dbc5ae85e91c965032062c01123762d0c0628b9901e10316062861d06c5031658f8011144e299c54f8abb222a4c84000881916862a2459c8cd716a232f47c68591211a2d2c49c893f128624f433086911b223b6427484ed121235bc46c8b0f1eda1c4438a87170a363ac43f08ae902621044074822d070205fc0aa814f018a18c44298a2aa22b2c7c5ab8011168646ec04f8b50a1f714cc04350db984a32b2862c69116452dce52f8a1f16e5208ea5c8822a0f32004ac7876123050b061b382c1157e0f145515057878a3b8a7d7c6e526c91ad625286b49ef31adc35884d324ee35343cf82d51b5d3cce1a98a712676451a761c0af1d862d445a18f330caa4afc5ab4eff9dfe377a6fcce3f1bf13cce0578ec316a22d0c58f9321013e2d5a761c0af1b61397e83580909b6346ec0084d9b80222b4c1e88b5499a72bf41e58ad286e30dc47574bc5832e2f122c4c5890d05330e1a990fa882b105418047d5883e1f52494c45f2b4214ac4944c59996619ec3234c3b8f6630ec3bd4c578d2a0d3c44d42a384d60a8a610cc552cee28b25f5c84d1052128c31548d793fa07140e08c210a66036243bd5eb2bb20eea3cfc1ad035e057a2aec0f70bd1130601086a51f09129e73887ae891727f43d7447f88ba334a09dc0870f5d004656980110aba2aec43b8ae9168613045a586911e6611fc48e8bf91986092460293b91ef2119c09d8d0488ff21dc5748ad30022157455d84c116963ccc1a984a7213a2d0c3488b2d09de012c83c85190a2e2d442c084c5103a3c3c60b8243091641dc23388d10e9a11fc82b90ed00f217742938558894f2d0c5a58691165a2c7c8198a89094e33e44a344c1a68613049a1879f16a121de2ae801106ce52ec569855d15760f3c0258a9f144e2d0c1198b9916ae03c43b5887712ea22dc46b8291051a0054124890f1abe3f045a5490f85f21c7438f911890ef2d0c5cc80f116ae21dc1b388c500222cb4a53934300222cb42ae8abb21362bf45a580311b3e) (q (ReplayFast.packedGroup 6 0x6c6c64a7980724f2a53bc039219929d600d8039257929ce01c92d693cf00e400d89e6907b006c01c883c94df006c8db4a6b803647ca533c01b1cfd298e01c801b14e9297e01c91a894b700e48af4a5780723a62190c0390641284600d80391421294e01c801b2309293e01c801b2419292e00d80392265291e01c801b23d1290e01c8e66922700e44894a3f807242fa416c0391059209601c8824905300e441448218072208251dc03900362dc242cc0390036216251bc01b00723dfa41ac039003620d2427c0390036213a044c03900360222419c01b1065214600d885080cb006c032484d80362132519c01b172528ae00d8dae941b00e400d8d3893e3006c5ba49eb95962b249358acc938b276c71f8919195a3c24558498193b6277c48c8ed518162d146568a5492c71cd49d74293884a0a4a4abc3bd1df60ee2493cb3716822c742d0934b1ed923ce0f29038918b1d2c8bf48abab5a2c2a43fd597169520fe5aa8b0b168e2cfc57c88178d22307a3ecc70f0aea3c2a3cccb4d168e2cfc5678b5515f21cdc129844d0fe50c563cc831513451e6638785750cfe3c2c04b802104e918f606b8bae8a2f2bb46b08afe890f07ec0968172807b205440b803c87474154309430982c20e4a00cc43b1fca00fc00c42a3902a02bc21283551946118c151903703f6007c00e80f507250aae1848a0c8547109445541e788764f349f740cd8072254c7da8f18814f0acc1f683f30352481201fc49d05da3f9201dd0b3073e1fba01cc03b14be03343dc803b14be029c52b80390fb200fc51d8093146e0aac52d83cb147e0d4c84e88d0819b26dc65a80390e2221fc3e58a62807f21fc53180a714ae033451b81e7007e00ec52f87b703cf0aac52d80cd146e0cec0538a570dca0d9c01c803b14be0f1c51f82a30c7a08548ec40cd8076297c1e887b90076297c1e889bd1912489201cc2ab007100fe4db89b523ca2e0c52187fd12ad00e601c8a5a807b565400b403994a600ec52f87d910fe298c3d989b5184a03345258039007e26f46b785190b02145c2628c89136e32d401e84870746079c51b87cb0d5a50c441f8a33223e28ea243c0a70e92295a1d1c03b14be00f401c87950f320c7c243833b146e0a3c1e883a3147520fe01d8a5f07a220fa43fc7d9197e0aac52d483f8076297c01e803911811f665298a470076297c3d989bd1ade00e401f91ae8ee3412460c456d86a647c2155c03b0fb2297a0f3c03b14be029c52b86e50fb2296a01dc1e714960aac01d803f0ee10aae52d80a72686295a0f3c0a714ae079c65e82ab1466029c52b81e714a628dc2b68619148e183451d934314b60c6448b8a4e8adb079c3e142ab87c2079e40c82ab14c6294c389910b1d7e247a053c0a70d22294a053d64b14a6260449280a7149615b40f38039007e32c48d78a46900b0f84658891a82eb05d40e6479d8e961e723ecc7b31862442a3cecee90dae2002303c42506aa3ab472a81cc87470f541e583a283cf079c2b6ca5f007a00fc6208a52874728cc60c8a3e8557207452d41e79026299c40e913f14b5055e00d87cb0f9e18ac31682dd0a7a06a443240cd807600fc2fd40a7807a00ec01f8a531a5e260446285fa814b006c612916f0236311409187ef12a60e8c91940a386a609ac32494451d8a39141c940a1858e0afc0c981890a5201e203fc0a100fe1c9440d87e10e921c9434e870710362f7c64140a180022cfa03fc72510361f84000842b16161dac67b807d103640ec58d85a10e4a3004572834309aa2d1c348904080fb2ccc0008b3480f734fc2b6879c80af24c428f405585520aac13293d880a72cac58e934b1519009e00d802700722e5200dc1e7152e0284051947500f601f402a807f00a6015c72d801b14de434c4ae8c450fd61cdc05240a381462a0c03d807d00aa01fc02980570142396c0ab90d2814701ec03e805500fe014c02b81e7152e028c54f947510262e846588a7f09aa168471692448147006c53781e7152e028c052d1bb1525028e03d807d00aa01fc02980570142396c052873721a62e7490840a18fb2006c53781e7152e1b9c0508a7321a620144ae8447188a19243f58a770e6a113434e8a7b0db23c441aa8425210612ec06683928143006c53780a114ee1f6441f8a9b21a620144af844723ca26e453d40a190fe2a0c00d8a6f03ce2a5c05080a3014e287453590d302320f143038960814f20fc54d87d903ce2a5c53f80a7150e259451a8a7a814f21fc541859f06821f6400d8a6f03ce2a5c37380a3014e1a0c81e89610e6a246444e90270d1e3ff243fc83f1536006c53781e7152e1b9c6478a7f23762a4c04f8a8a907f006c53781e72bde2a5a402c0a3014e341c3f747d9953e079c54b801b198229ba3dec42b1c6505163d481448eef063403c463d866e1a7ca3446018af241da2dcc4691dce2004a05857d20723af4a4444e7809e35e2257c75318350e2653c80fc851718f411d819c82bf0d6c9fd40b786a610ec1c8401b8036079c54b401b80360a2c54f401b80362a6c0af800104f602da145c07b00fa015403f805300ae057c72d801b1536000489f8a928473187c635401b80362a4c869895f196a4c94545401b903a057c051801b14e608e4a9c83e11c4a29ac53f818701d22a1c4f58bb325b908e603d807d00aa01fc02980570036) (ReplayFast.packedGroup 6 0x27344ed926f1fce4c5c51988c91322483c45888b719ea33b44928e2516421fbc3f591ff12a647f4508874494032804866cb2f257e2cda74bce4f189d369648181d09a4b1cf451d4a0182d22e64589416982d2171c2768a010033000440c843b003222e40df90a898eb260c6924a01802205a42768b8508871ec440c90cc82d328042218b210b8e25fc0b48af109da2b1c59793431662094c6f74a01966e28045974443966e2cbc2218a01813e2cca221c1690b8e2bc4276881d07c245449a18e9722ad05a62e384431b4a2cdc86a8aaf165e13b4563816926862cc426a860d15ba246c1128c3312ea2f0463a89cf0ba628043e750d580222cbc30e82170f862cc493590d49b4b110c6d2951d05364d4a6d2c44315ba13b45638b2f0c1a54745574443965e004427687b11642442c03e8d371662110c6d28b84a2172cbc2e38e1d02d24d0c598503da65a40f47c744a98bde2cbc2548bcca1eb2e54515497193da25c2276c4ed162643d48dd90cf225143d640e90cf10322cda867cb2f1afb4afc59944ed965e13b45578d7d197a3e6c1f08b31219e2cca6becd7d21ab20745994d7da1aa171c6be50d5903213b455787b100fa2cbc65e83e11662433e76d8b2089db433c59b95ef166213b44b090cf166e1ec4605807c89db433c59b8b2f09da2b7441c84d51e3e434e3888eb0a19f433c8dd8b32a19f2cbc3e493c089db2cbc0748f4509da433c59b44ed965e03a47a2893f178246ec5998c5512be35bc49c8bf9188a13540a185c704f61ec440c8c6b197a188c8668b31008e3c4c5fd8691002213b435993850e6e348c116922316f2096a867c93d139a46ec597932516653ae625c90ce99a33ae4598447388e620042be93d503d2334283cc047272a11a483c50cf89f257d2866cb352bba402c21580011732215c3968661037e3f926e6d167010d2a7e1aa92ce8fc7026c04b867a8867203c3f187e10e2240ec42b8b3f034606fc2198ae5219a2a7c2318ffb0dee200254fcb470d2202bc59a8b1b0b42125c2348dcd12da24e42e48a9ea19b203c862cd9d1c2e118cb5690af8aea15e41344433815e2cd4407903b163616843f188570372070c59f87e10e2243b46519395215e2d1c34e84330eb631cc6ce941b0b8642fe780867ca15f1a446e6896d22ba2fd212dc8590a46096a82fc3c9177534260a58d0925490bce64194be8537000405b881903ba0a6c179504d8422255a81ed30b249540de33e8e5e92af0d744ab503581fa04d49b0501781224b1493c5013a4ea492a801c5531ffb48d48484f9f86aa4d641c94e8d9d1a147a785c81922263c2a7bfd2cd0cfd352e33f8d4a9ef3074c3164f6d82063eb43ed94829ea301dc9d94f19a6e219742f34f0b83ba22e41768fac9e130d4c94b4eff8122179a778c69d1de13bee2c58f2303393bc63ae870e9db31f5cae58b7e98b3195462c4ec58d3a3d2a75ecb2f27122bca0a2c14528913a660ce8ca884df19ec137801685171eb41454e8d925628ea0a2c19d0b6609c40a24e83833a269e13289a688f711e423d437d86fa1f8432e8c829cff04040e34e7d83d235fa733c6a50e1939561aa83532ac9392e39a918e9a53026c83b8d289c8b08ec65248d788c2235c0cb85b50a6632cc9ce93dd057e376a716cb55168615a45a548d7832e235c043961508c24a1246bc0870b6a07ac0f494cb1966065c20492850a563b5c46b80789b270b1c6c948a9ab3e22a26e9c9fd0332193a6e6c8ab1135372e8578acf2d6e2be218ec5b5063937061a0834915ce328c5864db9878a0d044ed89d913be237c65a8ed5262a53843e78a7308a63f5412c8c9881df171c30f89f301dd082615e807881df03bc4a38919196a25844ed87cf29c226aa077c3410ac6169c73b8f6121664bdc07789d913be32d476a8fe729c2452c8ba40ef82360d043f78953019a0e7c42c88d310ce20a410492770706107c07740cd92c203322b1c5a7193624d444e8455128e257c4ec882f019912a659886910fe213bc557909b12962f448dd8dcd158d015e4868cb50f961f3c316862b0e361c640d484a90ac6019402b4db1ac8e1c226d7c82910b136a656d85a715b9364680b8b169b1f43145924d8d95b62dcc5524bb392aa27344ed862d0c5635845d94d7b904228aa6b8cb3d00022d026a8ca3714552dce277825302320f246e09295129e1e8c96440a5964a2cc45598119057500e601c80a48037006c5b94865803621926a6c01b00723de269fc01b21e9308600d803918412fae01c801b17d534e601c801b2005341e00d8e8c850b006c01c8284822f00e400d811699ef006c81a4985803600e44c2490f8036243a3e3c01b00721f1a086c03902192f9600d8be499d300e400d8d50992b006c01c8ef0875f00e41d74c41803636e261cc01b209930c600d91228013006c00449ab807226aa1f8c03907e1300601c801b1f3d2f1601c801b21a92ece00d9322834b006c0d24baf803648aa321c0390c852ea601c801b1b95095600d803904a92e7600d94b49223006c4884b958072374a5c9c01b1b512dd600d901296e3006c01c94b0953f006c01c96609537006c94d4205803600e41024a9780723d42549c01b00725a0a546c01b007252920bfc039003605fa545c0391a99278601c801b13c12a1e00d803919292a0e00d93e894ff006c9f24a7b8072)))) (q (q (ReplayFast.packedGroup 6 0x16de4ac8b5686230c444d1455d9b8224d228cc21104ed09a628c826910221f0228cc047165602bc01f85a704d21ba43718ad116822d24348960d1bde3cdc129873526622bea09cc1392d7a3412134c04710262d041348691015e00fc595960d0b4e3ce439a8e730d0211a45fd884715f509a65a4855d04d22ae4057803f0a32252c40980471656188437c451999822b440258b411b8a32246b7851909ca37dc12484a90aef2b445738ff1079e0a322aec269157237140578b1d1cf64d2c49f8d6f21821572134cb4f015e204c0358b1d0aee2d245a08e7b127e35bc78984e511221d6c70b868104d25a3a2bbc06b163a204c5a783e11c522caa2aeccc115a1143e55a8b2715ee2b8c71e882e895b27b42af449192ca10c649d9230865f3d34a26430f836e415217fc35517f50b8e07180eb1af50af60c385b52d810ae693c95a4856f36cc7a68ddd1c9509e640187ff0eae1b5a03dc33b0dca01ec36c41a1874234ba0b7ccbf173240ec9fb80c508760a1415b87d716fe1cac396810529e609e40f392972c6252340fe8e7f02aa1eb4a5685eb02de12d414c8c292a56078c62c81a084f30414375804f057217b492384dd096612d401085b70aaa179c1528625057a12441548d8904f10af60e38fcf1b9e421caa88616857304141cc42b7818a0a1421d93f7173232fc3f282bd1f5a0adc17182b9016e09e4883804f0a1e34acacd89db19c20c7484c87ba856f031421d93f7173232fc15b87ab0e121c3439a87910aee005c92c830f092607bc77287eb1a550ade062843b0fca197c9fb82bd197e4a5c15b82ff07cd0c763cc8b0a85ff024435187090e1a1e442bb81ff002e0c3c24942b788761f9415e93f7197e0f9c04886a30e121c3492c9516850b10ec1aa831d050a27047d682bf08620adc1f3428586aa500a062cb99197e0bfc2f08cbf17324fdc06282ff0f6626d462289bf1daa0a147d682cb1ca6286c55a8b450aba452c9c288b3254a1d0c6a84285997e0bfc500842b0f6626f478b8a6d137e3b544da8c25188a26dc67a831d27ee27049f78711034612b41978665168a2cf48a588b300622f645fa85d9098a132411682350bd628ac42680db104229dc1a38284863b16d432a93ef03224a1c87d831c94030bfc5cc8cbf0bc22804536d1b11d25280665f8b99018a0bfc2f087b3136e26d44df8cf51956311476a8a0114362ad45a28b090fde22cc1e992a522960d0c52593e3167928065cc82ff197e394c2f0c5e11699199665f903b05fe2e643d989bd1e2e29b437580c5009e28043328b67087a12349d84b678f6626d462285910fde30ec5c68447205129b68d88de094033a54559466587a61ecc4db8cf5065e26fc6768cab1d2a2cec56585910466012c61d8a851a990bfe5cc93f7197e34aa062d3f7173232fc0b082ff0cca2d545a58b2d0f6626f44da8d6f184a3c5401884c516724c042da865502022dfc06296631e810bfe17f8b268ccb32fc0b0866514022e6474a8b3e94032e64500466597321994500ce53168d26160ea8ce88ccb1cdc5cc8d371d262ca230ac6651369178689f8b468abb2d347498b5082c316cc81d93f71732186c76c855d0bc23eb432e86550fb618540b095412ba6394ca874615857e55747c292ed0a5e3dfc62e45e1a07616cc76c93f70fca179c4e084110906036c0b08e51239a40020b0c5b30aba05843f285e30bce320c26d854701ee567438641618b6615744c293f720763eb432e82bd0fb60cd450085e101ee284453680170cfe4964ad0968d25da058430a4a6d9f26119c1b24a1189f23cfa500c5b3237e121c50084b316ca0d92500d6811f0a0ae400b8e1f0c21157635186a501ee3c642ae49858caa0a7c79e95f0898310ec04a87e4857b19747d68655057a1302221c3d108851ea63d485e6921f58cc1de48f384f2553c3a78708916f1a8c842486f90a223323cecb2b20ba2c8a303c86f10b113b6352855c888708cc63d435f83b207840bb4291807e1ecc59a403f802a181c59b880b09da2b1c59784430f3a2b749fb908d008e4e54589897f007e4c7c21e8c8317be08841af8b66807f00543038b37101642349fb84ed05221f8485481bf007d1e767588f0b0031181e00a86071626011c5908291166602ac5974607802a22444098291166613b45638b2f22262abc2548add079e29645fd86810eb62cc483c8a6315e112a6448881318d23d3c19c86ed1c2e11b48578e3884d315d4134438d97962bc219cc81319463ab430388f30d010a4600a8811165e4d0c5988291155e01ac1f08b131c3a2c82148c01518d24d0c59884ed158e050c1488b21093629b45b98af0852300549a18b3110221e720b4c23306820f0c1bf8f8719561c7c086416380ee0ce415f84c129ed01f668f845d071a51aa00aca01166605a458980150fe22aba00ac011165e1ec4500807d166e2ccc9a18b3109da2b1c348801517f605a45898a0f1c4a2c8402584ef0bfa29d44c289c7123a478c97891d71baa292c5f29046802b28045998169162613b400a8add268638942128b2109522bc422e8162802b05a45898a01166613b4563881d22262abc0258b2f0f6201f459b8a0f04660f3c45b8839104e234c1468291002a09244878d5f1f822cc245bc01102d22c4c5008b33103a444c55784ed158e0f3c597823300961ec403e8b37141e) (ReplayFast.packedGroup 6 0x35821b7c6910e2624e449f893d11362f044e6836e886325940c3869d06323cc4373900d216a390c21844358d02204c0ca815f1a3e15f477b43ef8bfe188c4b9434d8b42315465a890d273e172c3e784c7035e2134a148828856f011c31142698836292a122cee51ac1067e5558ab119be54ca029c193081100be4ec890d13b624f42e681a70c590056134802f1682067c00a82b700a600bc5a09343169220748304053805e2c74134819f002a1684029934b16822d5c55c804f069a2b9c43c80e90b9e24e45fc82451692121458683ef02bd0e1e1318d92848b46ac1ae8244869b00bc134819f002a2d041a69343056d0d36029802f163a09a40cf80150b424d2c5a08b5716921a4467c897b070e0d349c583ef8492348c21a434d833e00bc5a48b410d220d321c3c19f005e2d240298b410d22246c1a6c225124d07fe7c68b1c833f00bc134805303fe067c87041ff92ca061c256826b0dce278c8d5869d116a10c45f881e910460efa0cfc05306a600bc0c38269163a2d5c8d5869d0632122c595847d04e20ee46028447025646942728b8880a700bc1348afb00a6061c4b2838717f5014e0cf81ff04d218740178b2b16822c7400a80531c3a13945a48e8b056d07fe5a0802f163a2bec0ff8ad11572524c573819f0c46437c5a0802f163a2bec0ff8ad11572524c573934b04d22d5c00a8f8d127e2f046b790c11b8a4d0c40e8b4922223bf41128ca5161907fe0178b4104d207fc00a91bb056f0d345a741ff805e07fc0cf86230aee1b9c0278cef07de22d400b8e43005e1a743d7826916ae2594ab28bfb0dce2bec58e91bb092242d433289db16f21cd49718265056e5aba2bbc5e1086b46ec5a741ff833e18740178b2b163a2d048dd8dc519f5067e0cf8afb03fe2cdc017896517f609a41c3d343169e2d5c139ce4f1ac107fe0cf802f26862d3c58e92a91681067e0cf8ad1070e07fc5a7419f84f61f0c0cf87c4849f1cfc1278c988487295c51d41ff92e617820e8c965011b35845fd402f805e38940e8402f84862bec5a081ff16921a440178ab9165609cc568808d16e5090e0e882431c4a2caa121cb4103fe2d24348826903a200bc55c8b57144617bcb0685fd103a46ec5688243009629d443a891d1baa2f944ed87ef088e440408785fb12962f44697824918724ee45734273a37607420ffd34303a307440ff8273074b1b9c647427383fe074421a8c8f04e613f4a2b86d301fa0ee2139c02f03a207fc21a84ed0c322ae46e285b31682317430981e90b6e345c09a83a5002e09cc66b43a58d3e2b440259043210a092426283a50aed16de85285258eba41da276c5b30b1510d60ff81d1005e16cc30c8435191e04e636585b318ba184c0f48138886b2bec573834104d22d5ca868b411fe22b440178ab9079207fc2d9861903a210d4087861309fa31da21acb4f15a207fc2d98619005e2ae40258dc52396036c2f484c511ee302a0ffcb2b03a22d3c0178ab903fe2b443738cbd009e269c741843515f60464276852515ce2ff41a083c5238d14962128d131e2113b657d86e704d22d5c5fd95651ac229f44ed84e511be431c34e937a886b1b9c687824483ff09ec1348b2b03a200bc55c8b5703fe1cd434e84350b6a13b457d83c902323b8c58688d7027614cc532870f058a1702276c8411df6004a21ac1d104d22d5c59581ff0d3a2d3c39e873f0e6a09ec00a8679086a2bec7268853216613940878deb1a3e0674009953120d2024429785252a2110d65958269002a169c34e827b005e2ae45ab8b4114460e6c1e48119105e19344b48947088e11546559083147606747018f11067e2b9c7f889350706037452b41ff969e09a489e8b5683a309a42db8b4e829f16d46479143029e221421a901309b648d4a08926503fe34a4a9a414f8c324cb4083865306a60a92017c2690c3e074413d8171143a1ba45a486f915f600bc6c285b3029e2b9c3e0906b1e6225ac27647c186822d045a4869104d226a45a78a23002a2dbc4ed89dd107238fc44e8f172b9a1cec7f58a770f824842017c6f915f62d040e88a1d16921a4413481710dd226a45a7827b14460cfc6e2802f002a2dbc4ed89dd1c7e227478b873b1fd629dc90895bd0f83232c192402f83a205c43748a1d1b8a09a45a48d850f5a1eac37c8afb16821a444d48b4f0c3e2d5c01787c11a6a139462e953513ae56843888fb11bc22c344cf8dcd1072395a3e0cb490d222d3c4bd8bd11c7e33d44ee899f1cae2de46f08b0d0e22356c09d46f983a2287413481710dd226a45a78b490c3e2d045ab86f90f5a36145b284e52a921faa37cc1d1143a2d240b886e90c3e09a46c28fa30b6645645b285791e0d07460e8817104d22d5c37c8da500260d6c717815e8df3074430f8f0f222609a437c94d706a6040c94b89e91b0e3ea237ccb490c3e3c3c5a78b4104d22d5c0af82491c8107465688b4104d22d5c57d81d11692094c889881d169e348c5e889dd16dd07460b886e303a21be41348b57033a2d3c8e68e9716191e66521868a8df32bec0e88ae706822b441e18b411fe205c430f879919560dfc1c181af0df11e660b886e31d9e2d3a37cc6e3169e2d041348a2319ea32ac4868e6907061e8406d85e9098a3b843888c31086a2a2c00a80b50c59199655c8afb15ce0f1446988df2a5231fc85545e184d2)) (q (ReplayFast.packedGroup 6 0xd047c684d5127224f48208909139a1a3c315874b1b4e1474383842d0fa5085e1e18216833f2b8470e8ade81cf004c057803f0b42067c017827915aa2b6c9758947121a18ac2e38c550b9614ec2e680e701be32d467a89fb02ce2b84b538adf126a4c941a58f9d17d646ec8f18abc84f3067c0178167002602bc01f92891272250c61288d9102609e41608e6d17f61a04756903905fe2bbc32084111be64b343a582aa85ff02bc01f85a125d656d213cc013015e00fc0cf92891272309401782791d7a2c8a13cc013015e00fc0cf9289127230942e3802f102616840b3922d0d220dbc5478f9d1f220cec13c868108c62e0481c419f805e059c00980af0b8e2a9c5598aa50682067a10bc34120421a448c58233126a22643d3889b208213d4458894712f62f0446c893909ae4bdc737956f1079059e05581670026171c3c341678026204c0b38e170025065660e947882cf004c40980131b3a004c0f5802f24b609bc2bc857517cd00be009802f02ce06543fd8620832b004c40980131c2e00ba0b3c02f00261d6c00984691012004a02bd291039900be2e38167032a188c0b385c7042e00bc490936a805f004c409821702ce004c057803f0b42171c0178007181625844af893d123238fc5488cb51aaa1f2c02b82dd0a2a0d341058b24805f10440178bfb082e2b7c2348d21092e0d4c1844217802602bc01f8f8d127a2734992800710224e4c83c8cb683a314542848682832b3d3c00941678026204c7c480128157011c009402f902211cc0ca4013802602ac00891bb005e47340b3402f8022171c00980ab182e1b8c0c3803f0b4246ec40e835310ba1a1c0f7914903a214649dc84470fde276c4ec802f127a32d448691bd0b961f2c3e7862b0a761a9c16e848483a3171c00980ab182e1b8c0c391bb103a378ca7f88050822036c3e78a91139904ae62289090fde04ac3f541cb988a24243f78953116618b40e98ce882cf171c5fd8965007e16841cd881d00fa059620887cf1d4e271c62289090fde04ae4a9862b0c5a074c2b28ce88027072c00985c7030e074401f401382ca171c00880ab042e04ac22e801282cb059405585c70022085c095801302be1b3436882711a3e25947a580d3097e4e643e589cd13a224f476a810882cb1a7405585c70022072c10b812b02ce09c43e28623239a2fec1ad8d1f10ee58cc0b284fb067a258c36c416780224c0c009412b92e609ac37382ff07720efc3d594ed07de04ac0b3900d002d0bfe373826b20ee1a74a7642178156085c17f8cbd0c921b9c24180a285ff085c0e580ab0b8e0bfc4ed89d9127a32d43e587cf0e2210448768de301b61734836859d12ca2f842af42ff8396171c10b80ab06a6004417f87ef0fd6111c39a8ca1277221dc34e8271091658cc01f86790a5e13ec2bf858110ba1a0a17fc3530fde3c8c22393811941085e2e38187007e072c0e8c7c91f0207446ba8e1d21fd072e05580110b8e072c1b38353042e061c01f82ff1b922fec0e88d7511661fbc42e844f08a244fc343914b146e286c52a8b3d03ea28ac38f806885ff061c26c86ed0f89085e05581cb0022171ca32821705fe00fc0e88ce729350bfe05585c728ca0c620e5c5c705fe072c4e689d1127a3b54870810883970bfc05581cb065e4cf408f41cb8156072c34e8f4b00b22fea197c7cf0f960b741ac42ff8156072c17f87cb0f9e0b741978c9f06b300442e38187007e16841ac8a1b168a2954868893918aa24f4622895f14de22cc4a9847da70a28da1accc0b12c224f489f8358865f02ac0088217000e4c94185d13f16750bfe4e88ed505fe302c00342ff93a23b544e6893d0396171c64f81870213302c86840b5816a069c0c240ab802202ac01f85a102120bfc4ff8af315ea11f43488069127224f47da85fd0e3a1c7c622890914661fbc4a9862d03a628ea17fc5a105fe276c4ec89df127a32d44868ed50f961f3c315862d0a7a06a416e8f8d09090bfe00885a10fde1fac6b084470e6a2fec17f8939127a242419742ff80221fac17f830a865f2734315862d0f961f3c28e817b0e221044754430b9aea1cdc6b642ff80223ecc4a985a10ed63e3459d939f1166172c51d84c7125624dc28f862b0fa2242c39089d105ba1f3a084c0ab007e168417f81090616271c484862b0a3a0cba23ecf8d15e50cbe40e86e30d3a46ec3a48d6705621c1c3938d631ad609d45f6811e8617207437187cb0e2246ec3a482b10f2a0c2c2b5827504321c2a084c2ff0d7200442d081d10fd6254c084832f1ada2bdc49c84319f6629ea197c7cf0f960b7439e932523ce2bcc56f8fb31fce2e82084c9cd0212274217fc01106ce4d0c0e8832f1da24c9417f432f8b4235b450d8af7127a2eca17fc0110f9e1f2c16e87ef14262bcc4d5844d05fe21720e8c9db13be042649e8ed5181635b2055c7c90b8e12b4055818702120c62055c5c7030e4d0c21881d112ca2fec0088d6108fa02ac57b4109830e1a744b286e719de04243d790b5065e2a62256c5c712ca2fec0e88431095a15dc04f8af68aef358400844ad92ca5b5c5fd443183a2171c4b28bfb0f92276c4ec8919196a1f2c38984312dae0162218c1872686001c0278431112d07462e3818703a2277c76a93430923302c59e41d180222bcc2e381d0890b284c605886488fb2c9c5778b2324c6) (q (ReplayFast.packedGroup 6 0x425c17c89b5188a050c507853719220c7c1b3841105aa076c54d8a330ab64bec51d45778f6e26fc676879f192115b601f8b350a5a1edc4db8cb50ad9076e1a990770926222c0ed906882b700fc59a852d009650c47088249137e33b4351815b021e0efc83b852f0e1911cea7f904d033a2e5c239452d965e15dc296803f166a2b1c1ea83cb15e2179458987b3136e33d462a89cb0ba9179601f8b35165e0d4c5578a0f27ea040c94b81292a622c0ca0982110a6e2a8459c87b3136e26d44df8ce1196a311476a8fb5224e4bec4a98a468a5b2cbc01f852d16262cd43d989b7196a315467a85770f9e10442eac4d50b96174c06d915d010114b601f8577166a14b457883cd155e4fd40818b2f16061ecc4db89b5196a31147978b330f961c443e784110726520cb4a87ab0f5a42d47fb937f0bd614a47d08d61037e3f5c59c452d8aee09ec01f8b35141e0d4c2ea8b330f6626dc4de8cb51e2e1794557852d16060a948eb91b30a6e21444668b2f05fb164438992411bbe0bf419245e58aee4a5c9a48b2e8bab17542bb8b2f007e2cd43d989b719ea0d4c4f18b310d224bc465a839b04f60d9c507814327ea4a5c1eb8b03082223ac8eb87cd0e3e20ca2eac577165e0d4c66a8b390baa2c0c212845d10be2dec0ec888a8bc33f1c42f45d5807e2cd450787b3136e26f44da8cb517a231148eb912725f6278c598858591663252296c577007e2cd41e68af1194a11744dc8b2f044a14b45984577807e2cd456e83d1078e0f4c5638aaf0aee2b7401f8af1166a161401f8b3515e21ecc4db89b523ca3114581933d1642175459985e116721fbc4598fb712a626122f0c35b08ba205468f8fa32831175699e8b2106b6117401f8b350f6626f46b786b90ed63c545e684c504ce4df468f8fa3002e0674b1988b7287515de01f8b3507a62abc1e38af10aee4cf42e0cb030b6f47944db82908b0b2cc43fe91b9160515de589803f166a2c84665803f166a27343e7837725bd0e361c68aae8abf362c12e4515807e3bb459a4509835e2a6a26cc82d112511ee97e8bdb08f5135e34c8828895b00fc3db8b3489172cbc0578b42890b0d849fc447d8b3a17645d287b688e7067477f442d937e3b54170917719d10fd646b8a99010e0664207924f058a005a1f7cce105c20332126c24d157e0fd430d83ef015e238c5778af1045e2be44ff8e5315ee10b44b08919204e3dec27286c6885b452c34185851e5a394c3e587cf05ba3a3c43280650f6624c44db80bd121a43221fac22f15f227fc55383f515ea189457987b3136e26fc6708cb51daa4fdc57d93250f962bdc38f842d12b61a1c3418a6f05ee07cc2c28a36885b1d2c70543f5845e2be43128c73102a2bdc57987b3136e32d499283efa7ee2bea1b7c6911a5e0c1412d424d95e64fdc1268af7045e2be47978afa849b1d2c126881528364e543cb424d815e238c577874b04f62bc412689b5184a409c7bd84e50d3a37dc18888c50e1e1c2457d82798a3a1c443e8424da75a08be4ff822f154e0dbc55f83ef15ea11cc5798691085a2bf40578af107ea2bec23e861915de238c27780311bde012c71089471296093467a890d1ade4bc4315862d1baa47fc28f80c104f111f62168f4f15f910b6216847307de2bd43e48a2f15e60dbc55f822f154e27fc23e8e2515dd11f6025869109de3a2453a85fd0e8625b44ae891d23c637545f2847d14dd11ce5768013085b2bec1fac00107de0dbc376935287df0fbc57b83f515da004c57d932115e24aa457943f587ea2e6457d43f587de10b457b434d93f20d321f7c36f00022bec0098aed0dc60ac41888d670d3a33ac30c816717d10dbe1fa836f085a0fba1fad1bb15ed0fbeaf78afa86df0fbc11791bb06de2bdc5778e4d10910fbe57a91bb15ee0dbc471913f015e2bf21b7c36f0c320fbc647436f95da08bc0098afb18d64d4c15b86e915ee2bcc57a8afd06de34dc97c8aee87df1ba47a783f4845f0fbc40e8af7045e187c6358afb085b4afc57943f598d63e521f7d113045f2bcc11787c30c3a2bb40098afb00022bdc2c88cfb15dd08be5768013045d0dbe57e8aed00262bec0008af7227e2bd21acc961139a276c7da86830f961f3c51f854115050d36299869d24624b0470f84b30bca005a1a5c7a10d1e4e6a19cc47708ea005c3ab872517b615d438583f50fc10cbe589803f166a03a459783d31aa61ee218cc76303990c261a0925685ff022446642e1937e3b544da8c4527410b065b98b3a84f320a44964167aa2626b207cc6a10d3e03d46de40ab84662f1a03ec45d00fa0eec1dc842920aa3b5c2ea8276802702ac00940e7805a00a42e8402f8a3e18aa009c013015e00fc0b3802f01ce03e47148d7481f3004c3e480af007e00bc07385a10b8e388a073c5c7000e1e1a017c0ab002600bc9c9881102ce02bc2e38cb70e9620040f5875901ce1c44468872701f242fc70f8f9f01b62a4462d40f98f561a94351855501f20e52073ccb70aea20443a588010e0e1c2c9a386a505c20ce49ae402f8156059c0178013015e00fc2d087c901ce1dac13c8ed1264a38a459d427995de2b6c3ce8d8f1de5039e0178167002602bc01f85a101ce2bbc5918adb1b1e0d0444d89391f19039e0738007005e059c00980af007e067c13c8031128e47946d38bfa84f316843e48af51676) (ReplayFast.packedGroup 6 0x10844218a5b1885108634889b719ea2fdc11989bd1ade32ac62a84d5084201341e995af1b6a34e2210c691136e33d45fb822d046a36844de8d6f18aa135428d854115250cbe26a86910f6631c44db8235045a3082187c80f1dd24e54698415d801a2cdc35c8291018900361488add0b8200fc2968b3505222b74507800d167212b44db89bd136a26fc65a8bd1188a33b476a8fe711662cbc9378c951f664d043f78af1088e07541ad868b1f6e2c8499e8aaf02ba14347a48fa685f7254c216400d801a369c5994125883a1c6c96d400d807e2cd41488add0a5a1ed44db8c55196a003458981251eea26fc76a89bd17a2283c3e591e7235a28ac1978e8105f625fc52d933d1fd62bc217dcc55126a173434c869705c504961b887ce801b003401f8b350a5a1ed44df8ed51d021452006c30f04f600fc59a829115ba14b43da89b5170626f45e88f17136e32d49088125235a3f9c00641258b1e0492006c00d0a5a283c4268b7505f2314417d86c30f461a5c1d4882915e202c41ad906a861f175412483df158e1084578835b08ba1ae4006830f0a020f0483581348a0314b401f8b351c6e140459c45d587be2b1c210803f166a14b4006830f0ad22cba187caf106b6117435c87350e6e2ce4a138d1f0a023a8433a830e8a0319b413b8a8088430a4456e8a63165d0fc6229938e87230b7447c8e8f08410a461c88b370522433a17bc00d03390a4614882f6871b10941aa839285230e345988391166e00fc59a852d05221edc4da8b8315e2283c6d3874b102a00f4581880116420d2422386d72042156c5ce438d871a2ccc3a482f7253a20545d1941b1e750e361c890cc85230a4402b82f796720e4459b83670ba90a461c88b3706ce0a442ea8b3885230a445908391166e12b44db8cf516620d4c1cd947d1a42043c17b800d20d602445978ec129fd0bde59b84ad136a30947758b1285230e4459b84ad137e3b544db8cb50736283c1488b3928fa11a46908c190aee04dc5578b030fee475c8d9969f039a0bdc1f8429187222cdc1c6844705210e361c88b37095a26d46228b31116626f45e889b7196a283c2bb8b0323ae4bec1c68b2e88fb2ccc01f8e5316690e4601f8b3506ae394c59940b38166209201ec815007a4adc0e6403d902a4a8c01e4357887638ca047cde9284e0b140e6400d87224fdc01f8b35166e14b43db8b37007e2cd41c8800d011e2cc41ab859d165e1a4423e8dfd16060d242348af086af2cbc4da8b83136e14b401f8b35001a111c0478b310d4a1a4423e8b0323ca2b741ab8f21152a2bc4590834914820eac5638b5f20b111f61c8846300190a4629686ca801b2cbc1488b37001a0e44404874b1af90e4601f8b35165e023c5988291166e14b43da89b5188a26dc65a8a0f1672593445987ef189e2dc4581429185224fdc04789b5188a0e4465f8b328723334459c438d996a084e8938c94801b00340dbcfe91dae07940db801c801b003439a808f1662080458182131666087c3fb831916420e349fb8b36871b00fc59a8a0f0a5a1edc4db89bd136a32d48f28bd1184a29ac56e92ab172a208432185f702260e3210fc57d0f2219fa109cb030e6a1a94010896f0e962ce433c87eb0b66276465f8b3723ca550c56e400d8d4a00843ec821f0426420c00685750e0e11f49fb8711160600fc59a8b370a5a3b74974841107222b72006c6a500421f6410f800d08fb2a5433c400da1062c0c35280210fb2086410f82c3011e2cc400681e907822bc41a493f71606023c598803f166a2cdc29687b7136e479456e867d0b3a4374597408f8d4a008437c875b011e3fbc3ec8219058637dc82181cd0a01023e22386f9007e2cd404786ef09ca1d6459b852d08f91d669fb86f88ddf1be402b8af1007e2cd46fb824904ca2b1c1e587bb136a2e0c85586ef1605023e3ad86a51756023c10f8ec918191be601f8b3516721be42238759166e14b464b47598df2111c01f8b3516721a9464b803f166a00843ac8af106ba09c4a2483bd0b3a176408793728eb300fc3bb8b348df32ce401f8b351a2e2bc43ac8b370df21dde1e683cb078e2abc5638add087608ec88346f99672345c5788759166e00fc3bb86f916051dde1b082c726091d6601f8b350a5a1edc3ac89b7160632d470d8fe88eb314b401f86f9a4762cd2377c75b08c6420a374c7b7136e32ac65a926f046628ac5428a8b2945015e01f8b3500ae2c0c6a78b331b8e2cdc2968e5880af371c59b803f166a14b43db89b723ca015c56e415ba086460a02bc353007e371c59b852d0dd2015c5908b3508d232847e2810f02b630b458946e988d23fba368c1d522dd1b3641a90f8861f0b141ad8f73061e103a365c03f192e2cd2363c35b10ed0cbe1978aae8d4f111c6264665863607ac2be80168c9b0d049704641994e3fa4597803f0f2a1e6c18f833b158e1bbc11982890d3a092438380a10812021c25c86e081430b1415f80a1002e149c2978776895b14b425645ff88be2eda2f2c71d1465129e7f4869d094d175601f8b350a5a1edc6708a0f06b115de650936720aa2dea2b6c7ef16710bc606d90ec82b70d4c296803f166a056c5578eb5252d056e1a9909d158e15b41128577282601e4876964705e208f406d815b012115de01f8b350a5a2b1c025856d044a23041248aa10aee2ce43db89bd1912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c51c85510cf215fa0b2c47f002a347c4b2800f086a00444bf800d07360f7c036816528d5003e2a5896506b6117499e8577001e3d2c5d585c08ceb3c048a14643964e2c8c9548b108c833b3485440d389761b4c06983c08c7b40c403c4609a1a22c622eac6a30df6063420641098212439a2e0d0eb0b6f1a8c81a454b88fe0054009805c8a6f178c6ac85ea8a5b2fec585450380222d52256c2331bda110c1bf81af18610fae1a983bd07d64d82250ced31099115e3528c3686734ef43e5431586a645a45bb92b2861f1e843558d6885fb2f1462141e182161f5c0f042918fca07862508ca682bb1d2c4068339100101ee1a3882880af37d43f5403f84664652006c1e1001a2cc402b829115ba01ec59b803f166a14b43db89b723ca2c0c054815d16661d2465a8fe716721a744df8ed5136a2e0c6228a0f05c21f2c3e791770e220b7420887070e1228cc1638a3b014251ac3268af083c301ec59b803f166a14b43db89b7196a4c5c597415d80f62cdc01f8b350a5a1edc59c89bf1daa26d4622815d2682349a0aec03f00f62cdc59a852d0f6e26d46228b3912a60a4456e89b7196a46b47f389bf1daa283c48986828153118c7f74057815207ac0e48099007e01ec59b852d001a2cc41488add166a283c59784ad136e26f44da8cb523ca32246228b0303c208cc34e8057167219e498b86cb232a49bc7f387eb05fa214439a873d119a2414193845705122824124841128da057202bcb2f00f62cdc01f84ad136e0a4456e81e1046609ec8f28b03136a30940548097001a2cc459a86771a9e1d6c5908b3300ae528c272901a83c30a4456e807b166e00fc25689b723ca2c0c597800d16622cd456381e11672353c7978b3283c30a4456e807b166e12b44db91e5160626d46228b2f015207ac04c800d16621fa433c87eb05fa1cd439e8b3306761b942a28449260e0572054c0a903c22ce433f855b165e0bf60068b31007e01ec59b852d166a0a4456e8a0f095a1b2c71b89b7136a0c1c65a91e5188a49bc98b8fe716062144519899714763ecc57887fd267a2b1c55786e90e89078603d8b3705222b742db800d166202a40e6876708d619d403d8b031a9e2004304869d058a01c409d93b724ca007c2a58dda815300fc03d8b370a5a00345988b3505222b7450786790fc640e433d87b70af215d44db89bd196a479478b8b031a9e2ccc597805724de1c4c13d87d50d3a28e429b886f05f9015e0068b3108c6015c84182751bed01ee0068b3103c20c3c590847d00f6026c83d407b81522ccc40d800d166207841878b2108fa00fc59a829115ba1a743a48725258601ec2b585750f662b1c8e68f3b137a0f445818461191210ac32040a9801a2cc40f0830f164211f459c82910a062e1434e80a90cfe13fc2be857520862fb485b83148153003459882910a0600fc34e81e1061e2c8423e8b390ed62e14215809908c20794679815d136202a427e86f10dbd140e0068b3103c20c3c590847d167200fc59a829115ba170439a869d094e2bc41a083c70f6a26d44df8c451daa3584581842b018a3fa4281809903be15040ae4503801a2cc434e867f2896140c82182971ffe349a2e0c30f1642003459881e108fa00fc59a8b3905222b742538f8315e1150627e86e12b6e112223ed29f03990c3e0f0800d166217bc33c880f2542003459881e10bde19e44078e17001a2cc42f7867900ae2bc401f8b3505222b741e387b7136a2e0c1a083a9049211b433d85791bed07860068b31007e2cd41488add0a2a2ce40f08b21061e15041e88ac7001a2cc43fe803f166a11f46784541861e0e6c0f08b21001a2cc428a8b39007e2cd41488add0f6e26d46228c250a821e941a187ef0adb254c9d18cdd19d1150601f8b35001a2cc43db89b5061e0784590851516721a7423e842b08ba0d6c4d884071fd202842a092670e0d150601f8b35001a2cc4187851516720784590829115ba1edc4da847d0ffa2b1c622845d06b610ac20382c513623094507871116fe2cbc0c484431bda005c8f587a10ab6295c4a993a3147511f66228c25001a2cc41488b850fd61fbc1358735088e2794817430f95e211f40068b310a2a2ce401f8b3505222b741e3923b0f7a2c0a0f0c00d1662145459c803f166a15b41878af124760784581430f801a2cc414885150a824734581845d08560c3a2b6c00d16620a4456e803f166a0f1c1e883d315e22b1c557826b025e336ca448e7128ae185a2a0c00d094e2cc228ac80f1b39129e34e826b01ae41dc7e283bf01fa04dca29946c861f0d6c25341e188560034598803f166a0a4456e8341078e03140f084ff09fa05720f0cfe91ce20f1c34e860f0c2e043c3db89b5170608c412486e10c7a0784096840b057e1bdc4e08fad0c4d05767f480870812101c0c982c51e75031634e84470bfe40fc06b400d807e2cd40628b33001a2cdc0ae830f1d2a2ce2062c00d166e1ef406245018a921c1a0aec00d166e03143de803f166a2ccc3d989b5188a03140068b3702ba15b4181c42b101e118c7568801175a40e20aec03f166a05745898b210f6626d46128cc9137a2f444db897f018a0f7c1488add141e1b445068b2f27762ebc1818a3a818b003459b86b9052214040628b128a0300fc59a87b3165e135401f8b350d222c0c1488add141e26dc67a8bf7045a) (ReplayFast.packedGroup 6 0x186482880750d4612d425990912b42184c307829f0b7a04b42be867e828f04fc2d990eb019e01f40a380790ac20e8c0bb8319810e399409d41778b6643ac09f814700f215841d18619019e41ac35184db0a520d546e68a112b424e749e284fd002e04b45f7831903be087ca57805102ed0e8e064906b0d4614a4ab0419b8f56021c25a955c828f01f42d98619027e109c15f840708161eac043955d171e12e41d1413f8b661864067807d0de60bac37b94111e2204ec205813f00f22dfc1768147033617a490c8f510c7257dc5f7419b8c3216cc259860f0c723d420a3c6190b66178c7c784b3243257dc309413f80e63fec36e40cf80fa420c0ce80cf057e058c09f87ab010e0fe40a3861903350bae2ab8792838b19e40f64147819e04fc20283f9010e0d543d5807d2106058c00682c5057e0674007822f17321a0400a86790336187c439814701b6177c9e28075037607b400b852f0e0e373438884e509f628e48dd82eb15b62c945918ac51b1e38520a3c00f027e1eac03e9083033a033c15f8163010e0fe40cd861f10e61a0433c8405058a07142f581470e0e14a42978079209e0a0a0a3c07d210606740e285eb001e04fc3d580cf057e058c04383f906aa066c30f88730d0219e45cc8015080a0034162822f0e221bf42ab8dcd00f206fc0f6801709f636048dd82eb15b62c945918aad158a094c119814685d7169c42a8848838b01f4841819d019e0afc0b1813f0f56021c1fc819b0d0219e45cc8015080a0b1426d85db14ca12d42598b6900f220740e381f9002e15fc3c7878b222d066e5cc81c509b629945b4819b00f220742f381bf0f7e1e3424941c58bc6414c2ab850083372e6426d8a6516d201e440e8a290f1a1efa09fc07d2106033c0b182c5033a003c8358e030d3a1c142008409033611fc09f85e30bce4dc42a695a5207a141434082eb0cf215fc0f68282827f2e6430c801500fa420c0678163001a380c34e800f20d6066c23f840108121044347819d045e04fc06c8e190d0200440e280ef15b6365c5928b230ed646ec21a40ef823203bc55241c58c32103a09fc61900fa420c06781631c061a74007906b033611fc200840908221a3c087813f03d210ba0cdc07d0802102420890831c061a74347819d20d6033c0b182bf038a3eb403c819b080603642b0810f230610be404840f80220054007800d00fa08bc5bd840f0ed646ec21789fb15b636a48038bb2885f0d042178b25164610d60b48ac4885f169cb6885f6881f3e0485183410ac5100e06782c503360a0c03e908302c60afc2008409038a01e42a98e030d3a06748358e192b4a03dc2ee868105d607b4083867885d7123c3e1419b80fa420c0678163057e3eb400a84010812071403c84111c061c1434e819d20d6003c11780990806036c70c95a501ee1774340840f17de0bac85188cf0682066a207c5790aa1100e0ce856f01b11006067807d2106380c34e8705033a41ac0b182c5057e0634064819300f2005c2b084030a9e1002201c07d2106380c34e819d20d6032406782bf031a01e42b082c50326005c38281630bd61534200c5050afe1a0433c4163858a0afc46b940f27ba005c2ba924f1ba6101460940cf80fa420c06781630f5642240434163a0d6066420740cf80fa420c067816320d60324207416382c6033c03e9083033a1eac1aa80870e1e12d42f1861f278a4864289416380fa3fec1fb816316fe199a0b1d307194d033e067816307ef155c2a4870a82c701f40678ffb1732199a067c07d2106067460885ea80fb01f4200842f1c061a74347906b033200340ce818d019e032420183f7088e003c1178b990bfe118c1c984351d2211848dd88d11822058c3858c070bd5118600890a31f020d0464d44359732004400684470e6a19943a68bef1f02428c3fa85a721f910be03e840120d6100c87586a50b6a41cc03a8f85173210d42179264886b43ac23185b5002201f417b859d02f62fb428e8633121a2764627407d80fa43ac16384351ec617fa21ac07d12ce0b1c3528711173e00542318429002228c45cd40fb88ee11d4141407d833a10d403e800d088e003c1178b990bfe11842318015002215dc09d80fb0d1e1a742088483260e444c2938cb1027e19e49aa854a8aef118c0088b99002a17fc83586a30a5e0ffc387870d0e6a40b207dc00f045e118c03e8b9908c217fc0ce8435010e04ec206868f0d3a0afc37d87050e0203ec06c856f0aee3a4409f45778c3e1374829456f833a158409f861f1cc211fa2b0c619299903ee006844701f6569407b80790a9615bc2bc85610bba15422b0c5590bbe154664986788a972fbc17590a3119e2f247c042eb8b260baa21ac35520d610941c98967012101f62da90eb0b6a17fc9d385310ca64f743289307057e199420687ab2d41003e0078561086a01f2242c80b021511fe0ce861f20e9059650e897082571a94242407d80fa11fc00a407d82ca0d6c09591bb103a01f2095cd1f02ca0034007812b097f16cc1ad906b21d604d2095cd1f08ba1f24008800f06b60e6c1ef8d970b4e41ac09589c70f9e10447f480cf28d512ee2bf801682cb003c0af8271033a3b12007c965086a11fc00a80130a960d6c007807d103a0dea007c965001e19d423f8d1f02ca58cc1ad86a30f5e12ec25f8fa308ba10d49a186c728a6)) (q (ReplayFast.packedGroup 6 0x4d4c40c800d001e2fec1a181c51b1e31b40ec916f03ae043c117850b052e16e20ecc5a1001e2fec4a3891918aa24344b085cb1f1a1724ab78f050d0a131c59d818103ee1a6426c41d79b1e00342d085c7001e2fec9b58e7722de4bdc7c68695023624e462a882d1212257c449814b22a9071600685c70b42227a0e0c0f10026005400086ed18d103c60068011036e004c00a80010b42003c5fd8f8d18aa257c6058b4514aa03c457141b780260c2c6b841b5801e0054009828083674cdc1dd419b921a32d40078bfb2366475c42687cf14ee18b41f2876d02fd04e664786190b661b9c0cd84ed0271066e0078bfb00d6047c8e64193973200520c6c0ef16490626057800c82ef0e2c72f41698c1e39f430940f98f5603e20b1c5330b6a32cc1a6413f86a63c8c3b2411f92063eea08ac35313d2405c9b0410d801e047a085d38514e503ee087896881df03bc0238ac52376011c5938b9901f503be129827b001e2fec057800d07362e64409806b008e2ab41e4804b01de04243b5874b28362004b7084470ab627544708c8917a20a3c14682d31b1e2a5c8a086c282132c9c07dcc0b12be32d43ce40ef869207cc08a844b03020eb446f81d6819306cc18640a5928e00c204cc6190b66497203ec6190b6615847fe85e8801f01f44b2800d001e08bc1ef8099002a004c503805d158603247aa8b15014a1a4456c94db06820f0c5318b191b4e00440b4841f083a043465a8cab0eda24d498b85af145622ec410888900120ad46dc8952819301f404c801500262c5c7ec8011162a03ec0648457189e1c4468540c980fa026400a8013162e3f6403e8099002a004c58b8b15001e0174064809704ea04244b2897f158608bc0528ad907860d04a6d800d002224bc20e841f01dd042634e807d0132005400980471ce2004409d946d01f71cd43a48ea50e262c62064c69d01320054009807d00ba259400780fb008e39c43d7813b09fa04fc064809b0b8503ee04c8015002601f434e805d12ca0034007897f01f60b140388279276d03ee34e8013002e09d43ae94ed0dc21b8c2b98b1927324662077cb11140e158c34a869301de114c22a8a7312be257465a932514f503be3f789db13b2246465a93171751029604c8015002601f402e896506aa109465283932c8e1dfc20382932bda06d400f907301e90266805807d0002110440c8b59173e2dfc04c81b912ca190420686f70d02259400884470fde276c4ef893d1daa042204ccb7f10322d640dc8b9f0002003c3d680a50dee102c18d80fb01de042c04c857d0af60322085c6f5010e01f4085876881df01f44b2800d014a2dfc40c8b5903722e7c37b840b01f6004422386f5010e0004077864309ca088a07dc76101f502965bf881916b201f433080a5173e033c04387dd07fe17fc297870e828f0c44a3c840a827f1eb433f80c8821713f4077cf9722cd033e3d585d48193183c30b861d1afd02968058b9f16fe259c0dc95dc80fb2e6403e80a5033a3b5c2da8fe902f610440db82f70b3a033c00a8891002203bc0648e0081df1c447fa8c4e8193004439a851d028e18ca052c0cf0e6a01f487580a50216021c09d818d0332064c38087f7080e0324208801101de1974753801481df403c33340c9a1d6029408580c9071a43ac085847f014a032409d87a9027e066406781930fee0034007869d12de1cd41178b99002203bc00a410b814a01f483586a3080a042c38684b502c63fec9004163814a41ac20286a302161c3425a85290a3a43ac0b1835502f614dc00680cf0e6a199c24280110c5e051e99a87ea821702948358405019e1cd403e871102163fec2ab8b7f002a199c7528ec2821741ac1aa80a5021617ac2f181b51ab1042e052906b07f643ac09f80cf00fa136c085807905da124c0ec801f20722f0a085c0cf014a01cc0c4896f17321cca052c0cf00fa0c648358355014a1bdc205931f0216136c6ed410b8bd6178c0e08d58814b01f4067831920d643ac0a381c5033617a42f5810b0c3e0292085c1770215066e26d819b00f102960b1813f001e1a8c439906b019e1cd403e85db0cce14a4ad08dcd0af6141c3ad8011014a07bc68a41c5a1d601f4067831902c6051c8358355278a187c0e281f9057e0b14381807909b63734035857b02e2444c3c186cf0ed107e6351840b0e1a2fcc25a85e282c7058c5c741c58216261c0bbc7db1f5a0afc205414780fa033c18c86a321d604fc00781470382070c08081bb08160fd43f28873058a1c0c0e285df02ee029639a822f002219e40f6896f05061d743f580a5138a3e020e2c07d019e0c64835813f1b9a15ec28380170eb607120a3c07d019e0c640a384b50e063fec2f5414780fa033c18c906b0d4604fc38683f9028e07e431d87f70ec2141c8b385db070107e609f800f00fa033c18c86a3028e187c43990eb0e1a058c006906b07f256841aa822f0cf20a7c3f281c703f20054008861f0e6a25bc141875d01df3e0407782ba853f176c0df8dcd03da15ec1414147a1d601f406783190d461c340b195a100e604fc39a800f045e179c7d681bf028e05dc008867903da25bc141875d0fd626047c041778fee1fe43e141478d4604fc067800f1eee04f404c81e911221f0c3e281790f06014437395f4827f033c03e800f0b6643ac09f814702ee063418c41778b66) (q (ReplayFast.packedGroup 6 0x1ae40648143002200640788001002a0d9c0078bfb021a0e6c0a7800d227e286c59e869106b217f444e8e3f069e0d4408a895f13b24e144a98c0106dd04560078bfb196a24348d087ce821b00040078bfb045e44fc40b8b3c81e300047c040c980b2003c5fd84ef01920044b618447089a08bc1a993b90776092408785f91232276c6f7800121fd0326057800d01921a440008f0d167903262778d9f12962f444a380af001a2434315820b001e2fec31681811e72211c19983050aca096a00ccb99000d0006003800f17f620747128f9b000202bc0088019089a03c40648115021a5b0c562411581e2032400080af000e00440078bfb003211343f88e252d862ab2086c01901e2094c0648001015e001c0078e2500222fec226934307922dcc6c7877c81e3006400080af000e00449a187f1103a3e6c712800f17f62acc5658b2507920832064c001015e001c008800f17f6006422687f1103a3e6c71280c9158a2a8c277811914f903263d08001015e001c008800f17f6006422687f11c4a032455684ef2d9a1fba064c7a5000202bc008800f17f60064046c44d20be237c8234019800201649a1881d1f36004e15e822e800301647878007000200547129343103a3e6c1b3800f17f60034009801100321e842d38a0b164a2c8c8ee81651589006600380591c4a4d0c0098011001a000400a87f1103a3e6c3b58367001e2fec00c8ab31596285c5928f03045e0d6408a891912ae27bc1088a7b1bc6271c70d4019800e01647129343002600440068f0f000200543f8881d1f360d9c0078bfb0032282c59191dd158a363c60f83591a1208bc41c8e3f113a04548f192f1069e0d444ab8a2b049220842748d2e8033004c0068059000e000400a8e2526861fc440e8f9b0ed600c44a38919196a24344ed8019045e04544ab82491bde284c0ab40198022003c0464013801a4d0c00387f1103a3e6c60b8e25093608bc00c85a700262ac41608ac88033001c3f88e25182e20747cd849b045e4d0c0c64013801e2fec00387f11c4a305c40e8f9b093608bc1a49343002648b45598acb164a253c1e4811911ca0eac3a58e748027001c3f88e25182e20747cd849b045e4d0c0078bfb09c203ba003c059001e2fec00c8007000220747cd9343002a0f840c38013001a25fc5038b1516222c5cad98def128e24641248f55196a24344b089db1542052c51f8010800f0164003843b26a620649908019215207f40649630800f0064003801500262c5438987cb1d0a439a023c9db13b21c6471f90cb033500660788013002a31ac311804701e2004c00a8c6b0c464c8400688190002004400c8b3d122e06da00cc05901e2004c00a9321001a1684635862308762064000967d0d22006448b8d7480334c840008059168a57bc00c40f180b20d9c0078bfb140e2aac0788001103a3e6c9a180151b222c545618b17021a00440b2c5fd06b220e471f92f123c609440b289c713a2311476a87ef254a292a0b2c00f17f6475c5b88a330fde28ec4ef8ed52709043607882b71e1d03c63d880f11076140a078c8371632016400780f1002a4d4c0ee829b063e145c4ee8f1721a61dea078cb1920464662035cc0b12c224f47c68bbd15bd016602c806b02ca57bc086405981e201640078bfb002a004c56c883714490596078805900d633040b2822f032a00540098ad915860f0c0da419580d6145408381651982204c05780590d3a1d6c70b941b032a410c13741659026188403540f1a68601aa052c27d19c90166078806b00b228743738cc102ca57bc008822f002a1a74052405980d64d0c02c8b99001e001c8334059801e2fec5cc80150b22262c02c413391061f9a083c47d0a2903c6023806b001e2fec1d291cc814b01ac0078bfb1ac2276c4ec88df1232479456d8aa521e6426a035c06b014a46ec057810c814b03c4035800f015e00440c380a50266390c990801517f6428c08691e513b2566c0a7812f25cd03c603580af002203c456d8ae120562b8a078c0af264200540088187001e2fec8f2895f13b2566c6058510814b01ac647818680d703c40358ad9014a070402380f100d62b6408380148383029458b80011632011c0cfd13f0021041e0078bfb23ca257c00890e72376002a052c00f17f60d0c58b897f1622367c4a380999b2224d2035cb99001a005404c87b10382140c035800f17f607140eb8107014a1644786819e83af31a49c9849a838b1ec40e08503013208bc0c68099045e003400a87b10382140c035800f17f6169c4248947123232d48f289610ce2302c6c6850f23762af20e0cb9901321fa40078bfb002a5b5c006800f17f6041c05285912056067e5128ada814b003c5fd8ae3164e47940524107801e041c5fd4099801e2fec30c8c6b1e1e005404c810795c229445a240998c32067c6358f0f008e026408384c52026352c2ad8011002a003c5fd90a3119e01648e291e5227e27344af8a1b167a20e4952914b0d221acc11a8a4a8133004430c8c6b002a3c3c0978e6b22b6001c04c8dd9043e1cdc25e93991d49067e02380110c32003c5fd822f033e08e400a8a35233a429a0cfc619020e40f492590130aa65af426e40f18026005400085c7001a03c40cf8b450c1224e46128031008e2c9a0cfc59101e2070402381c5033e2b6a0e2c5c70026005463586230286) (ReplayFast.packedGroup 6 0x1e9431543e189fa0f8219ec45d0679005622b8014896b1eac6de437d901e0df21a6c80f069912a63148666893718a433f448f8c52198a00ec6290039007e314801e890b18a429a44818c5219e2006c64f001911fe325800c88fb56140064199833200320c7c18f001911d631b800c88df194c00644618cae0032225c65b0019111631f800c832306440064197832e0032220c645001910d632a800c88671964006442f8cde0032207c53100191016335800c880714cc00644018a5600321ffc9fd00190fee2dd800c87f316d4006406b8d3e008427e90ba8013168403540038006002212ac25518bd02be057819a819303240cd43f5878e19321f2c69f0a81093e229824e87c31a8c75c43d9a4e21f1a134c41904d10f0e3eb8b90876f0f7cacd43ab97aa066a1d2c993030d0e8e2fa819a87273d640cd42f380ee0bca171c02905c5045e07e890e800b001408b4387805a2f121aec4651df104e61ae813886c30d841c3438b8d4628421c0c5b31d050d3e34f946c869b10ec1db434ba63e120212fc80f04bd0cde3d58ff681af1a7406b43338a8e12da198c69d25e50c7634e93b681430b1c050431b90fa06da13cc08b04f10c667248192861b5894296430baabe057217bd62d030d0bb6a7d850285a731240db406f80de070214ec75505390af60978cdb1ce20af2166c1cf19d10b06323800c857b09aca0a83bf0f5603f427e946d0cca185a15bc65100190a7e3d984ef136a309480f91ed0e821d0c303429d8dca41fc66684bd0f560cda078c0f101b100060008dca853700047164297800210ca149c0010bd90a3e00090c4851b000418e4283800222aa140c0011fbd006e000801a84fb000441f40238002008a13cc0011ac909be0008a1484b7000436a423980022982117c00121b1087e000916c84230004166420b800253920fcc0012a950776000950e83b300046db41d7800244ba0e2c0011b0507060008ace836f000450f41b580022be20d9c0011699067e000881e833700045a94195800218920c9c001165106360008626830f000458d417180022b920b3c001156d05960008b4682c70004375415d80022cfa0a7c0010de104fe9738465088904e609b8d44815f5834057411f8e3a3afc3e8895f2405014e27980532555045612b8feb1f4e159c3a3410d82ce1b62084c61b02023972078c0cb0f5d03be0c2862e815f2cac4039026811700040458083167e01645a38691015e003401e8b290b4e1d2c9988da711564fca045c74b02ba20343928caf1bce10f464188010a924da2041cda700b200f43a59331015e00340418a03161a2c045758b07160a169c34887b3136e33846fe8cb51d7e3ed41a087cf0e3a2a0a041c059007a1d2c99880af001a1fa43b5808b0f4a169c2d785ad11c6282c5958b2516461ecc4db89bd136a32d45e88b830f96475c3e7871d05ba28ac519886b131e208412b8feb1a5e159c5468747076242ac04183cd024103265a48afb17ba2d02045c0590e964cc4057800d0f6626dc486862d02f6022c5a48afb16821a442ae408b921a18b465a834b0f9e0f9449a4059807a20543a58f711746506c33d4053860a1d1a023cde3072608ec0bb4019810e014a00ac70901421c1a009d0b3165500460009044801f00045a98b2b100e17ca003c2c508de0cc2000c7b100b2001c0008013001e140c66084a8801f005400c822f0002003c5fd844d0fde277c76a89db12320044006882f1816295200ac019045e00040078bfb089a1fbc4ef8ed5002a3ee200cc00700261a7402c811f002a04fa008c00100b2001c0578011001e004c08f804f002a2fec0458a55164e0064023822f27ba046477183c9159a1b9c6bb408b8032164400780af00222fec117807d934a3582023c0070b6a01640078013023e1a743d7951f02c642d200cc059000e004c08f8cc28027001c0c98013008d0056003861918d600540098019008f00045a28c0b12be32d4b48401980b204e40034013800201f413d86b90dda011c2779353002a31a4008807d0032012c000800f17f640ac50d8a75138e24749d4801313b64bec4a98a3707b229ba009c04709de01640038c8f003201f413d86b90002246465680131251011e0038c8f18d20044000913f164d006600c800100fa1ae4045801114aa03244f98737002a03bc00687eb008e3a92064c07d04f61ae400080070dda05c203ec6b900b2001c0078bfb00fa022c00880c923ba1f0c63587c501e2175c08481031e8e1584028829d2826441a084c001119d03be000800700b22d7446740c980fa022c008800120562952045c00114aa001c057800d1e9e3c348ee407d800e032403e808b015e003440985a719622b12045c07d0002067c566407d81921e943d0859d02861ae4077801101160064084801500fa00342d785ad227e000402c80070bfa0d9c50d835911be04341a982a5206e1582086c0011436003c5fd822f089a09140f989f1272e05341d8407d80b2001c00080110d72003c0a7807d207a566c70c900327ba37e44ed408b800e03bc0088001001e2fec2d384ef001a40ac288808b045d042600080191f0103be0008007015e003440980190b4e32c408440c982861ae402c8007019204344098c6901de32c41178ac515420d4c2348297213a06ca086c0c90d720004003801901e2323c3768059000e)))) (q (q (ReplayFast.packedGroup 6 0x592147c57306be0a3c1be8164851f203c1af828e86fb06241af8573009a0df417b85a1009205c41a0953302b915ce1af819b036615cc18545779fd61b0c3608259180115ce389843e8ae301c434e84570e0e103c20184010bfe005c98380188adf021c5e945638e7e34922b0c2071f6634943f5435f80920f1c26e8ae906be2b9c0338547828614de0b687b2893b1a743ae854686eb1274383435f8a6e000402483c706be10441ba451b906a263451b87cb05ba0e4439091d714864ef227bc7070e5212762008078891b3f3471a43c59f66291a1afc35f0a6d0de662281231f6628ea1afc00100920f1c1af837518a62b9a1bac33b09ba2ba440d849d03de26841228ad686bf01241e384dd15d2314c573842b1ae62b5a177c7eb1bfe1a0a026c2ef000201241e38067009a02946d58ae6863f114c22a8a4685df019c026808b0002019c0268049067602940cd871105da234403a81fd063e0bba052c33b1a66206c1af4067809214fc1e28170809b02942f7806705da14dc0d9814306161c44000827b06ea1e841bc859102c20bdc11c85a324fa1abc39b873d12ea2494789851b09ee013448a884286f314dc24643758a6e123429b81b30002012403382ed014a16440a1871104f615441ba891f133a27646f08fb30e7a28dc0b08843047259d21bac537014a05c4185871102c20bdc11c8324863b005c7b7831c864b33d462a83792319038608e811b0035029629b806705da000413d8049061605c40c98341036606dc38885510aba038422a8fb3023a276c4ee883911a6237c48c8f170762362c2b0873704ba229c4528375118e1dec19280a505aa1ac41c291eb14ad158629b81b30e220dd43b9455d8b0e1cf47598cd88aa31c4439f8207244e2772070c53700ce0bb4000827b00920c2c0b8819301c20d040d981b702861c4451b8a3b10c6231c1ba854f0aa2167c2d485ab104a08b4358896d12ee33d462288d9133a1dec19482d500be508c1c24551913222745e08f1713b61ac43bd82350651153e0a18a3b032606dc3d08a5716fe046c0d18a430a9b064c7b4868a86eb14dc2c881b281c30d040d981b70e22066c2a68c45184a3ecc66c8207147603841ba822d0f9a27342a7889d0b5216ac00d454f8f422d6c52b40e18366336451b88c71476066c0db871101c2346c35b841d083e33d41948a33133a16343bd40e1833606cc0a1871109a61324070805f24de290c63089d081c328dc0db8a2b083e1f344e6883911a61ac41c28695036e28dc00d80e1145515364b689c7133649bc3e68375083e1adc2698a331a5a377c464873f0649019e29b8711087e14dc03382968a971a4439b912c8a8307f422580f28a1f16846ca87b281e706444b381c707fe03cc201800c891b1c4421fc19b233206ca1c0c19325ee1e621afc43f12f90c7e223844d09264c1c29643198a8a165217fc7cb0e3228ca024c1b5009214da153c2ff06510126024808b15f905b64da8c4507dd015620082c0809306d43d989bf1daa0e9c0da804900020cec3d989b5188a3bd2024c30b0002012402a8af70dca05b42158aeb036a1ecc4db8c55054e2bf40c48cbf1f1a0bda153c1b50f6626d46228af50d2227fc56a85fd25f623f451b884308420a9a02ace530369012620881b5061601540248e1306be2bd40da89ff15aa0cbc153c16f15d90126185805515ea1a440da853f00021dac19d816d23461504641843d0b0215342a7897927621cd4024893309de0c6428782f709aa146c48f891d19ea2fe45fb8ff90d8505b657d841118a606d202ac05506160c7c0b68001067610440da87b3136e32d4153857119061c443e68afa854f000419d854482db06d402484110a7e000470987b30b2226dc4de8cb51ade0a9c28d8c83098a135457683810cba05b218fc1b50092104429f80010f6626dc4de8cb51ade0c7c70985910a36131426a8aed07020a9c3ed816d8bd605b42f1431f891a2b5440d8afb23ca2bac2a29306854f3f6c57d405588220c2c0da8001201a015418f833b066a384c2a5843f0aba099435082a7135e06d470987b30b2226f478b85508abb0c2c20881b51c26152c215843f05921ecc2c889bd1e2e1a742a8d0ad0ef1152e0da835f95f61c4c96d412d825a07ecb4b835f085e07b22a3c40f0e0d150640d833b25161cbc6998c8312f914de7298e128a6b0644006453386ce0f44037453187a62aec5598e95156914aeaf593090775145e00b87550d750086010869f09fa39c4261451384d60efa1e2c3c502cd1446226852c8a1f16cc8a7450b889610cc03c4507803e007407a44f391a628cc27991c1045a297a282c18d0c1d14062178405002d13ee3f087df0866320a279c0eb127a234c2e886ad238111ee1609567001911e653b884c81a7034c26e847908f5121606f838688f311e4a1c809701361c443b1957b154216dc87b447b89ba0734b4f8d21026e1fda161d0b3155903e6350869f06a658cca0a80f881a71c4426e83530d3a1d6c384847b202a11e435d82c301a62eaa23dc7110eb618ecb4f8d21039a4d8a13ac31104ea1c2438780210e5615d42424175901a05d423d44ed96d20e2a270c5a1273513760458ae31ca605c226cc36707a60c348f28ab8897b1a841389004862f29c418b8c188973103c1604329932a0ca2004c5c70011000e1a28002896f) (ReplayFast.packedGroup 6 0xc1c2408af315aa2a9c57785a70aea42ca240d23b09ed0bb61fc85e30bce07b690e847a83772bdc91d8b08827b06540b7869d08560bb43f587ef09021cd4223908329ce0784148819d0dba178c2f393ef05d64284205921d0376166c259813d03da12ea176c42b086a0bb42ac43a782de10ec2608fad0f6626d44df8c451daa1fbc22383a72d19188eb0f806e8c431e043f7461d8c3a173a30fcaf715c62d141a090dc8c3b33dc0718a8a8c332c9c58c8e37192e48f461683070ace075436646138b422722305c49f00350c2641283088c132df4343430990da28ec0908308804b1cd49dd82490049181e12b8eba89af1db426b8934861f0b8c18783828c031a744a686d90db61ebc27f83111e5117de5848bdd168917d6a5b8484806f16844db89b5137e0b8462a890d188a29ec76a80370b9618ac4a988b309463a32196c6910f6e26d462289b719ea22cc73185ed10b2294c03d8235065917ce02a847f089601e22f6c6910f6e26d462289b71166398c6fe8a5f147517a61158c70816b168462a80b48bab0fec2ea83170a01177e2d285a3136e33d44f38bf6816b24342e680b51e091756538812f04923f4430b405588660152015c69d1ce209c46f586db0c1651140a74029805a00a4015936d13f50c6e18d89fa8ba3333c50545c19172112c219916910ad16ee2d0956e8b731a7c68e40c194ce030431645b7899e36ba2dac69305c5166667a8c55126a164e6238bf6816730942cf8e7722de297462b80b28073167c01c458d8b4243921bacb7f06e9161e0c88966882b3d4c583407b868a01ea0bfc34314ee05fc45f841510990b061608c2a84cb37dc3ad8265029e1b622bfc7151bad0e263f787eb088e1cd414842c1a2860e243d742938ab211fc160861b2432487414945759cee49b400245298d4614a4383457388020034026c04d032e25ba25dc6f7058a12ea2acc3f921860b02275c7bb136a309489b8b2d09d6409a27bcaa9105e2c02246cc3d0d6d120e3348ef087db2c8c0188b3a87d318ec3ad810c872f41ac70c8396874316cca47435f8b660674145826384c6255a18fc6910e7230d2139c27112ad07663d283e90c5901d603b807527de2dfc34e842b03c9045e18f8cbf0cba01d40eb93ef16fe4fdc241842b0a060774296811704e606d208bc27b0d3a1ae403b81d905b63cac08b431f8cba01dc21d81030982418a185d15b1ca2180473542ed886a1f941fc93ef0e56064429a8575080617fc837426f8f561a943518f5e834342f423d839881ef1eb47e4819c810300545bd4067884a127403885ff002e065c755404d832213a4845819880931cd40d987370ae2059201dc26f06be03dc01d818905da064c0408049009a1cd43a481650fd613bc4ed89191c7e019c2fd404d81020d7c0268001034212340b241a1807606241af808100fe066c13780f705da064c0b881b7009213bc18584df034225844e689db1f6a49bc17bc31f0fdd068648c8e3f034217ea137c68f01020d7c026800106161a440e2816502af3f3438340cd875e37ea033c3a10d9100ee1af8081007601fc0cd403b81ee02043b5804906be05c4033814301160bb40c985a7036e033448c92f7007627644ef8cb5121a3afc76a8fe729c2055c38e9174819b276c7d980cc81ef0204045835f0002019c0268081191a059403f819b05da0cec0b881b700920fb418586910bfa137c02f826f073a03dc7d98a3b146649bc38f823510f503de02684e907f60d7c040807f033605c403389db13b224f48f2852d08ae021cb40819901b2036c07b82f70472174a274c4030d461c1a206cd351fd6139427488210162100c5b4907c873b114c3a182590fe509be7f389c7188a0fc47f389c7188a3ecc4e88ed50d22273471f8839034617f442c8691036e35843f7852d073a115c27b8d2f0d4613a47cc80b11fc220a202fc6910bfa066c1a081b7146a103402f841f1fce09bc4e689c70e86227462285af0b5a3ecc00d8a3b13e208b442d88bd0569103634884df0bfa10344e689db29c23ecc4a98d50881b1a4426f8839081a1c7c2a5c2350d6110361a08691113a28d4428884d081a230c53b8743056a08b412b886089bf4c5c5b692f088f3095c444440d9d4a1fac4ed8e3f0d221c7444e8feb08f10fb603f819b0e6a25bc3a6961b03f614b42ff8493082209ba1bbc6a11e490c762d0854a85e70ab47ad8444855b1eac351819908190a3e1fd805483cb1274200937f001a0b040f2831c81030a3c176835f0ae6013404089c10a5a0124139c273036502062b9835f0102061c0d98591051e0bb40338049086a05840c9868312c2257448c8c450075020614782ed06be06cc2bf85730092131c26f804906be05c4263844b086601e42e38341009a1a7424e84450a5a113404082ad06ee08e4179437786be013402484c70866112c03c869d093a1114296855916f10bce4ed89d9127a23c42e9837707d902061af85c70b2201240b88341009a000417993c9044a1cd4185823916f23ec44ed89d9107224f496880810ba5111615f955d0bfe11146ed455980920d7c2638433089601e434e873529ce358429644c78b42302c4b0895f12ba24f44868c450b9618ac3f5856109a2131c2b290b889bf15fc2b9804d0b8e270424e85990fca320c20085590666137a2bfc28f05da0d7c0d9837da27e)) (q (ReplayFast.packedGroup 6 0x26d462289b719560f4c59e8a1b0012129c5a284f7163211d45848db511fa4bec19644f7894e05ba18ac009016e53cc1a9843b16ee3c245bf93ef062a591c261823d1cce1524a4c44c3ac8e03d412086a300ee1c34247840289770c5c28c8a70827304e4256d07710ed0c5621d800916ee2dfc05b94f3062a08ec3d980f5136a32ec294448388fe120a244c43b020a10d49f7448386a605bc3d983eb136a4e04622895119ce4ee223fc353027241dc0ed95eb285d04e634e96471eb6120c2aa402b9ce200ac09c8d0c865753cc05b823b057210ecb5280db06a639c4195835d02ee482caf6850f0a0217ca195c23b06a639c43d786a30f661a9c16842b98c92511425384670571066613587eb0e6a260c37040a19f8a09ac28987ad01fa51fca2982c118560cac2598fad29090156215845d13620d6c7f4911b260a0b140508054832f47340dd4055832e06440cc83ff002e2dfc03c86a30e0e15f402a41bb936a31141cd81ba88eb10ac1ad82f3019e0172222c0090ffa002413584a70d3a255c3d9819d136a2eaca248c450fde111c2899279012e3574160c7ad0d3a0b02219c45d08563fa40ce8ec502dd00260048e5315ee35cc58443b788764a5c081910704de05bc15090b520c6591c0a793a50e5a1c344a6922e85cb465c7b2822b14bd0a8681d816f1eda1302004ce53167a00241428355194a2c641f3822509aa036c1508c708013394c59e8af7001200ec571834105ca04f417980ab163242c45668113136e08cc5a2869110e10b9601d82e502c22c6417dc0370f6d0b96571803b15ee2c9c71b87b70b4e26dc4da861f188a2e0c4578cdd0d720fd4366426d936a31140ddc2fb0fdd044e5bf869d13821274219844500f102ae2158540812b0fec28080c48013025400490990376025400490990156037e579923b160902ae004809504da42643da89b5188a02ac4ff8aeb24464bec66c8a3b02262bb406f80b315dd037e84c87b5136a311466c92fb2446216455389ff136e31144868c550fde0edc1f085a10a1e315c0ec85cb01be1ad441441138156002484c87b5136a311404a8aeb19b24bec9118a3b146e2a9c4ff89bf1daa26dc67a826d08760b945778113086a1f949f7872d020a418a089cc25254a169c8598c3118ae044c002853909d50f861fd869d06eb1ebc0a7894c8157002484c87b5136a30945c18c45012a09b410387ef19b23ecc2268a3b14062b0455482e51602426c7048a3d0b5216ac05542e59c6e566c39a814f0c0109b684c90b11fc647344db89b5160a280c56b8aeb15822aa47ae8cab188a2e0c98a8a8519b2081c51b82e51475033e2d0826c8157092c41240958012033c3d989b71956025418d8e53167a2bdc5668b1915c602ac55a431b88560d54240844b086601e415f908f0efd025600480cf0f6626d462283df0fde111c1ba809506362c621bacb7b2bda0e3218dd099226e1ecc4da8c4512a61fbc4df8ced23b626dc6558095162a2bb456c8ac31556536c2b0845506822a1451b82e594ae12b209ec4350901033e1428009216226d4622842b189e0e240ce8b7f019e0b9409e42f593de33a2172c009029e05bc035813a84bb1e0469d40d188060ada062c4b908fe065c00b409580761edc4da8c45136e0b8401b80b50fd60a1c2b14009818a1ecc4da8c25188a0024068825d05ca541c3f58735076e10ec34e8095098213a422590b52afe0dd2172c25d01a2002406287b3136a3114acd828187f61a7404a84c10c6a1ebc0e390b484bb034406287b3137e3b544da8c450fde1e04605803681ab2c147c68afe81a3002406287b3136a31141aa83e72bda339c5bd4009818a1ecc4df8ed5136a309462289b718aa33d400482f301a2225c06a8e810fd5035606a8c25188a3584a8340d584ba2bb2068c0c500120bcc06a844b08662dfc03c8c83066a0bd406880c500120bcc30a87b2838f0fec20183e1098503461fd869d0f5e5a7406882810a0211d4ad040d5818a002417980d5038d09765798ad5154e03a496341c786361ecc4da8c45076e21fc5828b0915ae0cbc57f40d5a11a031400483fb05e63f8c18d87b3136a2e0c62289bd1ade063413d86b90d3a01d43d78c832d3a05a43f293ef09ca068c172862101960804ae292fb0076488c3398cd910b2148c529825d08262a745eb8aa681971cb41fd80d5019617cc00681c70a021bf437a848925dd0bce1798481885612049f7858707fd0bce215844b08662dfc03c82bf066a0bd4179448188561f949f785350806103c37e80870bfe4c12004c7b3136a311400483a780ba1882004c7b3136e31541d3928900122ad21d3c00915c503160b7869d074e00ec3db89b5188a12042d987af067e0314acc803b0f6e26fc76a89b5188a26dc655831b226e12ec5798aeb15aa2a9c9038db50fde292c11a8413115112ee01d9137040e3ecc51d8a37063600ec91d8b0515ae2aa490392a50b2228cc6188c3b046a0b5445440c582de1a741d384810b6604ec21583df0f5e0cfc01d87b7137e3b544da8b83188a12ec89b80c5154e1fbc5c6895303e633a2062c69d0b6604ec19f80c51c6e1cd41f281ef1a4d13ae52b86ae897700ec35c8af715c62ad498a80c507ea38dc36687351a0207bc1f2448180761edc4da8c25188a26dc0ca813d0376120421a82ec890300ec3f587ef09d6) (q (ReplayFast.packedGroup 6 0x6cc083850300c6050c03a81170542320c01d80a5086a0fe409e87e527de14b4388855102023584771855d0bd6276c08e811b098a20e42758a3a814b00240a18075054205c41a081b300e6064c2d380a5126a3b3a052c009036601cc0c98591028601d41508171068204cc2d38e0702ba1a5434980a50a5a038415d89690a9a1cd422381cf0a9e0a42099c4530e7e407417c8c98814b358477189db13ba038446f8f170e7e404203ac00903661644039815d032606dc13d8187047202942cf84c702360bcc2968d61183e276c5458be3108659d2031c1070012140c0da80730326059c08c80a500c600240d982850a224742031c009036a140c039819302ce0464052903b02ba05c401d807520ae42cc15d89690a5a251c39a84470856078403140a5801201cc0c981b3030e131c8b782f31232389c296407380e6029440d843b128a1af2052c073103640ec099816100e600f403f823f014a2ba45a18b1f16963e342d086911dbe31544db87b906d654ca052c073026608fc03f80a5007a0cec40d876b062a01747498d3b0e6a111c3c082d1092a14a4641423f814a206c27d41c380760bea099c073007a04cc2818ae9163e2a243c28aba826701cc40d872509f60584039807f0e4a00f419d881b038604cc6418e931a761cd4223822f8a520b420e1c03b0f7226d462283a700761ee44db8c550b42070c49a8f8d2b51070eb5382650d2209d20dfc4fb0e6234cc2858bfe82c303dc0394127857a139a07bc81b0e921c947d7407380e6049c0b7948d094e03da093c00900e6061c093816082c71cdc18e87eb174e578a0b0c00902ba059434881b308760a5c281873702c649f438887e502c20d4cb5296c50b42142a0b0c43b0fca06d4263850b066a08fc1b141278012129c0da818700e610ec14b85030366131c1404073867a0152035c1911bb50156039800900d6049c0c380090a0605c40ee842b06b64cf402a80cf02ce24e4944412780d601cc004843303b901ae004817100e607040ae82330a0606cc01d81b503ba0d040358187024e059412986911a4621c44bd41278012140c03981dd00d6061c0da81b3098e049a039c0090a0606cc03984a706f901ce004850300e60594004913f036501ce01d8073001205c434e8009036a0d040c38503036606dc0ae822f098e0bcc296816119ea32ac731807d0d7e1e8452d8c310d5d058646e891f13b231d203eccf518aa24d4872956f0c3901ce0b7800902c213dc0da803b02ce05742d981d70a0605c40d980750b2201cc03191d10fae1f6c605844d12ba14b4622838880c733d400485030366164403187a10b5e06fc03e852c837f0d040048503036610ac4e093ef0e22068c0df854b07b101ce34e895f13b21a2c3f587ef1ac207bc39a84470a5a10ac1f2813a80c700242818341036606dc655890d126a018c2969057029604445458a57186206fa031c3410012140c0d981b70f920f7c21589c127de1c440d181bf11f6295c039925100c6108a0dfc56113b6277446f8f17262a158c6f0407394ae28cc06e82350705002604c81c30012203c502834d0312111424781bf087601cc7f241c3801202641a68a050312097c2478009013228144078c03069611ac236801708c610ec50c81c30f565a5470f87f70ffd097e6018a0504be0f0a19ec80f07f909d658a8d991561099658b8d991565095628a929f101e06243ad869d283609d482180168133002404c81d1901e11a477388010afa3e2477787f7211a460c0ef834b077644c424b8dd10e1a152464140998012137401d8099167a2bdc1a08265168a1a44004880f0fd24fdc1fe903316d502662228265007600243da89b7137a26d44df8cf517a22e0c6128ed511de315401d84dd101e06243f483fd20660c0c7f1809904aa2c8c0e8893484ab3154944858d04aa116c577833d15e9116e2c492892ade18243438a431a7e1cec2098b0687fb3ba49ca81cd07f9099600481078a2a041c94f880f0eb61a74181941b002e15e41328e1e888b4fdc004417983fa03fc0bc42e986a604e423f41db85d23d6c0ed4215a20e4a5c10a855486cb053c4a6910281ef10ec68980f70cfa13043d78e990cba197c27e8fa10bba05a2004c00908b50cf63d989b5184a26dc67a95cd18aa30bc4df8ed52cf10cae0508bab08ce119468682c085db10d40ca82ec8527505461585250a25032e7c68b1e80eb10d41fc82f302de0bb434e8075032a320c14987e527de140430187af06ca032c3af8e0480d716cc0a7816f00d61a7409d4315806e1eca15cd0770a55049e240844b0225008e188922f0dc1002615c83151ca6002457180232ba614cc215833d0f6a07bc7de89be8047394c00482b900462cf41958b2708ea2cf450d87fd1612049c3d98b191a7626d4196c1230166293a195c27b15c62cf41cd8161094e336c99e812f1ce22c645a28b0925ce49a43d986910a0226f44da861717a2311427292fb11660dbc1168c708573002419680b7057210ec24142b980120cb405b823b08765a947298023044a53cc59e82b9168a1ecc3489519136a226c388832b0fca3eb4a69432d9ca62ad40048ae31b5a26dc62a832d2ba601542198d46865b394c0118ae3167a0cb4593844508eb2d143488dfd02de534a222ce53156a36b44db8c55167a11148748b18865b394c55a8ae31b5a) (ReplayFast.packedGroup 6 0x3b543e787cb0116104420e871110ca2d0c26893bd05c245dc01b85d3009a03a4a358a4307ea2bca089c08b000a04f43db89b7137a26d467a8cab17a2311408984d5005201fc5ab8b490d2238ac2cc87a50241044e09e814500ff1edc4db8c55195632d4937811319ea00a403f41138f46044a0a2c0050f6e26fc76a89b5170631144db8c55027a288c5ab934b00aa398c4f18afb1f6600e42f7814502863d948bd91770b460c220a2c0051eae2ae201cc00516ae31147d98a2300722caa09ec00501162b9c4fd8ae90f6e3a7426a8f65136e26f44da89bf05c21c7c38e8c910f421e942d285a318aa2f446228b831daa31c42e99177035e325451989e715c228ec55e92e113c62b52099c005164629e45a0413186da0da467e8eae80ff01fc3db412185c217b2089c7a10d2a044a08ec711022f1d242b841138d26439418740fb800a2c343fe8afa81ef0d0c1a0852d267a06d2075c0e901d61c7c38e8a3305c621b4731825711ba08c41d481d5024103863d2836b06da319a06fc45d0a5903562d28a5b070e28ac2e98c632c8102de20f80eb099502d600281930b3e140c0b28691033606dc5b180ab128e25ec4ec93a31c5628dc05a821f113627344b6926f1fce590451540b58b3e1a440db8341068a0d1c533801b0bf20dbc267891104663dac66240ab99ea315465a8e63126a49bc7f38347070e164a052c05d0a6502669bc8d3a812f0644468804c80eb025c04c86910f6632e44db89bd19ea31546b788ef00ea34e493640999ece2c9204bc0052a7e4d2c5a486910b3226dc008407f936e398c03ac7b3136e32d49378cf5197259045158a5b1bfa0d1c1c383732129010602087b2806701cc11980332d921a5434982e30e3a355c872407384661c7c20e8f7c80ab001462a8cf5168201260028ff1232d00fe1fa803f157d010668389b6807b15c409d8f970043100c010400986761b946bc4005800a00f40248cbf00120154020816680ab32fc1db4041807a012412f8cbf0012140c142852d000a06d46b089db11be0104146844d03820a0c1e48bbf0326175c1b24049800a00f4024818700fe10ec14b80550a5a06dc0da8041038205740d9850300e6025c1468d6113b6277c49e89191daa02640a181e70a16173434382cb035659e403a8192813307040da816707c23c0c0c94097887601fc14b8503008206cc0e081b50f42167c0c9807502ca1cdc6df912480eb01041f040738b42307c6b089d913ba243478b814b0c5a060c0c08a571516158c618877506460c8202ac03d00820d5402a85c109020c6c3eb850b0896329411e84c307cd015601e8355009210ec14b8503030e16840678939179e0e32024c03d06ae002201ec03d0092015440781d680ab00f4281804902e200140da83410082070401d815d00fe06cc02a81dd032604f42d3824f00e61a4c34a81930b4e381c0708e4d216501ce215834118fa227438889db0711012601e818702e201040e08005036a06dc0ae80490312203c2d0825507fa059410b8192809300f40ae818702e201040e08005036a06dc281807f00aa06cc0c981dd0b3e2ee40b384c701562dfc089804902ca094c8788d230b2e114c22a897b09ea2ebc51d403d813232fc01e406381be2d0a01ec09901f60264045803d000a00ec0318b43012e2cb2031c03d01321ef403a403d813200f440d8005007601048e687b7136e3154392900901a900160028357000a1ef40028cbf014a05d4031804100e6429c29980b516862b4c5878131163e16843da89b718aa32ac93692d1145a16ec2e490d7070d02d63b5800b062a2bfa052c063000a32fc04580730f7a010403a8b43165a2ba46cd8097963e135464540758082473456b8b0115fe14cc052407381f60012031c07f000b002402081c102ba001404b817104663b9c4078469100215f43f4804103823bbc9fb8e1707fa241c81981870606059c29683cf06861dba002c0090a06018c1a98041016e53cc21d815d03660ba40b28737000a064c0b784bb07d6061c9c0816307f6450a002c69101b610ec02081c10fd6276c49e89191c7e094486592ab2cca01cc94b848902ce001485940739be2061a031c00900c601540c940638bde002402081dd06b605740d9814f00ea164434e8cfb030e41ac0a240418082018c03980b501162cb205ac063008232fc0458279163e2e2c5a140a58f6e325c1708c81136e26d44a980b5085a0a1c1bc40a1a4762bca020c0a50142018c1ab80f70076010457a806301ee32fc58b876b24761edc583803705e501060318cbf06ae0294050876b00e6045c309804103860172020c03b1fc6010406f411781f6018a083c42114be211207dc81b037d029603180fb0e6a029207dc72501f60cec40d879b0ad64b0c9ef87ab0d4a38cc1ae843d059103ee215845d198d029674980a180fe018a04bc00908760a5a031c00902ba018c0398075801205940c981b302de3b6c0c3406380c6074400485030ffa01cc0c98075012e0cac05087ad07f2111c07d9414812f01cc34e87fd04d6013c13182ed033a51245d586a922e6029408792790576025c39a82c0814b1ff497382930d9e0b0203ac07300c61a7400481d10a061ff4296815d032606dc0d981870472167c03a8c550b9e036ca798171068601f203ac91f13b20662031c009036a05740398193036e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a052c3d9106628ec443856501dd027603e8005169e1c4419d86e50f6a38dc4df87351daa236a03ec05500fa2d0c04e80051d3a2d0204ec00516821a743888b3d0e921c1c28e87b5136e32d47f389bf1daa26d4622890d14261ae471b94e10fde18bc4a9886503a6160c366407d800a0154005807d16ae1ed44db8cb50f9600145ab8ad30f6a26dc34e8b510e921c44383851d196a4c5c9378a271fce214446689bd191208cc2e3920f0f6a26dc65a931724de3f9c426890d1956012c0018a770c5501f603e8e9d000a01f402a8ad11fe20e4c3da848d0f421e8c4db844304fe134c0028ad1013a00143da89b5188a26f46448ad10d72002c1658413015a091c586824902560674762843115f5027600281af1446214447f8e9f084501fe2a1853d0d661e84315407d80aa1ae400585c70f6a01f44db89bd136a26fc67a8cb5195632246228b831daa00a404e871f0e3a3f9c01f8a3300fe2afc7d99177147501fe38f87b5136e32d47f3871d10a22334193884d115a26d462289bd191232ac119807f05123ecc1258a7714f5027600287b5136e33d46558029136a311435c8ff115f60d047d991cd034a150c47a8a7a80ff08cc8ca83270512098484b800280fb065c3da4055800a2b9c56f8eb700a901ce2b386cc80ab2b8c02a80051d3a2b9a02ac00500e60cec372805515aa2ba456f89fb15ce1c4438e8f270b021ed464889b5137e311476a8d6100eb1a240d68a8280e700143da89b7196a2b9c3e5800515be1ed467089fb15ce1c7464891cd1f6a2a0a02ac00515ce2b7c75b8ae3020e00143da89b7196a2b8c57390a70f96001457387110d3a1d2400a8eb528d500be6128c450b4e1fbc3f593a31ec20c1c366400b800a00bc0ae819b001606cc04f8186809b107411a927a806728ec2b18cff248100be002800b074a0014005802f0066284c5a08adf167a2cec3d98125197226dc62a8cb50b921f3c8f38371109a01540c4804c80ab168426b404d936a311487f4033801600bc02a804d024200ca026c005001601540178a23169e0cbc5a4402f800a1ae40178ad9163a0134002802f163a2c5400580499d6e2c62017c005001600bc5a08adf00e600145a08b3d0f6e26dc65a8f75235a479c34e80491686122c3ad84e0809326d46228cd905c2254c5d0402f800a002c02a802f009201ce01d85330ffa46e47c54049805e002c019c07f00a900be002800b00aa00bc01d853307a62ae415e8048805f00140058011137e3b544db8b4f144601540178189006500be731890d18aa16842c6858922f6310c2678829125a00ba019c0050016015400889b71cc626d46228b4f144616fc66c803315f60d047d982071476297c9a5807c8067002c0198055800a2b9c7978ae2809b0f441e391b92849012600287b3136e4d2c5a7953f064a29742cc926d0e2a1c5c2da4033873600cc03f87b5136e315467a84a7009100ce002800b0f6a26dc67a8cab005226d46128c4518aa01fc9a58b4f16ae0154a9f8b2b01f6173c2cc81232746488c07182428017022c002800b00760e6c026819b030e05c40ae81b70a0600cc0b28691047201a4070913b007a1c7c38e85a50b4604f413d807302ce0f6c99e88e90a5a07e427989cc80e71a442fe80e91e8a24e449f8c55188a2fe45e0895f1c562fdc9c2822d003500f670e81928067002c01d804d030e057411c81448017022c002804d030e066c0b8815d036e002c0b28069016a17bc01981b5068254cc2d285a301d60352019c005033601a438f86910a06597c0db813d006602dca9981311456059c52d933d045a0274296403381ee02ac0b3400b800a013428181870472066c0b8815d028a06d41a0800b0dca00cc01e859d0d3a1d241588c8d08920924388813b0f9614b44e688df153900f600286e502ba066c2e59041127a1a3c0e289cd06ee11240fc8e71027500ce002819b032602942cf80cc801700140c3819b068202dc281823902ba07040058073006614b403a859d0b421a743a4803c828b0014281819b02e206dc1cd8c410326041c09ec5030382002c306852d02674cf40b340d5800a066c1a084cb083a105c05b850302ba1a440db965f073a0354515822d0d36095c45d820f11a904c6002819b028603a42658411082e14b422e81138bc251aa055c0050d22066c3d28343068a0d1c055852d12be25ec4ec845d22ee4e14715860b05a102965dc819280eb00141a08503033606dc0c9859f17720ebc96a90e512be276417b404d800a013456c8b1d0f6626dc8f28aff014a013458a808b163e001458e8ad90f6626dc65a926f1fce281c98b91e515fe26fc76a89b5188a26f4644805d1586536c8ca82e1148d0136002876b009a00ec03a8a1316822b7c1e98ab10f6601044db848b23ca04cc99e8b0480eb013401d81130a6601d408381218f6632e44db89bd19ea31546b788ef026234e496a4107801204840274075800a013401d811307a614cc55c8121000a2d2434883d315724d2c51187b3136e33d403a9111267a08b41b58b0d020e44ea090c26b053a119ca3f4113800a022c57389fb15d213543d98f65136e26f44da89bf05c21e8462a8cb5145a2f446228ed52cbe174c3e7871f22ee06bc54d8c95239a278c570404d800a1dac0898a1316822b7c3db8e9b136e26d44df8b0518aa32d47ba8c451706) (ReplayFast.packedGroup 6 0x33404e8a17196a4c5c9378fe7145622045198991119220cc8f28b07121a32ac2f7876b0f6a26d44df8c45170633b40138acb01d6015c1fa8af508ba4cf41688ab31a3e127c08785b1017249440ac841103de217a02bccb524de285c98b8fe7146626443da89b5188a015c65a926f262e3f9c3da89bf1daa26d462291771cb503ae3da89b5188a38dc2d789530e8a15946fa80ee804f1ed44df8ed5136a31144de8c890466483c8ca805722ee009a04ec00b00521dac57080cd0b66285c3b587b5136e26d465a91e5188a4c5c7f3926f160e28cc515884d1322027456580eb01ee24d43478a8b012e38dc62787350162100c38782b7058a140207bca17068201ec57a849f08ba0b42075cc4500ae29ea066ca17164a1edc4db89b519c232d46228fb5262e49bc4a9807f0f4a1edc4db8cab19c23ed465a926f262e28ac5ca822d06fe21444cb89b5188a254c4df8ed500ae29ca03fcc25188a4e8c526400f800a1dac014800b0b8e2b9c5a48b570f6a26dc4de89b519ea2f446228b83116638ac03f800f0bde16cc07587a501ee033408b8afb1f66213c04b81211e3e12942d880b9017e303c6dd8411088e259c20580b1058a100c28082b682431ed44da8c45137a2f444598e2b0f4a3ecc41a898d136e33d465593e3137e3b54b424117897e347a066c7b5136e26f45e889b5188a38ac45989bf1daa4e8406640f7800a1ed44da8c45161a03dcab287ee81ef00145a487b5136a31144de8bd1116638ac97d80891186213c4db8cf5195616cc07587a527c617bc13d89bf19da23c43b585c7073603348be836f056613942558e6b0b622ae405c80c3017e49440ac83f3082207bc223885e819b16b406640eb800a2d243da89b719ea1a448878935161a0d0457d845d05a244340af8d1f049204dc2b480170e6a02de1c584c529e22da2007c00516ae1ed44de8bd1136a311471588b3184a2e0c4db8a230ed62cac3f7800f0b5216ac05b80eb15f63ecc4f880f3947a3e9a075c9b5188a0e6c21640b7800a1ed44de8bd1136a31147158691116626dc6558cf514464bec5278825045a54643598543016d003e348893524da0d1c007407f800a2d5c0148b490f6a26f45e889b5188a38ac3488c25191226dc4868cab19ea2b9c511876b00162b447f88393239a536437f87110a8606943d28341068a0d1c57d800f0b6601fc04b961908de15ca03fc0051446150c0d287a50c56128c03f400f800a2d5c5118b2b001e4e8c53340e98c3e1c4c7d540e38e3e1f3416c86b081c31ed44da8c45136e035420d8c9081ab32d489388b32c9a292c3f740cd800a32ac67a8691144620d442c898d00f624d49f18a77045a05ac5fa40b7800a288c41a8859131a01ec9f1872281570bd43f740a98f4a0d449d18a67106a28ec8138931104a1484258407f800a2c3451180ab00fe069201fc3411a8606bc1bf4029805200fc045807d9ca62cf2014ce59005101ae34e8df72b0209240e68ec6805302dc035803f09ba06243da89b7136a26fc67a8cb5195624348f28b83184a3b549378fe7011600a458487cb0e221c74038863b145602a43fe851d1102073457b862f096e2c9c304807c816f01ac01f84dd03121ed44db89b519ea32d4655890d23ca30949378fe70052022c58493170f9628ac64887110d3a1d6c44084110c7601c422b80150152147441581cd0b8618bc59381c900fb47240c2406b800a00fc0458b4e80ab1d4440a8fae807f394c0028055001601f401f8b5716a21ecc4db89bd196a47946448fe7161e09e40028b57168649bc5138b5115a608cc98b8851119a483c06a962a807f01f401f806b000a2cf40668b4080d700fc03e805500d6033450d87b7136e26d44df8ce1196a47946228ed51f6a49bc05b40cd8f6e26dc65a87cb06761b943888545093a1654793406b800a01f401f800b169e041c57d80cd0f6e26d462280051ac22c3408b806b08c22342066c005020e2bec372800b0f6e48ec4da8b0d188a2e0c61287eb0e6a033406ac1170e4e2344983846103fa03ca066c00516562bec55c83a3176a426a05ac4030e1d00fe03e803f239a2c140028b41167a047474e403f800a015435c803f169e286c566809d8f6a08cc4db89bd136a26fc65a8c89188a3b5493793171fce465404e403fa39a01f402a80b50f6e26dc65a803f0f9501ae08b80950e4e234422f82c500d500fe00583f90e221c7c38e869d0e92045c2748a030f6a1ebc4db89bd136a26fc07e8f75191231145c18ed5007e0f1457540b5800a4734005807d07f201545688b0d0f6a26dc67a80b507263b843d184c50886045c06d88d108c217aa05ac005023a2c32055c00514460d0403d8afb11964cf455c804b212e0b5c907409d90a2265c02b8a4680fb001403e809d167a1b945a18b41067602ac3db409d80fa027413c8b50813b1edc04e8055136e32d49378fe7137e3b544da8c4523ca01f405a8a1b016f2c243fe931705ee2bda05ac33b0dca02aa056c71118f102ae4df8ed5136a31144db8cb50f961c4417740a5805e2c9a04ec7b7000a26d45c18b4f00fa041c57d8055188a0fd47d989bf1daa26dc4868cf5068202743728a230d721fbc71b8d61088e559439a802f165611241bb80b1229602ac0528687035a06ac60740ab800a2d3c372873506ee1ae411a827f0d9a1044198855b0032)) (q (ReplayFast.packedGroup 6 0x1fbc03887a10d62006411981a3038228844688fcc80e324247bc8a7a803320e497886b10d5e213411684c914ee01ec44e401581ca1d2434e815d0e22069c22b8071002a1c1c0e0851d04660064208892f0f9e1e9491f40198d3a51ac0a386e101ae0d3ca2585ff003106a6003800b02ba006c0b2850302e2039429691e511ba47343728107056206d41248a9c834f0cec37280ac800b001421f41a5800a12a20cfc00509b1066e0028988815f00140574083800a020a064c0050191004e0028012833300146c24197800a07fa0c8c00524c906160028e54830700143ce4181800a26a20a0c005028105fe00288ce82fb00141d54175800a37120b7c005269505ae002953e82c700147c04161800a06f20afc005074905660028f8a82a300146d9414b800a44420a2c0051f2904f6002837a827700148c34133800a3d32008c005002104c6002820a82570014ab24125800a52a2090c00514c9045e0028a3881ef001451140eb800a067a074c00515f50396002819a819b001457340b7800a2ae2058c0051639023e0028b4e811300145a44087800a2d5a042c005165501f60028b4080c30014568405f800a2c3200dc0050a061a442d981710336171c02983df00ae018475f87cb1d4a27644e689c713a61d043a187ef1072013435886af045a006c02f807c803700140cd87cb138e242429d84cd0fa218bc2d781d3003501f60db884d146629dc51d8fb303950186002850307be066c0db8061139a271c4e98e3f188a22cc71587ef00fa017e042805f19d10216002819b083e07c40be8fb3036206d4072813280fb31143f789090e3a1c7c032803f126228ec7d981d301ee072a030c00503361c4428186b90f9e104402f81b508ba0d6c99e946b1fd2101c7e382c510be09dc1e0946f026a25bc276801680af16cc01380970bfe101402b4053800a1a440b8819b036e14b41a191e5082e25ec4ec88b31c564bec42c80891476219c461802500a61f3412d8bb1139a271c167889d181253240d3942280a7105c1a1871f007e3f9c4e384cb125e30240d39654804b00140cd81710a5a105c0db8025007e1f3412d8bb1139a037411a883907b100fe38f85e4804b105c1a180e50995001e003802500f9009e0778097260e376c20482bf010e01e4201846100190096002800716821dac56f8a130f6a26dc4df8cb51daa3f9c3e594e102a22192007c0ef012e5862003c0050052001c0078b491d6e022c5a2400f800a003c01280290f6a26dc4da8c25196a001c26e81890016009c018879c804f00142e381890f6a26dc67a8b4f2b9a23bc4788cab0d22009c030803f161a0d0c6da89350eda000c0bf403f800a062403087b5136e26fc76a890d19561a4408b8afb068200fc49a876d045a29dc4968053181e06a40d68d110c5d014e03081ab034e1a24625862e804f00143da89b719ea2d3cae688ef137a2f4478b86910312171c0138343126a16bc042858f0e2a59fc02940858f6a26dc1a1876d0d2224d467a95cd137e3b544de8bd111e232ac519817f18a2000c18f8d2703e628ea013c005161a33d4ae686910312045c57d83410e7624d42d780270b1e1c54029cded07b249843bd402786821a44426885114ee230c1168606804b00a400787b5136e33d4477800709ba06243da89b7196a3f9c3488cf501c647944da8b83137a2f4409187cb264a56243e7884d10a202f420888c3164e00940748af70f4a29dc11682571fd60ea44448307056900961ad8025011d003e0458007800a00a4003800f16923adc5a2400f800a001c2df80292146003cac58e36801f00142df87b5136a31144de8bd1136e33d44778cb523ca49bc7f391c30b0a3ecc7ca800f01321e72007c7b5137e3b5499e93852101001e014800b001e009c34887b5136e33d465a88ef01c603348f280b7161e3f9c0918007165a21444cb8a2b109a1ed44da8c25137a2f444db8cab0d221dac2e380530b3a169c5ca809701de000cb0c90db15f9014e49a8c2700a601ea003c1230f6a26dc65a8fe723ca2c3c3488cf501c623bc4da8b83137a2f4464485b3024202140588ad3017e001c57e40bf9faa096414d40b18d2208cc4fa40858d221ed44db8cf5196a038c7f3812310a2265c48288c3109a28ac8f286910f6a26dc49a85b310ce2c3c4da8b83137a2f446558cf50ed6171c15a80eb15a6001c57e8085088e17fc1d48dbb0ab6095c05f8747203220a2042c08508b20ea46dd8257017e29dc414809701de127c2b740858d221dac0e4808512de1d1c84186c11fd612ac53b8821081a02c4468840308c214d2003c45d1a3e04dc4b7800682471c7474e412186822bf422e833f0f6a26dc67a88ef137a2f446448691109a2144519807b132e127c1688ad3046627d424f87b5137a2f440908a3b09e23e9c69a82490e6a0f04841813482431dac0e4808512de1d1c841829b026a4cca07bc5ad0a3e18ba075c7a5088603aca1140b78f6a00a44db8cf511de1a4465a80e323ca26d462289bd17a238ac7f385851f6602da077c46f0e4e15ca05bc9b5188a10b43f74007800e0b4405b801681d708cc1148c33150a129441040cd801e1ed44db8cf5005223bc670835915d102e63488cf5196a038c56d8fb50132161204ec097081235042ff850100af103c15b4027801e00a45a58c850016171c014876b15c2) (q (ReplayFast.packedGroup 6 0x14cc1358fc50a2652043d5942b02b65a7a005c00b0006427a005c00b0076000429987fd0241002e00185bf0f6e26dc4de89b5137e338465a8f17188a3b5400589fb15c63ed44a98d27268202e438d87cd05aa377a005c0cd0002006c00580030f6e16fc35c8a4900061edc4da8c251706311457b8ab5164e0d049708fb3213601cc3f5410195de0abc5764015802a16fa066c0cd239a001c01d85332cb6188a066c001000e129c01d40b999b20bfc51d405382222782000c00100a6033405b83d3000d01c6044806f811e3a542df40538002014c29f800680a700040298623000d014e02984dd03120004001800707a62ad44f9806f0f6626dc4da89bf19c23ed475f8c251daa1c6c1d982c280df1374000811b221a11a400c81cd2875015e68f806d1055014e00185bf14da000c00085310017000c2df87b71d3606ea000c00b0002033429980068003002c0298001000d014e005805300ae11a499e835b150219b47d182770fee420a02bc00b00a6000c26e8e531612383c56640538016000c2df801b0a6629b200dc0030b7e1edc00ac14302d9003e72c808e8017002c01d80068017000c007818909ba11a416d801500360d6c8868d1f1f4658cc3fb80171012002c351819d00e1006e00d80891c62021200dc1130f65005623482d1290e002a007c0030b7e050c3d989b5188a0fbc001819b0b7d000e04580150a06000c007803b020e01bc0b883cf02ce039435c800b00a614b499e80570325005600780030076041c29984dd0006003c01d81070a66033403783d50a6e2ba2007c08b003602e428181930202059c0b8800302ca06dc072803b0016057434884ef1d1217f43a18125196a479400a852d1476003c0f98940824b251c4bd89d90bf634bc3f7810f0492308a080c143003602e40c981650a0605c40db80e50016057434884ef0bfa3a243a1810109de140c001803b07360f6c13d91cd0a5a003c4a082cd0445040647388e9146e00544e689c7123231142fd81d50fdd02e600d810115d22b8456f80cd13f61ecc4db89bd136a33845e88c4501710406001801b0076002c3d989b7136a3094080808716962cb48f28031001e2c3a080c3d30736040405ec085017a0222080c7b3136e479407ec1bb0f65037e58080bd81320a7a00dc0fd02ca140c0b880e5000600ec005815d0d2204040b383cf0382006c2fe84df01be0d6c00c80dd0179037e072816702e206dc18681f9238a0d0c20b8ff3139a113c22881f502a6234c51b8a2b046a0e1200dc2d10036037a080c5b3025e456c30d8e6b0af2049424d81df03d605cc7289147077e44c4080835b043637640d2807705d64dfa092d15b0a0204bc99e813f0a59048601d839b23722c3c13687b281fb03f44fd8ae9019a332c1ac40fd8006002c07e86230076046c1ad80dd08ba006416880bd8d4625bc2979071085202f208dc19f1939042665a91d725f6161207ec003007604bc8ad933d061639ac2bc9077228e03f4084811b0a02241c00b81a5067604947c9411b80764b9c09f853315ad044e4db89b523ca309420a40dd88e20e3a06bc9bf1daa26d462287eb12a60b848bb86cc817b117499e811280f72bfc02f82af160101364db8cb5017a1f2a019c7290c79009622e8e788007001c0ae800303660394002c7130009000e0458002802b49bc98b8fe71465000e003801502e2057400580330262009407281b30e2603ac0c98503036e171c03d89cd139e271c4e8883911a6237c48c804d1e2e311476a87ef12a61fac66c84470e6a035c0da83410ac23ecc0018233236a1ac41c1841f0f42295c48980dd0701000e66c8fb310b2148c51b88c7068249ac38983290abe1dec1d6858f0232046c0018a57105216a47df40d78d3a06cc07287fd06b607047d291b505563f7203dc0e5264a06ca038c121210900960d981930a0605c4072852d03ba479451a894713b206d497d92230fd633641358a3b10b21cd48178025137500ce00380150326140c0b8815d01ca002c01986b900a614b402bc057004f1dac3e589c7188a1fbc6278447033a009c2d3807080af1ae43b5815d01ca06dc388811d0d3a1d242d387070a3a18ac4aa890d121624644ec89d112a61fac7f3803f132244243a240538a0605c40728a35239a041c0da403382e203942e381650d22014c01983df0f96271c62287ef189e111c0ce80270b4e3efc1a081ca80670f7c3488033138e31143f78c4f088e067401385a7170e072a019c0e50e3a1c7c1ef8691036e3f9c51588bb006606d41a0839d056a015c4ed89d9113a2e54116847880af22cc7d98a3680673f9c22e803313b62464018800f87f2003a019c71d0e3e28ac4598953189e28dc0ce93411282009a00ac00702ba0054098817100f6039428181b30e2607041198bb1083e107420880570a5a03ac0db87cb139a273c4e388391e2e311477080d7036a081c7d9803309a628ca06bc45d06b64cf4a3584071f8e0aac24c407b82ba04c402b852d03661ff40da827b01ca1c4c28187cb139a273c4e3804d1e2e31147d98de11bbe081c39e82a680af03940d991e514b227640e084a70a0635840da401b81ca47944ec87ef146a111c16881b480330d6c68f835d26110056003800b02ba006c0b2850302e203940d48057002a1f2c75f89cd138e2764026883902ca1d243b580e5036e) (ReplayFast.packedGroup 6 0x21c0a9805300fa02243488005010a021c02f80f700fe02c40b587b9136e26f44da8935188a309462b869117a259941a893a3277e23f42db80a880ff001402987b5136a26dc67a890d00cb0004042805f010e311497d808911fa30941a9909d00fa1a4407b819b0fd6234439a80650b4e409c6fe8c570181019600083530132504c152945d04de36c2029c05300c6000c029800500ca2d2c5138b2d161e2bf434883490f6a4f9c4db89b514822c7c67a8cb5126a2e0c56980e30b3a169c0798257172a22848c88bf519c61c445a88e1b0241019602980030f6e26d46708c452b2e0b4c1ac405380a6000c5098b430f6e33841ac4053800a014c0328b4b164a01fc58b82af0f6d01fe03f8b25142e1ed44da8a87005d01fe00083530f6a26dc59289b5188a4bec65a9127184a33d484e8a170fd6475c09187ef12a628ac72d8447017201fc2b38b45172a17ec4688201021e02641df9131054a43da032c053000a1a443da89b7136a33d465a88ef01c6019405f9033163e315c44d91d706a20bf205fc00500ca2cb43da89b719ea23bc34880a780020d4c3da89b7213a33d42df88d10246013404c9413054a517403c8f0904de591c0ed409980020fe4237840108f618c41ca40658f6a26dc67a88ef01c2014e1cd8005160e2c0458786910f6a26f44da8bd1188a38acb328b010fde02646744005800a029c0cf404780061f3c28492dc800b000c05380050f6e26dc4da89bf196a31145c18ed5008e2cec5a18b0514262bcc58a88fd1f663a544598349153a44d43e7851b14fe014a023c7b7136a2e0c4de8bd1136e32d467a80a7000a011c5a58b1f0b7e289c5878afd0d221dac8eb81230692038c0328a2b017e24d44cc811514b5011e3db89bf1daa26d45c18c45136e32d40538047160e2bd489391d71f66048c8bb834902e1011e3db89b5188a26f45e889b7196a33d434882d301c6042402340a7800a029c02f8089010e01f405887b3136a311447e88b325f628ec4de8bd1136e315467a92690d2203dc09887350302044c03080c30bd21c444688a5f1366068c8728a3282270004044807d01620d4c1ae814704f601f4044869107361394362836f0406052a053c0030f6a26dc67a88ef19c2044c00180a70f6a26dc67a88ef196a31544da800502762d2c58f8b0f15a6478c348964123ae20cc2ef886918ae24d471d8c4306a217d4076413b814e1ed44db8cf511de26fc76a89b5188a26f45e88cb5000a011c89381a702762c5c3b58e9d23ae45dc09180370e22292c78e80c2834f32d48938c450211030e000835309d240d435287070e12103c10c90770771029e000835306ba00143da89b7137a33d465a8d6f17a223bc0538b4b163e16fc5878b430ed6475c74e803f1322030c020814780020fec2ea85010a09030e34884e50d820c148fb8746814f1ed44db8cf511de26d46228cb5008e029c09d8e9d23ae4bec45988fd1d2a28ec01f8b3c814f000400280470f6a26dc67a88ef136a311465a8c55014e2cec58a88fd1d3a475c97d88b3192228ec20884191466150c17885d2814f00043b58005008e1ed44db8cf511de26fc76a89b5188a32d41a9835d224e038458b8e9d0246475c388831522ee292c1fd85010fda1cd427482d120ee12e4207813326d1011e00187b5137e3b544da8c45137a2f444db8cb5160e2c1471587cb116632441c882e1146d0016023819f014e1ed44db89bd136a338467a8bd1188a23bc00280c3160e2bac5878ac1160a22cc8f18146800b1ed44db8cf511de26d45c189bd17a232d40d3800516962bf42458ad31d461a441a4812323ae478c7238bbb1466159c54640058f6a26dc67a88ef136a2e0c62289bd17a2001459d8ac9044e2bca002c87f196a00120d3c7b5136e33d447789bf1daa26d462289bd17a22c1c5758b0f15822c148f18fb3116632547478c90833f017c0438153a47603a2053c04702a6029c061c7b5136a31140618b4302e7358457940c38f6a26dc67a88ef136a2e0c62289bd17a2324420c841b02e62d2c57e85bf0d220d243b58123017e24d4426885114ee265c08a40a7808e16cc2f780030f6a26dc67a88ef11e232d44da827b0b8e029c5a58afd0b7e122c34883490246475c071889b106621344288a2b22fa228c461823717ea1acc38886b50242223420880c30601029e3da89b719ea23bc4da8b83188a23c465a819f16762bcc47e88b325f60d2454e9135089a28ec12b9215050e22f4053419f8f6a26d4622817381c221fa0b8d2e11cb5056e0008103074211842378fa082a72c1c5018aeb161e2c1434887b5136e26f44da8ce119ea32d45e88c4501c622cc0a3cfb31f6a3252090c00104de0cec3d7867d216a23cc20190bd220e4f5a023c5b3008e0484066413180021ed44da8c4506a63c6c2b4412180021ed44da8c45010e0d4c152909d1c6e1fbc39a8181088e23441174047808e16cc066411b8006044e1ac8b42820f000425d8128819b00041a9914320d60244a98404780020d4c6488411008d01ce0008353054a00ee1ae802988de14041474005a24e0422001c3670003000400181b301ca00140ae401b884e212a005cb27156a20bc57b40018002000c003ce53011d0006000801b000e002c26e8001005214cc3fe811a800f0004003801b807600a2003c001001613742348901000e)))) (q (q (ReplayFast.packedGroup 6 0x260028b0f01fa2bac1e68536800b002c007808b0016021c02f87b5136a31140028d6101d10016005808700be002404787b5136a3114911913725f628ec03e80f7000a00ac04287ef0166018c058402b80020d4c01584a7029d0026005807d00be001403587bb136e31540cb80b10f7626d44de8d6f02de021c03f800902a501fe622807d010e03dc042832d0fdd002600083fb005e043c0978137016e013c0c6800900c205f41f180db09ca12d428b84050c1d01ae0058087000a018c64b808680c70004223812b030a3f149dc8ca104e2043c09889e901b605f2017c13f0a0200ba011c6e50676049c011405b80b609cc0ce405b8b160002010c9b718aa008460a814a80b3111c3f795a680ab000c3da89b718aa324428485d2806b00040498054805f00041a983bd1942185c23390ee8047000425780348043281c070400b800a1a7401187b5136e32d402d800b029e008498c83e88043016c0108023000a1ed44db8cb50d7200bc76540218002008c005814f00b6001434e80210eb60fa436d810d0282502408b85570421008601187b5136a311402c80010046002c0a7805b000a1ed44df8ced136a008435c8353097a54c408191db014a032474e400b80b6008c3da89bf1daa0084005861302be3d94248402f936e315405c80d1150e3462005c00100b6001401180210d3a024c031802f0eb618ec384800b245e0a2cac0829517563744883402f800a016c0318023005d016602c85bf0f6a26d4622806b1ac201fa035ceb71609018e000809306a6306c1ae82a50eba01dc293870b18ca0b24094826280b7000401180050f6a26dc65a869d00b6053c4a6802b00c61d6c36d81750f95018e00080050046016c0a7894d005e00ae000869d097a00ac6d18ca10a5604d43ae844880b7001401187b5136e32d4010869d094e018c765805b0eb613840af405b8f6a26d4622805900b63adc5a1405b936a2e0c02d40638002001425385b300461a743da89b51706018c54a80f32a3e3a6419f84fd00d609340b4406380460014253802e80b356645a8402f8f6a26dc65a85bf1d9620c403f40238046001402c876b00421ae403186130f7226dc4da8c551a3200bc0508f651645028658f802f1621018e0508005004601643b587b5137e3b544da8c25170626dc65a8ce10042001435c806301ae1f2c7da8123144e2c3c5968afd0e3e20bc34383490c1234fa050c023000a01643b580210d721ed44db89b519c232d44868c2501ae1f2c5138b43165a1c7c8598a6f014e352405d8a8a8047001401180590ed6008400286b90f6a26dc62a80a10b42039c02040a181ae2c7a011d2d3000a008c3a480010b661a74a8f86a90e123a64188834e80471a74372833b190e0c6479340218f6a26dc65a9319004206240118005034202843da89b5188a16fc0ac8d610181028600281a10312008c3da89b5188a02840d4873529ea3adc0c540a18002001408481a10312008c3da89b5188a26dc65a815509d21cd40c587cb014216fa010c0010046001434e83fb017e0084000809307c102fe00083fb000a008c34e8375000200141fd80230d3a02fc6548189038e0ccc27140bf800206841fd81890d3a056c08487af2826055427e81c7017e176c0b440219f2e008465440238f7226dc65a9319034600140d587490d3a1c1c38481a1004506ae00287b7136e32d498c8c8c8353000434e81090e1213a4b2390b52a160414104809082af00043a4869d0126055a0d1d2d30345069e9e680008347000400283fb0e921a742748ca8834300041a98043093a12b2078c00107f61d2434e86e51c1a0ddc6b38449289642d4895847d01e1067e00083fb0e921a740c1867d1d320d3c22484030dca0c445f440a5814a2d420c1c6a9000105d61888fca80171ed44da8c25136e32d400587cb0e262ac4591882f15e5038658f80e115fd05c662b8351070d052e670806c80b701fc543805b226902867a18713014104261fc869d00ee11bc0f240d18c322d42036c0530b7d010e0008353093a41dc83493b92bd614ac0368271002e0ffc02181e901a104061fc80cc81c32a1c58c40c99e861c4c5438b428183040457e40a381460002002c0c1000a0384084805f016e1eec4db8c55019206240cb807c8193022404787bb137e3b544da8c25137a2f4478b89b719ea03dc0c4807d0d22052c06485af0b5a05d418f857f1a4e416c0f98b930e2e370c871414b800202240c4835308d22a846908249021e15a47d390b31fda139404285d920d6181469e4109818200143da89b7136a32d46128ecb01a6394c06087b5136e32d400281890f961f3c16e8cf511de26fc76a89b5170626f45e88b3d168a2bdc34885f7069216bc30485771faa29ca069c0011a42043c00181890f9642cc069818281c30424002818901c2051e05885a102de310a070c001020603040848089000a062405783a10c36038208aca1b00822c62084c115000a03040c480f3021104ee55081318002040c6c39530822b1ed44db8cf511de26fc76a80c1000a06240af8c0b008104263da89b5184a26dc65a83ed00624c945a24031936a30944db8cb50062060a079c0010206186ca4880e1a23e121c2a993710fee0502060c08b000902fe0008403034102e62e88a06815327fc029407f93fe2a1c57b405380060d62002c05300be) (ReplayFast.packedGroup 6 0x5c0048189009a00c4057808880631ecc4da8c2507da00c47978b44806300c43d9404d80020a2c08180090c36524488f80630aa642d4a098fa10966441c0fe81790b7a0a642358492802f022c00440138012013400b87b3000234840878189136a3094009404d800200241a9846904ce0734a1d800e802f002400b800119aa1ecc4db89b5196a309406940178012005c0008d21025e043c0c487b3136e26d465a8c2501a6004a00bc00106a6099c7d1801708d220543ab880080432b0c1ea8aaa802b2bdc1e58acc80172ad41ea8acc8013002402d800b000a16fc00a8065213202a43d989b7004201ea00ac00b0012056402687b3136a005403f80b0814716fc0b1813d055e066a026c143001216fc02d80050f6601340b6806a809b000400487710b7d002e02d80050146002c02680648153019484083d513d5028e000800900b600140a78103014600540358199011200041a984bd2a61028e000805b2922447c90e855328264dc410a90bd220d016e02d80090b7e001405180a90f65005600480150f6502a6670816d079a02a202dc00100b600242df90490c9102b60a283cd02fd016e00180090b7e1ecc4db8ce119ea23bc79a8359030100be2df87b319c226dc67a88ef00a6066a004c009005e001466980b500d50026004802f00b6028e043812b1a7501ae03083cb01d1017e07483cd016d016e19d86e5015a3bb2017c009000a00bc035805b010e002c3d989b718aa32d468c80011c363c2202dc05b005e028c02f80b10f6601fc4da40a3801200bc03580b480f732d498c81a080d700041a986e504d651a419d84af20fe028c7d485b880b70024017802300b600040118353213a12b47d18103025254c4b2382710cd24b641de402f80121dac002806b00f602ec3a984ff1bd639c40598087144e2c3c0058b1f025e010401740b38012001403d80b30172019205dc00106a60ae205cc00900f602d6026800481671dc4000407b8dca0cec093406b800216cc011858a80cb01841ea80b680470004049802280130024044800500f602dc1ea806100fa1a441e680e9010e017c3d985fd136e26f44da8cf518aa2f4462292fb00ca02c40cb811300fd01960008009000a01ec05b83cd01d20f5403087b3136e26d4043890d19ea0d4c152806500ee1c9c1ae8e93001e1cd4035407b8012021c03d812b1a76021a03dc001073600240a180870ee202f203ccac907aa2ac2005cad307aa2aea004c005001600240268cd28013002c004827b00f61ecc4db89bd19ea32d45e8807911de2d2c5878afd165a2d0c27791d706921a443628dfd01c64bc412b90f480f301e43d9407b800a02cc55483cd15d501e600189b5188a21fc45989bf1daa26dc4788cb519ea00140a188ef00f2475c47e92fb146e290c473833907ae291c1a4844d242901e60028b0101be34ec1cf8fb6809b1ecc670816d00a60f544fb400b8016002403c8b4b144e2cb45a186910b4e1ecc08f804c801700240058079161e2d2c56987b3136e32d48eb89b518aa33d45a181010d22478c8198b1f298605c46fe40798f6626dc67a88ef00f1002e1cd8009000a002c5a58b43161e2cb434887b3136e26d467a8c55196a475c071807b00a22aec8198b1f2986315c2428df080f7000c513827b02860f5c47492f11465002e004800b00a201ec3d940a79bba4f5a03dc9b718aa02e403ccce100a50146000835306be0a942378195042207b4239400b800609ec1cd800502860f5c47388e911da1ecc44a89b7136a26fc67a8cb5188a3b54477800b00f64bec8eb81f71a020ce451b8a3311fa449c59d400b80020d4c1af8129054a08ec237821109b6339cb198ca080130014005800919a6002400580050a8e4262015c00107f6014430d936f223e4f34096846f243a4dc403c896f1385002600580090ed60014059814300561ecc4db8cf5196a23bc8eb8041016a097405340b5800217bc2ec80630c36040c88f87ab090e48743e5896f13861c4419b40b38f66031c4db89bd136a2f446228cb523ae4bec05a83cd15ea27fc0598af2816b4bec65a91d7156627cc55880b39166084a015c009001600ac0a187b3136e32d48eb8547014f000c67a88ef196a31545a58b4315fa2a2458f869101c64cac2e996410941026e1fd809b080a103c15b84b9026606e44688220805700041fd800b001200140ad87b3018e26dc4da8cf5188a013c015867d16c201ce00090b508061eac19d9087016a1c1c4e18d8906261c9c0b08789055100ae000909d054a234404c8172801700243b580050056002c03940a180a62c7a005c0010f6626dc67a88ef0016041c60c8d072095002e3d989b719ea23bc670811b0016014c1ea8ad280e700ac039800107f60d4c06680a107f610143a6840f018612e415b81b911a102868349077001e47549c0407380020fec015831714e204bc8328f330a02087410c86171bb2223a015c7b3136e338467a8c5511de00ac08d8053019600041a982a500ee0d740078dab0e9a01ae293822080c7000430d82a526de154c88f402b80020d4c1ae800f06760fec280807300560634307861109f20b4409a83b504764f5a015c00106a60d7428083fb001e29c40978cdb0c2e13e42bd80f501b2063c7d080771bba0fdc147400f80024c24834400b93e626dc4da8c45196a2acc55d91d701a9)) (q (ReplayFast.packedGroup 6 0x1ecc4da8c25000a00d400380b70212021402b882f01d1002e001800b00e10076001800b003a062404383f9000a00d402d80eb0f6626d462280330002519c0208ce705cd0076044818900dd005e4178084802708ac53b889a8017001c00180b7000a016c009800b00ce519c074805f010a340c417400b800603fc0308089000a007c0748253000e019404580870ed601f405b87b5137a26d41ce8c89188a22cc7d98a37118e012c88240038006006c0054003800a002c00180170312016c34e81150eb6380c0c8908301ae11dc00e40178116002e02c800b000e009402a80170042012458a4055800a000c3d989b7196a015202ec03507fe0b1c4b38fe908823bc42ff4059800600943d989b7196a001402e8017000a015698c8000804b000c003800500b6519c012805500b21714033c00500b6519c34e800704e6380a02cc00b00061ae4003800507be54dc3d989b5188a3094052871300f22ac45919137105e1fac39f80aa80ab0014001869d00b603cc7014025800a009400140418d3a0014003805b00320004062819119e640e48498d3b14d2248a019c0930001009634e81128027001408f80248017002c0028003000e1a743a48157003e426496980810bfe03f404780328007000c009801b800a001c06a95ed01f9004e00980050006016c01a84631fd2006c0ce8241021900b61fc805b006a044c086964700cd009602d83f901de025c98380cd2c8e0432001c013000e001400f90990f6a26dc67a88ef1922001c84c87b519c200141ef8e9d02361c7400181ad137e3b5467689bd17a2014c3468ea3157614343cf401f806a0094b2380e0802703fc009800500ba005c0c44013800a03fc009805d0f6626d46228c25002e007c05140178f6626dc65a80170f95007e0028007006a025ca35805900f5004e0098eec8033117c16280ec8027001407f805d0026005e2d0800507be1ecc6298c43136e0b74016854300a9004e0028013000e0024a9b817f028a02b43da89b7136a26fc65a8c451daa006475b801680334e140208c90802700d402d801301ba030400c845d01520b44a358e71221a0e2c00f85530129042602d8a95006a042207fc00501c703cc07180ff01f9047e1fc8005022f016c07780ca822b016c34e875b08ae380a07ac5b301e902be06980af057a09c4120411380b60fe43d740678d4a0ab2000c067000104361cb800081030204000410984de0002082c35f0001040e1d0800081f303e400040ff82ee000207ec38d000103de9dc800081eb30fc00040f39c8a0002076ca9f0001039e883800081c7329400040e19bc6000206fd0650001036e784800081b341a400040d79fa6000206acca300010246048800081a704a400040d1a16a0002066c77f0001024e049800081970a9400040c9a7020002063c4b50001030e1088000818357fc00040bfa7ea000205ed531000102e6a2e8000816b504c00040b3a23e0002057ca710001000e0018a8281534d9c00040a1a13a000204fc67d0001027621c8000811f041400040838206000203fc0ff000101ee5bd800080eb0d4c000406d80060f72035c3990001016e1aa8000808b000c0764035884a000200ac4370001004e000823b06c1001e00080050026001c0228015010e4fd4058808f00fa018407b801101d626dc4da803519ea315462280e919b23ecc10382e51475011600084250312328c2318a9f2c8e0aac1cc849301fe07ec28340158002004c003800527ea03ac01a87b3136e26fc67a8cb51daa057c00b80450029005e001800507be284c59e87cb0b22314c8f38074802b000400280152632019a00ac8ef013e005400b40358002109422e849505560092003c0350026001a01ac001000a4fd402e8013006a01140c4405598aa32d40234045822a168400283df0f663cbc62189b71426134462a8cb5008e1c6c3e540358002004c00293f500ba1ecc4db8ce118aa011401a8c1500d9011600180130f6626dc67a8ce10b7e23bc1ac4041800645dc00283df168a0e441f88a36806b0004212804500cd005e6488e9d05ba00141ef871d09aa0152009c001000a4fd41ef801700260a8c01a808700c201ac1e5933d02d602140088d3b136a3114612856c806b000400282a327ea002a009c001000a4fd402e8013008201f43d989b7136a315401a4041800200149fa80130017002c3d94017800200149fa82a3002e01f43dd89b7136a31540588035832e00c60008005084a002404b803928d603a200bc001000a0a8c9fa87b9001726dc6708c550ed6002c00b8c15140d005e02080a08027000419d842508c6205424a400b8002001404b800916f6412468c400980020fec2128355013900160028013002e01e4004806501163cbc00540178002004c0048189000a005c0358d21021e04bc4a48084802f00c400b803480630004009800903121ecc4db8cb50f961f3c38880830822053c079826f07d200c2026c13b0001004e00980090312051c00b8013006b00240c48e530229004e0098009000a016c01a804d148a01eca90404d8012016c01a8013028601343d989bf00fe0b7c047407f8f6626fc76a89b5184a26dc65a8ecb1ca600240c48a1b15ee2c9c8eb87cb0f9e169c34392f722960b7469f405b8026001400b805b148a01fca90407b80f6001203fc005002601ee797805e80b7) (q (ReplayFast.packedGroup 5 0x1c7c02340178002000c00280bf0016059c0da80e303820f24129801703260066417891900a5005e00180050002038c0e080bf02ce00d402d85b300a60434413804b2719003e003800f0002140c0c380138002000c002815d1f1a004649e8052801f00042968503000e059400781c1002206d4141827d011a169c0b381930166040c0d38553034900460008003038214b4281816502ba1a440088167020e036c0c984110b4e1f3c4e689c7113a311448481d90fdd0046000800302ba1a4400887eb1d4e276c4ef8411107238fc76a80e10d8208947cc8c328023000400280030a5a05743a0874300221c7c38e80130fde27644ef8cb51daa042c3e74013800a000c525826903ea3a1a008c001000600143a1874102ba1a443e58ebf139a271c4ec883912124bec3f78bf503b2004c42c400f80060014000852d02ba001c281816504f6003c0da828304fa11346b085af0b5a276c4ec88df196a3afc98b91d7224e00fc51588e91042095c85583b100da0534122400f801e000400180050a06064c2d380531232367a007c07501961c9c03b81050676018c1ae800f0e9a149c3858c65014d001e000815d02ca001c00881871c3a00240c94011800e00b400383f9022d002e05f803508ba51ac2f0801e800f00040b285030a5a001c0da8283001600040018005030e11340ae8691047201a42fe84df2a6608141ce871f0b4a106c519884d1476219c7d989db13be24f476a85d3270a0112006c0010006057498b8001000600140ae91d7224e28aa005c001000e0a0c0da852d02ba140c0b2800b0382094c04681670056064c6b0827d13b6237c71f90c70be234ba005c003000a00040038283036a14b40ae850302ca09ec00581931ac2408413e89db13b216ac46f8cb5262e449c8eb8a2b10a220844768257153a431c08c806c80170004281815b009e0fe400580d1013e100c039896f0e9e10bc01482b7016a56340f1885e801700041fc81b50a5a0574065846f08021c9c0068121013205ec208896d18123f0a003c00102ca05740038187007a004400380750016037c007907701b2475406440118002001c0c3815d02ca00f403a835d001e002e3a6809a800f0004281816502020fe403a80cb08de001c01d8050800f00040ae80750d22018c06981930186089427784c518de0492002c001036d000e0728001800e006c00180070162002c3d989b5000a00640088035010e01f402d83df01d6033c02e800102a20254020803901f50046017800b8ed6000c0438007016201f40088037006226d2003c0030016007400380b7000a016c3d989b5184a019ca33801701d1002e0058003003a) (ReplayFast.packedGroup 4 0x2800100064afc0ae4005800a00040d940058002022c281800b030e004c0008003000a0624281800b030e08e40038193002237ea003c0010006001400581870312003c0da850302ba001c0e080090a5a0a0c2268149233e25b449c89c725aa465c00685a30b4a08ac410400781e2001a007c001000605740058187000e08e400780430e221f2c4e68839127a4092007c075000e03e4a3481a111a204e403f809d00d5002e04580010006001400581b50a06003c0b38017032600640008003002e064c00a8503000e1ae408e8026802f005c00a400b801600560008015038214b4281800f02ce057400d81b505060f2400f801d041a064a00fc003000a0f242268d6113b6276446f8cb50752379498b912723ae092c0888a2b109a29dc5458c1e803b067c003401b802a003c003801b04e606740c1401b800e01d405080bb0b661d4c27f8deb017a0244468838b0a5e136c38596470171005e07a8006801f022c0008003001e06d405f852d0106001c2818015018e35844ec8cb51d7e1f3c38884110e9236c4073401582ae001a007c0010106001c03a80db01a6008c05e8fa3002a4ed402680af28e203dc1de850303261394223810f14f9001e0458003000a0004003815d0a06059400783df00b600d400b8187019e24e44e387cb262e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460611 : (runProg 6 (evenMask 217) (s2460611,get4 s2460611 0) p2460611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  intro h32 h36 h44 h46 h47 h48 h52 h58 h59 h61 h64 h92 h96 h100 h114 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460611 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3259 u123 123) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3910,Z792,Z792⟩,Z1466,Z2200⟩,⟨⟨(R u7 Z294 7),Z3441,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z962,Z3994,Z962,Z962⟩,(R u96 Z1616 96),(R Z2433 u112 112)⟩,⟨⟨Z460,Z3606,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4080,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u100 100),(R u117 Z2739 117)⟩,⟨⟨Z596,Z3791,Z596,Z596⟩,(R Z1292 u58 58),Z2011,Z2889⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3934,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1502 u32 32),(R (R Z2270 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z998 u92 92),Z4014,(R Z998 u92 92),(R Z998 u92 92)⟩,(R u1 Z1644 1),(R u121 Z2529 121)⟩,⟨⟨Z496,Z3654,Z496,Z496⟩,⟨Z1170,Z4123,Z1170,Z1170⟩,(R (R Z1876 u5 5) u53 53),(R Z2776 u53 53)⟩,⟨⟨(R Z632 u69 69),Z3829,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1330,(R u57 Z2070 57),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3341,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z894 u114 114),Z3950,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1525,Z2313⟩,⟨⟨(R u1 Z385 1),Z3522,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,(R u65 Z1685 65),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z526,Z3713,Z526,Z526⟩,⟨(R u57 Z1220 57),(R Z4151 u114 114),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1921 6),Z2823⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1374 u123 123),(R u121 Z2107 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3401,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z924,Z3974,Z924,Z924⟩,(R u96 Z1563 96),(R Z2376 u112 112)⟩,⟨⟨Z427,Z3577,Z427,Z427⟩,⟨(R u70 Z1086 70),Z4057,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u114 114),(R Z2646 u123 123)⟩,⟨⟨Z554,Z3760,Z554,Z554⟩,(R u121 Z1260 121),(R u7 Z1968 7),(R u117 Z2846 117)⟩,⟨⟨(R u71 Z723 71),Z3886,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1429,Z2161,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3263 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z3918,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),Z2207⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3454,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z973 u52 52),Z3998,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1623 96),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z469,Z3620,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4086,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u36 Z1800 36),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z609,Z3813,Z609,Z609⟩,Z1301,(R u48 Z2019 48),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z847,Z3938,Z847,Z847⟩,(R u96 Z1510 96),Z2276⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1002 u92 92),Z4018,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u1 Z1653 1),Z2548⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,⟨(R Z1189 u32 32),Z4129,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u117 Z1884 117),(R u117 Z2783 117)⟩,⟨⟨(R u6 Z641 6),Z3835,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1344 u59 59),(R u57 Z2078 57),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z141,Z3372,Z141,Z141⟩,⟨Z898,Z3958,Z898,Z898⟩,Z1545,Z2324⟩,⟨⟨(R u65 Z399 65),Z3546,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),(R Z4041 u114 114),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u36 Z1696 36),(R Z2620 u59 59)⟩,⟨⟨Z530,Z3719,Z530,Z530⟩,⟨(R u57 Z1229 57),Z4156,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1940 70),(R u117 Z2833 117)⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,Z1383,Z2126,Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3417,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z931,Z3978,Z931,Z931⟩,(R u96 Z1567 96),(R Z2381 u112 112)⟩,⟨⟨Z437,Z3582,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4062,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u36 Z1749 36),Z2691⟩,⟨⟨Z564,Z3767,Z564,Z564⟩,Z1270,(R Z1979 u47 47),Z2857⟩,⟨⟨(R u71 Z730 71),Z3898,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,(R Z2167 u122 122),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3922,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u52 52),Z4004,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1633 96),(R u57 Z2490 57)⟩,⟨⟨Z477,Z3635,Z477,Z477⟩,⟨(R u71 Z1148 71),Z4113,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2753⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,(R (R Z1317 u92 92) u122 122),(R u48 (R u36 Z2028 36) 48),Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3325,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z858,Z3942,Z858,Z858⟩,Z1514,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨(R Z1025 u5 5),(R Z4025 u114 114),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z512,Z3670,Z512,Z512⟩,⟨Z1196,Z4134,Z1196,Z1196⟩,(R u117 Z1892 117),Z2794⟩,⟨⟨(R Z656 u46 46),Z3841,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1348 u59 59),Z2086,Z3052⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3378,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z905,Z3962,Z905,Z905⟩,Z1550,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3564,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1067 6),Z4046,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u36 Z1704 36),Z2627⟩,⟨⟨Z538,Z3733,Z538,Z538⟩,⟨(R u57 Z1235 57),Z4164,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1947 70),Z2837⟩,⟨⟨(R u7 Z697 7),Z3878,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R (R Z2142 u46 46) u58 58),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3427,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z939,Z3982,Z939,Z939⟩,Z1572,Z2422⟩,⟨⟨Z446,Z3591,Z446,Z446⟩,⟨(R u70 Z1102 70),Z4068,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1758,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z575,Z3778,Z575,Z575⟩,Z1275,(R u71 Z1994 71),Z2875⟩,⟨⟨(R u48 Z743 48),Z3902,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1453 u61 61),Z2185,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3303 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,Z2252⟩,⟨⟨(R u71 Z312 71),Z3479,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,Z4010,Z989,Z989⟩,(R u96 Z1637 96),(R u57 Z2503 57)⟩,⟨⟨Z484,Z3645,Z484,Z484⟩,⟨(R u71 Z1155 71),Z4119,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2767⟩,⟨⟨Z625,Z3825,Z625,Z625⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2062 u100 100) u112 112),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3333,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3946,Z872,Z872⟩,(R u96 Z1519 96),Z2306⟩,⟨⟨(R u1 Z377 1),Z3515,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1034 117),Z4030,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u65 Z1679 65),Z2594⟩,⟨⟨Z521,Z3707,Z521,Z521⟩,⟨(R u96 Z1204 96),Z4139,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1909 6),Z2812⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1370 u92 92) u123 123),(R u121 Z2100 121),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3385,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z916,Z3968,Z916,Z916⟩,(R Z1558 u32 32),Z2363⟩,⟨⟨Z417,Z3570,Z417,Z417⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1718,(R Z2641 u123 123)⟩,⟨⟨(R Z550 u44 44),Z3741,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1252 121),Z1952,Z2841⟩,⟨⟨(R u71 Z714 71),Z3882,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1398 u32 32),Z2150,Z3199⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3434,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z950,Z3986,Z950,Z950⟩,Z1578,(R Z2429 u112 112)⟩,⟨⟨Z453,Z3598,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4074,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1783,(R u117 Z2732 117)⟩,⟨⟨(R Z579 u92 92),Z3784,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1283,(R u71 Z2002 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u96 Z768 96),Z3906,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1459,(R (R Z2194 u44 44) u59 59),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3260 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3911,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,Z2201⟩,⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z3995,Z963,Z963⟩,(R u96 Z1617 96),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z463,Z3610,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4081,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1795 u100 100),(R u117 Z2742 117)⟩,⟨⟨Z599,Z3792,Z599,Z599⟩,(R Z1293 u58 58),(R u48 Z2013 48),Z2890⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3935,Z840,Z840⟩,(R Z1505 u32 32),(R (R Z2271 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3491,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z999 u92 92),Z4015,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u1 Z1647 1),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z498,Z3656,Z498,Z498⟩,⟨Z1176,(R Z4125 u114 114),Z1176,Z1176⟩,(R (R Z1877 u5 5) u53 53),(R Z2777 u53 53)⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1334,(R u57 Z2072 57),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z895 u114 114),Z3951,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1526,Z2317⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u117 Z1043 117),Z4037,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1687,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z527,Z3715,Z527,Z527⟩,⟨(R u57 Z1223 57),(R Z4152 u114 114),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2824⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1377,(R u121 Z2109 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3412,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z926,Z3975,Z926,Z926⟩,(R u96 Z1564 96),(R Z2377 u112 112)⟩,⟨⟨Z431,Z3578,Z431,Z431⟩,⟨(R u70 Z1089 70),Z4059,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1745 u100 100) u114 114),Z2678⟩,⟨⟨Z557,Z3761,Z557,Z557⟩,(R u121 Z1261 121),(R u7 Z1971 7),(R u117 Z2847 117)⟩,⟨⟨(R u71 Z726 71),Z3895,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R Z2164 u122 122),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z3919,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),Z2211⟩,⟨⟨(R u71 Z301 71),Z3458,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z974 u52 52),(R Z4001 u114 114),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1627 96),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨Z472,Z3623,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u36 Z1803 36),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z610,Z3816,Z610,Z610⟩,Z1303,(R u48 (R u36 Z2022 36) 48),Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3322,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z849,Z3939,Z849,Z849⟩,(R u96 Z1511 96),(R (R (R Z2297 u46 46) u47 47) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3503,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1003 u92 92),Z4021,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u1 Z1655 1),Z2551⟩,⟨⟨Z506,Z3663,Z506,Z506⟩,⟨Z1190,Z4130,Z1190,Z1190⟩,(R u117 Z1886 117),(R u117 Z2787 117)⟩,⟨⟨(R u6 Z644 6),Z3837,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1345 u59 59),(R u57 Z2080 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3373,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z900,Z3959,Z900,Z900⟩,Z1546,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3547,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z4042,Z1057,Z1057⟩,Z1698,Z2623⟩,⟨⟨Z532,Z3721,Z532,Z532⟩,⟨(R u57 Z1231 57),Z4157,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1941 70),(R u117 Z2834 117)⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1384,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3422,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z933,Z3979,Z933,Z933⟩,(R u96 Z1569 96),Z2419⟩,⟨⟨Z440,Z3585,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4063,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u36 Z1751 36),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨Z566,Z3769,Z566,Z566⟩,Z1271,(R u71 Z1988 71),Z2859⟩,⟨⟨(R u71 Z732 71),Z3899,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1445,(R Z2168 u122 122),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z3297 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),(R Z3925 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,Z4007,Z978,Z978⟩,(R u96 (R Z1634 u92 92) 96),(R u57 Z2496 57)⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨(R u71 Z1150 71),Z4114,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R u36 Z1821 36) u44 44),Z2764⟩,⟨⟨Z618,Z3821,Z618,Z618⟩,(R (R Z1318 u92 92) u122 122),Z2040,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z860,Z3943,Z860,Z860⟩,Z1516,(R (R Z2302 u47 47) u61 61)⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4026,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1670 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z513,Z3680,Z513,Z513⟩,⟨(R u96 Z1198 96),Z4136,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u117 Z1895 117),(R Z2805 u114 114)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1362,(R u121 Z2093 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3380,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z907,(R Z3965 u114 114),Z907,Z907⟩,Z1552,Z2360⟩,⟨⟨(R u65 Z409 65),Z3566,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),Z4047,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1705 36),Z2630⟩,⟨⟨Z539,Z3735,Z539,Z539⟩,⟨(R u121 Z1246 121),Z4165,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1949 70),Z2838⟩,⟨⟨(R u7 Z700 7),Z3879,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3428,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z942,Z3983,Z942,Z942⟩,Z1573,Z2424⟩,⟨⟨Z448,Z3593,Z448,Z448⟩,⟨(R u70 Z1103 70),(R Z4070 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,(R u117 Z2727 117)⟩,⟨⟨(R Z576 u92 92),Z3780,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1277,(R u71 Z1997 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3903,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1454 u61 61),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u96 Z3305 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3931,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,Z2253⟩,⟨⟨(R u71 Z313 71),Z3481,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z4011,Z990,Z990⟩,(R u96 (R Z1638 u92 92) 96),(R Z2511 u53 53)⟩,⟨⟨Z490,Z3647,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4120,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2768⟩,⟨⟨(R Z627 u69 69),Z3826,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,(R (R Z2063 u100 100) u112 112),Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3947,Z873,Z873⟩,(R u96 Z1520 96),Z2307⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4031,Z1035,Z1035⟩,(R u65 Z1681 65),Z2606⟩,⟨⟨Z522,Z3708,Z522,Z522⟩,⟨(R u96 Z1207 96),(R Z4147 u114 114),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1912 6),Z2813⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1371 u92 92) u123 123),(R u121 Z2102 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3386,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z919,Z3971,Z919,Z919⟩,(R Z1559 u32 32),Z2365⟩,⟨⟨Z421,Z3572,Z421,Z421⟩,⟨(R u6 Z1076 6),Z4053,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,(R Z2642 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3756,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1255 121),Z1958,(R u117 Z2843 117)⟩,⟨⟨(R u71 Z717 71),Z3883,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1400 u32 32),Z2154,Z3200⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3436,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,Z3987,Z951,Z951⟩,Z1579,(R Z2430 u112 112)⟩,⟨⟨Z454,Z3599,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4075,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,(R u117 Z2733 117)⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,Z1286,(R u71 Z2003 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u96 Z771 96),Z3907,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1460,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3261 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z798 1),Z3912,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,Z2203⟩,⟨⟨(R u7 Z296 7),Z3445,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z965,Z3996,Z965,Z965⟩,(R u96 Z1621 96),(R u48 (R (R (R Z2457 u44 44) u46 46) u47 47) 48)⟩,⟨⟨Z466,Z3611,Z466,Z466⟩,⟨(R u7 Z1129 7),(R Z4083 u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1796 u100 100),(R u117 Z2745 117)⟩,⟨⟨(R Z601 u5 5),Z3810,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1294 u58 58),(R u48 (R u36 Z2016 36) 48),Z2891⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z845,Z3936,Z845,Z845⟩,(R u96 Z1508 96),(R (R Z2274 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3498,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,Z4016,Z1000,Z1000⟩,(R u1 Z1649 1),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z500,Z3658,Z500,Z500⟩,⟨(R Z1184 u32 32),Z4126,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1879,(R u117 Z2781 117)⟩,⟨⟨(R u6 Z635 6),Z3831,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1336,(R u57 Z2074 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3352,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z896 u114 114),Z3952,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1532,Z2320⟩,⟨⟨Z391,Z3531,Z391,Z391⟩,⟨(R u117 Z1045 117),Z4038,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1693,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z528,Z3716,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4154,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),(R Z2829 u53 53)⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1378,Z2112,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3413,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3976,Z928,Z928⟩,(R u96 Z1565 96),(R Z2378 u112 112)⟩,⟨⟨Z433,Z3579,Z433,Z433⟩,⟨(R u70 Z1091 70),Z4060,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2680⟩,⟨⟨Z560,Z3762,Z560,Z560⟩,Z1263,(R u7 Z1974 7),Z2849⟩,⟨⟨(R u71 Z727 71),Z3896,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,Z2165,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3920,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1479 u125 125),Z2214⟩,⟨⟨(R u71 Z302 71),Z3463,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u52 52),(R Z4002 u114 114),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1628 96),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨Z473,Z3627,Z473,Z473⟩,⟨(R u71 Z1144 71),Z4088,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u36 Z1806 36),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z612,Z3817,Z612,Z612⟩,Z1312,(R u36 Z2023 36),Z2898⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z854,Z3940,Z854,Z854⟩,Z1512,(R (R (R Z2299 u46 46) u47 47) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z4022,Z1004,Z1004⟩,(R u1 Z1656 1),Z2560⟩,⟨⟨Z507,Z3665,Z507,Z507⟩,⟨(R u96 Z1191 96),Z4131,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1889,(R u117 Z2788 117)⟩,⟨⟨(R u6 Z647 6),Z3839,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1346 u59 59),(R u57 Z2081 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z162,Z3375,Z162,Z162⟩,⟨Z902,Z3960,Z902,Z902⟩,Z1547,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3550,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1060 6),Z4044,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2624⟩,⟨⟨Z533,Z3722,Z533,Z533⟩,⟨(R u57 Z1232 57),Z4162,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1944 70),(R u117 Z2835 117)⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3424,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z935,Z3980,Z935,Z935⟩,(R u96 Z1570 96),Z2420⟩,⟨⟨Z442,Z3586,Z442,Z442⟩,⟨(R u70 Z1099 70),Z4066,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u36 Z1752 36),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z568,Z3775,Z568,Z568⟩,Z1272,(R u71 Z1991 71),Z2862⟩,⟨⟨Z735,Z3900,Z735,Z735⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z3299 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),(R Z3926 u114 114),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z310 71),Z3473,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z4008,Z981,Z981⟩,(R u96 (R Z1635 u92 92) 96),(R u57 Z2497 57)⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R u71 Z1152 71),(R Z4116 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R u36 Z1822 36) u52 52),Z2765⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,(R (R Z1319 u92 92) u122 122),(R (R Z2059 u100 100) u112 112),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z863,Z3944,Z863,Z863⟩,Z1517,Z2303⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4028,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u65 Z1673 65),(R Z2566 u58 58)⟩,⟨⟨Z516,Z3697,Z516,Z516⟩,⟨(R u96 Z1200 96),Z4137,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1900 u69 69),Z2806⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1365,(R u121 Z2096 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3382,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z911,(R Z3966 u114 114),Z911,Z911⟩,Z1553,Z2361⟩,⟨⟨(R u65 Z411 65),Z3568,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4048,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u36 Z1707 36),Z2632⟩,⟨⟨Z544,Z3737,Z544,Z544⟩,⟨(R u121 Z1249 121),Z4166,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1950 70),Z2839⟩,⟨⟨(R u7 Z703 7),Z3880,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,Z2144,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3432,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z945,Z3984,Z945,Z945⟩,Z1575,Z2425⟩,⟨⟨Z450,Z3595,Z450,Z450⟩,⟨Z1105,Z4071,Z1105,Z1105⟩,Z1763,(R u117 Z2729 117)⟩,⟨⟨(R Z577 u92 92),Z3782,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1280,(R u71 Z1999 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3904,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1456,(R (R Z2192 u44 44) u47 47),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3308 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3932,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2259⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3483,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z993,Z4012,Z993,Z993⟩,(R u96 (R Z1639 u92 92) 96),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z493,Z3652,Z493,Z493⟩,⟨Z1158,Z4121,Z1158,Z1158⟩,Z1852,Z2770⟩,⟨⟨(R Z628 u69 69),Z3827,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1327,Z2064,Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3337,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z876,Z3948,Z876,Z876⟩,(R u96 Z1522 96),Z2309⟩,⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u117 Z1037 117),Z4032,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u65 Z1682 65),Z2610⟩,⟨⟨Z524,Z3710,Z524,Z524⟩,⟨Z1212,(R Z4149 u114 114),Z1212,Z1212⟩,(R u6 Z1915 6),Z2814⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1372 u92 92) u123 123),(R u121 Z2104 121),Z3095⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3388,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z921,Z3972,Z921,Z921⟩,(R u96 Z1561 96),Z2372⟩,⟨⟨Z424,Z3574,Z424,Z424⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1742 u100 100) u114 114),Z2643⟩,⟨⟨(R Z552 u44 44),Z3758,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1257 121),(R u7 Z1962 7),(R u117 Z2844 117)⟩,⟨⟨(R u71 Z720 71),Z3884,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1401 u32 32),Z2156,Z3204⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3437,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z952,Z3988,Z952,Z952⟩,Z1586,(R Z2431 u112 112)⟩,⟨⟨Z457,Z3602,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4076,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,(R u117 Z2736 117)⟩,⟨⟨Z584,Z3787,Z584,Z584⟩,Z1290,(R u71 Z2004 71),Z2886⟩,⟨⟨(R u96 Z777 96),Z3908,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1462,(R (R Z2196 u47 47) u59 59),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3262 u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z800 1),Z3917,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1476 u125 125),Z2205⟩,⟨⟨(R u7 Z297 7),Z3446,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z972,Z3997,Z972,Z972⟩,(R u96 Z1622 96),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z468,Z3613,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1797 u100 100),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3811,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1295 u58 58),(R u36 Z2017 36),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z846,Z3937,Z846,Z846⟩,(R u96 Z1509 96),(R (R Z2275 u100 100) u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1001 u92 92),Z4017,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u1 Z1650 1),Z2547⟩,⟨⟨Z503,Z3660,Z503,Z503⟩,⟨(R Z1187 u32 32),Z4128,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u117 Z1881 117),(R u117 Z2782 117)⟩,⟨⟨(R u6 Z638 6),Z3833,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3353,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z897 u114 114),Z3957,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3545,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1048 117),Z4039,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u36 Z1695 36),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z529,Z3718,Z529,Z529⟩,⟨(R u57 Z1226 57),Z4155,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),(R Z2830 u53 53)⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,Z1379,Z2117,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3415,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z929,Z3977,Z929,Z929⟩,(R u96 Z1566 96),(R Z2379 u112 112)⟩,⟨⟨Z434,Z3581,Z434,Z434⟩,⟨(R u70 Z1093 70),Z4061,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u36 Z1748 36),Z2682⟩,⟨⟨Z562,Z3763,Z562,Z562⟩,Z1269,(R u7 Z1977 7),Z2850⟩,⟨⟨(R u71 Z729 71),Z3897,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1436,(R Z2166 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z3294 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3921,Z814,Z814⟩,(R Z1480 u125 125),(R Z2217 u123 123)⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u52 52),Z4003,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1629 96),Z2488⟩,⟨⟨Z474,Z3632,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4089,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u36 Z1812 36),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z613,Z3818,Z613,Z613⟩,(R Z1316 u92 92),(R u48 Z2025 48),Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,Z3941,Z856,Z856⟩,Z1513,(R (R (R Z2300 u46 46) u47 47) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1009,Z4023,Z1009,Z1009⟩,(R u1 Z1659 1),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z510,Z3666,Z510,Z510⟩,⟨(R u96 Z1194 96),(R Z4133 u114 114),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u117 Z1890 117),Z2793⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1347 u59 59),(R u57 Z2083 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3376,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z903,Z3961,Z903,Z903⟩,Z1549,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3563,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4045,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,Z2626⟩,⟨⟨Z535,Z3724,Z535,Z535⟩,⟨(R u57 Z1234 57),Z4163,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1946 70),(R u117 Z2836 117)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3425,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z937,Z3981,Z937,Z937⟩,Z1571,Z2421⟩,⟨⟨Z443,Z3589,Z443,Z443⟩,⟨(R u70 Z1100 70),Z4067,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u36 Z1754 36),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R Z574 u92 92),Z3776,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1274,(R u71 Z1993 71),Z2863⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,(R Z1451 u61 61),Z2170,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3301,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3927,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z311 71),Z3477,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z4009,Z984,Z984⟩,(R u96 (R Z1636 u92 92) 96),(R u57 Z2502 57)⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u71 Z1153 71),Z4117,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),Z2766⟩,⟨⟨Z622,Z3824,Z622,Z622⟩,(R Z1320 u122 122),(R Z2060 u100 100),Z2907⟩⟩,⟨⟨⟨Z88,Z3331,Z88,Z88⟩,⟨Z866,Z3945,Z866,Z866⟩,(R u96 Z1518 96),Z2304⟩,⟨⟨(R u1 Z376 1),Z3514,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,(R u65 Z1676 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z519,Z3703,Z519,Z519⟩,⟨Z1202,Z4138,Z1202,Z1202⟩,Z1905,Z2811⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1369 u92 92),(R u121 Z2098 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3384,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z913,Z3967,Z913,Z913⟩,(R Z1555 u32 32),Z2362⟩,⟨⟨(R u65 Z412 65),Z3569,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4049,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,Z2639⟩,⟨⟨(R Z549 u44 44),Z3739,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1251 121),Z4167,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1951 70),Z2840⟩,⟨⟨(R Z709 u47 47),Z3881,(R Z709 u47 47),(R Z709 u47 47)⟩,(R Z1396 u32 32),Z2147,Z3198⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3433,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z947,Z3985,Z947,Z947⟩,Z1576,Z2427⟩,⟨⟨Z451,Z3596,Z451,Z451⟩,⟨Z1110,Z4073,Z1110,Z1110⟩,Z1772,(R u117 Z2730 117)⟩,⟨⟨(R Z578 u92 92),Z3783,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1281,(R u71 Z2000 71),(R Z2882 u52 52)⟩,⟨⟨(R Z760 u32 32),Z3905,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1457,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3311 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3933,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2265⟩,⟨⟨Z315,Z3486,Z315,Z315⟩,⟨Z996,Z4013,Z996,Z996⟩,Z1640,(R u121 Z2528 121)⟩,⟨⟨Z495,Z3653,Z495,Z495⟩,⟨Z1163,Z4122,Z1163,Z1163⟩,(R (R Z1875 u5 5) u53 53),Z2771⟩,⟨⟨(R Z630 u69 69),Z3828,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1328,(R u57 Z2067 57),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3339,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3949,Z882,Z882⟩,(R u96 Z1523 96),Z2311⟩,⟨⟨(R u1 Z383 1),Z3521,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1039 117),Z4033,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u65 Z1684 65),Z2613⟩,⟨⟨Z525,Z3712,Z525,Z525⟩,⟨Z1216,(R Z4150 u114 114),Z1216,Z1216⟩,(R u6 Z1918 6),Z2815⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1373 u92 92) u123 123),(R u121 Z2106 121),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3390,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z922,Z3973,Z922,Z922⟩,(R u96 Z1562 96),Z2374⟩,⟨⟨Z425,Z3575,Z425,Z425⟩,⟨Z1079,(R Z4056 u114 114),Z1079,Z1079⟩,(R (R Z1743 u100 100) u114 114),(R Z2644 u123 123)⟩,⟨⟨(R Z553 u44 44),Z3759,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1258 121),(R u7 Z1965 7),(R u117 Z2845 117)⟩,⟨⟨(R u71 Z721 71),Z3885,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2158,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3439,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z953,Z3993,Z953,Z953⟩,(R u96 Z1615 96),(R Z2432 u112 112)⟩,⟨⟨Z459,Z3603,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4079,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,(R u117 Z2738 117)⟩,⟨⟨Z590,Z3789,Z590,Z590⟩,(R Z1291 u58 58),Z2005,Z2887⟩,⟨⟨(R Z787 u112 112),Z3909,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1465,Z2198,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460611 ok2460611)
