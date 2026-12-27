import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473729) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 17046683720) (lf 99517413531813) (lf 99517413531813)) (lf 3825606689) (lf 1876069)) (node (node (lf 1695889) (lf 3457383) (lf 1695889) (lf 1695889)) (lf 3288703019) (lf 1477224663142154308) (lf 139104127639781)) (node (node (lf 118208171532435) (lf 14362386518) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674337476628) (lf 5436448841) (lf 208915598770236)) (node (node (lf 8117414157133615939732) (lf 15435874321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325083) (lf 122610379350219) (lf 3178773))) (node (node (node (lf 73733) (lf 3408201) (lf 73733) (lf 73733)) (node (lf 6912532515) (lf 125358956118106) (lf 6912532515) (lf 6912532515)) (lf 97322144410151951708749891) (lf 129757741613220)) (node (node (lf 1712273) (lf 3391859) (lf 1712273) (lf 1712273)) (lf 12684992677) (lf 120410416439491) (lf 8523735119)) (node (node (lf 119307280507029) (lf 1105937) (lf 119307280507029) (lf 119307280507029)) (lf 170428463513638) (lf 46734814781461) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 119856968712216) (lf 10671579287) (lf 10671579287)) (lf 8389107765) (lf 1135028616763703500) (lf 3195163))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 10920724715757726105608) (lf 16913350780) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926681079912863791333380) (lf 130857454854342)) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 14832738507) (lf 1144045712428351662)) (node (node (lf 50031738740763) (lf 14630469639) (lf 50031738740763) (lf 50031738740763)) (lf 3825639465) (lf 52232641470487) (lf 3195139)) (node (node (lf 88521290481808) (lf 136350717116456) (lf 88521290481808) (lf 88521290481808)) (lf 1564735) (lf 69825364451415) (lf 3408169))) (node (node (node (lf 1679505) (lf 3408225) (lf 1679505) (lf 1679505)) (lf 8560118009301034107016) (lf 47834057990211) (lf 130307900137643)) (node (node (lf 117110136348821) (lf 1187845) (lf 117110136348821) (lf 117110136348821)) (lf 401453) (lf 6375989319) (lf 25233924152)) (node (node (lf 2214830107) (lf 11274616849) (lf 2214830107) (lf 2214830107)) (lf 136351858458776) (lf 122060220711062) (lf 3227913)) (node (node (lf 1351717) (lf 117660227125306) (lf 1351717) (lf 1351717)) (lf 8523341855) (lf 1144036915530088606) (lf 3522869)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441185969645944864) (lf 59930162274341)) (node (node (lf 1433759) (lf 3342701) (lf 1433759) (lf 1433759)) (lf 4094042157) (lf 1477224663142154248) (lf 139104127639725)) (node (node (lf 963857191810515078) (lf 15301910628) (lf 963857191810515078) (lf 963857191810515078)) (lf 12685090997) (lf 14027423888) (lf 139104127525053)) (node (node (lf 4228128799) (lf 16643981329) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 122060556427466) (lf 3326229))) (node (node (node (lf 1122437) (lf 3539273) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 138553095848026) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 61029808365607)) (node (node (lf 5570207763) (lf 3539315) (lf 5570207763) (lf 5570207763)) (lf 1433647) (lf 981897982156300482) (lf 13503584176538181550126)) (node (node (lf 119307280490633) (lf 11274616839) (lf 119307280490633) (lf 119307280490633)) (lf 170428463366166) (lf 1531270608053633044) (lf 140203773386943)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 1135028616360984732) (lf 3391779))) (node (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (lf 125908377247941) (lf 130857387475110)) (node (node (lf 29139004497941) (lf 3506557) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 14832738501) (lf 7315529777)) (node (node (lf 102815008792731) (lf 15435874311) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 12617996332616565440534) (lf 3285391)) (node (node (lf 2885984291) (lf 12080185396) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 69825364418639) (lf 3522857))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (lf 1342104577880981547) (lf 98531217785703672605851654) (lf 1071986469458493610)) (node (node (lf 7822230220957683957892) (lf 10201636888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318457376912) (lf 13893198023) (lf 141303956054201)) (node (node (lf 4093911069) (lf 12482723857) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 136903762026649) (lf 3178765)) (node (node (lf 55528894275619) (lf 15704997946) (lf 55528894275619) (lf 55528894275619)) (lf 139650796044462) (lf 23623090256) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 13134568224772871192612)) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 50033081294923) (lf 1135037413930598572)) (node (node (lf 18143619768329) (lf 1917061) (lf 18143619768329) (lf 18143619768329)) (lf 12685058197) (lf 5704933395) (lf 139104060407996)) (node (node (lf 6375596059) (lf 17046683665) (lf 6375596059) (lf 6375596059)) (lf 8389107771) (lf 122060489179290) (lf 3277079))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 136354743648356) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412128323) (lf 1612349146651181094)) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 5436448843) (lf 140203773485263)) (node (node (lf 7969714099905612644488) (lf 12482723847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825639449) (lf 119311307415701) (lf 1153061708313116862)) (node (node (lf 2214846489) (lf 102265856147496) (lf 2214846489) (lf 2214846489)) (lf 139100906021021) (lf 8523604059) (lf 3227941))) (node (node (node (lf 237585) (lf 3539287) (lf 237585) (lf 237585)) (lf 128105521160357) (lf 8412670172895966150788) (lf 136904835899561)) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452263) (lf 1695823) (lf 202317522141232)) (node (node (lf 120407194820755) (lf 16643981319) (lf 120407194820755) (lf 120407194820755)) (lf 8120639513) (lf 12617996332616565440534) (lf 3416479)) (node (node (lf 6644129827) (lf 125356405981236) (lf 6644129827) (lf 6644129827)) (lf 8523341871) (lf 140202699612375) (lf 3260715))) (node (node (node (lf 253969) (lf 3391845) (lf 253969) (lf 253969)) (lf 129205167038635) (lf 127008023044291) (lf 8389501029)) (node (node (lf 2080579607) (lf 12080685108) (lf 2080579607) (lf 2080579607)) (lf 1482899) (lf 16040714439) (lf 140754200232120)) (node (node (lf 12684861595) (lf 14227767313) (lf 12684861595) (lf 12684861595)) (lf 1414164371814563866) (lf 136354006204568) (lf 3293453)) (node (node (lf 55528894341157) (lf 14227767368) (lf 55528894341157) (lf 55528894341157)) (lf 4228358201) (lf 193520355377184) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 15705227350) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 128108474179749)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (lf 15906218155) (lf 113813212455107) (lf 1957999)) (node (node (lf 10330428896601853558792) (lf 16912523388) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163456660) (lf 6107586627) (lf 210015244632158)) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 139103053766861) (lf 3473689))) (node (node (node (lf 581639) (lf 3342675) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 136354877866086) (lf 26940786647049) (lf 26940786647049)) (lf 55530505183301) (lf 131407277777095)) (node (node (lf 1237139) (lf 3539321) (lf 1237139) (lf 1237139)) (lf 4228243495) (lf 7315529805) (lf 1144045712696983758)) (node (node (lf 7969822190145161560200) (lf 14227767303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 991289) (lf 118761551593620) (lf 17249059064)) (node (node (lf 2214830105) (lf 119858042454056) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913260) (lf 6376054815) (lf 3227943))) (node (node (node (lf 630829) (lf 3490139) (lf 630829) (lf 630829)) (lf 8560118009301034123428) (lf 56629748359235) (lf 136355080093864)) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (lf 3288719401) (lf 7449747535) (lf 2039929)) (node (node (lf 981871590655615122) (lf 17046683655) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 122060287959238) (lf 3547567)) (node (node (lf 1351843) (lf 138550545711156) (lf 1351843) (lf 1351843)) (lf 8523341883) (lf 140202699579599) (lf 3391797))) (node (node (node (lf 647199) (lf 3539301) (lf 647199) (lf 647199)) (lf 837765199746654370) (lf 1035945575395639430) (lf 8389500973)) (node (node (lf 5838725143) (lf 1089608) (lf 5838725143) (lf 5838725143)) (lf 1482805) (lf 5436465225) (lf 25502392428)) (node (node (lf 14832378013) (lf 14630469649) (lf 14832378013) (lf 14832378013)) (lf 12685107371) (lf 1558297154224275482) (lf 3244303)) (node (node (lf 99517145063587) (lf 15435874376) (lf 99517145063587) (lf 99517145063587)) (lf 4228325409) (lf 6778806307) (lf 3350935))))) (node (node (node (node (node (lf 286739) (lf 3506497) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 117661971955796) (lf 125905692598437) (lf 125905692598437)) (lf 11806195463340117327904) (lf 59930162520133)) (node (node (lf 1302663) (lf 3506535) (lf 1302663) (lf 1302663)) (lf 3020251173) (lf 12101424440460528091144) (lf 130307900350669)) (node (node (lf 711652314142883974) (lf 14630469637) (lf 711652314142883974) (lf 711652314142883974)) (lf 1387139475112755220) (lf 663629) (lf 141304224653533)) (node (node (lf 1302559) (lf 15436226662) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 122610379350171) (lf 3195157))) (node (node (node (lf 172037) (lf 3424585) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 126458467762266) (lf 6912598055) (lf 6912598055)) (lf 13356277955) (lf 1062977070777794724)) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 129206509461699) (lf 8523735087)) (node (node (lf 119307280507017) (lf 1187975) (lf 119307280507017) (lf 119307280507017)) (lf 170428463513622) (lf 186922681647172) (lf 141304358887647)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 8389107757) (lf 995415378645057692) (lf 3244315))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 17047568510) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 117111747289283) (lf 130857454854310)) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 15906480331) (lf 7449976913)) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (lf 3825639449) (lf 47834326425623) (lf 3219847)) (node (node (lf 88521156264080) (lf 138549740404776) (lf 88521156264080) (lf 88521156264080)) (lf 516155) (lf 52232909938719) (lf 3424553))) (node (node (node (lf 1286277) (lf 3440993) (lf 1286277) (lf 1286277)) (lf 1400875) (lf 56630687883331) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 1089553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 401449) (lf 7449731143) (lf 25233924152)) (node (node (lf 1946378261) (lf 11275477032) (lf 1946378261) (lf 1946378261)) (lf 136351858360472) (lf 136903762043093) (lf 3260681)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866543) (lf 1144036915530023070) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3424579) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 15705210964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441185969377509408) (lf 1603340847750594628)) (node (node (lf 1695903) (lf 3211631) (lf 1695903) (lf 1695903)) (lf 7315267629) (lf 1477224663142137864) (lf 139104127590605)) (node (node (lf 1253401) (lf 15435874309) (lf 1253401) (lf 1253401)) (lf 12416622757) (lf 5839167571) (lf 140754468831452)) (node (node (lf 6375612447) (lf 16644186232) (lf 6375612447) (lf 6375612447)) (lf 4094124085) (lf 122060556427418) (lf 3162391))) (node (node (node (lf 1220741) (lf 3162443) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 139652607492186) (lf 127005338427555) (lf 127005338427555)) (lf 1613893) (lf 56631493189671)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 1053955576194228418) (lf 140203773485287)) (node (node (lf 119309428007061) (lf 11275395112) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 186922681532436) (lf 140754603065566)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 95509714816837451367415836) (lf 1826911) (lf 3522851))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402149) (lf 954875284410613892) (lf 136904835916005)) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 15906480325) (lf 202317522370640)) (node (node (lf 120407194837147) (lf 15436144742) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 1540282755446358038) (lf 3293443)) (node (node (lf 6644080675) (lf 116560312827956) (lf 6644080675) (lf 6644080675)) (lf 516143) (lf 69825364418591) (lf 3162411))) (node (node (node (lf 1679517) (lf 3539297) (lf 1679517) (lf 1679517)) (lf 102816082665643) (lf 98531217821735768159698950) (lf 129758144315562)) (node (node (lf 7822230220957885309060) (lf 11274616837) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 97318323159184) (lf 14966972619) (lf 136904835801273)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 1414164371881812010) (lf 136354006221012) (lf 3195149)) (node (node (lf 29140078370853) (lf 136351925076026) (lf 29140078370853) (lf 29140078370853)) (lf 139650796044446) (lf 193520355377184) (lf 3506487)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 119861129461846) (lf 2751782947) (lf 2751782947)) (lf 5033730115) (lf 1603340847750348836)) (node (node (lf 139273) (lf 3408241) (lf 139273) (lf 139273)) (lf 11879686315) (lf 50032947060803) (lf 1067481769849749676)) (node (node (lf 31338296188951) (lf 16643981317) (lf 31338296188951) (lf 31338296188951)) (lf 12148056213) (lf 6107619411) (lf 1153060608667254972)) (node (node (lf 4228112407) (lf 17046839422) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 121510733455565) (lf 3375385))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 1612345298024710182)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 5167996997) (lf 140203773485231)) (node (node (lf 7969822190145161576596) (lf 12483354682) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8120639541) (lf 121510330671253) (lf 140203706269886)) (node (node (lf 2214846489) (lf 11274879016) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 6376087583) (lf 3309861))) (node (node (node (lf 368657) (lf 3359067) (lf 368657) (lf 368657)) (lf 128104447385737) (lf 1026937276964839556) (lf 136355080093924)) (node (node (lf 83418980732527781374738436) (lf 3441023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 5436465227) (lf 202317387923504)) (node (node (lf 120409073901723) (lf 16644104312) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 122610110881991) (lf 3449251)) (node (node (lf 10699552938607316860963) (lf 126455917625396) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 8523341855) (lf 122610245099679) (lf 3309867))) (node (node (node (lf 385041) (lf 3424613) (lf 385041) (lf 385041)) (lf 129204361715875) (lf 127008023109831) (lf 7315693645)) (node (node (lf 5838675991) (lf 12482723845) (lf 5838675991) (lf 5838675991)) (lf 1532067) (lf 16040845519) (lf 136904768684216)) (node (node (lf 14832345243) (lf 14228267092) (lf 14832345243) (lf 14832345243)) (lf 12819341499) (lf 1794139) (lf 3326221)) (node (node (lf 88253503491431971867082756) (lf 14362001480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228358193) (lf 23622975520) (lf 3440955)))) (node (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 136353804124246) (lf 6912548903) (lf 6912548903)) (lf 5570617411) (lf 129757943210180)) (node (node (lf 1187977) (lf 3506545) (lf 1187977) (lf 1187977)) (lf 11879686309) (lf 120410282221763) (lf 8523735143)) (node (node (lf 10330428900450345598984) (lf 17046683653) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825524759) (lf 6107586579) (lf 210015244632126)) (node (node (lf 10805829783) (lf 10201137176) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 139103053766813) (lf 3490073))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 138553901154406) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 131407277777063)) (node (node (lf 1269907) (lf 3187075) (lf 1269907) (lf 1269907)) (lf 7449468967) (lf 7315497029) (lf 1144045712696983726)) (node (node (lf 1269787) (lf 14228185172) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 120960574849172) (lf 17249042680)) (node (node (lf 270365) (lf 125355600674856) (lf 270365) (lf 270365)) (lf 1135011022429913244) (lf 8523604047) (lf 3260711))) (node (node (node (lf 9887797121271134814212) (lf 3318163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560081976655523119240) (lf 47834058006599) (lf 136355080077480)) (node (node (lf 99516339658901) (lf 1105925) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 5302214727) (lf 3080313)) (node (node (lf 981886983818403986) (lf 17046757502) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614182553) (lf 122060287959190) (lf 3383707)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 140202699579551) (lf 3424565))) (node (node (node (lf 9961593105864873607174) (lf 3359079) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 1035945575865442438) (lf 68726792429645)) (node (node (lf 84023517438318590189256710) (lf 14227767301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339638464533) (lf 5436465225) (lf 208915598770236)) (node (node (lf 12684861589) (lf 14630920282) (lf 12684861589) (lf 12684861589)) (lf 12685107355) (lf 1558297154224209946) (lf 3260687)) (node (node (lf 125905424130211) (lf 1917000) (lf 125905424130211) (lf 125905424130211)) (lf 4228259873) (lf 6913024067) (lf 3375425))))) (node (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 119860995244116) (lf 125906229469349) (lf 125906229469349)) (lf 1441185969646010416) (lf 59930162520101)) (node (node (lf 1433735) (lf 3539303) (lf 1433735) (lf 1433735)) (lf 4094009387) (lf 12101424440460528091144) (lf 130307900350637)) (node (node (lf 963853893275631750) (lf 14630821978) (lf 963853893275631750) (lf 963853893275631750)) (lf 1387141674136010772) (lf 663625) (lf 141304224653501)) (node (node (lf 2214846491) (lf 1916945) (lf 2214846491) (lf 2214846491)) (lf 12550758555) (lf 121510733373595) (lf 3227925))) (node (node (node (lf 303109) (lf 3457353) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 15705260122) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 1892455)) (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (lf 15906349229) (lf 129207314800843) (lf 69826438291535)) (node (node (lf 119309428007063) (lf 10200743943) (lf 119309428007063) (lf 119309428007063)) (lf 170428060712982) (lf 186922681647124) (lf 141304358887615)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 8389107741) (lf 1135028616763703452) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 138555109113976) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125907840311491) (lf 127558852591782)) (node (node (lf 46731190509587) (lf 3441021) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 14027432133) (lf 7449976881)) (node (node (lf 10404224882845128286226) (lf 15301640199) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639541) (lf 52232641372183) (lf 3227907)) (node (node (lf 1335331) (lf 139649252048936) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 69825364451407) (lf 3457321))) (node (node (node (lf 1417349) (lf 3473761) (lf 1417349) (lf 1417349)) (lf 32438747504683) (lf 56630687948871) (lf 130857723322570)) (node (node (lf 7822122132367603810436) (lf 1187973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318524526761) (lf 7449862223) (lf 141303956185305)) (node (node (lf 4093878299) (lf 12080021521) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 119311441764505) (lf 3293449)) (node (node (lf 55528088969251) (lf 125356808634426) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 1144036915261587614) (lf 3408183)))) (node (node (node (node (lf 1335429) (lf 3490115) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 136353669906516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1441184869865881632) (lf 1603340847750594596)) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 4094009381) (lf 1663051) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 15436128358) (lf 18143619768341) (lf 18143619768341)) (lf 12416622741) (lf 6107603027) (lf 140754468831420)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 999920078253801626) (lf 3211543))) (node (node (node (lf 1351813) (lf 3195211) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 126459138850916) (lf 783718705347707014) (lf 783718705347707014)) (lf 46734143692867) (lf 61029808136231)) (node (node (lf 5570224147) (lf 3375481) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 1053962173398221003) (lf 131407411994831)) (node (node (lf 119307817394313) (lf 12080021511) (lf 119307817394313) (lf 119307817394313)) (lf 466997) (lf 121510599237829) (lf 140754603065534)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 6376087639) (lf 3178789))) (node (node (node (lf 684626317392527492) (lf 3473751) (lf 684626317392527492) (lf 684626317392527492)) (lf 128105521160359) (lf 1026932878448541828) (lf 128108608659625)) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 15906611405) (lf 202317522370608)) (node (node (lf 120407060603027) (lf 1916935) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 1540278906820018198) (lf 3326211)) (node (node (lf 2886000675) (lf 117659824472116) (lf 2886000675) (lf 2886000675)) (lf 516127) (lf 105785658223678075989245982) (lf 3195179))) (node (node (node (lf 1679533) (lf 3309923) (lf 1679533) (lf 1679533)) (lf 129204361732267) (lf 118211393151171) (lf 130857655943338)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 1532085) (lf 16040714443) (lf 140754200363224)) (node (node (lf 10805813403) (lf 589841) (lf 10805813403) (lf 10805813403)) (lf 1414164371881811994) (lf 119311374647448) (lf 3244301)) (node (node (lf 55528357437477) (lf 138550948364346) (lf 55528357437477) (lf 55528357437477)) (lf 139650795946142) (lf 23623090208) (lf 3522871)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 125358687682646) (lf 56627600613411) (lf 56627600613411)) (lf 5570601027) (lf 130307766132933)) (node (node (lf 270353) (lf 3441009) (lf 270353) (lf 270353)) (lf 11611234469) (lf 1486230763086635074) (lf 1135037413930401964)) (node (node (lf 18143619751945) (lf 16644087928) (lf 18143619751945) (lf 18143619751945)) (lf 101716973625493) (lf 5839151171) (lf 2089087)) (node (node (lf 6375596055) (lf 92369177608216) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 139103053766869) (lf 3408153))) (node (node (node (lf 188423) (lf 3391821) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 139653278580836) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 1612349146650951718)) (node (node (lf 1220755) (lf 3473785) (lf 1220755) (lf 1220755)) (lf 4228243499) (lf 7315497035) (lf 140203773452495)) (node (node (lf 7969822186296669536392) (lf 589831) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 466985) (lf 120960776315076) (lf 141304359002361)) (node (node (lf 270367) (lf 116559507521576) (lf 270367) (lf 270367)) (lf 139100905971869) (lf 6376054863) (lf 3162407))) (node (node (node (lf 630801) (lf 3391835) (lf 630801) (lf 630801)) (lf 128105521160329) (lf 1630279) (lf 1117020816129425576)) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 5436465223) (lf 811091)) (node (node (lf 120409073868947) (lf 16912449543) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 119311441649815) (lf 3482023)) (node (node (lf 11208532131) (lf 15704948788) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 140202699612367) (lf 3457327))) (node (node (node (lf 647185) (lf 3457381) (lf 647185) (lf 647185)) (lf 129205167055019) (lf 963883583311200390) (lf 7315693613)) (node (node (lf 2080563219) (lf 12483338298) (lf 2080563219) (lf 2080563219)) (lf 1532051) (lf 8781650092566125297862) (lf 1153058409375531192)) (node (node (lf 10805813397) (lf 14362001425) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 52232909905947) (lf 3162383)) (node (node (lf 88255274378863047984037892) (lf 14630469704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228358177) (lf 6913040483) (lf 3522875)))) (node (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154436131) (lf 138552827412566) (lf 3154436131) (lf 3154436131)) (lf 6644359235) (lf 129757943210148)) (node (node (lf 1319057) (lf 3539313) (lf 1319057) (lf 1319057)) (lf 12685025453) (lf 129206375243971) (lf 7449927759)) (node (node (lf 10330428900450345582600) (lf 17046741118) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 4228177943) (lf 102157552558725185994768402) (lf 210015244501054)) (node (node (lf 12819112095) (lf 116558433779736) (lf 12819112095) (lf 12819112095)) (lf 4094074925) (lf 139103053717709) (lf 3522841))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 10920724719606218145828) (lf 139653412798566) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55531042086981) (lf 128108608413863)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 12249124497688531386436) (lf 1076488969238724782)) (node (node (lf 32437673631771) (lf 14362001415) (lf 32437673631771) (lf 32437673631771)) (lf 8120639529) (lf 1761367) (lf 3162371)) (node (node (lf 270361) (lf 126455112319016) (lf 270361) (lf 270361)) (lf 1135011022429847708) (lf 8523603999) (lf 3309863))) (node (node (node (lf 1286289) (lf 3342687) (lf 1286289) (lf 1286289)) (lf 8560118005452542083208) (lf 56630151028807) (lf 131407546245323)) (node (node (lf 117108525703317) (lf 1089543) (lf 117108525703317) (lf 117108525703317)) (lf 401455) (lf 6375989323) (lf 25233924152)) (node (node (lf 981886983952621714) (lf 10200743953) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716906541208) (lf 118761685827734) (lf 3178761)) (node (node (lf 1368227) (lf 12482838586) (lf 1368227) (lf 1368227)) (lf 69823216705567) (lf 1144036915530088654) (lf 3473717))) (node (node (node (lf 1302673) (lf 3408231) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 44535120453701) (lf 68726792429613)) (node (node (lf 118207768879251) (lf 14228168788) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 663631) (lf 25502392380)) (node (node (lf 14832345237) (lf 15301640209) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 1558295504352788506) (lf 3293455)) (node (node (lf 125905692565667) (lf 16643981384) (lf 125905692565667) (lf 125905692565667)) (lf 4094107681) (lf 6913024035) (lf 3408193))))) (node (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 125358553464916) (lf 125906229502117) (lf 125906229502117)) (lf 1441185969646010400) (lf 55531981545509)) (node (node (lf 1695879) (lf 3309933) (lf 1695879) (lf 1695879)) (lf 3288703013) (lf 1477220814650114056) (lf 139104127639757)) (node (node (lf 963857191877664902) (lf 15301640197) (lf 963857191877664902) (lf 963857191877664902)) (lf 11363464596172608667668) (lf 14027440272) (lf 141304224522429)) (node (node (lf 2214846487) (lf 1917073) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 122610245001371) (lf 3277077))) (node (node (node (lf 565253) (lf 3490121) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 136354072559706) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 61029808365639)) (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488486564) (lf 129207314768067) (lf 69826438291503)) (node (node (lf 119307817394325) (lf 10201653272) (lf 119307817394325) (lf 119307817394325)) (lf 1396149973103722518) (lf 1531270608053633044) (lf 141304358756543)) (node (node (lf 12819095703) (lf 15704719384) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 1135028616763637916) (lf 3359011))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 139654620758136) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 1071984270166769830)) (node (node (lf 46732801122323) (lf 3473789) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 15906513101) (lf 7449747505)) (node (node (lf 10404368998033204142098) (lf 15301927012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 1540282755446358086) (lf 3260675)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 69825364451359) (lf 3506473))) (node (node (node (lf 1679493) (lf 3490145) (lf 1679493) (lf 1679493)) (lf 1342097980676988962) (lf 98530627489893313900199942) (lf 130857723322538)) (node (node (lf 7822230218758660702340) (lf 10200743941) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318457409680) (lf 14966989007) (lf 141303956185273)) (node (node (lf 2214830101) (lf 12080783412) (lf 2214830101) (lf 2214830101)) (lf 34638710399003) (lf 136903762043033) (lf 3326217)) (node (node (lf 55528357404707) (lf 126456320278586) (lf 55528357404707) (lf 55528357404707)) (lf 105015844126878) (lf 6376005665) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1597507) (lf 1603336999258325028)) (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234853) (lf 43435877294147) (lf 1135037413930598604)) (node (node (lf 13745439023113) (lf 1916933) (lf 13745439023113) (lf 13745439023113)) (lf 12685058213) (lf 5704933443) (lf 140754468700348)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 4094124061) (lf 120960977551514) (lf 3227927))) (node (node (node (lf 1613957) (lf 3244363) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 15705342052) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55530236715075) (lf 1612349146651181126)) (node (node (lf 5570256915) (lf 3408249) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 1679437) (lf 131407411994799)) (node (node (lf 6789122479188201341064) (lf 12080701492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825639465) (lf 121510599237781) (lf 140754602934462)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 6376087631) (lf 3195173))) (node (node (node (lf 756683911430455428) (lf 3490135) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104447402121) (lf 1026937276495052932) (lf 136904835915945)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 8707854109071898132676) (lf 1657385143260282928)) (node (node (lf 120409073885339) (lf 1917063) (lf 120409073885339) (lf 120409073885339)) (lf 8120639529) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 6644097059) (lf 119858847760436) (lf 6644097059) (lf 6644097059)) (lf 1040447) (lf 122610245099727) (lf 3244331))) (node (node (node (lf 918828892453732484) (lf 3375461) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204227498147) (lf 127007486173379) (lf 1941613)) (node (node (lf 1677910035) (lf 12080021509) (lf 1677910035) (lf 1677910035)) (lf 1482915) (lf 14966972615) (lf 140754200363192)) (node (node (lf 10537361557) (lf 1187912) (lf 10537361557) (lf 10537361557)) (lf 1414163272302936090) (lf 136354006220952) (lf 3260685)) (node (node (lf 55528894308389) (lf 139650460008506) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 193520355377184) (lf 3359035)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 126458199326806) (lf 3154452519) (lf 3154452519)) (lf 6644342851) (lf 130307766132901)) (node (node (lf 401425) (lf 3457393) (lf 401425) (lf 401425)) (lf 12684992683) (lf 1486237360290627659) (lf 1135037413527748780)) (node (node (lf 10330428900450345598996) (lf 16912449541) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996881045) (lf 5839151123) (lf 69826438225983)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 121510733455517) (lf 3424537))) (node (node (node (lf 319495) (lf 3440973) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 15705358438) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 13208364209366475784230)) (node (node (lf 10403111059) (lf 3506553) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 5436448837) (lf 140203773452463)) (node (node (lf 7969822190145161576584) (lf 1105992) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 466969) (lf 120960776315028) (lf 17249059068)) (node (node (lf 2214830105) (lf 117659019165736) (lf 2214830105) (lf 2214830105)) (lf 851282596235411612) (lf 8523604055) (lf 3211559))) (node (node (node (lf 368669) (lf 3440987) (lf 368669) (lf 368669)) (lf 6789194545579406164104) (lf 47833655337027) (lf 128108541542568)) (node (node (lf 117108525670547) (lf 3506559) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 6376005711) (lf 24831082578)) (node (node (lf 837756402579759250) (lf 16912539772) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 122609976533143) (lf 3514795)) (node (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 140202699612319) (lf 3375413))) (node (node (node (lf 385055) (lf 3506533) (lf 385055) (lf 385055)) (lf 129205167022243) (lf 1035941177349128326) (lf 8389501005)) (node (node (lf 5838659603) (lf 589829) (lf 5838659603) (lf 5838659603)) (lf 102266662305938) (lf 5436465229) (lf 2072701)) (node (node (lf 12684894365) (lf 14362484822) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 1558297154224275530) (lf 3211535)) (node (node (lf 88255274414894044026257412) (lf 15301640264) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228325425) (lf 6778806339) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3375433) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 139652339056726) (lf 56628003266595) (lf 56628003266595)) (lf 6644392003) (lf 127558718357668)) (node (node (lf 1450129) (lf 3359091) (lf 1450129) (lf 1450129)) (lf 15906250925) (lf 129207314784459) (lf 7449927727)) (node (node (lf 101715094462613) (lf 1187847) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973103722518) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 117657945423896) (lf 14966595743) (lf 14966595743)) (lf 4094074909) (lf 139103053717661) (lf 3162395))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 10920688686960707141640) (lf 16644915320) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926090784102505085681668) (lf 131407143297191)) (node (node (lf 29138736029715) (lf 3375485) (lf 29138736029715) (lf 29138736029715)) (lf 91277957943850287122169894) (lf 13758980293) (lf 1144045712696787118)) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 52232641470535) (lf 3187075)) (node (node (lf 88521290514576) (lf 15704850472) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022027194524) (lf 52232909938767) (lf 3375401))) (node (node (node (lf 1417361) (lf 3375457) (lf 1417361) (lf 1417361)) (lf 8560118009301034123400) (lf 56630687899719) (lf 131407546245291)) (node (node (lf 117110136316053) (lf 1106053) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 7449731147) (lf 25233924152)) (node (node (lf 1286173) (lf 10201735192) (lf 1286173) (lf 1286173)) (lf 136351858458792) (lf 999917878962077846) (lf 3211529)) (node (node (lf 1400995) (lf 116560715481146) (lf 1400995) (lf 1400995)) (lf 8523341871) (lf 1004422578034032798) (lf 3506485))) (node (node (node (lf 1433745) (lf 3424615) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 40136939708425) (lf 13429788191944442740780)) (node (node (lf 118208171548823) (lf 14362001413) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337476644) (lf 5436448841) (lf 208915598770236)) (node (node (lf 14832607389) (lf 15302008932) (lf 14832607389) (lf 14832607389)) (lf 12819325099) (lf 12765570287405265141786) (lf 3326223)) (node (node (lf 125906229436579) (lf 16912449608) (lf 125906229436579) (lf 125906229436579)) (lf 4094042145) (lf 13060754226330580041762) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f45c488fb01be2d6a60ac6510c9e241c48588f717c22eb45fb4b5b809e04d254bc77f11ce0d6401380210de615a447d88f71712141441e87511042218424185450bd11f0e2b488fb17122a5c5e8479591fe1dfc47383590ace1bcc37880ed11c20094010879512361cd460a891711f62f2c41e883f0ea21d4c3e088c50df219c44838651172e23aa3cac8ff0efe239c1ac85670de603b40128021079e2d6c47582e3048a1efc3e187c70eb61d4c3ab88cd0ffe209c38e879508152d6e328864f10ea241c485831d0bea1a6c5ad8be0982f2b7c4374c1586b2159c06f8ad5026614dc2ed8179037d21d6328864f120e242c5f0869b10ea1c6c3aa88d49827117c3174c118742245a607c02500462cea5dac4d717692f2e01380230a551e5601380210b56179c2b0845517951dfe3ca877e8f370c74205477f92260cfc01180210dbe22dc3ab879b17dd1d3e03d874f0efd1e560798794981b1c8420586c70be1302e1cb836c981314142f84c0790f63016467881e9807242c600cbe1120d1e5619b879497ff0cac3784bbf977e14aa5fec83d17f7230c4304b23804e00845914bf99776208a5fbc821175d2fd621184768f2b23fc0768027004600840de811d0f2a1e5c3a88753107a218c5fa8ad50a5623ea5fac5ab0bd92fce2828bf18b5617c25f7c1bd02392fb61d6871097d709043e4c7590f912fa6352871897cf22cc3e14be5860e2f8e5ef86fc97c3009c0128b0297bf297c3ed4bb997722e225eeca5f107d2f6e34d8bd98bea18ba5ebc5f50c652f565c488fa97a717d434d863097a316dc38e4bcf8bb22f3635a872a9797120c47b4bc98bda2f1e38c8bc5962a217a5e1cbb30f292f06167808e977f20fc5dec5f317771d4c4314bb990861bf43ab88c8952f2a5c4664bb797661ff25dac4d90e312ece46187d897632cf438c4baf804e00845894bad918621c25d5ca790f7d2ea6434879a974f2b7c42f4ba5973a1b725d1c7e31743233c3fd4b9f8ea622c23cfc8bb0f3d2e7645888b30ffd2e6e1c4870e8eef01ec0a387770f4322f43d04b99804a00845cbc2e304892e563388ad897272e343eb4b91894e163a58bc6df162e1c725c7c6a10e312e363ad88cd0e392e2e18b86209713009c0118b84970f22d455b8630970b142c2934b8387221bf23e2c7550f892e062e78b7f894a16425bec4430a692dee346806e96f31d6c466871896ef1f643a887c104812dd637086fd16e722bc5b8c8c311812dbe3a888c10df92db62b186f296d7158c3784ae9804e008c5744b698c961bca5b3c5ab0e392d96410848a96c70094011830316c30c845afca790fad2d762e8858a96b721c43188b598ea221f2599c5f516652d5e2d8871c96ab16ac2ad4af195e2090257fcaff0f892d4e2e9856096a30c845a7cafb0fc52d3634c864296972b9c17f4b4987160daa5a3c4a70b211f863ac87e0968b2d0441e4b438eb6233438d4b418ea22cfe45786de967b2c5c36f4b3b8dc222bc59cc8c3166f1f641814b358eae210a599c027004a008430788710ea2208424384550ab92cc62938b2f90ea22644204b2d86062cae4218b2990d21f7a593c821164b230c41e4b238a0a1a6c245871b162a207a590c3570de52c7e55487dc963b1a6c58dc6e316331c6c58bc8ad162b233c4664b138a0a122a588c62f161f2b7c4564b0d957e1b82585c8b111662252584c5d10ac12c1e3a48146960b11743174b038bea183a580c82515ff226445a4afd8e7e1f2c13347b991561ee23f7c75b0fdd2bee3ad88ad0dc12be6012802306052bc657887c495ef192c3764af58d421c6a579c757104d2bc63aa88b50dc12bbe340870c95db11942a384e50c5d2bae42588b311a5206e455881a8b7f144c2df84650a8d2ba6286852695cf1b8455ecabd0fb11f4628688fa8e931e943a487d104cd2b961cb82fe95c70cbc10d83030c662b863eb8adf919e21ea56ec4c900dd2b6e21d860e95b317d43064ad782fe169c26084cd0cd52b162608ac495ab158c2ad4ad3919a234c3ad87530fae1fec3f38301080e04341914ad18c3e1874265844a959313c45644acf8d6e13c40474acd84ee19b2565c2270c9e1912564c2d3011d2b1e318823d10f6233c3df4ac589861c2a561c37b0b152b061358386957f21c455ec8c3115d2aee07c80f714cd2ae63f48ab79132220255ac0bd0a492ace17f8ab183c21882557c3e50bb61cca556c0bd06052aae0aa858a95531d5443a4aa781e60c8a552c43b0a452a8e10d8320954303cc066854b0a4a2a7e54b8846953b13343324a9b8ea21f641804a99818e149254bc75b10752a56310861b0ca20822549c75b108e151a53ec00903e229f2548c59900dd2a3e1d88a74951b0bcc17a801c9517199c33682a5098601ba544c7350e5d1dae3bb874380b61d0c3b54a878e7e031c542c73d00112a0e253866a9503033c53fc00914fb016c39e88bb0ed129ee4568a79919e1f8a53bc87b0c5d29d6344868700dd29ce2528a718baa1622537c3d90e3529b63388a6b87421bea534c4a10851299e110822314cb002403d8741117a1dda531c77700f5298637c8a5f8ea6231252ec6d70dba227c46788ac94b710943324a59844e191252bc7030a7529560ff82f106260074529c4470a71294606f8538949f0ce436f4a4d840a187a525c02b016605bc0ab807d00dd) (ReplayFast.packedGroup 6 0x340e4568cdd8eb6233460f4ccf80c201742d4807d0102177c2c08ccf0b5633742b54d018bea08843184cdd92e6027404d807d1246017447287351526337400b82ef01d2042467fc12f0ad9337639a86ef12ee142c67f897f130e34043558cdd1305340603f805f0e5a19b41bf827899ff25dc325898312de33f622f8cfb8a0a151c67cc8470eb6217c2f44a9392e625dc285807f12461bac2b683f706b625bc4b18cf719f208b4549897f0c3e1874215866f0a460b8c421875799521d5c44d4a938a162a7c21d89830a46191441d8455152533e64b7897712e6020449188e50036077423a8ad10c8a25fc54f898299ef017c47281d9041133d64278cf390d21faa670c8491186228266ec96f153f142c22f843b0a8e2a7c2914cd7867e1b7a667c97312ee33844c58cdd0a1616ac66b895f067e333c36f4cd7813a026c09b8131065602f466b4cf186a233be0de86df0bda2eee5dd88b099c3020403e806100ba33842f287350b51338667086f099db192c4c18ceb843633a6171824299c333744b989770a1616ac670896706b2339e4af8ce581e606f42a58ce3908e1d6c42f85ec99c325cc04e809b00ba239417c8aa112be04c405a80e89543142c5504cdf837a17b266ec07d124602e40844cdb982a22b2667cccf115933662858cd099af2d1465c4cd58c3625fa669c66b130d3346079854a999f03cc3ad88470a95330e661830086eb01fc02f872d0e1a199c1ba8ccd83be09e2665c07f00fa33261d683e6998f0b8c3664cc58a16148a5afcb5f0645330e60a87d6998316ac65fc6990e5532f61ab86ee997716dc4c94cb98a16149265bcc390c1932d655f860c9967018402e852f0b4532c62558590900b0f245ab47598eb22012657c5b70e3132b60de811694bf297c4394cab8a0a1b2a654c5050da5329e22f8632994b0c84651c2350809328621c860a993f10bc22b8486993b145439f4c9b81e632661e18322992f027404d807d1246037c09782f10211325633787109927086c3194c918a1e144453f4c8f94f60c8a646c2ef05e200723c9c7e3119e1e4a645c7350e1532262b1896f087625ca643c6990c8132160db80c9022d320e00487b70e8322f43a04c81837a10323b5c76b00f531fe079854c98fb0a34143840c98f703cc1924c79980e120253bc45f0a0a1b2c44888cf14ed31de0da83cd081531d61ab826098e703241804b85819a2e12638c1bd0be131be1c5840698db0d14635c38b05fd1da63b4805a98d3006c2554c6794c222c2632c50b18c703342924a858876182a39fc73f1509318622f854698bf22dc59a852498bb03341804c5b887631663058b2f0a45315e1e4871e98ab22ec41543bb884a12fc22843b9877601a41dc4c538dfa314645f8c4f8eb6233453744c78172040a262c4c7098a186a626cac50951312e264844a989313242284c47868e011408e4c45943e158c5084c438b2216242b080b70b36055a548c59b1521304660887d8988315942ae4c3f8786101a61ec5ab183d30ee1a286de98732afc36d4c37907a1d4443085ec986b149c619c83d18631d44617c8af0db530b64698c2b973e1b6a5eac23b06722f52614c89910492c6658c86da984f19bc30d4c23842219225ffcb4517112fde2d685ec97cb11543244bd584761b7c45a8755104a2ebc47b4bb984220c825ccc3d917a12cce59288ae90eb0a840374871879e1c6a3cac70f0e1a166c53a43f986b21bc21fbc3590ddd08ee489823b07ee1dfc4738bff004e00842b4856711f623dc47f8be517110fde11d89130f2a0fe41a088eb0ca2193c483890b11ee2f8443888730ea21d4c44988c514da245c39a891b0d36141436883f710e91f0e5b186f887f30cac3bf88e7166623fc379856917aa23ec47b883d0ea221845cc89170e6a246c28287c30b6e0fe42f84b9987422ee25b1cb15117d2cce3bf88e7152f159c379479591de08ec4898a9706561e5418d833511d619443278907121623dc2fa845f17c2305c3194a9791fe244c11d832b11de1e5437280ed066a23ac328864f120e242c59988f68f2b1dfc47386f30ace2a5c47f423b922608ec3bf88e70f2a23bc5cc88ff16c62fda5f2c83d0ea220845894bd58ad22f525ccc77f11ce159c378877f11ce1e544778b63804a008c1ad88eb06061f643a887c117312cde30d87030a6908ee4898c230f2a23bc3bf88e7004a008c11d856911f623dc5c48b3717ca210c3a889170eae218439a87df12360c1c28287c30b6e0fd42f8423b96c61e54477802500460c0c3eb87d90fb61d6c3a88753119a1f043fe88c5184a246c39a823b122e1bcc4758a6d0ca2241a608c8c30f812d8e3ca88ef0efe239c012802306b61b9c47583030fae1f643ad8751119a1f043fe823b12360f3c5b1871b0422086c34c8643121508ee012802105c608ec18e873518221012612c5b7183d308e4898c2311fd2cde0128023166d2f961d0802500462f92611c77f11ce159c3ca88ef01da009401183030fae1f6c3ad8753119a23142ad85ab183e246c39a891718430e8437e4c1f879e1c7260ec5b717a2306e5758546983322cc4254c15919e211a5adc505107e2eec2f447958f2a1dfc473835916b62fde378856911f623dc5c4883d0ea22fda5adc795152e1b943bf88e706b203b447088db004a008400f8c1511d60b8c12287c10ea2)) (q (ReplayFast.packedGroup 6 0x37642d18447095219ac6f2ca8d04f1332e02f805d0e6a1c343978ccb1bc70dcc1db4de180fe020435f86bd0e6a2bda6efc07f01021c0c3408af70d792ab634c897b00ba0184556866f0b4625bc28286cb112a225c4598899116221943718d191ab216b44bb4b338db62ccc2914aad9966333c556898312f6378430d863912de15646ef4de19966018402e8ccf0b462ab44c1897b11ca248c223896f1bbe15642ad8639017218740ec801c9bbf25dc2d68d28955b017403085a301021894659897b199e248c4b78aad17ea15644bb8ddd8a2616b467e4ddb9b06151a556c96f0db2186c310865903c208144b386db1a5222bc2d688c312ee1f646ac8aad0a71376604080610036075c254866a9a6b16c469a4b29840a193430f484390862ca41804dd788be2f626eac69b08be374e60d87189ba303cc19b8cd1079e33d41914dcf94f220ea6e6c3890e19372e326861a9b930c7431a4dc786462aec19047798ef201ea6e2cc670db536be22f854c96232c4436d4ce7817a03b4097482b917620ac24a4cb392f6027404d805d00c2168c6598daf19ce04bc2b28569065625dc4b7898b1b8716b45dd4dc190c634625ddcbbb1a3136f634c8bb099cf36f44c5856312ee144c2d68ce69b7f218c459884b19a1339e2b18ce712ed36f64af8cd7116222cc431896f1b7714146dcc1bd0be536de28985ad19a136d65e285ec86970d2c36f4db19a220c8a6d7cdaf0aca36c26d9c6ab130d36c603e8923098d2ef60de8bbc97772eec3714daf92ee16b428980ed0a9625bc6d6c847119e36ae42f8d189b531d443974d339a66211a6d3c5f31b4b21a4433475b86720f0466786df115a1d6c3f18d9d12ee368e2ad8da181da0c8a6cfc07d1246037c06c81029b3b16b46a24d4980c201742d38751199e248c4728a8d070235223a9c01902aa32c23a8c06100ba1d4439a85a70b52261c4c78ccf1246018402f88e5151a0bb46bd8967065a19bc34b83a1088e1c0446287530fb60c0417f80bd03c214e4372861e9b2f1d4c05e87db0601361e55d854c9aef2dcc3804d5d968230823a8c98b05da259c19982f505e6248c4728a8d199e1ccc34c8d5d010201fc03e806100be01746bb87031b0e168c0ac838704f6198c35582310dba22b445788b10eb61d443a9887b0fb2218c6cb8447085218840f08303017a25bc23d85390a0a159469dcd3b0be5365e4c1809f0136017c472897f041e17d4318821b1b1b258c6c4c65304b5361e49188e5151a333c4c38d7b894e2a0c1c285909aef0bb44b38333124623945468ccf00c201744c785a7130e129c2c886dd070a22bc54187510cde35ea6b6c61b0c7210a26aecccf1246018402e88e50e0e2a341bd85a71a9316446a0c4a7130d3486338860a999f35dc6a48d410b56020403e8ccf0e46177c2c08d209ab707bc4b14d21931e356c69088610ea223046c44d57813a026c1ac85691aad356e4c78967074236746c38700999f36344c58ccf1aee263c2d58d5b0dda15a44af81bd0bda21843a888c11ab9356e2d58d4112ee35dc4c78d8d131635b44b38d970722356a6cec8c10ea221846904d9b8a0a25ba6cbcd6d12ce365c4b1833505c61bf446087510ffa10141e18d5a9adb0e841968d9712c635b46cccbe305fd365e48f88e101221944327897f130625bc338845f0bea1c0445f875b108e21ec2a3854f0c6618bc28a869d157535b60f7897f12de192c4c1821b08be35b42a388470eb622fc37e4d6d8daa1bf46b6863299cf15a46734d958cde18726c9c3790cd536461cb86fc9b1f0ccc4b34d8d9b1a30c661888c09b1b35dc6ae898e9b170bb44b34d899706356a6c3c66f1a11361636d866f18cd360e60a885e9b0321ec3ad88bf0df135fe10d83249afb1d446bdc8c10df135e633689869aef3504667808100fa16542ef4d758d361c626b9c6dd0ce2319a5a0cb41118135c62fa8c929adf0e846aa4d6d95be22fa6b5c07d1246047c05881029ac7232c3f082fe9a8335046a4cd490b56358a6b4c6cb1acf23346b2c8cf1121358e6af898e9ac31b043324d5f9326307c466875b117e357637e83a10722259c6adc2ed12d5356604e809b06560ccc19f896712be15946abc0df027135565b186fc9aa71be46a8cb630e31353e63386dc9a9b1bf46a5cb7110c13526667808100fa16542f14d478c9e258a6a0c05d00c217442d38ccf0b5635044c58d459a5225ba6a1c3c312d53506040892300ba239439a85630de21bb46a0896306b619441ab864f1a8615745fa84770a7200640714d4380fa248c03088e502060064058844d0a7135062d58d409a7302f469c4d4192de141417183750eab225c3aa88650bd11d5e3ab88669a7f0f0469e86cc86eb1cd436986d10cde1a641ba89869a7b1a643964d3b837a257a69cc42b0a71349e0f78ad8999f018402e8ccf1a4e17442d14d378ace0fe269acc2d1a6134ce3ad88ad0db534c61e787209a4f264c2d58d269a5f192c3604d2d8cde182a695cd030db534a668c8bbb0db5349e4b78d259a32348e66e885e9a4334644b74d1f819a0c0a68ec5f51a37086c3184d198a0a17a268bc21b0dae18c45accb59114134561e78c1f1a270c84688c8d30fcf22cc3f34d0f91a63436459887e9a17235c59a852298bf317c3704d098cca261a683c06100ba16a2667c08100fa333c2f24d058dbe) (q (ReplayFast.packedGroup 6 0x248c040896f08ea10ec32085230d5620f45fd8c049abf1d444c78e33132616dc6af4de5930e387c3ad875100fe017c47289231c46263c2ca868112e6186c285842b0a4620ec46788cd1bca1a643558caf1325388e4c3875b0ea2333c03f807d00be239449186f712de219c71189929c67261c667807f00fa388e3558e328fc71f8c39948678b6e34644308867118621a446088d70df21c643378e22907f22cc41f85229c8322fc46788cd10e138ee3388e3a9c7f2f742914e3d916620fa71dc43b0a462986530883e9c3f192c4bf8e1f131e19c402f80610d2e25bc4c3875b00fe239449185051bca1a6471bc6cb1c6b35f44494e1f92de192c4bf89870ea21d6c667859512e6142c21d8523107a230c4308c050e6a3672602c9930b6e34625dec25f12c52a3637c8a5f0c1921ce45988728ea325dc3a8898b1c3e159c4918ccf151a158403e84c6951b1d6c4bb8ccf00fe23944918081177a164470e8381070a2a346a08471130e1b043364bbd8eb625dc71a87511316115470f896f0ace257c2ca807f00be2394491808100c2109c2558a8d089625ac2828c051bca1a044bf8c8909022ef44114c0592de14144918081084e11dc03084ab08aa1a6431c86ab0cba264c30d897f14de32244668c050901387e3a8898b1c6a1d6c4bb8ccf00fe01f447289230ab2387c39a872f07ce0e0471d8a8c8f2f22cc3cb4e1f9326333c3ad89770ea2262c71a85590ab6165404e809b00fa017c02e88e5124601841e78e370e06387c71e4e199c32235271ec0b9098e04e407482ed05de292c00e8e3b884e164270fc0ed00fe017c472892301020cac37383231c761b0470f4e3b88aa25cc472806108e225bc22585050fd2226441284810876335271bcccf0eb625dc3a8898b1c6a16544b9855b0ab211541e780ed0de21bb41958e370c9625bc4bf8505087612041918cf399e6209a71bc32b08aa03b403e8923130638dc081835b12c6086c19187e91132220471cc69b0c6938de4918081003211da571c1ef15c538d671a8751131625dc02e80610ac616a271ac98f12ee333c2ad80ed1c6a259c71b896b078638ba71bc75b199e25dc2ad80ed0ab223944918a8d084e16441c08d4113260f3c7174e359a0e1d444c58ccf12ee156c03e89231aae131a719c7330fc61caa718c40717460c8a717cc21065a3892716c4891c572314714c8b31045389e0b485ec9c4b23143f383228ea31d444bb4e238d3237923f6c8070fd9388645988d30e35387e4c38de58cca199c25381df1bc9386655b862e8fc735241f347518fc61d444b785050aca257c6d4c6db177a22c2621c8631b711f8e70c8ccf0eb615840768d070db622b446787e318860bb44b3833306460f046a083cf132535066678da89887158407680b900fa387c6a08c429c3f23944918a8d003a25ac17789670666326270cc75b1a0e25cc66788e51246020403084551c3211c4225896f0a0a1b6c45a8899151a2094240843b12fe323470e859109561a0430d86210c9a33da70ec07d00ba386e05d81569c3311543ad8d0712e6333c03e805d0db622d444c88251c320064213859112de055c2828481087625fc4c386811af53866491808108ed2c0658084809c2f006423881030ac13676355872a9ab717d43388a849a8b1a643334ccb8d321b2a659c43b0a553236472892319191d46667855b0ea2264c36d88ad119e1f8c19c80ed155b0f3c1914751999e1b6c45688cf0fc6156c076833906460f041e1872f0ea225aa3eccd9b0be51d6e02e80610b4625ec665898b0eb636744bb475b999e32cc556897f1996262c04f809b11ca248c0308d590ab2156c3ad898308e2113429c86e3017a02c4457801d11861f640ee82ef03b235ac4b382571ab60c0a3adcccf196625ec556897f1996262c6a289930ab211546ac85f50dba22d444c88810c5e1a643ad4d458b62351270ac5470c5e384e55b884c95f72bec43d4e0b86722c5a701c0191a13006c17b4ccb9c062ab46598ccf1a12382c4c9872b1b661a64709866f1995384e37686f112de195c282835b0d96257c44b81bd113221942f94e119bd22002705ce031a1232cc4bd85b11c160e241e78c1f119a233c3fd86f11c1f0cac2038405037a0b8c4af835b12c5382e4bd85b10e1a19bc1e78e0b13061a6c38e88d51c1b226444b8d9b0d95382e376864f12de258c1718ca91c0f33744484d099c062ab44bf8cb312f6333c47280610e061cd44c985b11c0e25dc56a83cf1a12156422a8e09130611c42268d6b0a7138265ed8d0f0e39381e701897b0e6a264c2d8896f0a0a17a4702c86710d2235c6124d09879e1564379845512f616c404080610e3a234c459887f17b6260c238863909523422701c05d00c2169a700c6711b8937fe34c8d089bfb089c3214aad80ba018455685a69bf72d045c14df98c96190a6fbcc31170537ce459884b0a8d2ab66ec898b155a32cc4bd8ccf1be61d6e3ad87329be7376439c8df29beb11c42ac4df39bb2262c556897b199e25bc39589930b6234a26f8c34f0dc537be22a85469bb32ab46ec89869bdb23546f5c6d11bd3226444b4de7885625bc6f0c45f1bbf14142404dd980fe017c472808100c21a0433386650952006c212827905da2a52556ccb3199e01fc02f805d11ca248c0408061155a262c6ef8de119961b04325861b0c3a) (ReplayFast.packedGroup 6 0x141e0178c48898f00f426340a18142141a23ac04108e911e6020847888f7010423d4477808211da227c02f089d013e01d804e8a13028428440e38056038a073c02b01cd039601580e481d300ac07442e9813e0ba2175c09f05d5070604e81c0838702740e1404d80760132564c0411591040e01e8102820f00f40834105807a0412116c03f0459042601e8108889700bc22540eb805603aa173c09f05cd06fe04e81be845f00fc1174231807e08c2228c02f08a11136017844c88a700bc229420f805a083a105c02d04150836016820c841300b41044e9d80563a726afc4bf1abd0eee01783ba8e7b17d42fd85fd001207d439e88bb0f593bc614982e69ddf06f41a184069ddb05fc2d4806d077d3bae2d88b169dd312942c448b1916222cc4698bd09dcf12943354ee59ace1c6a771c4a50cc91e563ca8a0a9dc3129435686649dbf129427a4edd86622a9a76dc4230c893b665e285f09aef35dc36f4ed787be1c6a76ac21108aa1912769c65f0c391f6e45987da9da3080c30e4ecf8d06199425f861a9d9b02fc08b4ecb94ea1c323bac77500f53b2622f8e6e9d8f0a3c17f43a987521bf2762c2bd1d870aec1904ec187c23afe2de871c9d7b03241d48300992b3254369477180b6216c3b84ebb8b823ae628985469d6f1b543054eb598562252759cca90cde1882758c42b090135a62828d69195d225e2f888971132219243dc87b119e22446554eaf81e60cc41928cf50a9d3ab65b888489cd739ac3654eab84223aa607683249d4f19443794ea58bea281a751c75f0e831d0400448139156204a750c2af055a0c8274fc0bd0601204645e88109d3b02cc0b780e89d37075c1074e998d323a5e22a86409d2b03cc4ce4e9395d63342748cb630df53a3e2d58e8d8d561cca745c6990e653a2611085fd0c613a1e13883869d0b10ac3074e838b561562740c5d10e6539fe16b8e7d8422095a737ce6f0c5d39ee32886ee9cf319c437d4e778ce239b273ac6cb1acb359443d4e73894610a2738c513140939be36a854c9cdb1b34735c6fb1cd32dc44494e6780f61dd43ae46918cde1b4a347c68f00da1a4240bc8bb102d399650486ab141521fe459887f0c61398e1ec836c9cc301ac03486929cbf16543878e5d8b1616241528171158a01ba5d0c5950bda16b44e743eb834e06ac56a43e987d602241f44847866e06f466884071742211a72dc45f0db6336c2a74e27918a218c71386fc9cb335a45374e219c4221fa72bc59f0b3a01ba72ac4d50a8d394e035806d076d2c3e36e8b0f0c6539461c889e895a32b44727c02f0c3d316e2fa8c5a9c9b0cd4725c3c30641316621d850d18b1228645086d6978300fc5e04e4987c61cb2723c5530c81391601f82cf0459390e015802f0a7138ce4ef89dd13c62a962868aa49c47158c29b4e1f83de35d46934e0f92a6023a6f3c72f1bcb069c2b04d878bea28da6c0c1710b1d2d6622f86d716b218ba3bac8bb0ee935d658f82fe9abf10942554c178c5e305c3054ce18dae33842a34c05805600bc29d4bfb9096263c088897f0ce2263c5decdc513152a4e39d872a909725fc3a8875b0b2a25cc28581111316212c59948cd8cea0b84369483d8a462cbc30748239c26151a1bac43b09022c9c29141118222233439a875b199e1cbc1e087510b2a25cc4c3850b104621f443f88c3116620f41ba897f0a46212e21d896e90471d6c08888cd0e6a333c39783c11526260c5fd87510b2a25cc4c3850b180a22cc4258823177a151a602c37512fe17d45de862e86eb22543ff87350d021c341c48e0f0dde19444b789630a0a0b8c1ba48238eb6044466787511526260c2ca8973119a1cd45fd85b512de212c411850b123e0244470850508be12042a68635085a2aea466c7511abe2334467885f180a25ba6afc7511526260c4c98d078b6e35d266ac7350e5529562db88c1837a348c2f647e38cde1be2088ca931306333c03f807d02221a6434d87e317f5220628288678cde209617186d282231d445498d070222260c472892312de141422f8cd512fe209443d88cf1122207c3658de70cde295430d48259526260c3a8896f08be33544bf898f1a0e044447289230c5e219c46188c10df22094440866f14ab19443108a5519ed219e424886699ab263c3388a93130632ee2fa8d810c5d219e430891f0122238431a862f0daa17ec4b788671a312ef622f896e904f17d46904825923e02444708de712de209c411882508be21a445988991106218c426862f0c6a346436a85fb10cf16d46c34111931e341c3a88a931306333c296856912be25bc282845f02221b544338bfb0c5e21ec467885f1b71219e04f809b0dd21b9443388c51166208c43f84890c6601141088bbc90cf1be4337867119a9044654989831a0e25bc3a8845f0eb614142b4895f0a5a263c667807f00fa32ec46188c10222219c37288810c5e1a6434d87e38fc6264a6a0c3e70e6522062fa86f9184e25fa433c45f17f6219c317411190f62204467889910be207c426811090cf01fc03e805f11ca248c2fa898712fe1be433786210c3619444338cf713260bb41f3872e997720844248861022312242a681110be52fee34c869b0e56264a549c75b1abe16546f28e1f130e1d4429e8ccf17f6129c2c88e1d1af60e043818d410dda1bbc65d8a9297f725fc4b9850b0a7a)))) (q (q (ReplayFast.packedGroup 6 0x31c7b64f758a1a3dce36b87e112553dc65d9892a9edf00e426d8f6d88d23dae004881c9ed3143450f8f611ecf2c947b2c523087627ca7b1cf31145626e4509832f0a1607bc4bc894112063d7c7b0c8d11e1d3d7e5928bb310720c0c17f85f70bf23d7606780c707261cfc3b48f5b887a148a7acc4950e8a20ba5ffc34903de1b7c5ff8b33115e22b445b843d086a2c945d98839182a369465c82ff0bf2151c2f480cf018e0e4c01c809914fd3d263978f489eaf16b44f04f55939e16b44e64f53940a16b45014f518bea16b47a7ca190d56285a7a4cf311e9a3d244e08a3113d62e4c4eb4f499e9a3cc47a789df126225a44e389e313c2143436d8d35115e22b445b8b25106e305458a8da5197215e42bb854b0e3a17a406780c71e913d3e7a68f311e753d367988a47146a246c4ac8991138a27bc50f8a111456276c0f785130db60d244578b33164a2ecc41b8839087a10d429282ff0af217e405381631e970e4c53f4b9387922e4c4954f49831a051426982bd1e8f1e845314f45925223ac4b0871d07ba0f6c36d88af116e2c9441b88391b4a14942bc85770bee17e42f480a709a629927a1c3491396273c28686db1a6a22bc45688b7164a20dc60a8b151b4a15e438e814107b6272c4968965139e273428685470a4a17b42bc854b09c6059c053810d1e83298c3c180d09e7f20b424a4f3d8a26152a79dcf0f1e73234c5cf8f378dbe3cd619e8333135d24ae1c5892a9e633cc4799c5b10b6e284a798ca1f0b5a28aa797c26d0cd13cb62ec85db00293cae1e1839108093ca628184fd0ed53c9e4f483c306d93c9607989a69e4703cc2a74f21867e0cf44ca4f1f8456192278ec08d09d63c6e33688db04f13c6627784eb08513c5e020803d0ab9041e0d481069e2b3c3c4f444e789ce0282789c82513293c460d281569c9f00b47274ef9801e24ec77c4f0f87b21c72786c9ad138a2804785c505008a1222784c3d906d535c651a89c51ae228f2783c5dd09e6178c04481a90d8218e42ae4f0589e61b042f0c0890bc917762f0808b0bb93c0e04380830bc93c060d481089dff0c64177820a809f026c0274efd866a0cdc4ca4efb8ce228ba77cc447094e14ec33288db0b1e1a0c5254ef78016003417b4ef581e62682779c01b03be12a43364ef19d36169c29a4e9b8a7205f429a493b999e164c49d4c4b884a110c4a3495b9b221be433889d092af0e5c338893f12a72f7c37d494f805a00ac18c494b808200fc32445438a860c924a3c66511b61a5a4a1c6670c42230e0eb88c2927f07bc572493b8b02165c46d806e926f1da40c387749267129c24f8581125f113429a492b8682249e0f782fe92470f0c490c3350809246622388df894e10a246dc665053219b2467c1bd069a1032461c295041122f61e1833504360c8445dcba3080922ce19a821b04863344024401d92020072454c8fd1151229e48c88a6914b245445248a3923a228a450c9111141227e47c889e913323c444c488d91d22232436c90d10d921a6484886890b723b442d485991ea216242ac90510a9023e472808e90a72394429484f91c6213a01dc029007500c646e80308ff3007c3fc48ab805a3a6a160c2c11895013e014804e809b00a4026404981260122023c093008d012e049804a809300cc02440478066011a025c0330095023e46f808e802b005404740138026023a008c011011d007649f801c915324ec00e48a792ae0072452c9530039228e4ad801c9143253c00e489f926e007244cc92f00392236493801c90db252c00e4869928e007242dc92b00392166499801c90ab250c00e485392460072427c92100390216042801c8107020c00e40418082007201fc03f003900ee01d801c806300c400e47f991b60072043c087003900f601e801c80b71fe402d40098ff200223b3c7f90ecd1e263fc878880f7216c03d474b90b61d2a3b2c85b0ec91dbe446876e8e9b22343a64747911a1d1a418c88d10611eee44687ba8ec722343b1474591561d123d8c8ab0f611e3e455878e8f0b22ac3c2476191561d82416c8bd10591f3645e87cc8f5f22f43d74783917a1e0a3e5c8bb0f951ed645d87b48f1722ec3c54809916620223d3c8b30f4d20e646188a0897b230c25e4421918610820e9c8c303a520de46188548fe3230c3f847d5919e1f523b9c8cf0ee5201e46788528ef7201c3bd47f5900e1fd23cec8070f391df6434877c906b21a442c480d90d2213a15fc899057d1b5e45486d69017229c36b480991461b5a3eac89f0dad1eae45286d68bff21b42ff451d9072147225ec83509791ea641b84bc8843202421047a7901610823bec80d08410afe3ea82be83a71ea40e9477b8f56074a3b9c7a703a501ee3be807a8edf1dec03d405b8ee6016a3b6c76d00b51d363b7805a80131d34004474b8e9600223a3c74700111d163a2800895a70cc45694a8d8ce22a3260bc5f5182d33b619a8cec957700d455d4a67806e299a70bc0151c2d1cf6012873c961f17d45874c8586863212607c333181d2b3e0208ace81f700d407d40d38046034a0fbc02503ed07ce01281f283eb00940fa4225806e0892233c03908cd11ae01c846a88d300e42344441804e110221fc027087d01260108048808f0084023404b8042012a068c02301a13a6e14a8e9a9897027c7784bf580822fd2624c02f1895) (ReplayFast.packedGroup 6 0xe2c777830106da0dac17f8405027e050c0e481eb05b22bf60698afd0f013ebe22384289f4f0d247bcc6df1ef222b223ecf3108fa26ec4e88a351f4b3c3c7cec8d311b21f6c3f3875907920d047cdc38b194a0bfa5d0c2db0da111f62ee836508fa3cc47ce8ba113b23e6c4e14ba19e623e947988fa713b626bc4eb89cf0a262e847d6c6db107222ba7d5c3490dbd3e9e7988fa7148e27147d4c92b157b2af461d4fa797262704458cf350dbe0f244584f9d9e623e747d2ca1f136e2e4c4e6410d821a17b27cecf9d145626e45c989ce9f47034c3a387869f3f1d143e782669f3b144c7ce89db135e27645d083c91ee22f425d0c965125a259c47788f10a2617dc2fc83c917a2234c46888d511ae30643f888371bd236942a38f9f1742395c2bb85e90af206ec13f84b11f43050c53f4f9f92ca24b4477870f0e160e24337836d06d605040a18cc70e8a138c15b87789f3b144c7cc89c51eea24a4475851f0bee17e41e4838b17a2234c46888d90fb61fc43ac836d1dde04fc0a189950e7e15a43c086f101a60cac1804f9987863e627cdcb9314913e6649583411f2f0e2c7c7cbb30ffa3d9617184049e9b1e143b64f498a0a1222719c099012a17c223ecf49078238cc23e89df11e626c44f289c713c627844f6850d0b5a3d344f583490dbe2ccc45788ad087610d45928c150a4a031c7a8c8371f1e15da7a6ccd51e9a277c4f1850d107233547a689e313c216b44ef850d109221842a3854b0bd217b426a89df13c614343ea880b107620d429185790aee10f421a8f8910631e9441884949e9b17d44f386ab13d111f623e8f531eba3d447aa8f4d1426142c7c54f4d8a1a16b450d89b711fe25d449e8f4c9ebb28542d68a209ea33d547ae8a1d142633542868f510faa20ec7b24f5d8782142c2d68903128225e47ae89b897ff25ec00a80110026215223ec47d17fe281c5188907137625144e88a151f2b0d2428586df115e22b445b8b25107230547c3cda50a8e3d2e7bb85e897ff2ffc4da8a051406272c506851306921b7c45788391cca1caa5ffcbff143626dc47f8975127a284c4e6834903de14347a54bff8a162ffc4eb89cf0db622bc4568b25182a151c7c3854a97ff142c5ff8f8b920625044bc89b9144e3d360f783491e971b7c7af88ae97ff142c5ff89c11e961f544568c3a9e972ffc7a6872a97ff142c5ff8f4a9f070e2c7a1c2e3117911f67a18a071466241c4a289d1142a288466a850b08fa2c9441b88390a4a148c2bb841f018e12cc7c58547182a217c2f484d31f053e4e220800910293e2e29184b30a4a031c20f8945120e136c7c1447d8a16212443085470bd213547c587d5101620ec41a85230aee104423e84b71f231104415c82b101d3e2e2f484d5128a241c20e8f771076201c2bc8577028612c47c1cf830bfa3d627c1ca2d0d5628ba7bbc41d09aa149429180c708fa12dc7c14f439e8626d45028a031396283c2898cd51ee639962fa8e649e873d0c50e8a1319aa14347b2883b0faa17d47a74f438782142c7a18903128225e44dc89cf1ebb28a40f78cd51ece1f5436b883b0fae148c21a832f1eba084c3f683209ecf17d451186ab14493d0e2858f4313b2335434c8f771072142c424886110fa151c2a585e90bda13547b38f85966a202a7bbc5f513a61aac4ea4f67925a23bc2928523014a04340b3843b086a03443c088170e7e3a242344f438a161b647a589c319aa3d344058b351e853d362fa89bd0d5626fa7a1c50b1eed38ce7988e331ece3d3438e88d311a238f460c8b9f1f0a3e2c7c885130a8e152c7c389b51e8628327c3c83715d214942bb8f870a453e4650d8f43136d3e2e5188f4313753e164dc8a271e873d0c36f4e339e6238ca7b3cf311ece284450389b51726272a7b3cf311f0a285450f8a130e3a14347b388d09f0b142c7c28a2b1442240c4a089791372273c38e81ef11a20cbc7af4f858a163e2c483894513a228d438e88d311a2235c71e8c19101220dc6d285231972151c20e85770bd212cc23e80c71f093e2e2858f8b13b623bc38e88d311a238f460c88370a4632e42a3854b0aee3e1e21d8435014a3e1a7c5c6d91f161c747a589c49f17142c7b1c8d311a238f460c8809106e2ba42a3857709b63db27a4cf490e5e3cc47b18e3393de27944f08f8b164a38ca7c7cf870a8d3e363a287a29f17277c4f1850d12d224c4424886111a2151c2a585e90bda1c7438c84d5030e0af43b787a51f1215e442b8e3d1c653e260c380ab02c205127b1cf311ec6276c4e589d111de24b44b289cf139a14347b08b25106e148c2bc8577087610d40a081431f0e151c40688d70e3a1c641ed84df14c620e42fc87409f0f20e47b7c5f50bf23dba7b1cf311ec628445038b9313693d8e7988f63120e251451a8a151442144c7b08b25106e20e42918cb90aee105c06384b31f02151c7bf8f8589b63e0e220880f102e1cfc2fe84689f03203446b8f0e9eff151c23e8f7d8bd23dee42f8f79962a3c3a7b4c78f0ef13d8e7988f630a1a3da44e28f61164a3dde291843b13653dd67878f71907223427b4cf310db23d2c7b44f5d86063d7417f4f4b8a1a3dc442488610a8e152c2f4823b065e026426a803903de14347ba85f70bf23db441d8845100e1f842bc857705fe04fc0a184b11e953db62fc85f70bea00e42918cb90876)) (q (ReplayFast.packedGroup 6 0xf24811c38b1ec9401e7ce8f0f0b6216f42dd8a05120625044bc8a27200e28847ed8a630eea409c4d08347019a408c80a8c6303d621044228c290fc20c041ca876913ea011421b84ff0915408e2de85b10a1e144481150278ace1bb43258a23204b1a6c53750239282240c3a081e30f4225e41a380cd06061f5c3ef87ef166a2ea44fa852b188e10dc0dc8743028e0e4c7314fdb87b63f6c38d502183c607ac648501f98521e62803c5b10b56407c4d085670de2401c2ad501f83de0d1c06683030fbe2cd480ec52b203710ec4fa5019963e0c0a80bc43b107d40561a38b2d819a2cb463150138a0a3762808cd1913e9403e325861ea01b143c288873ea0130f247dfc38b1f7d3f6668c89f09e8b270c4da89b90b6240244e08f390e321a647a289bb1fb226fa7a2c5b10a1a3d12804c9b9136a1434804500b9a3226ca804c5b1125223ac29e83c907161c7446988d111b21f9c40487f1106e1d641b6836b0aee3bbc0a1814103a2107c4ca87410ace1e3437880fb06560c8a7ccc5ab01da2b52389cf990e2626bc4ec89cf0b620f24801c71d11aa23646f4875913920b8c4918fa987121c343378ca89f37146c3a24b1787920d3c58b4b938a0a2722389cf990e2611f48018b9306923ea451085b11ef12e4e5c98a21146216c42b18f0f0de2234c46c832b0fb61f9c3ac83c91f352e4e5c985ab0b62289c2b186f115aa401e19580ed16bf0f245af892aa00b104423550039f321c4c28f847d137626e42d883c907161c7446988d111b21f6c3f38b9f0fe21d641b6836b1dde04fc0a189950aca400c79b89c0a0070e2c378832b080a0bfc18082871d4207a457e50018ac61bb27ffc98112921daa7f5c1ef12093e6638989db138a3e6451a4fe7976634e63fe897b85c6248a482cbad1766183c69c83028e271c4c7f585b1120a25ec7f38a289ffb146441c4ffb8432085453247138e263fae48e89931fd629227fcc38b060124562b285348e271c4c48a89d91fef270c7d38a44922b24544788967189a275248acf0f11a62e7c61d89151316313451f4ff589fe17a27f9c61f0c363fc615182089fdf0e4c7f6c1eb05fd3f3640b880e8e2711f42b186ed0c961c4c51489d91386292451d85b11f993fa617188ce8e27158c72187131fd2264c7f5cc4d14853fa62d8897b1fcf2894626c681189a395c38547138ac61bb4325871313b626bc4e989c91e1e1a6c7f2c50511aa3f8e6f48dd89f2b146c28c814114c91c4e2b18e430e26264c7ca8e57189a290a7cac5630dda14d430a870a9bb30b8c36847138ac6390c78788d311ae1f6c6d287131bb2395c6268f878bd23d2e28289fa989b1a3438682a1052e1884333866b088e13b462648b18a0a3eca389c5630de20cac3768e230a6a02f430a830107121c4a23ecf3108fa18044588f4b141e27644aa8917143a29247878f7f8a16234c46b8e3d18323e1c4044f4b8c023cc47bf8f4b148e246c4ac89c5143e28447ca89da9e973dfc7988f4b143626dc7d389cc9e973cc47bf8f4a9fc32ff42914fdf9b4a17a27a5cf4b13ae273c69a8fdd93aa1a647ec4f4b9e96289c36d88ad162a1c647edc6991fb228927a5c6011e1e144c46988d71c7a30645cf88091b4a151c2a586db007208ec7a58a0c9fb31a043328fc58e161c345628fa49eff3cc47bf8a1f1422142c7e28fd514853dfe7988f7f1fb23f5450c4fd98c96285c4f98f818d362f1c68c4f7f9e623dfc7ea89d51faa3e045124fd78856078430f4f819faa3cc47c08fcd137d3f56340870b0e1a186c2648fa582fe168a7c0cf311f011e463a387909f033e0428986d90c02151c2a5845504763e9479d864505a23f4e1168fc1803607545684fa5807228247d28f0e9eff3dfc4e58fc11392142c67d4f7f8c963dfc50289f514463f462858dd49f972bac38c4f7f8a261b643008f7f1f02151c2a5823b0a2600e422f89f10d361c647d2c8d311ae38f44048da51e953dfe289864b14123ecc68c88631c7a30647bf8522916311f479888b11f4a28a450e8a490a263f2c78788d318323344376856913553f3e3ac88d89f9b3c3c1ec832f0436344a7e5c64b14763f266ea89fe9f4b3cc47d28a1f1456144c4c9891d1f8a290c340861d0e161c341508e569f8b192c51e8cfd14013e967988fa5139e273428983c917a2234c46b8c191b4a151c7e08fc49f8f0cd41904fc58dda15a47e1ccdf132d3f0632589d308be27227dfc2e3068210127d9c64b13f13e967988fb31f4a26da7d9c51f1f6626e41e4834107162f447dec8d311a223643ed87f10eb23eee180836d1dde101c0b080a7030a3ee60a380d30f0a1e8a7dbc3d906453ece28f85131f6623ac49483c907162f4446988d111b21f6c60c88090fe21d642a3836b06da3bbc20e81d1027e050c39f878101a60cb41804fb591a21c627d9c5130a3e0f241a0838b17a2234c46888d90fb6306440487f10eb20bfc18085470a960db4777802503c6029401c841d027e3e8a7d8c78101a53eae27884749e77192c32048b188fa3cec4ed89d71162273279dc6011e623cec523891b12b2271450f8a2b0692144c36f88af115a2ecc41c8c150a8e152c20e838b18da0c040f180a50e9617fc22f8a009ec30b8c6544f3b9e623d8479d89c09ec33cc478788d3173e3d847d58a269ec323643ac8f610fe22ecc28f83c90682) (q (ReplayFast.packedGroup 6 0x15cc2478c6b189e1c6c78485b70b7616f482f82ff0fc222e482e505f8ae6123c6358f090b7a16ec2db83c9189e1c6c1c5904f194a417636f8951131241743eb8a790fde0c8c7b480ab06d9417681f8301018e4172652c8ad117229e43ac8ca4a0bb25444c48f6920ba1f927b4c3231d8a3da407d505d8fe20db43bb836aa04710ac3104f098ae6313c7874bb5976a17a2627c8d30fb63fbc81f88d90eb223443f883c907164114202836d06d60bfc18082d9189d31ae2b98961125227041e4838b1e121b7c38d871d115e16f42dd8bb30fe240fc180836d06d6031c3bb448f891e0cbc6354f8f90c23462635c48f20be3e3c82e871718d61ffc811505d891e3e3c63588d31e1d415e21d86129f1f415c0f783651e1e16ac82e85bd20b63e3a82ec05d00be04441db870ea0b7416482d868d1522397282dd0591cba166c82e4f8f8e1a0e2438b8f8f0e1a0e240f581e30ae640fc18080c705c61a8c20287fd0fe20db4583836aa0af415c1ee905aa0af15cc82b5063819a32ca635c7db18d5417e82f8a6ea0c3159c474505f891e0f2446c87592045417653a8a2ea0b723643ac9044a0b324243408910a0af234c46887f111b21d6482ac7db207e0f241c5840505fe0c041b6836b05b20b7c0f180c7160d123e82485b7136e123c19586f10ace414e1a18994a0a337a4420448f92c623b482485ab0b6e26dc72e8a910b3616641b2848f0d321c5c1c5904d132a413e0668eef176e0c02826c5670ab6156407f80fd02ae1644274842709563c5c53a904b84de199a247c8ed12c615cc4b088eb125241242de85ab1cba2a4413f83c9091e1c6a824c3c90e3a0cb4784c8d90eb223443f888d30fb60e2c1e4892911d625842b982ff208a3c2424750478a16152a822c38b036a101a784c39305063c22525c0f31329123e46987db207e23443f883c90716292c1b6836b05fe0c0405381c9028e1e8c3d287b10e8a1d340fa8435091e19cc28184bca087142c404503f872a40be0678300989f031c0e48b06949723643ac88d10fe2234c3ed83c907160db41b58301080a029c0a382ab1e8d1e5623e87951496313c5244ff7802a004401f4c4f9fee270c52285bb0b7a0d2436f88af176640bc4568a79116a30a43f88c4f0e2e40fc1ca90418602058c1b6503f8d322ecc4e18a450692245c4c6895520820c0c19183211d8a0294108821b14c628ec3c187430c92034c4ff8455021e40fa820c699138629141a48917131a25541908ec50422086c11b8a6314761d0c32489ff08aa40fe27f8488989f270c52283490dbe313c4564ff18c3e186c0ea8ff0a06f1e843e6826706de029c0a350358d0a1882819c4ff1cbf01142454a4b86ca292c48e8993138a2844523859506921c3c3858e5d07120a948208a350d0240cc1db4a4b9496397c5064f398ce6140c3654e5f936a0d2449c8971206e16f42dd86df115e22e45d987f10eb20f241c5903e94973ce41a08f390b2a1c3c38582a5071230141b290351e1e16ac72f858b0b120184040898b1496410429d897f0d02357a820c1ef169540e60f78612a06b15cc7dd4f3993823ce42ca8c0512c639745afc5ab1e1d1e5623e85730f2a283c4e18a49065e40d42d585b7143a400456a80ed20722d7c519864b2077409451d4b5f865e2d7a81cc8d30fce3eda81ad03513853f7634d8a3a9f7723643ac88d10fe2234c3ed83c907163eea3cac3650f2a264c3898a108f2b15cc7ee897311fa26d44b88939206e16ac2de85bb0b6e280c72e8a9120721e54503868d07920e2c820903b0e361ffc3fe87db0fe20c041b6836b014e058c3bbc2b70eed41061c588d311a223643ed87f10eb240fe180836d080a3bbc20380a702c20b6481ec0d30f0a1de281cc32b068e1bc42b3899c8f2b25cc47e90370b5639742cd87950ffe40e481dc70d07120f247b24e5d8e1e3974385479583de23f44b987db05fe0e243ca503994ea282a81bc573206b0f247dec38b06823ef438e4fb9814e3ee27eec3651fba1c4e2ca870f0e160a946028e5f0e261a04345806f206705c40bd858f0a76401e2758d5e9fbb1654387870b054a0d9402e83b68e271654387870b054a301472f871302f601bc562858f01663c42389c2a50b2a301429d84cb089a01bc2128d8088fb1c4c23e89db13b2272c4e785b1200e274481889cf0b623f7438c503191ae3694816cd191391401e2d8892d11de3c3c7acc50d11a6234446b8e3d101220dc6d285230bee17e42bc85770bd210f40a184d31eb13e5e2fd8f5f8bfa29927a2c7f511b111f6389847d1e8a246c4ac8991138a29245088a2b0a1a3e5c52383490dbe22bc5928bb30a463d7c51a900705fe0e245778a42a00f10ac0f086211fb71a045214f5f83de3d7a7cbca110a1a27147cb8a351f0626b41a380cd18c621143f08ff89f4f108c2b04f838ace1bb43258f8314793e5e0f79015135a159c378832b07863e2e7cb892a9e8b1c4c23e8f45200e0d247d385b10b7a16ec5028903128225e45148f8b14421b7c45788ad164a2ecc58a8fdb0ef240b441c85230a4a105c0638745039631b2817c3491fdd40b650289411206143c288874503c631b27c5c3490dbe22bc5d98bad0db207bc7c5902b860640a636a85210c1d3e9e7d38f44a00f401c5078a29148a16c4787850d11a6236471e875918c626ac2b386f10656) (ReplayFast.packedGroup 6 0xd2c1ec90cd21521b7c51390cb219a25e44a09041127e288481389a1215e42ca813d0cd1b2222fc58a8bd1204e284a866c5b1216542e65b1871ca0671a6c5044749a17227141978749217227142b9834b078640cc865c7e11196364285bc18d0156051a819d0ab148e41044c8891b072e0bfc7f78301127e078c51a8d91118a22fc3f38e290fde0db41b590cb206642da865c0a701a61e043cf8323031a051a819c0bd03c228448198c451402011427f90cb0856122a865c48908be403c51e50338a7210ac8198a00a18b065c2da8a62856b0ad413350c395ce0c0285cc7490ae60d2c1ec90b9136a430c19590c50e3a234c5cf86db1382414c864c5690de1431e009885aa18b0cac2db89b71e6a2dac4e050c3a16641044948961072e16f42dd8d91118a22fc3ed87ef162a0c041b6836b0e36029c3bb50c18fba30a424050b9865e42e285fc013114942e682090b8a17b192c80050b78ee242da85dc7f106d941061cb9040a17315cc1cb90b91b2142de84787d3216d42e646288bf0fb61fbc58a82ff1fde0c041b6836b0e361c740f180a7056e16f458350b780ee099a85ac6df12a142c61978397216241061d488c5117e1f6c3f79040a16342c4859c71d214e2342858c93912e215cc2db8d91215e280c5b8907d133942be2dd85bd072e364446288bf0fb61fbc58a830106da0dac38d80bf0eed3d367a680d2a15b0d24855c6df215322bc853cb711b21429646490a39b4a17b2850c1c90506099a84fc0a50a2e152a84ec4f90be11dfe01180210efe046281bd03714c5426e245896ca1331f7c5d48118a12f0bfc7f7909583c629fa849c5170156152a848c4470a69423e7f783010e9a029c846c7a5028d1d261a58749138a42261978d91118a2e7c3ed8e3d1322256448d83970dbe0bfc81f8fef060224fc52381e3018e033451a89ad1f06287c2858cc51012105c39f876920ff10dc500474986960f643a4505b918a22fc3ed88090fde0db41b581d104ce015c0f58147018e0c12801c8c5117e1f6c3f7900306d91d266c888bf162a1c742dd85bd0e360e5c3f7836b056e0db446287db1c7a15cc5e58a990e922584494876f14c61e940a380cf060a14940e490148e930cbc3a4504d819e0c123a4c71d0b7a1c6c15b87db0ae60bfc7f7900303c61d22801d03f0602031c0a34a998a222a62623cab70f552ed6271854688fb16ec5da434b86ca11f41a589db12ce276462387131395311e4ec89af188e275c1e483352006259c47885ab0b6e273472e8a91209a265c0de907f0e1a0e2482d50878d36274a83fc68913a941364b388f11cba2a442cd859906ca159c826855b0d3229bc0768db0a0db032c08e505b880e200c6d28b93972617ca761c70f0e1a1a345484c4793b2259449688ef135e0f2462386db115e22b45928a79162a1c6c38e84e50b7a3cd482d81e503da3b0c3ba8a63202a317c291843d086a1da40628740a0b741b44e450558876121a749c0a50645311e4b389af1e6a1b7c45688b9162a1d6438e85ab20b61c341c48f648f2b17e42fb8740891f16dc823434b88fa1e5424789c3149241544d5834b148a03341a38917131a25542b98e9306021f5c3ef87ef162a2cd462381e31e1e16f42dd907f14c60f6c1b582b70e3541fe63190158a1e14443a04c47819a0d1c2b9834b148a3a4c18087df17521f5c58a87ef131a25541ec836d06d61c7438d8191056e16ec53187a1202a311c4ff5015832206e40a38511202940863ef8b350fba2aa48344e93819a0d1c1ca907f07b2408450e85b70a163a4c5e8502183de28cc84381e1122e26344aa851f13fe4084844871b11a638f4293908b8856187a844c6991fba417e79d847115a1408628785112042417c21b883b0a55421e3258a3b210b1a6c841c21b2103344c38d507f868e033418187df166a1f5c58a8a7907260e5448b898d12aa0f6438e871b0b7a16ec19183211d8a03bc10990678eea1de43a284310ed10d2e0668347131a25542b9834b115e2ecc18183d920cd41c60ed8278a0ab270c19789c30ae641c452283c9071641fc4958a33210228745e888d311a223643f88759208a4152840c5670dda192c7a18a3aa0ff1f5c5d98b1517a2287483ec56716ab1f9446883230e3a03b45aa505f94f21fbc58a83210e3a1c6c76082130b76417a83cc7c1047941c64c689550dbe22bc5d983c920ce31b2247c79508fa123c4e28341078641c44d690778716413a838c3c3138a41c4523899112b2246c2b9838b20ee287c83c82ff03c241ec4958a34a0f741ec7ed861ca0f7192c7a18a3ca0f30e2c3eb87df176629e43f78b350ffa0c8c190836d208a101c20280f70426058416f8c4f028d41de1c58f83146a3f9c49550758a16287a839c843197141c64c88959123615cc1a486df115e22e45928bb30fe21d6481f8fef071631b418081e3018e313c1e1904520df051c1b64c4f8f461e943a284310e99123e2478c4f20de3cd44e0506f8682313a836cbad164a41a2835c093012e0912834c43b0a461b5456d4f098dbe22bc5928f08a0cf1b7c4568b150e3a16ec2de871b115e2ecc81f87f1164a078c0128c6b20be143c2919065882e20e282fc7470e8a1e943bc8147056e0dc282ec7750ed210f42954f098eea1de43b484310e8a31ae28880c718bd10c628784310a45313e1e4838b209e))))) (q (q (q (ReplayFast.packedGroup 6 0x329625f844c989f43ac29d4c3f87923e0a1cac777138a329419790cb138a42b452383951422364446287e7072e271482089ad187e16ac8a08e3d0602031c81f899112b2246c2918809082e41fc84b4c3f9236271457281e31b22231471e903f13223fbc4ac83970602031c62788cb0eb2446485281b5226e22fc40388c51c7a0b641fd90672006134c2868576872b41ec4e290ad148e0e5c500851f1322256448d8c3f0ad231144d685ad0b7216d475e81bd072a13fc6c88d4b0be50e561ca908f14c60f148724c3f95ca0e5c18080bd1402271429c8d91085623144658e290eb244dc11c848b0bce30fa83dc9c514023fbc83d50a5a14a364283dc397138a26444ac891b1b22446446488cb09fe13e46d28759224617b489b8743036a0b645314ca58eee27145248ca507160b8c89f89c505c60e2c89a89c506820e2c17f81e120f5450e22f8480a283142c50f85670ab603b464c513f946a44f689a892aa27719cc33a91398ec21db289bc923138944d65d987fd124544ce3ac886aa2632bf4240512f8bd244b60c585f2a257140c25d86caa047078481151298a1a148a893c26302760dba652c777138a291c1a4838b0dbe22bc5d98c6d07863292892c457223d448e0dd85eca23b029407d50d58bea28f27ddc5650a6d3ee62ca85368eef1ddc37b83971f7225844948fbb1b22231445f8e3d0fde2c541ec90cd06da0dac38e8af50e36064415b85ab14c61e844dc813b136a162c2c884c10b52057c54c81469f773ee43bb90fb07b243347dd871d17a216ac4db8ad5216303b47174fbb8a3e3eea82dc06f097e163a826c50513653ee63bb839721f63ee41ec90cd2162364446288bf11961f9c3f78b150eb20db438e8af50e36064486a904d012e248a826c8bf0fde0dac15b836d118a1f6c88e807b0ede298c3e987a520b6144480a814703c64132858d0cd21622812890c44b0c4141061a38c5c9f7b2f7c1804fb98eee0e5c28f8fbd0b6216f41ec9121065e41046c888c5117e1f6c3f783011f720db2890cd91068e232c3ac90269f7b147c1ec90cd1f793866352845d1c322fa288fc5150a8d447601180250609446e68c8d4b1b2144666c88d4b0bd141de04c8f289eb3153c57ecc15103d1dde87d8f9d1386258449483c907162bf44da8f590b5616c42dd85b7136e41244ca85670ab603b41968b5506462ecc3f887ed207e1ddc46c871aa0930d0c83b4f5987160f2449488eb0e3a23443f8883706d6098c82489b90a1a15dc24689bf0cd61a047ac89baa22f04d409b8175037d2bf687d8f9d13860d9457e85ab0b6216dc4dc89b70b2a158c56a858b0a6e068405b90eb01ba055a57ec51f1f3a0f2438e88d311a223643ed875921ee445c4dc838b07921fc41b68143027e0dac1968d1505fe0c0415981cd05062bf288bc51f0ae63eee1968fbaa227142c2a35037808a444a7cecf9d07920e2c1a082e3080a1ffc3fe87fb0fb61fc458a830105fe3fbc1b6871d0e362bd40b181e3032216c4351894112f240da7cecf9d0ae63c3c2de83c907160d04171871b080a1a8c3ff87fd0fb61fc47f7830105fe0db41b580a702c6078c58351158a0a1b4282fc64b20bd444e72f8489085a11aa888c6650e0616221cac347072a3fbc3a14def9bde1912887c5b1183d443646c875921ed442e788858ea21316ac2c550eda1da16223c2c78501a5441e3109105918619aa881c8c30c3944060678cb8a1ff140c2f450fd830e0c8a87dc739021943e628186d0a1ef0f2487ac38b1ddd43ce09f8578a00b12248028e5e97cb08445f250f1808a121a877d0eb0b1d43b60d2858ea1d705bc05980e2a1d3138c24050e782de14ea872c38b1dde0db4871c7f10ff943865d98b54a1bf01142449005091543761c5836c9e9300e40198f4912691dde180836d06d6031c0c88776a1b71a0438850d988aa122286bca991ed1435601a8037065131ce3408620872b0e5463950d38ae2156a6fdc04709110d2e1318666821b0d2c0868da3892623425d0d0b71cc524fe3518ba0821b04341a589db1b4637ec4e5893f118a1f9c78785ab0b6e27342b18ad50de203b41958fb6a1a30f24813493f9e1e24fc5374da3821a368c4698b9f0db6275a6d1c10d13ae0d2c4ed8da31e1e16ec2de89af06a61b7c45a8c290f8a22bc5b88965125a23bc37e86f907320e6c1ec871b21a2298c3a184b90976397c4e450d185620aec12180451391368e4cb89d71bf6272c78785ab0b6e27342b28f3507b21b7c4568a791b45433e076855aa167086c5a84dfb9bf6422619a89ae927f1bf437c8399073624fa6fdc965125a23bc4d78dfb13ae0f645c188c5117e2dc471e87e7162a2f4438d871d15ea27342de907d132e0c8c1908ec501de084c5318779202a1d144e4842d0a45409e1c88f83837a101a786c967002200540098898927f16ec2de8965125a23bc351874994c619dc3a1449396e22e0a086c34b0e92409c4e2832f138a0e5c6c888bf0fde0f0c515836d027e050c8448a111192369440388c5173e38a43f387db05fe3fbc180893f03c628d436f8a471e1a124c0868322892726444ac891b135a034c7c187810f0e287c39f874d0a26124c2bb50af9a322802786c9c50b563cc47c185630ab2115478650278e920d2c857832f0e920d2c81390af93720f6486650a991a6117c6f950278e92) (ReplayFast.packedGroup 6 0x3c006800b005a187c310864b0ca21b94337886d10b6117c0228505091230a47148865112a346436585ab0b6e1a64395891c96570bfc59585229ec710f421a8a7e980b002c006800f1ec6229c4808c0511fa142c90688c5118e38f46f485232422242421d889ea42300bc007800d00ce002c01691210c3e19bc32888f91952483e171885aa41b003c006800b17062164176920b98422262904c66f0ce2188448451ff8a16003c006800b1c7a3064686852308762424325865110da216c22f8c61043616ac65f8634a3f31f5445f4f63a3f22474480800f001a002c8ff8f63113147fe60288fd0a1616dc6e888e9005600a41ac8c1f11a6235c60c8da5208e03b4901812e9ec747e448e8901180a23f428585b71ba223a4031802b0052003c006800b065a3d8c42a9207241204bc09886e90e161c3c337838923fd482678081090342162a903c1bf033247c42c552058b6e142c46e801f184a234c46b8f7f1c7a30644048da50a8e17a426a8f6c9ec716dc28588dd003e30947b18f7ea40706bc2f652018d5a3c6a8fec4eb0b1d47e639a870f07121c2c3378901180a23f42858063001e003400591fd23d60bb41b988990e5e0cb478091f123fe223407981bd19a247e442851ff805600a4007800d001604c409786eb06b6393c47c885b121207bc21d82ff163e184a8f5c063001e00340058ef7061247ac718888ca3fb1cd4387800f001a002c2d585ad19aa1cbc42a837305a6162c8fdc1a307cd47e619b800f001a002c3ce87ed022e0c8c06683c323ef23c41768858a3eb158c7214e319dee23d44a7838907860cdc8fa8e3091cb2394007800d001603cc19187eb101a3344823851311521c4c42a51f5837a16ac47c8d1923e744cc2034e319dee253c47a83c307121cd4377800f001a002c66a872f05a60f9c04581a71c6200742b0863908ed38c60de833701e638c28f5c7350de200ac014800b23d6159c780812f23e3067c0df51ef86b247a41da83ad0b2a1664088870900de00b4005800f005200ac47e91210de224242b388f9120210ec285852310762c54612891d23d63c042eb91ed837e04ba8f5ccd50e5e0b4c1f381a7033a04ba8f4c94f0e1e044454851e78cfa0e8c38051e58d0a1a0c03751e3843617ec19280f70e8947862a68e139c2618ca8efcc070911477610d80f308be011463f884d10a21f143ce87ed0486046c1fd832695fb117c0228c7f15fa12228edc46308ca29928ecc3b3076a01ba56ec70d0e160ecc1da8adc90eb1c34385861d02fe21d28eac3af076247528ebc3c323960c8a8eace5700de132c38551d38e261654387870b075e0ec4265806ea3a3143463151cf829e163a8e6c5b51e45472e41c87e4a39303cc4d64a9b86462a6c3f251c7878627ba8e2c3a11c3d470e4e291c187223d0a8dfc6cb237b2c2c36e51bb840a18728dcc3a1068246de0f791aaa36b02d41798040a3670f3c7128a6aa3632eb444951af874a06dc20651ad8646464c1e68774a3571f6c17f51a998ae359c66351a7896610fa8acd1590c15468e2fc880894fb07a453e51a1874e19f437d519f8bf220e28cdc6710bea1a6c8d0871b233618bc43e8d0d16e2225437d83f30d99466e3388e352335465601c9194a3371a6c8d0871909c2467c01c871b2336065c2fa867122aa1d3c40e91a3234b182c55488c70df1468e27084110b6e119a8d0c6710f85467e34d8671195646763388e34a32b1d0c8ca519b8d3619c415c82af17a63594366519986022cac29251978342040a8cac4e1032e298a8c9c32305720c928c8c51508ae15328c7c0bf0601463600980150079462e2e28be8a31315742778bf4a30f13c45fa509b8132024c84d51858b8228528c1c50d0af14606850836aa2ff1a8422d8dd296872d0c45f4d9583c236528bec0c70e894266011802104762be484c88e6a2f7046c8bcc79d10a145de33886d2a2eb19c436551738f3e42da8b8c8bf100e15da8b7c7f5119545b60a1813f01a545ae16e840498bb0d0c62e51698a1626d28b3c2a5076d4596211844ca2c7109c2748474a2c3343460c914aa2bf2cac293515d8e32456e34d8a36a2b32aa43d551579bd21b2a8aac099012e1b428a9c3db22a31a8c38d4b7b8d162dea8a7d06b03de25f28a6c4550a02451e21b8480a1f72f6c504507d807200d42a64a87950e1da21cac43d0ce640e2086c39513b626bc08690fb0792368c2db89cd1706232c5b88759228e265c19a907c9b470f246d1871ca297117c8a4c62f0daa151a8a3c34d21a145161cc9141a26e1da489fc6770df144de1cd86fca26b218c7138ff50ed10e661cc91118cf21bea872c42b198940166a586f8821b0e544ed89af021a0d944ec90fb07920b8c87285ab0b6216f42dd85b7139e27242829005220737b438d50058a0a26bc4e682e312ca24b44ed86990d461a6c3a789d5103a444425284a7200a265c2b383e90ab602e407f88991e1a077c0ee82d50cce0a7c1755005a14a01143ff8e29200943964d7833507921c7446c875911aa37a44d782e312ca24b4477840508160e3c1c681b51392141465486d10cde1a64351869b0d4227544e98a630cce1d0c461867313a2192c30e50ad8e8619cc36950a5869a423e0de840aa0ff14440528c5ea0f713fc2f950418cea1b3210ac5fd042a18c2801d1030ccd3fbe29a8f83884a)) (q (ReplayFast.packedGroup 6 0x397c718caf310052436007800b001a061c4788359111a023c8fa88fd037a38c437382ed11ea0f0c1ab885b06560b8c870840b121a1ffc57b8e29121223e4282843b1cbd43860c388f1001e0034005835710b60b8c17688f507860d64446832b04360c843f487c50486011444f4e31811e47d447e8e4f1212061c47882ed11ea0f0c007800d00160d5c42d83591c62223280ccb71241938c617188f9214a1414022843b0ffe2cae714848a830f023c5958e3111d2159c80c86e7030e23e280cc063005600a4493c139026a03fc0df4187811e47d447e800b001a003c49388a71656141471888e90ace1cd448e853d11c6237472786f312120cac1ad885b03de0b8c1e79019018e033c87082ff073a48a44378879175a29e43ac88930646102c36881870d423da2914c1ef11c6237400f839523fe2b6a8afc5f70bf21cfa80cc1ef2032457a718c00b001a003c44f9229001600340078927114e023c8fa88fd00ce00b421d8e30a04307bc8108302a45b0194014802d2457097413082c305cd48a604791f511fa03340de921511f12cae0478b2b0dda003c005800d0ace22348fa88fd1c9e242406688f9244710ec0de92158a0a2efa8afc8f920c307bc8304b2b801600340078927114e023c8fa8067005a2cac718506188762b6c18186d522bd2cae595808f06560d0c83086f0965723e404791f511fa10ec005800d001e249c4538b2b0c9e21b42fa9213111a033490a860b0cde1c341c488430a55485643b8b350a55484e2b38fa986b61bc2595c8f9011e47d447e800b001a003c49388a710b607bc1718b2b10f22eb43f088931f520bfa595c1ef087640e456d866f0daa1c341c48b2aa4231f146bac2e3047933f610d823c924f003c006800b113e488c1968927011e47d447e8063005600a490889091aea1b9c90a80cd19f935d691186f10742023c8fa88fd2422242421d832d124e003c006800b0ce2484c327885b03de35d481c5213801e0034005808f23ea23f490889090876249c43686571ab60d6c43b888d166a03349095227898e48960458476a4234844007808f23ea00b403391210cde38d2911c32d124e023c8fa88fd001e0034033800b005a159c47c888d019a485448491210cde38d4908c08f23ea484290ac00f001a002c21d852b1082211455487e1060607bc476864f1ab621b2493c08f001e0034005892706561bcc2b383311119484e04791f50a5623f2902c6d50a4d249e49387db118a48328ffc5f70bf229fa493ce4f1212023c8fa88fd001e003400591ef019a23a42b386f306b6216c1d08926a3df0e8418051ed9bd232a28f4c9530601330e28580cd1986334282cc1ef05c6403e8d587ff08093bde2e08c1e9c6338c44844cfd91d2301609c8135033606fa480c50b19f923965e28d18811f2404047891d001600340079213114e485460288e50b2a390c2b48855111a144c6e848e5a42a00bc01688fd0a1623943818621121223e421d8fe11a31239647e850b00ce018c2d19215001e003400588e51ba22232718c60120b24482472c8fd00ca003c006800b23de481444c45eb887607bc41e408f9202002c006800f2426229c90a8c0500c600ac01480670e6a403c47282ed11323c042f58e3111fa168c55085d50bae23a404783e323e21cb409886b70dd621b472788f9153e2422718c5eb06562404602800b001a003c90988a7201e1cd490a85951c8615a442a86eb11f222342898e4f01e6334448488510fda0c94191821107821cb434c84f308ea1914436845f0bea38522f5c90111ca3014005800d001e484c453900f1e020bb444c8735242a1bc42f5886d1c6216542b4885511f22234289845f18c20cc40798eaf10a2086c3f688ed064639ec1e089090e5a17d434c8e149c630034005800f05da2264031802b0052019c47e85a31542175c8f688e88bd7002c006800f2426229c39a86f10dde2404602900f11ca3c041768899242a00ac014864f11f2216c2828e3111fa15b48ff812f10c606bc2f54e31865e1cd4007800d001616542b48855111a144c0798cd110a21fb419188a107822446355872c91cb2404602800b001a003c90988a7201e1cd4031806711ca1cb427989110d561adc04785d70b46390c2b4888d0e6a019403391eb1c621c343758e4f0d252446005800d001e484c4538901180a403c90a806300ce21b448885d710aa168c2898e430ad223e44468c6110a21fb477b8e3101e60cac1ab83250436216a488c901001e002c0069213114e403c39a88e50e5a13cc04786b3122123964808c05001600340079213114e403c39a921500ca0f040d592230bbe3bdc8f591ef23d2223419588e4a4471ca40068f1d1221488623a8648a01f1cd4032802f00ce00b466a922324421aac8f5870d201e1a4a910d223242a003c006800b10da488442a851319fa23e2911c7350e5e335416983e5011e1ac44885215801e003400585ab0b6e16b448e88550e6a3354397921505a648841f28381011e13b42c852218e6a1cbc66a82d307ce47ac04581a30e1a1af432e8590a42730144808063001e0034033800b0dee16a4721856911f222349098909243f19c428286f9119248766d28db8a43706f490cc3a10be6352c3805215801e019c2d585b7123a1cac39786ab0d6a1adc90a5217a00a346290ac4ab011e068c2c85213805e) (q (ReplayFast.packedGroup 6 0xec482d52df871202f41888899068a0c0296ec00b0106021c39c85e525b7158c78b418786a2061a96cc58b15864b5e0b88156a5ab16c470552d3985a2292968c27d054d4b3e14a8278a593002c96452cd9d9622825a5c33316954b2e355864896370f3c58d52c98d321a6c4a5886ca58f1a6c2828e58a3db47b440052c58b6e142c6e852c38d022282960ca7511414afe2e583d30e414af62db85e8a57710f421a8a7ca5731534270854aa56f07bc18152b583d20c0a959c0f3022d4ac60668b30a197432c57250618d5e48ca598c43b16624182957c39d03e20c1a956c45f2557144c954c5ad0a8d4a9e2e9855a85bf0b7c0f6823ca54b37a466352a38716387a94fc513253d4a8616b8404a53f17042a5529d87123bba94dc5c10e394a6628985ad0a954a5e285854ca52b1624949c4f30cc94a4635885d50e654a3e0c4818b0e394a366b286d0a5170b8c1d08e6ca513101437d928796e21ff2941c2b925054a160e382fea5070ab420252818a2220e2902c43b240a2a1293fc5f324fb1b24206527b9b4e200a93cd275080d49de6d28dbaa4eb2dbc3fe52738a1a1492938ce3d198949be4698c24a4db03b49254fed873a3fb2641c46119060892935c39d05fe49a61438404a4cf1dec1ce8268a4cb08a432352638aca14e289cd139008d4986270862e99470cb446288cb0fb61f9c3ac82ff19460c7a92fc7fd24bb2dc4610525b84ea19b292cc2d307d9495e1d083cf065a234c46c87db0fce1d6417f832124ab08d4929c3a1080949460848f01034e1cba927c32d079a03e4191509583d64252817c39f205d2e7636f8b9d080d49362e4845b0a8d492e0d7813098df0cb41e18c6ea493066c08452478c9e1bca922cc311841490e1d080cd246d485621d9214908703344218c64a47b1bc4376865106b948de18087db241323146105021819a40828fbc32523eb29e442f50ab845a19221f0c3e10646065438e4ebf8cf61be2721c0a702892e1e1d39110923b0f840788322921b336c2a649098b2a14ea3fbc74d0fed23f62fa8ce091f30ccc85548f58fda0c92478c51314b923b607c854a91d311dc2b048e38bf62aea46ecb870db905a633588a0811f0f042d5873280c70f1c822402f87ba3afa016c6a10b921c82015c40b02d21012014c2dd1d8a1b4200fc4b71989003e006840702ce32e2006c16b1971002e007800d001623d4007800d0016023c452923723ea22dc6d288f911fa24344568a7900c60c8c0768321115e2ecc59288f111c62374017802b0052007c01685f30bd206bc0c581bd037623a4097891d1d420b8c1ff88ed06aa226417f81c720ce13942da91bf01f619bc484878c923b48dc8fa88ad14f222d46f488e311ba00bc00f802d0da21b4c76284e50cde298c484c6210e8619cc484490d80c648dc8fa88b90eb20b848fb840491f34824017802b001e00340058e430a76165442a85f30bd206f42d6923c80c70034005800f00c623d6282889e80c70f3c48e806307821ccc34c923723ea019e45b8da5116a37a436883fb0be5019635085bb0e31018e031891d0b562432031d2372412003c006800b00ca490c33788a1248e018c38580670cca19ac359830986f209e2033c00f00ce4912031d247071248dc007800d0016018c015802900ce1c8c8f886670cca0de427584a911ea0bdc2eb85d107860c2408488f9025e23a2923d209001e019c38687110e461994922c4eb0b0212a2921d1f5116e36942d5912323ea22d46f4924305c232a4007800b001a227a8fbc00f001a002c1c6839d23ed490e8fa88b51bd222b453c923f116e36942d585e923ea22dc6d285ab11ba007c83b9241836a17b291fc2dd1d8a1b32904c00f001a002c90488a6a2ff17248bf5209a412003c006800b011e3714452507f8b5a346280cc3971aed3b3628285f291e3003c006800b011e229419c88f099df30c437d48f1801e003400588f101ee03bc00e88e919de22a42b28e4299df003c006800b011e229483f88f199de23f4007800d0016023c45291f5115a29e41918c6b11e20bb41e188f499df003c006800b011e22948fa88ad14f20c8c45b8ba9182a00bc0158e430a764064453859510aa0f0c28d885905da226467785ad003a159444681bd1d9933be007800d001633bc2a5923d91d2159400e5019a3ea4064457523b8e8606545315209805e00b4904523983e20e7417f5237801e0034005808f0672229291ac3df1d8a1c6a919c2750ccd48c6108922f879e0c82916cb251072180c2915229837217ca8fac00f001a002c04786df114947ae0f78cb5996a1b72727c1ab034a0e1a4a7c0ed035e04ba486c00f001a002c0478d2b114923e6007800d0016023c4528187837a101c3ff8b9f19ad023e0c388f1121a253c176806300ca0ef48f5891d11ea003c006800b011e47d447e88dd003e393c476922d0c9e1944436890911f217d434d920d887614145378e5911a619d44398d0d1012183c74490e1a01a40de3d681f29c9f061c478890d129e0bb40318065077a47ac48e88f507860e2404791f511fa14f447188dd066a0b8c20288bd0ffe1ff43fd87e71c521fc458a832306da29bc57a8ec122a602ac7b48779103623e42829036921b061c47882ed11ea023c8fa88fd001e0034005835906ae223442d83c3121a1bac47c8e4f121210ec1718505214a) (ReplayFast.packedGroup 6 0x4446cf897327361f644af835b0ace04e49c483f916421cdc327896f13061b0434d85f5236219bc4c386670e220c5c1d6907104ad1f669cd86011b3e25cc03f807d010206f448e85ab0b622ffc9ac88630fb14d66085811100fa38a44b785050876120422a856126b2040a48ec337037a0f3c60f88d311ae23643f38da50eb2448c2f8840b0a0613f448e9386a73b3064937539b8c02367c4b989770a160f3c4b7843b273620ec291539b8b6e2c5460a872118c2151c34c898308aa193c32053318d461b426cfc96f0a0a367c4bb939b12be15a41ad9330a73716dc1e781bd171a4e6642f85f09b3f044404f809b00fe017c03093090ac6388c226801b084615746b58d9f0de6083c9a7c64f269d4e5e3378ab0a72b02f418080df12cd4e4e15d8a629897111c62553918d82199a0c9c1930a954e3e2858b32a71b0e9437e538b886e148a9c4c09d0136017409c8137016203a29c3c91f012223848f2c2dd23c94e1633c82e10d994e0e10892eca703299c319537f8cde19929bec64b0ddd3b5e3518ed6976b13945da4b97808a0d345cb537b9c7a2dc49948522984f10ac613537997ba49ca70ec58b05da38729bbc1e104814dd605d8e1d26e70bcc429537187221bea9b7c4d709ca1b2a9b6c3cf154d4dae2538588a6d31a8c531536784f219b269fcd3f08094d96171840ca6c73324488536180fe01f4040864f25861904664821108aa3abc786535f880232a255fc43b157d49f693e85f0a6bb2a144b7535b8836148a9acc0b70b154d5e1458404a6ab19bc36287110712101255fc6db157e183a9a9c5950eb54d466199272a69f08c412b534d8db6262a9a5c0d50add4d26700898aa68f143459951a58ce246929a2c6e904bd4d0e37486e504c14d060de8db4a67f05542c751b18a0a10ec36591b10c154cf621d91a4a6772aa499cc8c714d54cde1ab8656a66b20e43f28aa6a66707741164eab8dba22b453c88af1766027c04e809b16960c040f080bd04b63aac0985331813a026c03e932287bf0f7c3518720971f2c545c7532f94c60e8c3a1532d88ea1902995c42b0c354ca62158c270df14c9e2db8d28a64b16dc29e8d05013a026c03e832b067e257c991c137027202c408453218b162ffa98fc0df0a6d4c76113825aa6371a0c222866509e210a298cc64d0d2d329652d8ca4a62f09dc335488f8e9e223a98ac6b30e6545461579150a627193c590514995be30548a45311829e0602987c83511ad4c3617186dd16161b32985c5d302a2162a984c5630a694c1e266817f00dd3e6e28c8f9aa60b20dc2bb91830e3a137c0c780a7057a298c3ca8838a6070ebc386530194ea0ed438752ff8452190a97ec67b19414bee0d48102a5f30bbc178905aa5ef1c6c57a928f0562298a97ace4b13d94bce01380250c25181630282fe98470f6453783210d32308a8fed1fd0b154bc6067912317fa32e2977c95f00260054008888ca5db0cb419052eb8a064af2974c17b01c54b9e7df89e0a5cb4b741908323043603cc4d252e3935e274c7a189c6a5bb2a8c50b52db80fe4b660ee8230a587027c04d92c184b6483e3758256a3cb0b843b5511f8822447a8ecc42b0a7602f408e847f12dd2b7633786c50e220e24206400b80162b728e9c00b23a5475600591d4a38b002c8ec518d801646325bdc00b16f546d600591e49d97002c7654875801621d27fbc00b236939760058e5c9d87002c7614f1780163fda626c00b1899021600580849e07002c781493b801624ea041c00b010500f6005803c810f002c043403f801600fa72bc00b1e2d010600580409297002c4a54d798016395a548c00b15212a560058a9480df002c0374a8b80162a2a53ac00b14e92a3e0058a8e99a7163c66785909997109c667807d010216ac238896f0bbe163c70e837b070a332c4c7870f0e4635e2665d2170cde334a38fc17f02e60e1a384c32f238905a6005803f00821c7c322886d2586483c4348709113e332c3878169114a416c2b48735003a2234451845f0a0a06f42db8bdb174e17c20b4c00b0e1205a490792cd0a7600fc020871f0c8a21b4434866f010a00ec36d88af175a2b640f092c100d2038444c8d2710b60b9c12d52c1801605a442992c09997002c3848169241e4b3429d885302f64b0238fd2c3241e1c240b48ccb0ad21b94966870f0a7605ec38f52cd89961132665c00b114a483c0b4866f007e010436d88b51bd2227c329850519961922961c1690e1214d4265844d241f4b0c0b448558b821c6238fc31101c51c26005816910a61c0c384859f259905a6005803d00821c7c45286db116e36940b4801d0ac216ac90741698e3e22940b486db116e36942ca88550b5a483e68c889e8e3f416c38f801ca0b7002c96d471f913e002c0b4859510aa16b4289803f0082141468c886310ca30646f48c6110da1914324864f0d32483c3684169801600f4020870b20b621540b4873511464b7496483cf0ac216c438f801d11a6235c2898c191b4a227c2a3800b007e00f4020803b08be141443685f10c8a06bc0de86e50dce04dc446416980160214388830920b6021c45292d90a7605a4970c4bf09510c2614b8308a5bf0a7417352d986224b7c55e8898a0b7002c041871125b21c2c42992dd0e6a229436d88af17664b7c29d905b05ee47641da84bf2215416e00583af06f6)))) (q (q (ReplayFast.packedGroup 6 0x2eb45d98d43130617d4305842b272a14ea6a1c7d913261804425870f00be01746f18910992f30e44b982af12be027404d835501be04e42b28c96987330e43ec89930c02212c385866f1a86259c02f80610d261c3c03f807d150a17d49b189829a8710ec28283330dba22bc45a8bad164a30a42458b5d88760abc48f88e1150a40e490285f90bee21ee02380c71d450abe1578d8c8e1319c438442af8c02212c706887b10f21d643878389066e06f420382af075a350a157ce0d0fb2264c43d8aa9116a1b6c4c588790eb206f4300884b0e1e0cdc1c4840707821cbc2d5840d055e1f8403f807d01023c3417f887b10f21f848c7886f182a2d744c1891f012223840f483cd060202f406689731c4625dc8ed8f229c1b21ec55488b50fb2264c6c687352699363643d8aa9118e36a44c74d898786409a56ec465239921ee5ae89830bea2b744c786710c1610ac5ca81e110f61cec0888d8d12c6383429a8d889c1b027c04d93429b1b07bc171896705da25ac1c888bc9b1325cc99e896e90f72b744c7887b269124be03f807d010229ac786487b96ba260c2fa8add131e19c43058b9503c2042c03f807d0102044443d8f0d1a4e24bc4b1487b96ba260c2fa8add131e19c43058b9503c206f443d896304364edc4b74c898cae1bba43dc7d9132617d404f809b06ae095c3788211191225bc4bb850508be18cc441887b1b4a4ed256ec7d9132618044258add13161cd43858d890cde2d744c185f5021601fc03e80811e1a349c56c860b12c60784497cd8d0c02017403092c312de10ec4b98537125e038a6c6cb5d25b536260de87d91326180442587350e161c3c19b83890cde01fc03e83ad12d633241e1872d080e1a64706880095bb0d445ae89830db622e43ac88b7175222d455b8601109617d49ae8d89037a2b743178d8d0cde1c441c483ad1a86101a6c6cb5d130617d48ec860a95bb4d745ae89830db622e43ac88b7175222d455b86d90c02212c2fa809f013606f456e8ad90c16078421591d90c66084429d80bd023a08dc6c64d898db622e43ac8601109601fc03e80811e1a46546c481bd15b93626040807f00fa3c349ae8b5d13061b6c45b8ba9116a2adc300884b0bea349c56c860b12c607846c4863323b306f48ec4d8996ba1b64300809f013608446c45195a6ba147c5ae89830db622dc5d488b5156e37a42fa891f012223849cf862f1e72465456c860b0d961b349d881f10822141427e82ad087e203c40a873f0eea016c07a8c84a32b2d744c186db116a37a479c8ab70bea18bc9cf88b90eb222dc6d28ba90c02212c04888e10cde19d43888389037a49f49418eef232a0c74642535d8db622e43ac88b71b4a1804425935d0cde1c441c481bd24fd1b2636485f2a6bb2d744c185f526ba25ca9b0c07f00be1c4433383ad05de09e25aecb5d12dd36a633886f89a8f19c475b4bfb803608b25aecd470c022fec3ec899300be01846d4898b276e258c32793610d2e2d744c353b9887646925aec07f00be020403086ab0cce19943218641084e089c838847510a612a40aa8b5ca6c336a44c58d47276e258c327860117f61f644c9805f00c21cd438786ed0dde1c2c34986ab12221cac32186410b56154c123936112ed4ede0de8505012223841a6804505c64e9412187c70f8a2f9c5d48af31002225408e8e5f0912233c85286d30da205ac21c8291057a46526d4c5051b514ed666085f0a767247c04888e101e203bc53253b18bf2071c30653af923e02444474d4792de14146a38c42911f223c3544d4792de141410893af0c92115432183371c522e7c24486dd008a351c4c553af8fb236cc4c953ad8d4e1c6c15c939ea7572eb4305492f803224ba9d4c01901c5343e68787209d6f3adc29153a79aaa1c6a9d2c045069a06f417185050be2218c4328be71c5237a41228e5f0c1232a29d0c07f00fa02042d585b117fe4e842c553a3897217ca874c4f921d142762dd909ca743129c606539f8bea18c29cdc34324854d662d88718841707541054ee58cea1da2710c3cf0bea086c71086308fb34e6c3ec896305c63b944008de91b361b42772c7d912c60b8c9cd860126b2212c19a83cf080a0e24388866f1dc94e6e9ac87d912c60cd49cd88d90eb223546f4860110960f3c1719355195225ba9cdc60126b2212c03f807d0102443c5ff8c1f130e16ac9adc5890b16129c9ba5359931e19c44c3807d00fe02044c790d917fe4d643ec8963079e18045fd8ee50d3237fc33384a7181a1f0c8848c1e9dcb3b9466353598c02017c0308696a64b0cd40f783a11ac7358c535487f8bea086c43f50d98f86443a6cfc8c514d5303603e805d181a005c13b8156981b01fc02f885302aa09e248ec42708ed1f6611983cf123e024447087d913160ce436e88ad116e22e458a8a791b4a1d6457a891d037a303420582dd0ef2298c3dc88710d361b14191922f01de08943ca81c7196d24764c583390dba22b458a88b518520f3c48e89730e36257c1e78af50466247c04886a3184a25dc2b2896f1d82307c28287750b561d742ac804721b124764c5851f123a25dc2b59324923b08cc29e891d12dd30361e785bd036a303248ec6dd115a2c5457a88b5185222bc59285050876122c24080470eba205c48e8b1d08d5247621d935a8fb31c54300809f013a026c03f805f0102) (ReplayFast.packedGroup 6 0x352439550e99316020403f807d055e25fc5948f0d0c9a187c0f0853b017a44ea6d9c111261243a26acc92f12ce0abc4bf864d0102356423a8db30c81339e1998ce69ab3259c6cd8853055e25fc326853d0ea249f44c58d5923b2339c320527d816a388a8ecc96708aa14f43a88d9b10a625bc6ac86df116a30a428284810856433605a853a9b370abc4bf864d013e026c0fd931c94b311d452c492f855e25fc4c9808100fe01f44b391d91e1a4334326892f118a49f45cf8d9b1876262a93ec019055e25fc32688c5117e2e7c58a87190d32190423890e92699481603f807d010216ac2db85b10ea24c82866d375219a25ac17a9372a19b01fc03e8081232a0f6445f90cd162a2ffc5e8871d0ea244228ecc2af12fe32342238b2898eb081463a5195872e1bea89dc333167543a6157897f01020444874853b088e214c23a8acaa1d30abc4bf805d21d215a42988b2901c543a6157897f0c9a01745b48b2106b6038a794c5691d570d6c3794d9b822216ac2db89771c46158c3798d6b15a9362e1e792ec92cf259c4c58963067a353a6b1cb4b1e19339e34c8d9b237d150e2a18cd0999707541164bfb84222d325aecbfb08e923d647a888485b7086c282804517ce1f9c714824304820c9472f848905b6078c208845d2765259e4b7896312ce257c28281bd104a369c44d4967822201fc03e80811aae15a47868a6b07420d0446287db272a14da3fbc89316e229aa3ecc5f5267915561d091e885bf142c71d42af85be04442aa896706220abc33787110ce2263a157c55505de259c18987f712c60bb44b587d913260b7c157895f16ba0fe439a898f192b0e449b88c39a50e25ea5aec55505de01fc4b383130fee08b405e82af12be0b7c6ab8973191a0bb43ec89930ace261c4bb896f0a1610ec29388411552182c2fa89830d564b2c2138f1a92cf0abc4af82df0aaa0d64178809d013601f409781391097159c08445558aaa0b7c08887d913261cd438783890e1619bc040807f00fa3c34300805f00ba018419683b705e60dcc10787f712c6387c4c189110d2515564c78671010201fc03e8f0d0c02017c19683a10aaa25ac179820f0fee258c0f78d628fef0b7c157895f013e026c03f835b269e09822aac3a1065a0b7c157895f013e026c03f9371118a1f6c49582ff12c607841ad826104ae193c96c42df90960f0c4b58d8b0fb2264c42583c312d61fdc4b182e313160ce416f86db116a1f144578bb3055e257c04e809b00fa07bc11e8303130e084410d80bd130604bc09c86ab0c920bd42aa810890971fdc4b1898b06720b7c36d88ad14f222bc5d982af12be027404d807f00fa02044258f0d03de0c8c6738302909746544c583390db622e43ac87f712c60b8c202838918ee0b7c4568a79116a37a44578b250c02212c157895f123e024402f8eff0e2202f406f866f12e6209466384d90a4a32e42888f688fef262c19c86db115a29e44b3821106421fdc4b58d8b232a0f341e589670422262c19c82df0db622b453c88b51bd222bc5d9860110960abc4af891f013a026c04888e1064a03b409780bd255e0c041c4839f07e63ca464a49678fee25ac16f8601013e026c02f825705da0bcc10747f7a32a262c19c82df0db622b453c88af17662c945d6860110960abc4af809f013a026c1e18321064608440768257025e078405e8c6d12ce037c18b871112e619bc902896e85bf262c8ca86db11721d644568a79115e2ecc300884b055e257c04f809b00fe01f4040832b05be25ac1e18321064608443fb896306aa3c34636838b18de07840f48301250606ec12d80a516ba0abc30080d30f02194c3da862504491fde19588b90eb222d46f4891f012223844bd82e3042e0e241c6838f18ee1c44794886685bf0d94195898b0fb2465436d88b90eb222d43e28de90c02212c157895f123e024461c896706aa0eb44b1871105c619bc36986cd195213642818c7705be4ebc3ba821b0eba012412142dfa32a0b8c45c8759116a1f1437b809111c20f2c10b840500560b7c1d5c7f7075530e6195898b0db622bc5d982f906be08cc61c8973205e2d764b788b5185222bc5928bad055e0244470843b0a0a122c5ae913b008d30e68ca82f906be08cc195898b0db622b453c88b5185237a44578bb30c02212c157895f123e024461c838916964e5429b856512ee25bc92785050052332c30484810916116c73380469873465417c835f0656262c36d88ad14f222d46f488af175a180442582af12be247c47087110cde48fc6658c39042209349768eab079a0e741cf83f320ee1b4a665d195115a29e445a8c291bd222bc5d687d90c02212c157895f0aca04ac4bb896f249e1414365853b0856182c87485f5275d30e602f8c390fb2264c8ca80610c02212c3888693055e257c66587250a6a14dc06a82f306fe05a4212866c999718048ca884b0e22017c3ec8993232a018430086930cde212c29a85370856182c2fa89830d5619247fb8ccb0e65465639d8c389d6f2e7c61d4ea3817a0c62706c0df0a75378e13b86669873262c61c8e01131d36361d08cee987330e44b74d43964a2eb475b4c978422392a61cc98b0c02212c282870b0cde30e44b1834f237a209261cc6011096262c387838900be018438586930cde0abc4af807f00fa020461c8973192e3c3419986dd115e)) (q (ReplayFast.packedGroup 6 0xb6c282807d0d321a6c3338983181a481403f898b0db62e7c6d9407f855e25fc040864b1e76400423a407d8052264c048898f130e1cdc16d85050ea2262c088807f00fa020438c88d71b4a17c40de895f1aae3524786925712c5044608882af12fe264c2db875b217a25da3a8c0291326141436d8067163102464c3807d00fe020404d842b0a0a00a44c9897305b60184225842501222ffc00d805f0cd609e41c28cd2812316c42868fe10bd100a616d809b085601fc03e805f010201844c3802913160444645898f012225cc225801b084a19ac13c838505da163c7868bff0742143471f86fc81230abc4bf809b088e0b6c014898b1916263c4c38d63130602045fa8505085601fc03e8c8d1e1a0e840488751228625da3a8c111010201842b18e230aba156405a8d6b0ba2214c37887231de5024619682af12fe0444410882917661f2417f830103c202f430e85370ca215a4676896280530abc4bf809b0122111c014805f00ba323447082f3076d024616d89870052026c03f80610896006c21283090cd500a616d89871ac6260c36c8505013610ac157897f123e024403f807d01021d4400d81c5191a077c17981d91e1a199c4b5861d068a1b6c34c83c30716196445a88ad117246fc5a582331bd230a453c8759051e07d40148481208a1ebc22e8a628ea30b6c4c38d631306141404d842b00fe01f402f808100c2238422586db084a22bc45a866b16e230a413c848108be1d44388898f05da308478648e181360abc4bf844710a6028c16d89871ac6260c040809b17ea1414215891f012201fc03e805f11c2018464682f501723c344b58279068a1b6c1e1866b0cce22d445688b909521a646f48c29156e29e43ac8b0900521204744904523b625da6b1c09b00fe017c3558a5b1ac6199a645c1111915358e0ef885305ea09e269dcbc5257933de5928cc4977b4544998475b80fe02044c986c10cce4e843324251808a0d34122409b81360abc4bf82db0c35026e157897f013625dc128898b0222192c4c1845f0eb60b6c3108bbd19ee151c2858973062614ea67bc1111b5a2ef603f807d010216ac2d68e1d17fd1d6e128898b055e25fc3ad82af12fe194467b4b778dd604c2128c09b12ee0abc4bf82510c9a2ddc30b8987177a4c9c4c94bbd80fe017c35586671186075c176827896ef0abc3ad897e85b70b6c4c34251855e25fc128875b930e188416dc2af12fe19bc3408d6284a31b6432c82af12fe08146c7809b12ee260c22f8505055e25fc36c8659040a1b6c45a8c290912261c30b81e1010201fc03e8f0d0db622dc6d288af17661b645a58389060609441d0898e84a30abc4bf90db0eb616542f98251022a257a04dc2af12fe017c2828bbd131619444b182db10c6225404d82e3104a1b443378699152a18844c381d70ccd02760228b771a3d026e4b185051a760abc4bf809d01360d642b38139104a19bc189862085b72ef44c582af12fe19444b18335177a262c157897f0ca2192c29e875126120b6c3f38be7055e25fc32889631c4e33b64af804519d9389e157897f0ca2258c32589830436027404d83590ace3aa409b42db8fce260c4b1809d013601fc03e805d01023c34197821b05b60c944af80ed0ace04c4074855d003211da5decc2b1779358e04f898e977b1b64282853d0ea22ef43378d6313261ce4385898f0cee19e484b89869ac72ef4337853d0ea20abc4bf8e270e2218840f0838900fe01f4040830f1ac5389e2828bbd112a218c36c898f0e7619dc4c38d190a7a1d4403f807d010216ac39586990da2389c2d785b30be606ec9c350978a7a1d4403f807d010236cc2d585b11c4f4d6c5ff4db391a60194431891f0122238471385f10e321d0c9479368977b2254282809f0d96263c157897f0d3214f43a8805f00ba261c340866721b64d841bc83b684a30abc4bf861b0c4209442b59388925f159c09c484ba71610b484b409f813e2ef237fc39723d1027e497897300fe01f4040809f002e006405a82f501720bc44b58f0d072e1bfc46287db109631744af484b855e25fc04e809b00be04bc098835b0dd60824568409f90960bb44b586f911961d6404f896319470e444bd484b813e258c425895f125e25cc040807f00fa3c341a392429097020403f807d1e1a29ac4628e3d0fb624bc02e80e9013e33dc040807f00fa3c344b1897300c21bdc2d482af12fe027404d832f10960e845358fed205e0bfc18081e3018e328c09885670dd625dc6cdd0e50c3d328e4648da5123e024403e88e101da04940848ca307960f341e1896b05e6214c20787410e7e298c3b484f70bd201fc03e80810b5616bc2ac8bff199f109c2c4484b80ba03a404e809b00fa212a5efc3311a3d027e040807f00fa333c78682af12fe19444978973074229ac46287db013e0cac1ad924312bd027e04f809b04c207844b3c32d05fd212e9c4884b025d24be157897f1b8a262c0888d9b12ce24bc29d84471a92257c040807f00fa333c7868651013e026c1988db310a608c417a825b12d607845728bdf14d536ce157897f013e026c0fd81dd04b5366e6e2898b12ce3524667805d1ab302d40714d49855e25fc673c6511e51333e157897f0ca2027c04d8c74925f259c157897f0dee01fc03e8081125e366c6ac8019088e2ca47868db3131643a466782f719ce) (q (ReplayFast.packedGroup 6 0x1cba5d2cba527e1505e1c89275204d50560be80e4a827097c12e829b05cd2bc6358873286a70d4c0228af0a8231ad435b9020a81f013c09b540d9e5a15823dac04f0ad604d2141c1c705660a0c3da4bc7978e17baa05c1dd03b2096aa04c2f105de228a8a3c01f228d2436285890d0db5501e2868c5ea80b388c984817b099601baa01c58b0b12053c24f806e846b0e84941840505fe49ac11a87b5844a1ed40fa54018fce20242fd8dc6a7ff2edc17f53fd8ac615629fdc70d0e1616748e24fe188763f848ec53f99ade1c6a9fbcca91cd24dc29facc7720ed4fce341864b1e76190c9ad81db0cd94fc617190a49f57190c7d58644a7df19bc6555141915e22b45b88b1522a64fbc8a086a10b8a1c628a0c3dd073245029f7c8ad162a454c4578b7107321c7457a85c722831dd48a053ed8d662862139c27300254fae2ef873295cf0d145738c6ca7d30ccc4e64eb79d6e234a9f3c6b70e594f9638893e387624f861d7806ea7bf1c3c38583b116f54d5e1489356a4d30a3493453dd866a084c917530787064d8a014c029260d002e014800aa3a700a48e951d5805247528e2c02923892dee0148b7aa36b00a48da4ecb80523b2a43ac02910e939760148e5c9d8700a4761471380521c4a626c0291899004e0148012802300a4008401580520052796c0291e5935e60148d78952300a45484acf80522b3a026c02900992b260148ac880df00a40374a8b80522a2a53ac02914e92a3e0148a8e94bb142c52e53db8a1e144453353d980520abc00880150026010432353d78052165c2c9806ea7ab037c9e9c1790a6d04f63b6813d0ef14f46150820ea17f00a400a90be9c1f00a42ea85d71c1d4f3e2d5872ea79b25ac3a153cb94f20c929e4c2e304862f9c3ff8ca2a78f05fc1de53c5854a0a8c18c50d1a1a24f0e9439370a78300a453a8666a77f00a41d883af06ee01bc548849f0b19431e0148015218d4ef62d58d18a77739a436553b789da4ece2c88b090b124ebe0b9907090df02c408143f3865e086c2fa81ef0c1e21bc43c8a790f921f84190823d07e60bfa9d0c6450c824e56168822ca26344c42a650ad85c626344aa8917043642b417689eca15b17d463b840500560c841c687e91bd22adc319863109c61a7c83b90ad14c54e2634d8d0f9a1e2f4a9c3c5930b1d37462db8dd084f319ac33282cd04f141061709040a6eb00a40098011002a21629b9c3c326db0ce46e353698f061e329b1c2cb04f14d8601485990b364714765530180524c043854d07956e2354683535d8daa37562db8dd4a6b713a421384a8a6a7193c321534f85ea0bcc44c534d8d6e1cca838c1a120e14d260d581a30b154d0e5e28bd08f6b1ed43d6533d843608840f9533187460b8420245018a0210e424053278ed248fc3ba532183e61d2c3d9531d8f961da2721c57d0aee0644721531b84c60a9a938d27111894b6e1ec8328a59f04344e352c38df24aee5b18c1ea55f175c78652a39a86218293ec1b520ed499e5378b6326e1490e9b88b631e1d48165b89370a3d7129c23a51dd9a86208260bc45f182d476e26084aaa3b316b42f451b3865a32628d3c5f5232f19c48c6c50b22a347e437c514393ca07bc4d8513b938e0e4497150e9834e0f9a872c5910b1205cc0ab50bd80d216a284bc67113c941c605b81569bff00a43978dff0e5541664cb89c71b130cdc6c44ddf8876377a822c9cb13a6356c4e45021805200448c64fff8bea182a540c50f03d22a027fdc3bb0b2216240b984c90b5130de0de8c3718c532b6066834319593fb60bd83be91fb0cb428585f511fa1b5c41c8f7708ca118c3f0884907860f2c1e690470ef201ec07b8abb0e8a1f4c0f4926705fd3dde2858ce10dae119423187ed1b8d3dbe1f2838b13d93db62ec86b10e553d4616986bc9e3b0cb407980cd037a2a9c3c981169e2f00a400980150022229a76dd0491355389e33786651df53876162825e9bff069c5644db383c22e526c7c6b1143135ae9cd89949ac7285438489b69aaf0b441574d49a736267a157c029055d33b69cd89a499a71b547bb4cc38a163db25f1c23317c532361a390208eef0be43bb46bb866e4db235cc02902de01ba2d2c6b9011a1aea2d0c5a100d61692645c5131ea130361a0905897c71c540864bc1804a4aea4c9c33523b9263e01c91da93170be408647778e2a1dda4c3c0371ff5126624c931a93070cb48d9497f869247aa4bbc331198525ce4858ffe92df0d04951496b86823fb24b1c41f1edd257e2798f1c923f104c8d3491d859241c2470c4e912390c260ef830883af075c9674853816e465a3adc0290026004400a886c8ea300a400880150026252a16dc02917810abe0098f168223283c524848f1439027e104862081371e74422409197c6259a040c3d9064100a6014896e80fb0e844b340619db6112a02fcda51a31017620085f080530abc4bf809b0122111c01482db00be017403093530e221c2c39c807d0c96187464681d9076e0bd4429407d8052264c4c1869b0102026c5fa82af12fe0b6c030809126a61c2c39c8711088e1414215807f12ee158c03e8e2280ff16dc22f84812292207a03ec05f00ba157464680b126e60eda030c2af12fe026c048844705b60204030807f095237fc03e407f931e261c04f86790cee00a439b82af12fe026c04884471326) (ReplayFast.packedGroup 6 0x54697895eaa571a6c58c55298566532465292d38e523ba61bf8666994b0acca64951319490fbe15994c91f060fbc2c74ca58b1a0fbe1c1866a85674d24a6494cd05660fba4afc01125a50acea94934929923294a6694b90856111c159895f0022227c02082db0b561744965801d0eb6117c28284810e9330a44328d18856753342c58ee90276055c42c815f00d205c49b187110cce229c1f786991dd2227c01e803f008200c442787f90b1212941e08b09259600743ad845f0a0a1204410881f1c521fc456f9149112a0dc41b686350b6a16e436582b3050a1d22a94d4c9299a52e4a9481ab12be0054a795529a99252e49b594f29dd33ba400854f3aa2653cc2254ca5a6920f9ca6482d3194a5392a93ca31148e29148cd8a38a9e701b413c54e585a61992a64d4b929ca5324a79844728e2055445052d3914616ac96954f3a992544ca7952d3a5a61c72a92caab29da1622a91c01109d64cfaa90d33f1141547ea0e938f115154769428234a1e330a44fd89bf146e286487889a6aa37290c38e88d116e21bf452055198ac215642b38852aa2f142427a55158d7e1d42a85d50b13d9544e25f8425089554468108bf50ac1543e4f58a470eee275a96ed2dd136d5326a6483e8aa1b0db44f5550b8eee2762a82c9e10eee273276dcedb13b143c622f90f08eff1dfc47354c9a9925394a5c9505088e51c405d9509810a0f9aa82d4c929ca1864a5c83c12a0a1c9c2ea87290ba21c2c6af82db29f21924a8486510b1e02ec09d94c11e2205c417b831906b229043fa94ab13c227744f389b1132626623fac39106da1fd44658b82aa135414a7287292992175416d85d129f219246af87270e1616aca5c858f017604eca608f1102e20bdc30c83c1063228fc32c832b06aa1b8c52088af115a1fc460a9509295627846688998aa1339441b654c98116357ca6454c5a98a2752a83c10d13dd54162c585890346357c04683e6aa07162c2c480bb29d95396a72838128e153b66af8425010d5396a76870b1f0653942c45501a87215728a1d143138d5356a6a8a3ea9ff0ccc4ed54eda9da0fa2a7ed4c10a6d53e62118474a9db52e4a3881a329ee175439482db29da0f0421594f9084619245208a2f1df652543058aa9118e53ee72894d6a9f3021409d82f113aa27a45208efb288953de7c18588a9eb193c85554f38702163aa78c8d3173e53be36e8a3ea9db0054a75c0111141530605994c0a9d3182c8ac8aa92956231c9b854e7947e537e36d94df115d539639383e8a9c7290c38e94e191a2537e5b88a4129bb3bec37c54d79df61bea52fca5f26e1535652194cb985a533aa63c06b00da0ef2a5cc2f3297152f61d089d09aef0e846bb54b9a972532c9a4801305960b4c00d83c129aa199ca6b8d5f05de51c42c494c7027605c438894db1e3e52f432885691482438e89d90e313d226fc7288f42a1c7279ca5890e3181552f600982cb05a60bbc33394bca9b7154c23a54bd878252f2a6cc7370de1535e00b8537298251c2a6ad4cd0112006c00b947102ae01ac22654cb85e6532aa69c3e307ca004aa68cefb1481533e38e871b0d36527aa66c2d30596199aa65c01b089601ac25f94c7a98e53260d581a30b19531e00b81570b1d53163bb89e8a98752fc08689ef13ca466c4f354c182de055aa5fc10d13d9329e50f8a3d194e2802a5eca41291622bc3f889d5181627a2a5dc1dd0c9152e617994b7811a022c1f354b5937a279c7df89d2a96704d409b817501d152c64f389d321ea2692a57c10d13d152b62858a18a957278428589dea11f423c4d354a9948e2ccc50854a78db628e2a49d4951df6290ca49915ca94b29242db8a1ca947527c8cd94a18b6e2852a4fc5b7142d52764e28a35147a1c244ed549b85d20a9aa4cc45f1431525e22f89faa92b361c517549391a652064399480a92316dc50c548f8b6e286aa46c08d01160fb2a45c6db147d522639c870aa90f4e6c4d15485998a2862a41c7e5115e1b6c4d48edd143552063058a2ea8ff0bb4875547d94ce0c82a3dd19b10d151e60d080b7021151de2cb8e22a8eb1d041eb547382723a9c027424183de0d041204afb95f64e7a1ebc3d507ae298a836c01320d92a0656d8a990a562a04291454390921f942a15471a3fa357c2c7546f8a7602f4861546d8b2a3b0c385868116f605c40bd91fd0b1e357c29d546b998a148c2868a12a8d30d145a08a6ca8cf0bbc1788040a8cb089ca1854638c821924326822c820304042b054618c9a517e0fd8ad0a8bb0d3c17191bc984f37a461486cb184e1202a2dc56528a6037c29b84c91af24714a2cc2010631515e2ac855b08e603fc8105139837606f489c54558aca4c7aa29c0df24c549f693e840aa37b46f465454518c9a190a7d0c13f1f413d961a78f64a89f176c2ec82ae9113016c444867ea89b0374a25c705030151269438fbea88f3c2c4d55445872e4654a21d16f06d9510629c8e9b01c550fe0f090caa87b0054236940ca87741244d2543988e20102a1bc015114150d61d08406a867355c32254318c9a1912a17c81b0ed950b62388648a85710a478c84aca85312342bb506d8022005445141b7836e41b2a13c6af0d5a4082a12c7b10ed9508e2538278a8431aac4504e6d85c639b2a0fc47108e60044020541d802a0044009801ca8370e3c83b54198e76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b458a8a192a8e2f42ad2d4711f72568e0d294c0ab43118c2a3559f8b56290c51f86db115a2c5478a524982720bc49248134ab3b0f244f2559b9f0611342648588ab070f244f65547879227a2a9bc1ef13b153962ca8506a9931754a42c5d72a7d124e008815687db27b452289c3067a0f0caa343779ca22dd2159c3911e4d095615984c9092654dc21294e52a66095430c959b290a0ddc1f65103a2b6440a1bbc3c12b2e0e241bb83af0b2216aca8d548587822a44037814f0b220bb452185ab0e3a23445b89583148134bea428a0a84ab124ca9b94e52a66108c212801b04aa0acc21594c90b2a5344ace80151a5e53d427994d4ab3b534416982cf0c9234baacdd55929a954de12a849305661324acd95370c32192c328912127ae5644ac4559bab1e124aaccc0131141563e17a953985e62282847d3fd2b1e1572652d49519493b9e1768ee684ab124c15984c904aa109421194e52a66423c30c953915220ebc7619597002a142439c95590e4a13d2a9cc255211e111c24994e52a66109415984c92a71565e16582c5054d54e61e085a9029e164417685ab2ab2290c4ea95391d6f3adc38e55938b2255c60b985a8a11f124c12a94e52a66108c21282b309920f04a64852d0b2a142432995712b26423aa72c4250cd6533452d83830b2206aca725595941628649c78a3eab2754242ac557187c600542ea86b509e955661f185d5002953561c085909b4309c4335425589260acc1e093372ab24f5c12a95712a6e1934ac494d51b42186424982c52ad1348651a8d211491563e2e79020aae30954159955927ae4cdc24984c92a6e186432c92252ae24184ac75571aae20fb4a99c1ab2a6555c6046808905e617943a98084a44b0bd41798e56a11f290ca4894e29b43368491283ec9dcf0bcc1064da187da069c0d5855e84ab0accaac93d70b2a14cc2cb9337092613241e083e307ca06fca9b861905da564c32685090e76565423c82551dce3b7c00890211e1a3c5c452803b2ae1095651f86db115a423c53c804d04aa2754099832d1b41423e45688b914f21d644ea832d06460c84076821102620d8412b82d7211d56562e8958b15921caaac9d5592a6e186424983e30566563c9eb4edf8baa1ac476f5571874204c4ab853ab915e4eac517559187c6563e1749568ab1b03cc717558b8ba21562ac4d4cd04e2199c33584a50d81561e54883af2b0b1ce4761558398422752ac0c739001555fe54883af1d8555a61bf8373054d5416a828a1ea907160433284f30d814cde2968c488927124c1f44f6f995e2782249c493266e533430c82b3099255dcab483ef2906192c3289121009e14cc296859527ae55b41e083e721d20ee4174819d054e04c413195792afa552c7b79542aafb26c44cc832f25ca55ee5d193f0aaf344ec4ec55778b021ca4332557593d636444eb556f86320bc407254838566124c1f79569299a5564299852d0b2a55bcaba83c107ce43a4a41819d026209540995575892653341e0804f29060d7c8748134aae73b8432686ab29f24ccc3245571830e4bbaab7c2b309260fbca66956daad60f9a5a2cb45115142ce19e90b2aad70bbc1788082aad3124ca6682b307de312429693d70ab6069c05c8ee700790fbe00c84a707dd124e24983e8aac728444ed8c37135954e652389fd11ca1c72a84c1ab0b9e0b6c00a82d30c91124e99b9509088e108c00d80192a7206ac1598619099210ac2e887270e52175416d82f70c92002c2d4817d02fe0c6424986512a830d64878ca0b14323314878884089270cac51f86e32aaa22bc2498a40aa130fa415995590b2a14b42998597266e54e42e887272a121944378804f035647c4aa083e6aa1306acab182f105de5422ab3ca0f0a162872aadc2ef05e2395aa9cc2b32a72556aa94ce3d173e54a2ab2cd9113a9558e51f86db115e2dc4520956193aa36444f4555f93c203cc4cc555d85a61caaaadc2b3266e556430c93d70b2a165ca9983e7011a0b2c1628d5f054e16441dc82f102ad556662482b2aaaf543c086955593be52ac599553b93be28443bb89ca968b2d146624ba586a22e92a72c4f300294cde99b82b32a761604a7281ab07cd554e4f68a1d17322922773c26f1dce004aaa8c9ed2a9f2764aa6c38b2a85552e1cb8d912a6b45bc1b55483a90627b452289d913560e2c0c35483a90626644f589c70742061aa41c3910dfa54d45b8948313ad55262fa91a4aa8f28ec52290b3138555165c189e4a5a713247c192d3089934be6978a40a66f0fa415994c90b2a14b4264842b2a7606ac39387290ba21754a7c82db2a7a537c378844d0032006c324933705ed550e4f68a3b1e86270aaa0d54305e202e4aa05543810a0424177954182620d72a9fc015002653aaa9ec649292954ee15995372a73006421283eeaa6f0acca98c4c90899537ea6f9530aa6b1b6c4578b710dfa061c4d555338116068c6af8590aa6328c48d28a44aa5f471417b552d90ee2aa459a88b52a531b6c5068cc51435532615994b98992114aa40ce510df94b4e00c83ef87de1642774ca4129a234bea4a86f9194b5204462495f8df229021f7c1730346055a159c3c12972532415983ef299a3294223934925a634bca91808712be192c3608ee8a5a74b4c697c3810b15329665281ab29920fbca66952929720f04a89866509e6) (ReplayFast.packedGroup 6 0x55d4a2489d6abf71d647df534394364d0c95e4b17abee0eec81d818f266e1934b1b864d2ab62c5c36d88af16e2520477095faabef095481d873b0e5e1cb42eb85d50d6e0044afb50a993fa291c50d95d721522f42b0dc7e71c9957ce5b89630962f27b45248a1d138616dc58b503babe640ec51c8a470d3629144f594cb98a22e0a81dd5f3031e4cdc21594cb2ab61b6c45788ad16e22c54b1889ed20762922a65c6db115e22d44568b7118522c54b1996312812532cb0d56379e6a1b744578b712c6252faaf9c255031e4cdcb1a8479099210acaf996371435393610d8e4cac6f28e44fe845f148a1424282848110422dc4aba8a3f1dbe57eaaf9c255031e4cdcb1a84c92be558d6ac58e8109e211daaf9c5090e7611e436d88af16e258b476f872f0bae57cab19ca3b143a37844ff56318dfa58be1c883a1138d58b6a408a40a4e349c45c1562b98625202b14c0832bed0ace79a86dd11721d64b1482b3136158a63bb89af07923d92159c3cf1ec9063e0c794890565522e1e489dc85670acc0c7948b077557062ad950389de11daa45d5030c9a589ca45915b2b81589eb138a46aa0728fcb1394c506721b8c4568b15183e16ac1779502ac4f27bc6fb8a48ac4b456c5d85623816e00f2b10caf31135587ea4f947aa95341d4a54560f8792279ab06d15b0db657064568b152b81575ea478a46aba306842b05075a0ea2842ad4d5a9148553ceae887189edf29bc7b742b38776063c159864d1dc257eca5f950f1e6a04346ae89c68567063cb0783bb0c3210ac32c94f308924a54159555382da386a159c2b308ee554c2f295fb2c1a02d405c80112bae31040e0560d85ee57dc0ef81dd2b660b1c153960d00de1594b0bc0dd0a6d554e23b82b30b16530429b95532b5f15944298560aaa704ecafd955313d629144eb83972c2d554eb1095528567022c15995af0b1616acb0f95538672554a94ac4a525294a4e2529292ac435294b0894cba9960f242db89e0ac3f27f451c8a471436141434d807eac3b56bca6055d7abaa161c0c0806f04da0b9415354f3aa26112ca7986650cd6575403580172bae022c36055538dc622b458a95532c37307cb08cdf713dd57ee17782f12ad657eab07c3b905de0bc4ab580872bf70214afb42b3811656bc2e9858a831f0acc388818f2bf6576458956098db622d46149499946e27ec7a5949909012c4e2c5858f0baa357a0c7c3bb05661c441c4870b0c320954215857314e658442eb85d10e4653e4ad986650cce114425f826305820a5c18491c500de2474042815f0146112c32c851f04665834085818f13d627f451c8a1b0a0a117c1e184810ec758241b5418f86721b8c45a8c29031e034c861960f1399063e45a8c29115e1fc43c087870f3e1d8c0238b1306de0dac0c78146ac33018c531561194e60eec15987110712180412a842b0b163a342c4813b02e212fc838806f238a09fcae5829709264f040c181510d32020c0e2865908ee08cc58496112c2f27ac4fe8a391436141422f83c3090220843f8950cac230ce437188ad14f222d46148de922aa58444f089f311fe285c4e68505078646ccb0ad0c309020c84052845d2c2711645335611916a30a4b0889dd1bc2279ab08c8af116a2ecc3f88c290672583c17f81f50f5a1f2c15a560f939237844e9560d809a0d8412b560b942e33444d256098fde207a145c6d105161b2ab03c99d1fd226d2b02d36513790ad61b782b506d92c9e282845f198a2c9c24056039b222782b00cc291bc157fe4fe8a391436141422f8c7998f218d2159c2b30bae0954a0c55fd998a2782afdc5d70116357c2c455f980220534ae5806e96030074452889f10da1b6c282845f160157de85f93751bee3c5a159c2b314e6095439d95f296272c4c4ee55f595f223baaf9c9110e5e1cb42d585d10d321acc0088e0f002650743ad889f0db6117c8a488ac856751c409d8a3f0db622bc3f88a41056627a2af8cab7192557be1af812eabdb117c64955eb93c20f0c96e55e99412280c63089f0abcf28246bf89b4abcb27ac4e091c11471578e6fb89de8e63357cade85d50e615096a1281f2abc3184c36694e585c626eaa64c7511e3e252a1ddd4c929ca0eec7c190ecabbf088caeec0f7131d0eee1dd8652abb702c401e43bb8776576ca6494e52911576ea6494e529ee17546af858f0e2257660b88e1aabaf055c13984f30b1956e650395b9141d575633282cd0cd5574e53789e4aba31a6ca3dcf0f13cd4356008947a9a4328d486a8d20a8f73c5c3ad801328f641b2797c6b31e5d209e0088f170eb6004c4138868a99353241dd8652ab9f2c545cc55af81121b04ad755cd81121b02ae5c6b304da199aae4c15101050eee77083bb1f061134acd8665270e01ac35781a5092511462288e8cab8f412c03744519dc224442eb87232596199c164875087773b842838451077601b433590ed04e609e2ae2ca4113d246544ea55c38d6e08a4324553188565652a64c2552a625324acf94f6ab83551c38d55b9a3362822a64d53129ee5324adc8652ab7f5254a6f55bd89da357aaddcc2d1e1d56e635b95b78e761cb2adac39706dd56ce1398666ab6309bc33555af82960544ad7806eab471624ad1858eab5f412c041433f837a0cfc1c883c3173956b650e8a3b18c227faad5c3c306e156a651f95a78db6)) (q (ReplayFast.packedGroup 6 0x108c21584470886534403782ed06f60e14b3882e50c9e0a9ca4a81e1148228bc30588790fc201f44ea566b904e10942c785ab2cda59d412a96912cd6538e52183cf29c559ae00d864b0ca2169411783852cd55a462d5842521da005427985cf2d1d34be4628e3d1a5d5a3e211801b29ea290c8ae88d308565262b46d68d183e290ab46d4d111a65a2e4398a2f2d135a244ea567184d6195c1bd8ee7054e0b1cb385689a07226fa958ca2f13f626fc50c89d51416269c28592b0a21701ac8855675904e1094b3a8588ad0f1d6452089a713aa3944aa38eeead0b290c51f8c2d22b931ee63d899cad070f0c4f2568196e2394437d567f939607bc4da53e18e22110c9f0567d916e2ea4b3cc9d5141632b44d35675904e1094b3690ed084659d42ea85d1002a59e4329967bab86196ab3cc42b088e5652b3ac827084a59b4b3a5677a576290ab3ac5ab2c9959ce2858c60aca309acb2882a6ace30b0c324566f845a5962b36d0ed252a575400a566b85aa0b5c6f656659ace34c26f6ca431e96456c6f68718acbb28dc52189fb1432456cb2bcd071825209e413965696030bcca904827889e209c5808ac2904f209c227964b04aa0bcc3888b01155616242c59403113200f404280830076021c02088a7029e09c433385612ae61cbc90386e50dce4c8c071888d0a6e4e6c45455738d82192c7c14b018b56113c1798827160259742e882f510da0074ab9965f8856194442d889f0a0a117c10d8481103e2b7c60a966a9603113c58095739f06163ca88c3850cd52c0622782f3104e192c94a8d612a260bd482d80830bc9209e41395732c96113c2158b00a7230bd41bc808527212c061798dbd0ba20bd45804dbd8b560bd49a788a511460cccb2f4b0d85ea0de445288a31e6a36f4333437d8b1e0df43354827acae55cc227964b08562aac2c4858b2cca12940a9951105e64d3c452808506662c344135511ac96595cb32844f280609c42c581530b12129455595730c32199c34c966d15860a9c179934f05ae0b94a8888a510da229c44f8339003a1b741d0845f116a22b445c8ab7182a1d6431a8ec9063a1012b36d5730cb159ae63086d50c6559a651f83390dba22b458a8a432ccf456c4385573889e0bccab95665889e500cb31c3af0e2155ceb2b965d2ae6113cb258f832b364cfc33285ab114a226445186992cc30ccc5d8565d9dc2095422886ab1d0211d2ab9c44f05e6595c22790612ae61934b25965d0b560bd445288a31e6a597e9648bb0acbb595c22790612ae6592c3268aab28060104452803d114609c479b8667115a1a6458a8561195e0072ab9c2550d563a04ab9565b947e27ec36d8b0b1951596627784f30c91595e227947102aa54e2b2ac2f32c9d31e622f8505043631e2b29ca3d138a280450f8993135937566ea89faaca3092c16a5537aa6e270ab27c085010e020ca8a5365a6ca26fab26ca431a5628fab25c2ed089d535e1c4949529a228bc3058aa9118e535c52053ada75a1daaaa7d317010e528e33295d50d810fce4f289b107e6279a2f0c08d0bc1113e227818f2a9d524e5218a412946524ab24d5a30a6d591e042808701064352b22ca3b1466270c34d8e20ac3b466c4f25549a3862922a24c90511a14d0e51a8a492a9228f20c7c507031e192c328804f28924d0c2ca946d0e22112437286e70712471429b963d02f602d494a806f240e05a4071961d026e412c2c580ed25c658fc34c85ab2c8a26c44f3821b1a620f3c68892ecac8b29bc46996438fce46caa4cce29293158fe4f78a3d1e862712a24c18f0ca2192c28394492c7d344e6898a6eac83541ca82810d13ba26c44f38e3988be341c10d8e38ac7f194432595792a0e1ddc4d889ed13ce1a6c92b8870ac7b568ca388d5f01165302b1bc9d31c9a26baa56ca371e8626fa6b0d5d5252a35828e1c9ef238628f25b7d4ad1415141e0c7850716de192c7c1844d00d613241dd4507831e1cd4389870b0e1a13242838a91054244825b7c44f16de553e7c1844d2b3601ac9c380bb1e214cee4f2914313ce425c4e3933b1729526e51689bd1256274a871d1c113753f9e6d28f8696df063c22786510c320954215944907723f9c99b85970a664f5cb1a90e3293627744f689e7138e278422f8505074212045b78820a937553cb1a83b92af2364446288c911961f9c6d28759009e58dc17b80bb017216442d585d70baa47c400881312b96526ab1bc04f002e077cad882a705d202241638109037e1ccc09885ab293757dca4d92e7a5ce26daa4dcd191dba266a871c5810e6656f4359866329353f9e0c7844f0ca20954a24842b1fce15a4b1e83bb0b1e04ec0a682f703be19ac52090e32bef0f0c4f44fe7ac6a14dc05e8fe713ba26c44f689e7138e278422f8505074258da7f3d54f072202f4afb89bd13a60d047f38300ac7b1b94397872d0e62175c2ea963b8d66004400982f6abef0e4405e95792bee58e67a189b6abef3d0c4d9845f0a0a0cb4afb5637868257de8608300a8930bc4177885b10b221b48e088a6889f4d0c227496f936a272c338896ea6873124a898619224201ac1dd4b2793ba279c4ef8b2713c140ee8e089b4962f210471e8c29118a58c4b1943bb8b1e43b470d418f831e0eec2ca8c488777063c99b83bb20761934afb8b1713fa141452389eb138229141e493432ab6) (q (ReplayFast.packedGroup 6 0x186409984510fea13242158c790ca244840279513084616440b9815300de3684ab883af037e3b0c37286e72a324c8c621926f20ea594a937d49924dd310e4f9899f29321414621516fa2b6290a63cc7f52b0e04cc22887f5099209542158c7900de053c38f82f305ea1644a7684a7094a09d499b8e57010642fc009951e98f31fd409984c92179305e0998c078fea1324a8984512b25157e10d89b48a0f525c31a413388a21fd42648255085614b42cb853327ae1654b47855f0e5e1ccc373869918f245949fe8c170a0e006421285910cae04ec8388157011602240cc86bd02662a0c0268263052e0a4c14a831904ae08448b78a1d13fe28ec5198dd7180e58ca8b7d3912926274c4f383a122de39e2a49d39f2be621f29c8c9d113ca55148b7d16f2b69305eb4784510fea132463c916527fa157c12a87330d3216542158f830b225444a688a2f13f628dc60b8a189dd31f6c03e4c7988a2157c12a968f0e661a643fa852d085619442239635089e0bcc17a801d113e21b463c885a8abf11443fa855f0b2a165c2159391089e0064212859102ae022ca518ee8a7235a3c22887f50992157c8b293fd0b2a0954215949327ae5a641388a828abf1fd49eb852d08a2132412a84470a12113c9c8959f02aa16140a9855f2b325a8617980848abf0bcc2af55998b4a11e427a9598ad3f3dbcb46569d8dfa22fc58a87ef1ede0dbc4f7569b878627b2b47d68f0fea114412a859528315a3eb478652ad334e449eb568f8fea4f5c12a8447089e59a49c8cda104e2161425282f327220e1a2afc041007a157ab46c39113dd567e2c882f305ea53b2586c2710cd61614179838705ea2c3400e85b71145546e3258452a11f0a5c3354451a11e11442e985cf0ba2209c3fa85830b0216ac264825508a6112c3258651002a528ca8d8a911582290caa0cc1f11a6235ca98c7e71b4a34645a2551b8c96546c52194d7a2ba23445b88a41298b3084b49508f8fea1654296882708a2174c2e885810b56132421594c522ca1134847855d00325754a6b864f0e6e1bc408183592d19535e52185ab2a6153162e788270c96111c5fa844f211e43c61798f0385ea0212228c8270fea16ac26482551e06114454885950e6a1c3439683af052e1a642838a832b02114c32890f1279327cc4db8d191bd714141718deb10c943c64fd8a371202282a780c9dd13be24044f344518fea132422884530fea132412a88271e0611442d4817f02fa175c2ea85810856186432586512242006400d80152baa3c0417b954106313c06027817902fa1c7c1668f010e5a1b9409890f088a33c0c2ea94f90bae095441387f50b0616ac264842b0a5a165c29994c529ae193c228844d009e006400a86b70c9247c410882c91e0204c4acf93c92cbe520446589bf13d21d64651565f93fe270c9d289aaa79327944dd8a3313ee268c19a80452791567ea6882ed070e0e24b2f96892b3d597e43b8aa91b4a231c3809684ab3f28cc90b89f6a9af3c0ca6287f527ae14cc41385d70baa09542c18581099210acacf85070032006c00a86571e5e0bdc1ab820129ae0c62acfcda10856113400a826b29ae0e1aa62c8270b56192c223844f05e60bd400e965f10d93c0e3fa84c91e061654a6284529e071fd426494c508a617843fa84c9298a45944138f030036567cb4796979a5e53d2b47c7f527ae3c0c413959f0c9e013c299852d298a16ac52d8a8325261a6413885e50352067c0989661acc228d450089c5274a26b2b30cf6f11a2235c5b88da52cc25a1668c89feacc31be46d19096ab3f1fd49eb94c51e0a59ac3fa858114b619a4138844eaa6353848ae54c5904e1fd42c085ab0992192c78285e10cca5314b47844aa98b111c781c44f05e60bd47814b4593ba26cc72689f8904f2d14a9885d104aa1fd42c194c51522209cb388ac12b3d589616682c90c9156062ea85d727ce0052aabd557141a286c51c890113f9555e505938f29e334a44f94ac1875e2b02a62d557168a209c3fa85830b56132412a842b0b5205f40bf95950ba259c4a7384230c32290cac096850c9a531418c8f15065653c2ac0c38705da0b2416689d50c920cb4b128a3eaa63555c5a29530aaaf2d1441387f5088e52a62ca94e6a37346e44624b45904e1fd42c0842b14b64a4caea86992ce200545a294a8aa535604aab54a98bae16aca5487192a52234a5a2c8270fea1604aea9293002a175c52d8699150616ac29993d70b2a09c414b8295168a0c64b13832b183e2ec446b805f13f92d165a28a4513b259845244b45ac62231445f8b9f162a1b6c38c8a46904f113cac787f5089e4cdcb25858108560bcc17a934f0cd6229472b833304e200749eb8b448feb209c00c842506f61fd42c45691a9ea195ab3ad69113b121e62b4931e86f71c442c790ed06f64b5a3fac827084a59b443c87f52ce95a5666389c28feb2c4c09d8a4113d257dc3fa567590f216ac41384252cda546e5218a4113d20f64728951aa9f72dc4a7d8a40ace3173c2e98014acd75254b2e508f8ba6158c8474d2f89e61afa43cc827084a163c0a790ed2cda59d412a842b23e259ac2ea85d1002a21e4b388d2f2d270bb44ea4d2f948253446978a6aad2327fc50789c3146632344d55671885618643258651088a013c037837b070a0a9c163872d0dca1b9c99190f090f3) (ReplayFast.packedGroup 6 0x1354317569fa38a1c42b4ec0ed022d5a6604c80950be5086610c86a7273d5a4610d8242abf722bc5b8938c9d7f2dc475f5585807200dc31952939522500a696c49f099d04ce2158d2d02652fb621e867b0c152d0e0dd85f285670acc5238b432b0e4a4c3408bed0c4227bc0f08d4515ce276a949c2b31485442606c853a9a8b5a44b4c42b39686561c6a291090d0218841598a390d364a4c4e089eb2b0a29bc1e4969111b257ec4eb42b3ab0e2d0c88486810c424a4cac38b4322121a043108d4505655a661038a9121b50aceac2838905665a46150868103fe471424f8278ad1f2a44388568b8db659a645a96619bd2594e7a586caac9729bc4e35109a21228fab13d0dd236606340558a66ac1b0cacaff8f20a21358346a2cb4317da2dec2cd814f0d0228fc616910922b92d0e6a28b432c4d5886253957126d655d62c88173236939b61c88e6c9a8b351451c869b168627ac522958714de23445b886592aea0814310866f26e155d6aba8a44abff036c18c52058bf618ba6a2cd451686561c32c82050c4219bcaff9205147654aeac1952aa40b081431086db0cde481445755ff9b8a27b29cbc0090a393f765d98b71232a4e5c5724d45abfe3514b104dfb8ec237ea6a2c6db07b222b458a871b210e3f744578b71173e0e5c8ca866f1a89372622f8dc91d9158865a189e70d36271c1998b1aabff2d0cb064c4faa464f5c62755ef85e221b2af0c0e12aa956d60a6858a9a8b1fcc469836b0e36098c6a255a7832a569aad5c7a1216d56a61cb836aa3c717f48f149438d32250aad3c18b0235561e30a813298a70e5c6294b4385da2fb433795871472291c52289d70d36291cabf8b4314d5566637c9157918e14148ab55878cde0ce436e88af16e2566433783392b0d56665248a6b13b5561e36e88af16e21be451d89ff0d36561aac9d15b0e35561e28291beaaff0f3c5235523a7ae162aa48d5231555257e4af8a70a913230c3334dbdaafe1c2a5f6cdbd031e18845f6929384064a4a5f6cdbd031e18845f681fd25272a44a444bed8c422fb410482a12b092fb65f682071521482e1e08b8da9222e326dec18f2cd20bcc9058dbd2ae20bd4451520baae20bd44524dbd85da59a490592932946129c1798dbca4171b6cb34818f115a2c54310957105ea482c453954f147609dc0fe849f0d36500c037871b07821c7a905c18f2cd218844578b712ae20bd4aa7920b093e129413b81fd0cce500c03786c1299a1c7a905c18f241655c625384290cca13c4a51555785a21b023e1c7c30e3555569eb853aaa53080c9eb551f8b1616240a7849b00dd539e076967884ab230c12a8208a17f004485f54998a1636baa4bc56101fe15c2a49ceed070d4e464708560a5a3005481088e8a17b14d429d80df0add3e9e103862092bf128404347f589420052228c06d217909f69048a4084ab0a841c3418f8fea1324099818f0c96113400d801908a2546c2ca93d70b2e193c7c182550856164409d895f02ae02247d38e8d0e6609f434c82e925a14cdeb108e5ea5a32904a689481118a231c45f88731bd21fbcaf081e1054e0e247934fa78266063c327804f0fea1324a8d85970c963e0c228859112be41c4299852d089a00640ab819902620224045813b003645949fe8595180e296c541869904c65984a52969d2d3e23447b7cb7118871be43389544980f193c32586bf2d21257e099818f0fea1324a8d864b1f0611442c885950c9e10aca8882ed29a2257cb4588c4831f1fd42648c070b2a114c0c7845104aa04cc3978c070fea1c1c2ca8a911d1a1cccade86b5269a18643268c4905d2006c22792d0980f09542289419031d113e00a81530b21063e3fa818f0b2a132422987f5031e16540998c07089e108c2cd8451084a1644838801902ae2d4c215864d2a51301e3fa818f0b2a132422987f52b0e063a586d11514012a261098f08831f11443fa84c9031e4594544844f003210942c8817320e2055c5a98b0d14b61a64b138f6f11a6235c5cf8da50db627f4aeb8d18961b13248b284250b2205cc838801902ae2d4cad44a89831e3e0c54487f5031e4f5c6d094e695132a240c7c13308a21fd412a864d180e14b49eb8447089e592c912818f0b0a2c34acf418f8fea301c0998447089e4f5c22885911b420554b2a41338266063ca5c87f4951311447fd44b98742275a0c7c45104aa3e9c6218a890fea310c25c818f08a23e9c2cd84250b221324328801902ae0224174801b01162a4430c94a304fa54bc1534fa78972063c2118425081e006409984510fea09542158c430b36164409d8157011602247d393b30e661a6435e8a8304c64cdc4898989147228344fe8a1b2bfe117c282850b120244c42da8abaa66f555436d88af0fe256aa7d3c4b9031e00643fa8c430b361094228859102ae022c099842b1f4e528caab95d72b4e290a7d3c7f50972063c2128c430b3611442c890711f4d49c61ec91c6a4df013caf74c438972063c212813308a21fd42649592982f28344f59271143512e609984510fea132412a8c4309721cbca8987352b2512e660b87f515220ebc13f8c430dee1864300813308a2095421595131b42164439982ed070a1a6415382d7147e1b6c19c88af116a22e45928bb31bd21d64afa86cd0da2455425c8c790a5622240b58167081931e628289f09887)))) (q (q (ReplayFast.packedGroup 6 0x1f8c32a865318d25e3461597a70b16576432a8c2b2f695ede66389b0af6b27a479b88ad14f25ebabd9cc6d13a95ec64da89af195a2652bd1c9df138e32b44cc4c2b8caa194cac38c690d32180411997a30b1604ec61582050c4219bcb4557a38fc65e8c329558b89da12aa634c7e30566195432997a72b165ec46344b8b97161c42bd8c58b0e664d24aecd5d91c361c4430b960d0dc622b453c89e92f5f28dc72689beae5b2dec388862105420eda634c58b0b121ccc9a494b70176386c17b806b18d1562e15997a70fc6162c32a86532b161cccac38601027608cc61590bd0ad651e41e0934929825764b9683390dc622b453c97ad94322a9c4d356d7837a269a615c9e907861b6c61588af13d21fcc3ff8bb313aa0d141c58c6d2dae49a41b481c9055607d413387cb0f595e9e3f186530cb25e8e548868d2b0e080c310558b85663a04bd197a70b161624a60939120e202dca5b885300d605c4255871111c2006c30b958b05ee049418c57a78566196439587071522080cbd357ab8b2a5cd2bd4cf510e5d323e1e18c8eaf4f2a443958e812f461c0cacb57a59cc21c42bd1d73b1d015e8604580190942055c2c8579fa1b6162c150963782e201ba32ac7e32f3e195434095870c4207846a28f37116a1f1479a8cfd115a29e44578bb318da58da67ec9e713620b8c67e579f8fc6194cac3979d8d025df43108a91040a436c1db81710b152c1e0538185880a101c1558185160d5e6eb93969eaf3327442fa89d2af2f27944f389df13c217d452e531b98da0e2cb6b81e106d60b5c98d5597ab2e0f9abcacdd9137d5e4e4f497919ca252b2bc7c4f109da10a4043578d8116022435e578b8cee29fa771c6b11dc54ede27893b6af1313b404597878b221624bc2c1731c351f8e3f1962caf0755ac0ec808304120544228858aaf034dacbbfc4512ae95cce1ea977a99fb33f44d85635aaea1a1481a9497852a2a0a3f1c2b30ca6561c32c96c304665dc435986b12efa525cb9995870cb21b6c4578b710fc618841029630a92f0acc968973b2aea11dca4b9634aaeb129c9b5957528455b0eb61977d840640d2bbdc5fb0bfa1d044c790c50a8d5cce4ff8a3b143a117c282898d12aa245c50786db121a22d445680f901e603dc6148ab7182a58cc2449733085a011c2da8a670eba18cc2fe873eabf356ccafc8084999b02342529777199a19b2bbcc59727ae46d481a82950ccd5dde25288daaeeb46d4baa577388ca118c9b957718e761cac159576f894a251abb6c4652e010ef6545829707795dae0ce81a7026d3dbe7b788aeaed30044009867110d15d9e6d48a2c953b127c54e5743941e5d0c50e5765899a1622bb1ce4d14715d8622f8e4d1572324a249c2f5010505b60cc816d09255d7e10393d721795d762608590aeb7157c19052dda5ba0cf44db5759802650dababc58b0a76068ca605755a99a5d4e33381d70c415bd625296f4aea3145c2dc8a66ae9f16ac2f4434b87222dc43f8937106d619bc1a5574d93025b3c4b6574b802600544345749945e282c4fd843b2b295d1e00c84aaae8b27c44f997438a161f52ba0c9e713c22774a558c60ae7f28245018dd713e132c6249801519615cf65b89480ae7717440d381a327221642b16c6db2c5a22bab9cc38b068a51bab16cb712c595cde53589c6a9ef53dcb9ac58b298214eab99ca3b2ce6283ab36c4a72cd95cc60ef8666ad6b0054b5a55e180d25782b5ac0112d695cb61aa972d02695cbe1aa81392e5b094c18c572b8ba21caab94ca1d17062782b5ad6b5114d5c9e24f8664ae4b0f94a6980152e4700444545721ad6e27fab8fc5ab19e24bbab8ec0fd00794c1e39393070b215c6e55b8de90d3e4e7c15686cca25f1a7c361912f14c55c660638bc0ae2f19ccb6257158b2a1c3c38583ad238a132c2619713ab4614eab86c5f52e195c4653a859b2e1f2a3c387570d95b22f043054fb58a163ed2b85d0770bd15c2629b853521d651c2b83c59927c61c32b82c2c903b608c2b81cabb17a53ed641c8fb4ae03118c55d56ff8b321c2ab7ec4a701090ace1598652adf70a8414e8256adf329d438856f78d120b0417293c10cd613b4360556f840255ba9b0d36126015bd646d9402ade74f149eb56f1a502299ab77c33306455bb6817876aa04b40944f656eba04a2662b74c999170626aab73d19b141d5b968cd8a1c815302a406956e388aa2f5ab70cbb312cd5b7e3078b1f12cd5b7605e8cb8a0572eb45d9902b10715b6e17a80e2adb31d7cb5e508d952216046d0506f8bea1c6c46988d110e638f468687f10c1e14ac291939f0152143c84681c70e8e0bf406787a520dd5b5e1c5834508095b562db89f2ada71b5455d8632ada33c3c4e356cf8132024c4ba845f09115b3622f8f22ad974a3c2f656c984464e7a540c8731c7a2a02b63c43b175a2c9454056c58a56148c0678c90a11b144487081c703924e7c38b86a706e20dac3b7816521195b0e9eb95230b12127c35c853a9d47078475154238036508ab60c6db115e5afe5b89544ad7b011c24556bb894e236ab5ccb8313cd5ade5c189dcad6b2e0c42c56b3a48a274298bc49f262d5ac61388a90ad5f4a3c2f756ad8d4a1194317561bac363c3ab55c1b50bdd586eb0d88d2a8074f5ca0156a980920912b53c095012e102ab52c10d13c9431e00890c6ad47) (ReplayFast.packedGroup 6 0x5fd453e5321a6423acaa74d54d13d94c86abc933b0ce24dc4b2188c494fb5fac32b8ca50caa15cc53e89d1140e5f541ad948694fb329453e89df2fc6277253ec5f526420e4433888fb12e224e44e589f114da0cb463488c529d246ac37f80a702c610bc21c8a7cb00b004443457339f7e018cb9958039ac627324b7c96f13bd5f56bea8907128a25f450389e513ee274450a95450a16117c48088c50b7238f47148c19101232e48a3854d300317ecbde57d5afba39fc33893212e8b1f644ee53218ce217d49b888c5117e21cc6ad97449cff39fc4ef4e399c725fccbea86552ffe4c82bf7c45f12fa251448395d311a645fcbf757ff8b1616244709518afe72904bf98a2eaffb1a6c52457fb8d3628d20abc59111b602ec0ab95cd81165732beac65508a24c84bdf86eb2fa95fe64f68a0f14925f664d589d92b064122bead7bf0ace0134a6194232faa591c13c80b927215f560ef81d92e62077433584ed04ae0b1c3605045a08a2742a61c4cd0d2d4c86bf597d5142228d450082df143d38e6a618ca58caa38e465295872ff24c8471c93d7194a561c32a8207206a5f62bfccca51c72561caf086552cd65f66328979daf262902b40c207278a1882b35d587236a5d4a652ce390caa195c1ab966b2f063294990c5352eae1b943974ca59c72195cb35865506ae5e0c90694d105e2578411982f90b264f5c13f82ef2f12103c5178a41292a1be48a89681118a22fc652887d10e61fbc01389e92b0a2b641c883c318d20dac05781c926415e260418087010a32c2906c2ef2fea5784178920d0106229c0438085113e5da42828e370d3255b4399566b8caa195c71c8e512f9a59aa728c65506ae3944bc1cf832b36063c2c484430d2e14cc9e24e518caa5f34af0920d05e23942906c8df2f4211ea871c72f0e5652dc7a84eb3a1c62792728c2ef2c8d38e632a920d1c7227b432889c313fe561c171821b1c9a0cd43f48de90f8a08f40f08eb29c7338e490697831ca21954bdf86e52dfd394632a86512f121b9c72857898e561cbcbc48f50af07483471c86552f065efcbc0856728ce55ac2638b08af0738e49068ccd0d621acc34c86552b0e1944b10978313c226c44ee845f04364a3628282e3251a18d2bc1d783238226cabc1c47b11be141471b866f0c4207fcbc188c51c7a1f9c7148c191a1a5d34bec845f0a162404bce85b50bf62e242a697f7957618d2bc1d7832d693336ac38733199a11ec46f82f105de5976042956cac4340ec4ef4e51809e27ec5058a191ca2142c22f86fd1e9623144648e3d1832369465c854d0be602f407681af025e5b5a71cce39148238e4a65ca4322b6532c4f451dfa3be18ba8e1d65d14321b546ea4e398caa48343289587258e470c50e89ff138638e452452c7af7e5884ab5856728ce131c2b051c3a41a195432891c30d36561cba9866f2fee4b1c6b489e0afef5b546a952c78cde4b1aba9c6212ae2081c0ff8279094a5d4cbebc2f101095d4e3609752a687343460c8a030b6e452a906d7d72686283c32b89ff046628cc2fa97f514921a6c4aa891713da0be49065343afae5fd4b0e9343146a1a6cbfa94cb14695fd632a97bf0dca5cee39796ff0e565cec7b682d325a15fce8cd8a42a687466c9a18a112fe310ec50057ef98323434a00854d063618d252fc6712336284452f8a00afdb331c6b28d1aac3b58744f757d7afae5fae5198a0f2fd3287428589ff2fcf117c2828374afcb1f9cbd757d78caa5f5cbf089df13ba2794bf1c43b164d5f861ab97e113ee281c50a845f0a161414aa288c5119238f47148c191b4a1494244854d0be602f402180ed021e06bc09789a2ae970044ba557e186ae17d4bee91971cfd5f7e3389150afbb27cc50197db8ce21f6252fca5f1ab539fe4f885050ce2117c9b888c5118e21cc7148d0d1bd22e542448bd7195207840218e7eafaf5f5c4f089df13ca425c2fa918cafaf438c81d867126e223143f397d72fb357ac19a89b6afaf17d482157d5a33627dcbe9ca072942240450a57d1998a2f74b5c57cf97463932924c0df06b215a492457cd8ac65efabe5c90510f95f26406880aaf8f075401f4c1d88be30728b4d169136d5efebdf855aaf8b16dc54f57c38032040abe0c3d913bd5efe2ac88e1275d5e763d586d7156e1fb46098b44aec327c4bb089b4adff1cacbce872e988f1a2cb7f4c17988e324a32ac655182e28fabced3b71ea14ebe2c493af0b215dc6079833b0649305e32995870caa27ac51c8c170d0218846a289d707165e747a189c0ae5f0784893c32f2195305e32995870caa0accbb886b10d6642fc60b936b0b1616240a8814b093e229403781fd2069305e15986550ca6561c52297710d621acc85f972f14725efcaf289eb07221bf445f87ef182e1a0c24f8591224e19aabdfc2b32e765062b97d6c32bc9305e5068a1b0a1627ac1c886fd118a306471e898912a2244c2b989fd182e117c21684370a9a151c65c8195017a5ef44eb82052efa18840378c7f005215ac0bc972f13515ef6052850b07221bf445f80cf0faa17f43a287a30eda051c33c8c68af774dacae4858aaf730b741118405273e2b7c3fd57b587864122bd3c5252bb3033cb8c4a9b81ee031c54d552d8fe60db2a21d52d2e1939de21a8cc498d30e449b883c3288530ae8218a1a8fc70b7434f8e768cab)) (q (ReplayFast.packedGroup 6 0x397454882a1206a52ba881c651220659028b4d14911221b42881c6512b0e45a452191c3079e26f445882e3220545a63409752a2773b0c62391c49a0f44ec425865522d247fcbff97bf15221bac37285672ade4fd46839550a8772824a1d89d29a0f4fd434d8d072b1b277c4e583c3133a29bcabec38b15a547fe32a916922765efc2b391fea2ff276c50089c5191a26b28b4d13b1fba279c48589491302282451e8a2d13a6285c4fc83d90a162e648bf88d311aa236471e87db0fce20246f4875907160cb47ad800f24d6493c30293269fbb45a44f289f7146a281c50a83d91fb945a603f9168aadf27944e88a35140e268c1e49048aaa3279c50489d3134a583c82453f593b6280450889ad25a710ec967c505019a06f45df4d07809a341c906c9dd1f6b2724a4590491335341e34d85f5087646c4337870d2df608445e9887d156e2c9446a852b2c960334b75494f9c7a38a460c8da50a4e253c245407f8bea1a6c68392cf241a3ed433a86730876141403f89e111fe25d449e8a6f2d8e2342967c9cd2f8a2722906cd070bea46c47dac9f32daa3ed2683ca031a0e5cfa8ffd1ff2d493e167c28522a3ff043496789df1362277464689989ee717d47b9513b8caa195c1ab913b2352279c5048a3d145a27e450b949f07b210ec282850b17a2234c46b8e3d1c5230646d285270916582c4a7c48f0be202f4021894ea35308cc728c2f91ca227dcbe98a349ca339448b4ca1f140241d4bf38a109ca31a6c8b489e11ca227728b4c69b0bea29bc46988731c523064686974d2b0a5cfc317863117c245a4b6a89f32eda411a8b4c87308762b6c305828f038e4384404513b8caa0d5c42597ff2f7e16642cd8a910ace4714ab74fdd8a163072696cd2d2d3d39466838dd69b2f44ec9e24d3985c6246c4ac963f1c9a0cd41c6838f0fd21f9c6f4971b0ffe33369fa8824994b1a6c2db91a8956327144dd91690d3629bc2fa8f7094fb28d4a50961a9097195453e8a3b1096561c3288ab1137a274c19789e7072e3f7469c4ab1909629f4ac38a3705de58d4af7484b956219544258a7d1476279c5168671194a274c8ca88c7119237a46d289f90a0a1b2c34c8d9726be17ca652ca7d146e212c55886550cae0d5cbc1920c9563195453e89e7147a2ac43288ca50eee274a652ca7d146e2ac4ac3884b2bc259aa558ca7d147628f442589e70caa28b43388ab113a6465445f8b152f9a587a558ca7d1096195c7288a36909729f44f38655156233344e98ca50ca23eccbfa89bd142e0cbc504850b14760e5c4c089491216364483988c5018e033c71e87db1096331289dc0b501c9333653e8a370caa29f46528fb30a0a28ec55897f52b0e333434c86b11c6e11ec33788df0c4207fcaf74e7d942e27e450482df147538e665189bc9a8f031c8ff4ab194fa279c51d8d4713a6282432a8d91118a21cc71e8ab1145a19440864d4794fa28dc53e89e7147a0f6432a8ca52b0e22c49638a171a76533a652ca7d147628245169767118a21cc71e8ab193f210ec6a34a7d8caa329453e86512aa2195453e86512f26195453e8ab12fea3294ac38e390ca244ec86286e50ad21cbc1e0957d078239f44db958d1329431629a853927ae02d481a81fd05ed39f6bab93d72e5e40d271ccca50caa29f432895510caa29f455897f5194a194489d8e392c4223cc4b489e1126226c44ee8b271e020cbc10d8437085a0b8c1d09073018e033c45d83c1079643143998741279a1a645708e88917722ec9764e39afea15ccb108d91118a232471e87e71c5236945e58b452e9a3d2468c85050be6062c7268d91118a1f9c71e9169136e2024292938b300246ca467c2e31356511c71888ce9563195471c97cd0caa29f43288ca5297e329432a8e3914fa1944ac39507021a4b3ca9d869b13622774bdf832f043614142b38e37133219bc558809c9c73195453e8651194a590253ec65514fa5f346528e7d13da28cc4ff8a1d13b214141c58e391bae21f44418d0d17662bcc44a89672c6618243654e39994a39f44ec865514fa38e44f6832d07160f0c4ff8a1d146626344aa89170d321a7439587330dca5fac9698539017a0c043ee87d7185229e4b1396329cfb329473e8907128a25f44fb89d1142a117c2829683065a601cb5f8c130daa551446288bf280216d48a45807865a5a0c4f2897d128a241c34e95451c5e446446297ef8a825002b5fd6bf10f939f632a8a7d1c72195c28f8ca50ae617d43388e7d13c223fc49e89cd072e1bec4628873101231a45ca860b082a02bcbf1c1e9272d39f63388e7d13ba271c282832d1b2e1a64bf14d9787421cac39986e52fd64b4c73c85391b2e2312bf5d34929ed589e2178dc69cfb19c42fa9371118a231c45f88730fce34344048de92e361fbc97995850a2a145c73e8dd70c5e18c48aa89c908ca3e7e1e196269cfb23144398b950ce24bcc45f87ef0d321cac39986e7078239f4ad481e903e23e7abf1ce751bad39f64628873172a07844638de91a1a38a433885f513921414654845f09120b5c31980431cf9590e0f481849c7338e451989ff14922874aa6c45f1a0e2f6a71ccca52c3a38e44fb8a35142a5fec1ec8d072fde1b546094e398bea19c48cd891b1322276c50f8a01232a117c4628c191a1a20246098ca70a2a145c34e8abb14ce16e42a74a7d9c72) (q (ReplayFast.packedGroup 6 0x279c4e98a170a160cb4bed4d9b8c361874a89820303f609e267ec45f0a1658c471f88c5086e10b471e8c19197259cc2a681952f792c9e412979092a7148432a89531b3627742828b270856187c30d81e1040a19bc4d88335104a33f43e4889c9b37254cb1085210caa366cbf783911e8660244db57ef8a162e0c46288c7119238f43f38e291bd236945e58cc50856187c30d82050cde2d1422f85052716122441286d30be65d34bc8c2e12271366e50c94812f2223141028e3d1b35254e29086552fde271c1d08b270856187c30d81e10cde254c4b357efac42148432a8573072258c446288bf119638f43ed87e70fde1d64bf789cd065a0f0c54c8967207e49a419090dd2b5208840c257efac62231471e8bcb0a163314215861f0c3607843379631118a306483e88c91b4a231c6f487db2fde25944e48d19078614142da85f326be5002bf7c39112cd588629096212fdd602e0ff8ad0ac4319545059621301308148dd8ad10d0a55d2c03c61b3007544cc00d5d503ae19aabf7c9cb140624e44b888fb13be0f0c63c97eeafeb0e4456881e115ca403c3ee87db184e23143628a6aafdf0cb4b1891191c5e23142da97eeafd70d6c37757e9940628444e597e3933a0f2487b8fcf17a15f8683b85f2afb7432c7eb8e3f9c7e58c2bead4b70e655f3e17786552ea65f541788e1b00d601a40b986952f9e1622beac58b0b221144260869505e25f3ea76861aaea75e3439981a32a66162c2c8845109821a5430d57458dfa231446587db0eb2416462e89a6ae67076430e53c78786267419b93c6ac3f5e04ab554878b16164426084ab2c3e34229e3ca03133a4c8681391979746326e19b8c9a92df182418245218a4227b451d8a0f12de35244ec835706b2270c4d583c3208b5f3c9f84d4993da0e2cbda89ab06b6550a4b7c5211466283c6a485210caa1bcc5078a3312de26ac4ad81bd147617d4bff89ff08a2141421d93c70be62efc43180bd10e60c640f08ada9a935fa451d496f9476159cbf4495b93da2764bda8a0e8a4314844b7835706b2256c75985f50a4225bc1ab904526420d646a45045ac4228224b7c5210caa1bcc4b78a2d13ca41142b397e11d654116aa288cb0eb227946c489a292df1954379896f0ace41148cb8a1705be27e28cbc5f5232e5f72822c6550de6159c5048a031cfe58824b7c96f12b7279cbb3895b134925be4b790452643425cba250458bea25bc6a4cc4311961d646c493b9133525be4ef899d072219c437d895b91961d646c44521a08a35244b7884312b6521c6a4852112dd256e8228d490ace0d6c2ad80ed264114861958521138e4164943895a8a431484b1fd39b133114862fa83911b222314338880923d214848d24d498656279c51689d32ea6255c1ad89bc908725bc1958d4913ca28544e883911086268c1ad8eb29a9325bc2fa8d4906b619c48c698029a9317d46a49197139925be4ef8a07139625bc536835b11960f0cb1f899ca08b5cccbdf8567208a5d4e50496b799da274a822d7332f7e159cba99045290f521c4e85045a08a2314bed96b6a08b21cc822939b1ab6266aba9d7330a7a15cc4ef88fb1272281c4e583910ce217d45369753118a267443987db10120d0c8c78b950c161054bf157b9a3f229b2b99d7331cfa28b2b99d7eb2c6223144658e3d18321d64bdc86d50bea5e64483894512fa279450a8a992faa26ec1a09732afab15ccbea57b9af725fae2b997d3940e5f544b757b9ac622314404850b2fba28525b7cb6f10115e0e9dc86d51c755db619886feaea7195454b56e7adce281a5b1cb6329015cfeb7689daae5f142c7ba40e5816605bc0724eab8ace3aaab7dc98f0a8d341e4e68d0713b15bb69cd89ac9a9358c446288090a163522b70d1c72db326b482489daad7f17d4b52c43b1f0959ae5078a111a0e280ab0dc9e7147628f4a4f8da29a0f16dc6d1484b93be281c50185f52ec1195632a884b06ea1c4c2ca86e50a6e162c29a816f031e29d4b1e43759096195468383750e6a39721bac65506ea341c42587351d86561c54882a1206a438a9c1c9e1140641244cf4375ac36212c32a8d0719aa1cd439782d307821a6432b97f521c60f9c8748183033a068cb20859b15223b2c1c4966b06ea28245168a1713f23c741969073087614144d280bd198a0d6c67f8841008630a42454375871209fc9c1832b06b60dd44f28a072092268a1bad6a5209e0dd4285899ead4b277cb9f899d110a58fe3ac90f4a7070e2413f82330de215b40859383128a27dc5038a1508be14141968a9b20e602f467f804323be122439e96e110414e0e1c4827f046617d49c183750a1623fc4ba893d13e610ec8d885052dbe19cc0f496c7202a2084b6c43758bea2b8447f8975127a27cc21d91b10a0a0cb4291867306ea5ee4422845d0fc25bb2570c5f52fce23dc49a896d065a2a6c83997b9019e2b844c7963f0c5d4e0e2fa89f1140631e4b9f845f23be221402187ed27065beab35c9d3139627444e689c92c97142cbf356418e6a3354385865d0b1952d6a5a8bb7976e526a570c1e91d122b844b3563f9c2a21f42da8b2520cd58d64ea8525019a269ab13ccc7135d33fe67f86f0ac3f0064ac58590ac37212c32a8d070e6a55469b090e2a3ff166454891c505461c32683c84b0caa341c328958722065efc3728ec32276) (ReplayFast.packedGroup 6 0x2c8c46b921d132d055e9b584a72846166c0ab4b238d3617d48d886730cea10ec38d8b2311a62344714909b1e925b1a570c52101ca1954425887b2f7e159c5708fdd2ade5ffc938810d152208cc13f943b0d3617d453788d311aa23644398e3d1a1a20246f4875917c22f4cac291552b1a2dbc21d8adb0c16071c33996c521c12dbe4e490f713352b86425887b2f7e159c4a7ca112dc227ba43dc84b0a42039432a8b6f1fba21ec57089e71412285cb07949f13f228b45f185050a16533c21d835911a6253c46b4ae18a4203944258b6f0caa3f7443d8ae10d3629bc4698d0d2352394468e8a7c97c71484072884b16de19547ee86d919212b864ef89e113ba5f144f2487b95c2042c9fa807f13ce242c4a48a0913a6583ca4f89f9145a142c5f194cf0a0a10ec4698e3d1c5230648d185270916449443d407fa7ea01fc50394a11fa227da7eec6810c36600c30e4c91a4e23244a678a09142e527c469850b1832582a648c69b14de234c46a88d90fce34346f487592e763f7447f8975127a2854bc08e891e7217d41c6838f192220227eec69b14de235c6d288d31832142c68687e70d3616dc2478e330a8e08ec2328c9b29cd37461c5896695c355bc57092712fd2533c9c188d311b2142c40487590bea52c25b7c84b01ca148432a8b6f1ba2366e3408d450c392dbe425852101ca1954a838b6f0d02366a5b7c84b1fba28f2072c84b0caa03945b78a9706b60d64a574f45879229bc7a290dc96df28dc42596fe81cb2dbcbff89e91096410c5b792711486533c46c87592aa2267c9c1978127e20e244db820506ae0392aa8c84b24e2290ca6788d318321f9cb9d9551134d039618c80e50b155546079848ea0872dbcbff884b292a55448ad89e914de234c3f3973b14de234c8218a18af03267c19b8c3eae77280c64d899caaa3287c4f789ad20ea472c64d517fa2fe1c440b883b6a2ff130c3494b6f8a4245fc425865515221c0c5b7955106b22a5cb4389e91486456ca4a8a6f11a6282cb7f9043142d5bfe8e18a42aaa32dbc8bf85210e062a4432a95512d0f081c30e555196de45fc2908a9110961954aa889e91486456c51b8a6f11ae36944698d0d0fce269cb20c1bd0be614144fb961f97a62f6c10884550ab21ba40268b4504020972aa8c6d9148627a48ad8a0b143229bc46b8da511a6343460c850b0b6e123c95e8e330a8e08ec27e8cd129cf26944d19701273d4fd650b807f142937469fa8a1096df1484548917f0e06212c32a8dd116de3b44a574b6fa95e0d6c54b8a4316de23cc4b489e713be24c44f289e1138e16dc47e4b6fa2b652545378b6f11a53746425917f0a421c0c54886551ba2187410189e92a0e456c537948bafca234a8bfc5211cba148432a85990b3645fc5bd8874a2ff212c32a917f07ee5faca5753f5946a287c51e90752fce28028bfc5210b32212c32a8dd1197a4714386866f292a282c5178a4322b645fc38d91b1291545fe46988d10fce350c21d8b4494fb29f44dd4e95a2fe28d26e8d495109655bc6e893f513d2456c425927114de234c46c87971a1a1d64a588bdb08aa539c2b04dd195c25fa493893830a1620e43ea88d11076533c29289ad019a276a570c9e1295627bc6e889989097148439a95510a42195439a86ed2e761bbc66a872f05a60f0434c8e9507ce060c0d196410b32166c5488ecb14ea09fc1c488750ada0d6c971884b2c3e279c4f289e129562b82b0fd4b52c72142c7a18ae113754e0e9c189cca997280c4e5899d258f43d45d18edc9d2b148439a90e29097212c50449538f3e051a474ce9514051486b0f89532d0e23a44a9973b0a42290447489532e76532c290c953258e1482474d61f12a6352447496878dd25efa6a4ca0f1a922762474d6ff12a6148432a86ed0ace587c19596872f022b4447481e103b221648658898adff254c29098132dfd5f66b76968713da5f645075687ad0e282abe7ce2513620e8410d82e3117538967129370addb5bb450852c7af025ffc62492c6ac3f587c32a97458e6e1bbab0fd74512a6148432a86f30ace5f3cb0f9781098e519c58448e9817602e45c088e8ae8b195437797450e6d5a1eb7696312d0e232ab76c9db2dda2922ba2d80f12a6195437985672e8a27b44ec97b513555d164a985210caa603c379856730265d14b1f89d4ae8b0e44ba258138caa5e0456881d905ee02ec05c8b81302311dc584580f941e277c4a986550de6159c4ce8d892be61ff264ec51719394d0e4f8869b26856036264861ab013264c4e157db84363f1a7a3c32d066e265a751cc1d13fd31d61e181bd01e60cdc64d87eb0fce2ea43ff811b27e2102c02189c305ae31d24a9c953147614847a38655143a283c4f68a412fb60d64c0489c32a860cd41718e4d04360e243f287e9164a1f1465c8ea304795fbe0f08318afb727fc5078a1d0a1626ac2b689931642270abe8cfd719895ef61c580cd068641ca7a3c9531e8e28eabc8caed2c43493c5314b1787860cb41c590731202033c2da85b91b8e1ffc20282e105ba298c3a18437162e33126e3ce3d0fce33142168dc69e8f287450789ed13b227fc4c68955122e15cc1e1838b065a2a6c28590731202033c2da85b928021fcc3ff90dd080a051c16e8f4692a7148432a895313ce282450b97d12d7210ac46587592c42328c52689bcac43))))) (q (q (q (ReplayFast.packedGroup 6 0x28b451b86b30e5a0f0c1968a9b05b60b14a5a835b13f2141421d96df03c207a40f882570086122c410881f164a30547ad912514fd210e00880152f89125e11c85ab1086125c4f094ab23864fd4a65c9ef0d3625a447983cf065a34c446987e71832493c19083230a8e088c11095dca7eb27b42d5873513c2277c9fa89e52f025d044ee89b1109a117caf853f592d223cc49888fca387277c2d5977b1331125e11c94cb108616ac17c84972e5e58e450f93f522063f748e156398a163dd45008a43153e28d44bbd1031fb9125e11c94cb108616ac2ea85d712ee125c50e873507165d84bc09638aec328541c58735283a3d0c4db835b13e6141421d96df03c22864359872d05b60b1412b80430e92122a24bc5732ec2125abc8c6812ea95d861c5850b162e1cd4bc0962108be385434c872d295a1a04a6683e6ac433d0c4d94b1785f2245c4c68955162e27fab0cc011002a004c44f4497892e4fb648089f695c349ac89c4497865a0f0c1c58a9b25e2142c54f88f712da24d424b87dd0fae1f7c5d98aa9156e29e460a8b350ffa59545709790892f142c9f6838b06020bfcaec81e903e2125a9f6c6731eb62cbcb8649778472210c2eb85d5299616acbb089770e6a0be42b6923c92ef1cd417c8977270650741e093ed0e5925de196909912ee58644d14977871625dab0cc50b12ba249497783c30552586470a85470d3a21244288bad164a1fb4b2a9620ac33142c232846328fa1f943f38bad164a1ffcb2a9618aec32874bde89aaa99716aca65972394223c3c9a188d2a997210c5078a030e6a532cb9197612f030d6c73d57238b56532c08587350baa281c23d8a0b2e461c2c3378a7502be5e02be2c01311515e0650189f108be24e447d897107860cb4bc095e91c2a2124428869d175a1fb4305842f28f95e061c585150a2e3e8c3ee87d7156e29e43f791490c661a747cf4fa3865a259c18081e91f455c8e2eb85d50b32166c2c08a9108a629d479795b111be5c8abbdcaa113c15cbe50e972f14915da61c58c5d12562652a65c2f90786532a421c8432e332784780c5ab1e01580e54c970c908716ac42197192c0623246d28d1913e5210e17c85731406210c4f8845f13e231e417c83c320760cb43288e032fe9210e42197d29b47368c50f57198a163642b7fc51508c63382b7dc3250c561532182c7b1060a1d12b70c7a30f9e42dc15a44d789ca135c36756c78ed21db439f87b1060b031c1808305068207d2b0fc3c721b933f614789668473039451c8239147e17d44f589511312244c50d8a0d06ea0be42b989fd19fa587ab2acf5b2c7a1d0cb20c0cf0a4958f633a81f115b108e60728a1b141a142c4f58d9101ca28e450d89fd141a0dd411c964b2c3f29147ee8a30a60b1434982560d8daa5dea856c33521594c361a7930cabc70bd4b2a55598b2a556289cc095227156ee3448da0aa1311c4a84545b86aa516aad2c50d0af950160149404989b51b4626552f8d565cac4888bcf0e56176c3a882cb0cda533426182db26b61922a3ec32301f203dca3e5327a5e64c9a982c0232609347604a8d1c964f008459348b398c222ca97bd3e32a5d3f862858fe0a09f025c97b4cd38686413a5c7c03919a522ee19688ba813b0d1c04e45c98b922e3a870c02521c155ce2769572aab35694a1d50d5802a435289cc0212271554e10d93ca843f17f410f5551802a5da279ad60d1e69539e299963ca8c3006ca3054db80364e829d9c5d127653f566268fd4a2df18948b743ef87de4daaa21c1ab2ab150161529404a877165429a539189de536a9a7c1992aa54b86176934ea5a710949704029854a00a2938c7430ed2298c10f873e9b2347e46c8521da2561102837c287051e31f42f386d2973b0f1c0da8b9ca0bb13f42f45043812a025c2064fd18d021872728c0cf20e534760da85e72df52f8e2dc9240843f1a7c10f86308f4f0e2c5068a1b0a1628e44c48951122628c43d380c706021f743eb87df17662aa455b8c15166a1ff4576852700c62f8c56c867515c241725f1c1f10c125c6c82e47a78716142c3d387dd0fae1f7c5d98aa9156e305459a87fd2e1a2bb47ad80630cea1da43ba8ae18d3e4a0c31847a78716142c18082ff03e207a4b8c84970ce6510a24bc38b0ed21d0c62a873f08c61e9c3ff8063092e220c319862f25061df634e8a62892f20343be85470b6a125a3d3c463183234343d38aed092d21eeaf18a0e8d4f0f443538720909716dcadd45219226254451c8a0d1436275c52395d70a160e2c1e48f0f11a6234446b8c1910121fc46d2848f0bf617f4a869123216e424c7c6423981ca28fa0abd1f92c610396290884b01ca21ec570936105de5ffc381815704720bc442c42398a42212c072865515c2366c43d82ef26c25efcbff8a910e06055c5f1856724e23474bdf85672bde195434d8a6f11a6235c3f38d0d1b4a08e4b2089a284731a6c53788d71b4a23546f488d31a1a38a43f3887304fe19542b985f517c2587c5ed958522aa10ec2828adb1a32117424586d10b7a08e48374d1d9412267463c869b037a17cc648cbc514dd2f8e29080e515c221ec177884b17c64dac2c4858b114602dc9c84be3a6c21c0c0ab940895c3195429080e510f6212cbdf8fdd0ace55bc57089df1332271c96989dc96df06f4066843b177d2c8e34d85050e36) (ReplayFast.packedGroup 6 0x28e42fa8a3113d628345228d39170616ac46283751c7a1f9c6629763085629344e041e7847201fc4eb8521148a079c89d8ab11c1e1c8c51f86810f4e5e6a558c23900fe275c2908a4503ce0dd45584ab59522162a558cd9b147d29f6130825d058608c23c9c1bd066e326c3c992b28f4f160454887031e5d079e11c807f13ae28342908a451436079c2d5850b13d6202c36b8b350fda5d8c64d89c113520d5451f8ab526c20bc417788a526d62a44383945883cf08e45068a31147225444c489131436142c40587ab2dfe338459a880d1b4a2aa455b84651eb6411c89180f901ee2aec938939f0cea1a7c56c81e7131d148611c8a0d13d62e0c61588c4847303942d5807f0ae608e436a8521129228244858981142e279c4e987a7147a586c78788d311a2235c46c87e718321fc46d28759091e151c9759123083a03dc4bb8a2d1d6226f49ee897b0e8a0e343b649778bf2457c3a287690f460e345d047a793a616ac2ea85d70eb60aa46528981129228ecb5c88c5119238f460c8da51972411c8918be30bd217b405284fd037a3d02290ca7d047217d436a80e50b5601fc29087a712ee2ac48818d9b14863c544698eb12fc92ac650a8a352b3a30744fb497781ca16acb358ab11a720c123d3c7a72f3225dc4ea452181ca16ac2ea85d719e61484652c73526c244eca4a452181ca175c2ea85ab1b22329429086d51a723c5c52095ad13fe11ec426845f0a0a30a4240842b11be0bc46d1c2ef010934e62fe85fb0bea1b541c886fd118a232471e8c191b4a33145c48cb92ce641f482385e9014a007c7c94521908614845074ca58bea281c519897d120e3294154974a99e723bc4b289cd13965e644ea8f0d055232944ec87352aed32962fe86d507221bf446288c91c7a30646d28cb9208e151c5f180a5131d2ac66d18a1c847303942d5807f0472282450b89e70a164fd450489e7142e274c71f8a3b0e6a4d8451b4239847229f64f08f0101c908e603f82391baa03942d58cf314fa273450f8c1f11a61f9c72689b71d6246a253ecea300fe039411c8dd51cfe33cc2d58a7d2206366c521948b183d29f6751807f01ca08e46ea8e7f19e63c142f08a7d15623e34652866f1f9132966528d389f93520cbcd4f8d948645bc7104ea380fe039411c8dd51cfe33cc7518eb186ae03942f09103040a0bbc118825905ce0a7c8dd4ea380fe039411c8dd5235239fe28585ab13b63dc4b684dd581ca16ac2ea85d719e61cd46ea89cd26c228626eacdd526c224044fd4dd58a1625944968f0d055237544d78e67132e5e044e48a9f13a1399e6688cf5193533ce07285ab19e538fe28591f9170537561718e4d066a1fa43f587e70f8a2adc40687ff15da22cc63b8e6699e733cc6c8c9f32e52341e6a58d1899e7142c3ea8ce1117e117cb904827a38226da3d3cd0713b508e607285ab00fe272cb918239141e1cd49b08a0a847303942eb85d5108608e4503852194161acc50183c32076194410289f118f20d2c30f845f10423ac211cca03278e40ec1aa8e7e80ff01fc51c87a7147e17d451889eb141a286c28589511312244c11c85ab05f215cc290838b0baa175c70786b30552209c34095b32b96508c45280a3065a0f0c7a18cf30ff61f5c935873d12cd209e4f58e3f14891e9e03f8a0d1436142c4f58a391312244c11c85ab05f215cc290838b1b2217542eb8e0f148a0aa43d38a3f0d661a04ad995cb2846229405183c319e61f5c4b381e11fa2209c3104cf394f2305492792ed0a8e08844c747a780fe283450d89eb047215cc2d592f1065a1e9a58bcfdb1469125e62e89a280ff08e42d58573092e1b5403f89491412242c50b89e7162e0e2c6798a3d2c1e3c3c97888d311a230643f8848f0a8e0db41b5841d212642dc0e88f8c99e728242ea85d70e6a1d6c6798a2d2aee28da679c9e712162524bde82a907160be430085f91b0e1acc39683c1065a2a6ca5a879504661d7c3db89f9008e0894282843b25da33cc2454b1780fe285c50485ab1476279c48586d51842231488c8e3f1c7a30642a384d519850c1636a8fc9149101fe18286d50b5601fca6589e080ff0c142f085f50b560be4782810d00fe368c50a8a19143a194453fc6811fa2075c333407f860a0be408686d50bea29fc03f86511fba3754521407f80fe28d253fc6d514fe16ac1e185f50daa38fc7518a4894ff277c5018a11079230744f843058bae17542fa85ab14fe0c1439a91c3162e27944f4957726e9470e50a8a192aee507258bcb170e6a470c1c593ed2f0255dca5653ed8bea4fb28e1c9012c312c5e39a8b170bea470cabb97bd134d55de34086b3299a1cb28e1d7bd13452c5ebde92ee860b29fc2d597190bfa17ec2fa8573162e23fc49e97290716231445f88cb0fb61f9c3f7875912ce46cc63783c3065a49a40dd83052dc12c5e58b85f51c7f1b5417c96311c7e446446280271c7a30645c7854694ff175c2ea85f50daa16ac5058a0710861acc53f8a0f0e6a470a53fc8430d66280c17c8c7913e257a422f8849109a2dc46148a6b090219bc21595b32b962a5224bc239092e285c504850b13ce16ac53f93f59eea28f253fca170bae17543ad89e71412142c2d58d9114761cd453f8a370d66470e340872d2aee1c2a53fc98113ce242c4a497bd134a4bc42858d9114761cd43ad838b05f2)) (q (ReplayFast.packedGroup 6 0xcb49fa8883110a2bcc40687ed2d9e451c83e9673249e522e2da8dc6a7eb117c4c38635267259cc73785b5063a5a9c55d4dc78a0a371a9f6c99112b2246c8f28b0ca67321342828c26a40b1b6403f81110c6e231446988e31d6332bc5004dc7a3ca1b42471c6510d4e27fc535866f13f63f24771861d2c3207ec849463798f618dc47189db0a16306499c498788c64812122c75d0ed201240f5824491c731ec71e8b891a1a3064714898708be59cc6098ec92d9e18d42da88e2930f31ec31b850b1c7a2e246868e291d125d3450085b7079e364231bcc7b02221b6403f86371c7a331465c88ef12ca343460c8dc71d6226bc4e4845f2ce63b2431a85b50b7202944c34f0b88be3c2a758ce3d0d4e2764662842b0ca22724282861b0cde38da31bc6d900fe04443538c7b0c6e263448b8d0d183238a428589ff2b5a58cc22f8ec90b6a371cbfb4637822231ec71e8a990a16306483e8cc51796343471483d11b8e3ac422f96cf0c6d3ac63008e891f25371e23184170c5d18de60c850b0a8e16d42a681951c7a2a6483e8b891a1a0cb45338dc71d6218da99cc5b718c227228f0c5d723870f943974c7b82221b6403f8a09139631ec46288d323c21a6c8e18a10a3c332bc50889cb23871a9c8f08a0e98f704444e587e71c52306499c86d900fe282434d8a110d4e470c5078c7b136a0b8c4f893938fee32a263dc6d900fe1944504869b1422282c7e48c7b06b627c463c845f09121204021842b2826187c0ea823098f71a644ce834318f6023c5534c7b933a3c8c3168c7aa68726d41a0855f245d4ce608886d900fe282499c934314214ce64e586a7141e470c9c9865113e231e422f8c2726714f1e28185e91a9629aa9c9d28b1369478653591c38cde282c7e48ee31e02210a353c735091f3b0c62393e287a319dc28187f70d95044608883d112ca24b447789d3139a272c4e8979913b6142c84385b71c2a123c43191230d4d123e231846511de259424743d1822247841e88a35145a5284bfd91c311a634c28e1ca150a1625f448391c314594ca68f28759081541a60dc85ec891f30646869703091d0f468f0811107a223fc4ba893d142e287c2fa869b20d214148d886730cea4adc95fc863112a1b4488185bd0b762d0c8f2510391a6225443191030be14ade21d85f5150141a61e889f295db127c98b933f00390f468f0811115da242c4a48a3d0b6e4bc499489bd05c64adc8348863112a0f449758ca90d461a849c9506983de21cc71e9068a56f26f451e85b725e2260448592b711a64afa9c9c6750d865aac4b952bf983e28f21e8c8d3112a0b8c2db92bf0e421b4466383d10cea41da95bc2e303de0d044398be70fb60e5495b8245019a01249e6875ea65328f42db92f11292242c11989f90a0a2e14431889511a64bac2f881b522061a8c350897324e30b8433a8ca8a2071c841fd86d0970b10ec28588731c7a38a460c8b850a4e122c89280c7008e1d748af873f03d22b6a550caa11349329e1a0914e97b72d0c3a14aed8bea4784285910302222bb44318bdb0b6e1a6c9788a9f1c6623dc3534bdb8bea142c881891b1322280454f92330b6a16e4410881f175a2c9456f9655194e4e4c6eb4aed8bea142c4398e29183234345f0974d15da48cc500848f17b65c045e9523388be377a8bcccad22f2411a8e1c7e71832151c23291c2a3c304445018a09140e284434d85b70bea25c447d8d3111a61f9c6868bdb2d5a470e23190b9879e0cb4a3e411182221b6403f87351a3a5c4451781110db201fc39a8d1d2e22286450590b9146d46a617189bea2770b743665103807200d401b91e0a173592c4fd4d1dae0e1c2a088c6d900fe04444e989d113b2466c4ed89d51f923d0417dcf011e19044617d8d1d143a28ec507891712aa2634bfe8a331492529428585f525e23854353846508c63064686970302210bee36c807f05f629047a08fc91e023c5a17dc6d900fe0bec5178f4121533c04ba58fc985ea3f22780c2f3212534861f194d307ca0054c0242fb9a420bec4a48981142e0e843388701118a38f43ed8cc51e0232e217dc67105f6367a849c0890bae3f6c24942fbafba306471e88730a161494b208a9920fa0bea820c6b324653f6e253844e9a4334845034fc98d6609d4b508f8d894e19b2690cd2114113d062ea9291094a1ac4538859108a2530c73ec3830cd135461f197249a430e842fa8a03127225c447d8a6d0fc623144398b9503d239fa353c5f50a1638542328863112a234c97586a7257e1dd482087689a3b3484adc8d1d145a5284bfd8d511841347673e8d1d2dc9348651e8a1112b2264483a8a35074219c438088c510e638f469097a717290bee1d086711cf22e54b8688cb05f61d648214f01abb2259a758c3cb2c193a8e22894c29cff34343f3924f1012145428b898f0e8a18bc34e87789bab1f6c7d14d91865a1f9c60c924f25da0c8caef85469a3b16dc2858c21118a22fc4648e3d1832468c58a8da517962a6435385e91a3a17b26b7d5d905fd33ce85c8a6a994b280c5078a11185735bc6124c1dadca2852558c0f92bb92936b738a1086eb19448dd4239964a2dc49948cc480ff08e44f5807f1436291c51c8a0d0a160f2485441e7840a0bbc53e407f847201fc4eb8a391436079c2fa8a31147e0dd4290c6811a8a366cac3862086eb) (q (ReplayFast.packedGroup 6 0x37a41918cc7065a26ba6d8cb9b009e044417a82f31cae0bb467696710b5612642cc859b15224bdc2c180e923e209ac1c3947302620f0419580ed05da36c4aa78a3d138a280498383232803404c988cde90fd10dee1bd8711242b126c9f14ced9cae15642ad8c7b0846109c07f8ff30b1216442cc859b25ee3a740df8ec30dce51ca5cdc11105ea0bb43288ced0ace039c5cd8d612ffe174c0e08d6b16f63b8e1d893109ad7186c388844527c535862cd8a9116f63b425cdc04d0ca20bd41798ad125c200fc4518085111a080c1e7941319a62a443748b9a99db194417a82f31d4e1bb472b835b01ce31ec2e981c102061574211861b16f61c14381931098f715642ad84270abf214c2c8449985da044424c855f1412281c5268a110d36358467694ca8abf12642af86f718f635aa74ac55911c2162263dcc7b0932157c37b8ee30cde3a8c9b5949d0b564b0a63dc55f09321bdc63d8e951ad70bcc6b5508d858e097a74ac6f71dc619bc751936b0b564b0cb9f4d6b85ea591a63dc55f0dee1cdc909811090db132c229455f8932044463d94011ac2347474a855f05ea0bcc42d886d10d24b247104d619a3a159c5e24c7b8932044463d8ced146627644d580cd037a48544ff4ced99da3476b888d1c99db044424c82f3178a1b94374804d14fa22ac10780690d123684b7b93c1094a555c12f4c7b98f628cc51d89d9122e29244c689550bea5ff44ff8a81887614148d886730cea2a0495f4c7b8ace3ea45e2c2f305ea395c2afc4a70abe29d438191ce8abf59b48468d7a893331ec39b84991412272c5078a110d360e841e7832d21021c6c2af8ad32f02267224cc49918f61cdc0888bc51ac25cfc67689d3135e3d1cadc4ced865a35ac67695b98d364fe610d92a5879e42026b0c2f505e6159c02786ed1cae561c25384292ae235848da8179029e05f42c8855702612f1624c8c7b0e6e5e04b9f96b7254a421c4e48997079e14140de871b178a17ca952c3cf0d364fe224ccc7b0e6e044417a82f30932229c51d8a49094e5ff46b085a9029e16445c085ab2b72528c60f97810cde235495289c2ab73276491e89ab019a06f44ff8505177e10ac2a984289ac33584adc858e98f7126434093e318f61c42576caed1b4156e60a791b4ab3b0cdc07d55898e022902aa7d15b0e41532e71089b4a9073f247808012949b29345045401ac8a292254eca9d00dd3b8e2538d612ae25754a418ffa8c6f01ac03486948223044436c82ed00fd1266341849f2baa528c6b09483093216440aa954e848b18840c7861c82231b6403f8111048a18dc50c8eb19f924abc1f2941d0baa3b8c25286b10e561a1475852af9f924a44720cf01283918de12289cd142e287c31b869b143a39046104637848a044436c807f14321a0431b8dbd0e0e31ee54882711b425624576c585070d18de34090db2cda2bb49f1424582221b6403f8c7b048a274c31b8a3722fb3f2461583e50eb617543589777094a3ac43954c2b9f924a44471cf010eb518de36c807f147a238c31b8c2b147518de34c915b0d021994333849f04e218da471ca3d0b6e4bc44c089491216142c65783cf065a234c46b88d91c7a1f6c3f38c191b4a1d6492792ed0646151c975926b01ee1db4471821d0e8a104466248e392162524b8542fb8a160cb492787d506021de42fd85fd22f9091636c807f02220bec9838c7b2996091436c807f0d32180447189d51f9245e42ea92aea2f33f24399872b07ca3c34bbb84a51d61238e34e869f0d320e8419692091c7a1f9c60c88e30132025493d904291c7142c83e924f198a0e841969073018e008c72887791026238c2d5873307824bb411090670cf24cc49438a6a91c7240488f844109764f1a122c955131a245c4ec86990a161a7c34e832d048a1f9c60c924f28022024313960d01ee1532122c9d9148245e41968fc912aa263448b87ff10c622545f187790ec2238c4e182e3048a16ac39983c107ca102c78b85e710ce3b8a122cbe312024bc42f482452aef0e7483b48e3918a45e4196850b0466238cabb804708be14142d584890e66208440f83c1107229e42fd947caaef2314431823311c6141422f96730be221340da8dfb985237ec3bc517981e63c740479178a99731ec36c807f02220bec983850b0d3e1a7434d97fd13b6246c4ac89910742532c71e87db0fce5904662842b12ce493c0f08a630c3e194450089c527164f32a65c3a11322256448d8863118a2f8c5358a63065a19e433b8e510e854c1e35386990c021a6c8b78b170cca199ca89827104ee2a52758cacd1cdf4c1c3364637a7c65a3a17dc6d900fe3ac47378637112a532c4d78cc713aa19bc7e48ee305f5532e36c807f02223ac47378637118a2254a658c210d4e404c4e154cb8db201fc0888eb10d4e18dc4628c2113fd091627e8503065a0b8c63b8e51080a0f2c3ba824520ed3ac6737863711a622547588505195e1b4417189c4a9173084524520587423fa2758c63711a63ac2608c39f20ed09164b58c11048939be31b88d3112a218c08886d900fe39bc4b2892d11de272490286a713b2141436585f317c6346433b81bb29154fd61e582dd0815481665789da9cdf044463d8637112a1ffc902845f0ca21b649fa883b10822b7c60a91491852261c31a8e6f0b6a5b3c11d8abaa7eb117c2858b892c82) (ReplayFast.packedGroup 6 0x1944755809d009a4c1c9a0808d0462504c374972b09da13c420d53418ba24b441f18e810e5e355c1639344a60f0bcc04590932ea54ade4e989db13b2466c4e8527180d601a434b51df921e25344c2876aa1c3241c4a2897d0ed5435617982ed04121874ac38a949f6b133434a4e21808200f42b0489f9152216c44f8869111a323444c4e0993b22f7c4d54ded949229346cacd11183d2a06b5c8a3a949b27b472689c28abf3aacb9f441baa321642057c3a115a502762ac855b11c2157a02ec09d00ba106c05789ef238e28f44e290451359169672689ba893326c471089e4883704442b3805d013a02bcaa4950714860d6437985210cad04ce1ac8a96815f027402e80e50b56550202ec09d01ca16ac088857300ba02bc0268a81083601742b98111013a03942d580af009a2a042d285cf0ba6435452687370466307c46988d110e62dc46f6849905de0d5c37886ef0aa604cc6a4d767147504ce2fa813311be5f5a540c73715c239ecb768d49183e57cc4684a5f95ca365453540af8e6e08cc29e85672f020fe4057841b93de28f45248a5f1469017604e80e50b56017420d8a81148537b651697fb1bda268a687c33713392b86328835703cd2a06ab48f148837027420d805d01ca08cc2d58ae1150227bc8e38a3d1422246c4ac8991135a280451a81bd066e10ec28285f50be2218c43588730fce38a43ac860b0646377c203840b0ce603c422e838f23c92a06540899d18f2277c0de8ed91e1d2a06540947b13f2343c4d24b23a6823c3a540c2f9164606f45408db51e1d37b64fb95d31a1f06f42828ed896471a6c4cc96eb124a268c4cd83c31a1d2b864a7849914121a6cac64499aade12645408fb507922c8a20dc6511fb9017604e80e5046616ac088856706b62a5c753841b148645748ad88d3146e343498384550aba03b4505915d11a6235c6d287e715023edc7a5805d1bd9228e6de89ca88371bdc119853d0ae6106c1778ae1147a28445008a350bea346443188731c5204cc6ef84550aba237c07e88a29a1f10ec2828d0f1cb217d446982210cea3dd443990e10c1d2b865708a09145a51ec4fc88d311aa235c21d85051c5237a46d285f109163fd4938913895c32b84be08a0718f2277c34d8e590cde38240c784550aba237c07e88a895c31a6c5408f0f0792234c46a88d710e637a46d28ae10bea382422a855d01fa00f409988de95c3455448389f70a0a3fd48918e5905162222540c69b13ba279421d85050bea34c488191b111ae38a433986751b4a5914245441b815e27bc8e38a3d1422246c4ac89911402276c51a832d08361a7454087e71c524bb43168dde95030e2c3ff886300c610147fa912323c9106e1c585f5140210ecb6f81f10a0a0cb44c88959123646c433992b70ffe218c44a8c6f00c6448c9f6913908ba477a057ca81141223ec49c97c1140e272c4ef85f527121a6c7ba82211e8a382420d80af272d2a065408a2d28f6583c4fc89d311a6235c46c832d087614143ed8e291b4a1d642f8848b1fea2b82540c69b15023c3c46988d111aa235c46c87db0fce38a468687f11bd236943ac96391392274421d85051fea122c1459645a27217c2b1cc3c90d360e2c7a2836b18de46cc4b38e89065a06ec055926903092a0634d88f3126225a44ee89c713ca17d4540561b87a641dab06c9dd202626c2af8c2af28252e9e4ee89b1274a266224cd60f134a274c82489e6813b044424c809d174e159c1768a0b148227549cd89a6abbf290cac7d569183d535e13d8386974f027424c8ba70b49476e2c891db0b152e9e24c809d0e6e290c5d385ab29ad2e9e08886ed2b0e15642ad8e9511c211442c8814f10a601bc1fc84cd05e62a522d2d7f3146d027624c8111013a0bd42d285671486456c5d38a0b266e28ba5d3c1110ace2e9c2d5915d2ad3235caabcda518f54cde4fd89a7137e3d2c21d9337202531eeb6b8f4b0be12e9e088856705ea5ffc2cc8ba727c6115463d4ba7a92a456c51b862f174e553eb6b92c19e9617ca63dc567009a54642b081030112069c1c382f305da22ac1608231258113d62c484f50b3214222d2c499013a04442d28c7b0b56174c081855d08aa532e521915d11a634348ad9307a92a4bde3178a3698f7156c63d8853020616442c5808b23b542264fd89a7274a26fa2d2c499013a16945218a2f22b628dc71089be99db0cb484445a585da126452185a519d93b8e38884cf27c536f6196832299db04441ad8a971f520bcc72b8ced0b56174cb388ee30cde36f2771c35b06f6166c548858301d206fc56082e52ad2094c09c4dbda2b645746d8d66111a933b61798e570ab2156c74a842708da03fc810859915224bdc381859105ca0e04b284b9b8406188a073c4e90b21027624c8a0b02220bd417982ed09322e6c676856701ce36c42e981c12b1e59c404e8b7b0b363b8a04ec5ab1b7a0dec3728a910b06187456081e1078202726d8d7ff0b324bdc76186e51fe653b4225859108465462676cb9b02220bd417982ed0932395c67685ab2ce24c1c2cd8a910b062dec5608db107820b14ab481e1013b532c4ed8a3d138a28044d6821b0139532eaa7949d9fce235a6d8c11109322e6c17682f305ea33b42d58db1260f0bd41798e5705da18041bd866f16f6053c2c784270aba03b458b915b1a620f3c46988d50fce)))) (q (q (ReplayFast.packedGroup 6 0x43c49f1437b81ca0bd42c1858706f610a4a71c4cb2a3543c624d858e994b0bcc07282ed2cb23294327864b29c643c4b3b82f50106129c8768ea30cca063c31c88dea1e31abc13a866d094e43c2b3bcf0d0ea23c5c86386992aa24a2aa71c26b01ca329432582ed0b562754520967729a229aa652d65904d6039439b8ca505ea4f242e9968ea7931794a1c96a0994b596413580e5194a1794b5082f528713296a7180e505da09ac17a959f094e43b475186650d321cdc37686ef0ba616ac652970308aa15b41ad93c90a16151cb5b884918322c9446985230e325fc2b81c4a711be52e487656ff8df21bf433894bca9c709ac2d594e2adcf0b1c1618642ad9f0b241668642acb309ac072808d2cb213bc27986410c9e4ccaaf1ca151dba268a776ca1f13b63b744d642df85be27ea603c94b094e251a3a9c1550ea62aaa5c2ceed0b150e0e25286ad159909ae135948d07051d4ebae875287070bcc135838101ca09acaf183832dce16442c584c10956109cb758c068707039432596cf04d65bfc0a9815507062e149b58ea315055bfe072864b2d9e164425382f501062e167108b84abc709ac07297012dfe333c0a980e50b22109caf156ff82a65bfab80d6a105b62b2432156ff81ca164425396ed85ea567ab67c26b01ca0bccb6756e785a61afab67c2f52dce0e042c585910b365b3cb278427180e0b4cb75c2cf0c915b3e1bf96cf2782020c92c56e7ab3e3b9c1c0859b0b225b3c2138cceadc304140e181acab3f00fc02086449dcf16242c581532d42109c0204453adc228ba20dc46f14d109ae072841b04d65b9c22982f51d463fec7738ee12b3d3b9e072826b08a60bd420d8ffb2dce3a8c773959f85e61144b279439085213042d4871f2c4a09ea773c2f51e8241845bbc01500263882229c0e504d65b9c20d84530b322bb43a982f32bc62ddca1c959f1dce333ab73caab0b162dde17994392a3109ae135841b01ca2ddcb7396eb08de578ab75c41b08a60394b73808d0116578c3fa8ffb0851114e07296e7011a022c2cc845305e60bd4af1978f08de1fd427a56e79dc22bb47514b7784d603945bb95e32ccf023404587f50b1133fe2a38aeb183d2dde555936b05e6021a135c41b04d62ddc7518cff29a2290c52086f9145e22fc58a8c1f05da5b54bc18ca4a8671b548d24ca5994a272a67fc2f5083603947a09061002a2e12667c6450c820b4435f4b7796ee333c23a4b7784d6106ca19873701ca599ca8f858b00d20bb4903815328f23a7400a96b9009e536c9588b7719fd5ae632782290c89599eaf180e4a8670bd420d80e51e824dac5c24d3ba86653225c2c47529921abc4219619283a3c5c16f974a84d7599c57680e51522578c179859b0b321d4c20d8b8527c60bb4074804f08a634ec773863d0c72109c2278591011209aca3c81bf05aa0a7c38686e502624ac2773ca9115da10a42c28ac1180d34eeb338aed01ca2a44af1841b170a3b9c2cc93e31a76536c22784552dce190c34c96b8adcf09ac16182a70cde282c4fd8a2f08765b968ee8ddead73282c50c850b1ba6290ab33cac3170a106c0278aab01ca39742c5966705da1b940a794790dce03a409a92b19dfa4ac2576c59927c62a442cd8a7504e22bb2b5bca15146a374e2db8dd2accf16242c596b72bc52b0e9498ac30d121c425c2c0e50c9e106cb5c859b05e60bd417696672d9e2e1469dca91084e16143208ac10d7d2e16072864f0466113c11486430d3228bc5c28a03142231e469d8cae970b275450c890f129a290c4fd8f4b0b6e32bc5c288d2adc3377c4fd56cf94ea35eab5cc64f155635ac2c4858b2d6f109c0a996a18c8a355c3204d6b8c9e11d45659666883703943258d6b05e60bd471094390c8a190420d94db045213b425386be9ad703943258d6b0e6e5a84046966b01ca2bdc2b6978126655a866b5873705ea5a3e072864b0dde2bdc2b683592f025a3c00d8ff3088a5a82b47c4752d1e2b426b5c0e50c9635acb35808d29da4ccab56c4ed09d21902b35c64309e21912a76d4611ac22aac2c58589029e1294a76958c9ad70394325966b1ad60394325859915224fb4b50c44b29f2536a6b5caab0b16053c5bd861d0c3635aca7c968faf8e1912b35c0e50c9651846b08aab2cce547c3468d6aaccf11d401f8644aca30f941f183c11e1a1d6c78b9651218d51eea3d89aaacab28f44ed89c52ca30e84171821b1175420e51d8a4913865ff46769082ac8f0bcc7f952d9a5b2504a96fd2df04c13a46748871cac730a8c107560f80363fcaaf9c271236a19aaae9c7d712cd56369f6861b098601baab4c06d09862a5260ecc1d142d51ee4d2919b13454fb630f82a30c354e5e58a9666a60f0cb491b50d5943a28ec4ff980913553d063ec82f505e6020a3ecc08901163f6a088c35b1d4d039686a811100ba17440729307272e3d0451794d1141628dc52087d913f54e5e088805d0ba2039498393412ffe435496883e31f923a04a6894950d320b3451b871f0b52130420d84550c5e343444a9652a683022c5578f012f194c1e2e8873519aa347439791e11ea22b24276841aa1ab044402e85d101ca1a9c17997ff08a24c1c9a090d52712424c96850d5822201742e880e50d4e5ffc22890d4a7134a441c08b80a6831a9c7e490d59f6a4352983c11100ba174407282f30d4e) (q (ReplayFast.packedGroup 6 0x27b44d58a1d037a326c85187eaaec35d9cbb04543918a2dc460c85431e455d9e84b86711346438c50a5761aec25c2e4f089e713ba5c2c4cc5761aeba266c6839370aebb4f0c6c457419dfa0a8c75985f50ce25d749b88391118a231cb1087e71bd21414af58c9b1e25551600e8735148200742e887352a8a27a44ea8f470786269c50c96d701e65cfaaa2d5452f3a55b60268ae0aa8b534452089e926e2232c3ac8d89134d438e8cb8d88854726944de8a1713ce465c651401d854655b4ba990e323c23f2400e872f0e5a4a4461585ab0ba21a649779619037a5074282916110c617c200ed0e305e63f248f0956d2ea60f04aa2872b0d321ac4176875b00224bbcb0c801525a23c3400e80f31dba1fa43f58ab7101a3b22aa2c5ab0ba217543ad92ef283a5c2cb0c52c79b0617c2151d56d2ea6438c38997672ec20a8c397872b0caa0f0435986ed0dde0f9c19581a30b22162ca91920f0cba198c2cb852d2b1a0ee496382d7054e0784b9295450ce25cdab92c8c511961f6c3ac972520b14b1e96387fd10022dc46f495452e4219c465452c7a4a64162151d7670e2655b4ba990e30b5617542eb82a30e5a1a6435993751e2e1d6c977941d2c3236248b087fe854755b4ba985d703821c4cbb083b9009a438c39483e705460b2c162893b0cce19b4ba091b50b0e02d40c0520f93da26ac4ec92c714390a8e87187290bae0f9cbb3956d296e0b6c16582c5009a483cbb097a7009a5d84ab690e32f820a8c12b57c1809a5d84ab690e30dd6096c151c20f0546572abd3c7130de224cc19586690cde521429c80bd2f4e5ef64f689ab0f262872bd3d7372ef7231446587db0eb247bc82c520f92765214a0581d9241e14d2bb0d7670e2655b48718357197a39ec32a85d50bae11ecbb0872d0d321acc78b875b283a5864ba595512ec717d453b556da1c655b48f08fc92ec61cbc3969291185616ac2e88699218e4abc171961922d3117c2829168aec75d8c871956d1a3a5dec39586b12ca15dee2ea9650aec70bb4ab6c71321c65d8cab697a70caa438c394977aaf4f1bb4377856906b95deebbd85690dda195cac397790a695dee389957929d20d7437786572b0e5de429d9755017a19bc77e8554aadb1c4cbb390e32ada5d8abb3c5d12f995d8e397872d2522175c3598f170eb6431c8e09374aadb52dc87182ef08f655b448c82f12cb955b687197610e560fbc359956caec30bbc2eb872907ce0b2c49d948511be4424042575d93c226c44ee88f513315cde9b89736a90b3e0c33650e3a90a1754397872b09da535487157538ad23ea2871d4850baa438aaaacd6520255216aaa86bd290a1caab9fc323174650d2b91c3e70e52068c70191daae33268c4f287931429555604497190e561cb4b9583e305b61c4caaa85691f521bc41fc9723065655e405e94e92e5f0e8491b5555858a0f8cb9787132aaa5e72b97c7132e5d5c66169872f0ba25c642b4973f23a650eab9fc5692e46035437880bd06560fe43768fa908f6195cac385350b023ebc04282f303b255e431089e929d219bc37f57238dda3ee429c97231ce95c961d082feaaab5cfc02697410d1e5c941ab8cbd04ae063c10083132aa95d063288ae128160bdab8cc69905a65c62b92c5d12e495cfe2ca97150e1e474c974853aae5f0bc4b92c9e914822754b1888c50fce0cb41e197ac96272c4c29d57198e5e17442d59718ae471bb4ac38538ae33286451b89fb18f6458443157118baa2f32b85c45f1b5a3c8a73ac68f031d2dfe2ea8b7e982739d4609570791ea117c36a8c7e91eb117c10d833b01e623d464957038d5e4bfab5bc6ad2edd5a3e23a96a0acb32b447f9820900da112a16fc2df14315426b5684272d41538e07294e3031d535e25390e4a96719bc30d94d0a7931abc3364ffb8b2216240b997a0970b03941358ffb0bae0f948f08e8d0e6a0bcc5c250f18a4a59844204b8582a60f942eb808905da162c5c2845129ad3fee13580e51ff617442ea8f1f05ea43c278fc01b002611d435b8f1ea1e309ac7fd85d102120394878864f009e192c2ea965907c63f249f386e50dce0bb49e45493936a27c450393a513394ac696588a0a1e30bcc17a826b1ff6175407290f12b3e5a841768015159e108c32182291fe543c61358ffb0baa0394958873521e20f8c9f352b184d63fec2e881090baa039487886b707c63f2404286410e5a109c32196cf05da08a4027949329664ac2a49d4930b1d52ce0a78e9d296647c4a8450f1802a567a7fdc2f521e20bcc7fd5677912620927fdc0e50c960bd4072826b2a363fecb2cc015284350843a84ffb84d6039435a8087083633547fd551b87c64d32878c2f321e154566148452919f270c46789feaa131ba409754b3829e3a740df8130a79352cc95850f184d603946aad59f19f65c049a6801499f71ad42378640994b1f9c6de4bc59aaa1c625c8cd8b13b10dee27784f30c8109ae17980e5194a0bd4b2c826b0b560dec04481530356020c5c886bf19f653d43258455178a290a5c8caed172133ee652826b2cb20dec2e980e505ea020c04485ab0d7e333c3218455084e08b48768d61178a287c83a8cfb14012f1660f88d31c52114e2298a0a86f7039417a826b27920dec68e85e50dca2f121bdc0e504d60bd49e4964f2a2a1794a1c95092c4a0dec56083871522) (ReplayFast.packedGroup 6 0x3cc19681bd2e7e0f341d08a6b23d2231405f87e71832141e8c880f3239a299c19242a39656275419683a1009e0a8c2b48afd0cf2243c4a68985143227ec4df845f05c6086c45d83c107960f346068c930a0e1a6434e87330ef21dd42d591e30fce44d2606c87d110a2ecc3f6875906020c949b280bd24d92bf64df82e3272627ea151c9bf143227ec7a582a315fa269a5bfca6b13a91c264398b94849f08dc00e8735049e15a43848fc905e6389484990c5003a1cd411b824f14a21c241799179074215a408586570de60cac5bf8a2d185626f41e08c0c96ff0e846b18e1d0ce22dfc70f89b29c3b42a4a7289bb2522086c1e088ba96ff141422f85f50ce2387453b892912c22dfa8bcce251f9242b478650c586b64c8c85190ad8baa1ac4b7a50a38022005401d5093837e05d49e94e258116424a70ec5f5192607bcbe54709946e29444ea832d07421a3ca6885690e120d6c379818f0a7202f48f44709a9a228bc70f89be849f08dc12782331c4a0bcc176870913a6269450b8c2b1e8e3872384cfc91e8e1c244cd89f3139206f4079973f07824a4478096188e133d1c282870912ba24944cb899f1346117c2fa867118262dfe34e869f243219c42fa8505036a06ec3bc8761008e1224410881f1c522eb453c88952c7a4bf499347098a0a06f43848a15139a19c490c4709837a03cc5bf867121522744384929096ff06f42829219037a1414bcc89d11826423434c8bad0c1610ac5bf84a7085245e4277847a96ff3f2424988991e1a05545bf4e259c4a28da846c50510c217ca712c01d0e6a5344a4a8b2b1e8e27544fd89a7143206f422f8a7701e631d434c808f2e7d31d663d8d831e45093e11b8efd165631d412789a5142e274c6158e1d837a03cc384c3c12e7d093e1278709132a26dc4dd89b3135e06f407985f50ce25cfc53b83c11d151c261718e1d1baa272438489f69c3b265c38489a29bab086c02282430f7e1f1c53c8af306423c2c1e092ae849f3f242ea85d7215250749779619049e431a63ad495054628da595c2ed046d0a8e4d38a1913f623d44df424f8bea23d211bc24f2f9a0a8c12786550ad21bcc1ad801d0e6a2944abc94e9074208dc4f089e713ba26c422f82e3043622ec1e087330d324a3211bc2a3049e19542b486f306b6007439a8a512af253a41d0851f0216375419585732f2643142158c75137a27e41718ca30a0a0f0c80788bb0ffe08dc5954c758742588428283c31e8626dc22f8481104220a45b88bb30fe21d641cc82ff18ea0c02151c24f2f9a0a8a63ac3a1286a56a460581bb160f072458342a3849e195400e8735054627b451d89ab143a0f0c0de8337193603cc90787eb0fce31d45d487ff1466046c85680431386389470e500387864dd273fd4b725212bf636a8afc854701341278655003a39fc84682a320061ccc851978d23821644a91865d1da1428e127801d0caa013473f82a320061ccc84690a3252258ea851c04d0caa27541d08f4721460234276858921ca4f5c00b8c21040608c4465825b0eb20b5c64089a6a14719547598d570d7a521c37482c72982096ca948536a007400c0d195230406428c342861ca14754cc9f65003a96e0f9c16d82c1058a1ba412d82032a464f5ca7e42a3a11a007412786550e6a3bf415195792f260d741d086f320061acc35890a32382162ca91852d27d947060a58151236a5ccc17b50a3a18e3d0c9ba50038e660f04801866f0d0a5f3ca91813b288a557a846c04d15c20bbc151979305e24234948847b1232216c8e08858a11b0bc417794b708f62464b2e4e7f803a013412786552ece5d0473f87330d32387484680891c06566c85189e113ce2774bb189e4a1470e449b888c511961f6c3ac90591e8e47a457280bd03c214e4374941303ba29f2846c01d049e013470e87330caa428c19586e9211a1cccb9b8d57009a5decb9280bd03c214e412d959b058e005270ec65506ae3874851c7330caa3acc846c4ed2f0d3aceaf88d57211939febb383c11c4a5cdc46288c711961f6c3f3875920b252c41d08f471dde0bfc57c95e32086267c49281e90bea5c6c73f4e258caa0d5c1608e1d8112504c1778230858352dc1f382db1c39093e00e87350ba217542eb87270e460b048518a510ad2276478b94e906b604443798a41126659242cb93d723e2389412793229c4b09b417282d49bab0cb499d8391078652d47598f430bea19c453688eb125231a471288c5015621cc4048dd5082a182a851ca510ad2428c98f893b0a6e035406e82f7236a56ca98fc5ab263e277484b9216a63f15a44998e27126631a409d893b0b1d45ce06a85389bab0cb41c8919523d231a446281631ba9428e2b490a302225e4a851d0a313d129462b4931f01be0d64b798a50a1470e44085851f0ae653443478a5113aa4dc4634832d23d2231405381630fce034c8d991730f0129462b4835914a2063c37942c1803a1cd42d585d1214617442d5970b003a174439a85ab0baa175c39195452ec224ec0268ef907225e7433795b30cce098c16083c306d61fbc3fd8d8912f64bbc4468995059202d429b865126895e761c8804d2f3a26944cf895d11ce266c1e18f430a0a117c4ca8ae11e8e0d2c73587e51042212434e947d223e1202bcecd89066e1ffc3fe87e716e2326c8ca95eb15c22732bb0d7612147))) (q (ReplayFast.packedGroup 6 0x11d4965864129760b3ca7a494b807e1a9c00e86ab0baa175c49d8f1f0ea214ecad180b52df91a9e00e82a38d560bcc7e482f5215a252c11b8fda807f007401f82a30c961a9c5bf844718563af48ed94f92d1e02ec32280891ad64cca615c5d50bae5a3a5bfd3ed0c3e4f5c18581d90a76223605a82f68d4f007432582f30d4e0bb417a959f088e4fb430d8ff327ae339c29d863701c50a8e63a888d007e00745bf8c2b0546566c00c801b29b60d5c17b4c75911a3e0c01f801d16fe30aca8d959b089f33ec2274c2b807e22345bf801d169b17542eb8b4c96ff1b9c0c791d30d1d2d36a7c96a0911b223401f801d169a50ec29a85390d1e4f5c5bf8a5106b603541dc82f703be076415382e9011a022478f4b7f969a14e4446803f003a2dfc75e830d288243ac00c91da96ff2d34a1d888d007e00742d585d50bae375432783570dda51043918019002211d49324b4d911a00fc00e85690dd21bac38994d120b25c44395872d0bae5c02446c01d05e600fc446951b18ea50eca688c2b14a20d6c6b1822d0dce29045a68b7e9857223463a8c2b007d38760dd84069aab15544e44c75803a0bcc01f86e90dd65c448f087531aa9223600e82f3007e0cac446943b0a6a14e4a6880bd1856294406a8c751c92510c70e88a69c9356044504e1da886155444c4c758b0653442eb85d50b5600fc195801d0dce1c9c39193d92d9e0e1c1c49589118a23243ed8da5060240b2615c539174e0d5c17a9440974f0c341ae488d8bae175400e86e90dd60b0c56796a0858739249ec403f803a00fc161864b16d2111c29694710176567c0ee966b29f21912161c03f003a3e0c44685690a5a51c4876813b058616242ea8ba70dde1c4c73a4ba7809a31d42d5873529a2387c6348ba713c90b0e01f8f83003a223429690ed0ad20134179952514e231d4a7c82c2911b1bc437987351ce90b0e00e82f31f0614b499f8e1d0d6e0f8c04295810dca190201fc01d007e0b0c32593ed0c361bbc9eb87350a761a5426195a2858700fc00e8c2b05863af4446864f248e1bbc758873529a2402c82cc69920b228744ff89ed1356141464d93110d954166a4088c7119637a43ac8cab20b143160de89a2a0b3266c6c489dca0171ccc0d191db0b223ef62138640911b0b0c615803f20161bcca1d85351d3614e4a688593017a5ef4a4088c7119637a43ac801d1d7a3bf4446905905e243147de913581121ccc0d191db0b22006c21394f4a18b3c7c65890e52f121adc9a684272dd5402e615803f201614ec05e8a1913d21e4c4d3500b807e00741618eb1011230ac2ca94d120161b94395869914825204860d661118d402e8058a1d138627b44d590a9878641368cb93f0a0175344a4088c71bd24ccc3218fbd8d323e2e3658cc720993ac600e8ebd2e6a165c2c98eb09d7b1ad4bea4eb199621adc9a6872b1c4b1b94b8042c3803a30ac02685d50bae31d42d5803f058650ec6ead4d11c3e520446388c9119637a46d2875920160b8c6548ca313b90b0e00e8c2b009a17542eb8c751e3e16ac01f82c32bc20bc47888e1d010a375439a97149bab007435b82a91c4a1b949f382cf0c92109c6ea4e25aa1237562c793d704fe3bf46ea8e1facbe28ca6ead481118a23243cb8e291b4a1dfc7a485ed0bd206d40dd9076858700742ea85d71e3e16ac10682f70032004423a82c30e264f9c1dc868f2b2e3752161c01d0d6e1cd437283b90d1e191c16482c3054e37569eb853b017a4224b8c403f803a0bcc01f864b16d20bb49f686ef0ad20bd47f993d7189e1c8c026945112be175c11495f0807f30ac01f8dd5003a01342ea85d718ea0bb417a801d05e608342eb85ab1c3a1adc1f193e7010a1cd437295090c825b3cb7384551c3e43bc29d4e1f8d1e53449eb82a70712233c3809557119138762eb85d50b565d2c97790c7274a58626eac2f505da510263ac64f0dde1c8caf8822926a500fe615804d007e0bb41798c4f18ea358a615c01d0ad230ac9238e9b0bae013c8f8932298eb1cd4347820d2b22534463a4d63803a3216a8d971123c21cbca698753286d00fe00e951b0c9e504c11382f5007e321467d85971dcd32166aa83e502a65b82615c01d0ad22944923943b29a2013c615976b18eb1ccc34c8a4116ff594c4498b7116fd30ae84993229787270c51989ed1f162762446c6ff14d627948dc89b0849f0d044ca42378baa175c00a401d803a1cd411b824f111a3f241798e25215a3c5a446c01d0e6a2904127c237049e174456a801d0e6a4d045e18563013a294417a888d05e6395c2239263181b02f459589d4911b4ff41519263017a22325e1cfc9215a4082446d4d111192cae1d09306911b2754283c3a114d60cb47de42a38846566a127c237049e0bcc00e82a31f9245f47588e25215a08c417a82ed2c32428c00a884f0ff245e4196845f07421414446865119ce504c97786e9037a03cca20973f08560f342409131103e145c53c8c150a0d22361798e251f9242b417a80150a0a3ac422f82ed22f20cb48518109218e0b8c6ea888d0ad2424c99181310dce02f47f9830108564302151c2a3146d2bf641289bc8547093c59589d5065a0a8c6738afd0cf219dc50c89fb134e5b5c22f80f318ea5cfc2da85b90796477c6428bc31d792bf650c890f130a27ec4d3845f15f9141e079850695fb) (q (ReplayFast.packedGroup 6 0x37411b84290b0e126c560806e81cf039c15182c30ba2113c3478e8d14e6162cbab81a3242a5c02227c2a301ce17447468a5905871aac2e8951b2dea2abc3a842a38586039c2e8844f0d6a1adc1518b1327ae16542c2928d27da4ebc296855a8b0b039c161844f0d6a1adc15185d1162600749eb8699242a18e49d985590b0a14bca4382072d021884195866f2cd253ba589c5890b1656f493280bb2e6a50e4ae842a38ba20bcc17a8e2105461654851444f8586039c00e972b089e2d3474085d10b12162c8f4975703461d4490a96ac889f174400e8a930b2a0a8a161c2c30b2a007458942c38586113c07385d10b12162c7c19735261606845a9855b08e201042b2958b00da0bbc62742c3889e039c16185d124da301c67d959b2f56465a603c5d124da00743a88d090b2a47a2227c0e70586174400e951b089e301c35a87531962165482c86b51e062b3c69d4cb185e63b9a603c5d12a3600745578a9327b216546ea42c3803a0b0c2ca8b1381ce1744a688cb115250b0e07385d10b12162c7c182a3058618e4ae894f6858717448bf42a38ba2162c2c4801d2a362aac0a987f51c42413400986b51525039e07382c316261a3c07382a316263a341f786ab14e65d5c23a92150c812c4e07386ab054617542eb893b1ac63be423a94c9242a4332161c0e705460b0c7468a5987de566c74697570d1f1aac395801d16990b0e2ea85d71e3e039c355893b22fa0a8c00e868f08ea0b0c00c84a72216301a347d67b2d410b0e23a8423058650ea073d20f1626039c34782a3003a342494685890b22165c9eb80bb1c364fb4045844729f229649998644a51b5ab46af861b0c6e5632907cb1301ce1a3c151801d0b2a162490796ad1abd474e51f94d123a549b6045900aa32f1cac00e873a951b28c45468a4494b3296404140e78d1e0a8c00e8b130c9a48548cb85970b26165407386b527ae32c433786212ebe07f4a4380bb05ed32c651f86992d15039e00e8d090e6642ac9998cb11c36039c32451979626485434782a3003a16242c580bb2eae5cd43999265232e020a932c01b03b2562c2618620a42b18540c7520f8b1642f4b9a814b2e5947a62c4808d0112357cb9a50ab8116068c8ed85910036109c85551e1ac5a28fa8e9c6db115e22d45b88de90df232ac4ff4b13803a52a45894d098d6e2a4a589c68f0b123e0c00e82a3217a2c4c684869922ff5d5c3994d09a9a259a436d89fd148a27ac4eb8505072e39aa589c01d0d1e16247c190bd0b160a8c48494f7016645fc045806d1a1212aa347c01d0b561a3c6b18b1318eb165463a51cd8d6e4bfa6b1c5d50bae3c7c6b1844718554706708897aa373346488dc97b13652c4e347801d0bae17541518c2b2d42542421195a3217a242451f94d10db622bc5b895c48d1f00742ea85d71e3e16ac151868f0b2a2c4ca75801d0b561a3c2ca82a318ea19342ea85d71e3e2c4c04282f1237227f452289eb2236275a8dccf37115e22dc5b88da52ac25a12589cc75088e28fc63a8b130db622bc5b886f92ac219bcbaf862098eb534463a89fd242e291263ac6db115e2dc437c8b139a5227fa347c5d50bae3c7c63a86b70baa175c78f82a3003a1a3c8cb847516265322347c2a3237200742ea865b0d1e570c0c78475084e5c4a8dcc5d50bae3c7c151801d2ab20b0cae1865b232e05a4589c0b501762c4a8cbc019088e42f417b42c3a722108c21395a312110a8e15182c2a2fb17542eb87509e07106c00a495f9e0653aa161c01d0586546c17982f512be165454986b51142428e00e801520b31cec8f0495f85ea546c00e858b12be054c1c080150e5e1cec826c2f302d10b0e2ea85d71e3e0bd41618fdb846e2282161c2c305ea00742eb85d51e3e139c1f193e7010a2d34223853b0a6a15bc06e873b1d632dec38892151dc50b0e2ea82c3003a196c75894f9031e4b34ae182369d63175c2ea8f1f18ea00742eb85d51e3e0f8c9f38b4d1d6202140aa8b13269614d2758c01d07c64f9c5a682c30cb608a435b84e72b86109c2c7873b1dc60e1433782d505ae596a73acca913913926b228488969b165439d42c3858637fc5a6844e9bff111c17996ec889f546cacd8f83089d2d365a682c29bab5ab42c442c38586546c6ea85950b16162455581530fea54e26eac2c3003a2a4c35a87532a361cec8f082f3286d0b0e17982c31ac7175c2ea801d27da187c61596a12ebe082411b8acf0e5308a4a2842c3803a0b0ca1d89090ade04ac39442c3803a17542eb82f30e760b0c35b8c75846e53aa394c01d0ade31d42ca85d50bae0bcc00e853b01aa358c16187291c91358e273872327b20214a8486431dc608a43378d55947e27eca2e89be92ff0b8c6aa8895195227f44bf89c89aab21cc5cf860d1e6e07bc4eb4c758baa175c179873b29a20b0c34c86b71c1e08dc00890a32be24c3442d46a7943a270c4f6904d135500fe1e18998803b007401f85d10ac62b549fe847308e237fc39a86a712961aac746955b0172416c1e083eb05b65c04ad9909302064d4c32586e70cde013c09c80bd18ea33b45e14c7599da15546aa89c7135e14141a5967692974ebc25591db00d641c2353c01d0ba24ff423884730ac60bcc35387531cad00fe00e803f0d561a9c63a85d50bae252c3a894f92c4a3ceca424c758d562dfe7468ebd07de) (ReplayFast.packedGroup 6 0x5074b0c875b08be141436d88af116a2dc4614848108565cd49eb86f927da55420dcc01d0256226414e88e301ce195452f83ed127628ec78b8917131a25544ff8a1d0306141422f86db116a22dc6148ab708f23694b1984890d321a7434f842b0ef21dd485e876127ae5de42f9827f146617d42808c930ed206e40234a5f8b2a366c9b5959b2179238e176829c8a134dac2c5847703422c22080c5050d9619bc84b861b0c3a2fd422381d90202020a156c505051644542fa8afb1e7218bc156876908ba1dd223ccab713fe287422f8dd70a0a309c51943ed913204ac0738a73094a3fec2c984790a123b7a14ec8e3053a226409580e7003a1cec58086b114be0fb439783ef034e11dc5a943ed91c60a7436d88af16e25c8447186db115e2dc4b1880e71132238c14e801d02562c042c386db115a305445a8ab70d32245c50e89ed22960f0c1f64a5f81ce226449d88e3053a04ac58086b10caa4dd478b8f0d18760d1480c88af2aa22dc45d98a5e9603238c14e801d0e762264395429d81ce226432a812b0b2a162c2c488a1093e052cbdd815100de29d438881fd07120a741508f830a7614d40ee833901c604a4a37825b25c5238e095893b01ce238c58086990d62520c78091792042005400880313022586436d88b5115a30a455b8a79182a5d34a0e8c0f2296261c6e485b526d9238e09580e716021ac44714b0182562264a01919715831654344966292bf039c44c812b1f9219543598089003a5cac450873a92770074073889902563f2432a86b30112228454943ed8db622d4614974d115a29e44aa8a1d2c660fb42da842b2d864db42178a3291431654bd5936b2b361124bcf8fd0913300742e880e70baa11ec2d5812b1132244c4c489fd1c1e28e450d8fc90d66117c28289eb1266120421588a112be24ec85e495f948a44644eb439987324a1c998493388be207c56f8c1522923184892854f0d3a5b4a450c595121250ec46f95a30ade127c06a80dd010a29d4ae348998b5622644508d29126522862eb85d50b562284095493393fe37dc4ee45878b0e279a450cfc91a52586244cc12b0b2a2264a36870b0e1e29d40b8817b0b1e3e0c48448998b2a00742e880e70b5604ac39188a1113242f421589331f06257c36d88af175a34a44fb937f1ffd24ce90a8d9a913304ac45085950bae17542e885ab01ce0074580849f113215bca1d8fb91266436c90a817b16252266095801d01ce16ac2e885d50bae1c8c4508b01093e129c2ca895f113210ac7c190db0d02485430e838903c22b045a589c89133165448480d501ba29d4037904b11312c062ca96490ade147c085895f160224d44b689f313922774b0c86db068a0e2c15488ad116e2e748618c151b4a448c84f80d30f021dd434e846522912c062ca95a3121210ac4af8ac18db622d4614974d11721d644568a79115e2ecc19c95f5158227844e691b30a0a018c1e1838b2c292b0636d88ad182a22d455b8c2908be396c8928c610902452405680f90daa13649c0495f9a5227e2450c5950bae3f24a4882f3046e05a23fac20104b51cc622f80f318fe464476486d50a2e1a743198aa70b0b0f34533412b803a04ac51f42a38c5a1202095c2a302561654b1642a3803a04ac2ca80e70a3e1cec15183c107c60f94176833912be1b7c01b88af115a22e45d98a790eb229044ea96a7146e0e84a1a8dbd2a7e088c1808eef02ce06d405284d120790a8e151872e8587013c09741fd83fa1872095c0e705461624470858b158204ac1518589003a0b0c39d87f50b0a1cc4a9983e68b0b0a8c3fa82c3003a162c09d90bd0b091fd6161801d02560a8c2c4858b1556054c3fa88a1002613b4549495f8dbe22b453c92ed13a90b0e00e812b054616240738b010caa0b0c4af95bd1abe022c6a04b1396f601bc38882a10c390b0e7c182c296030a8c095858b0b122aac0a987f520992b06ad78e9485cb0f8c399412b811a0a8c073801d02561cecbd4872a8257023405082a30b12357c044858b01ce0074484943b2e6a05bc05982ed01c61594095812905ca3ac45bd80850c42186c0fd865885cb0f8c044808d292a194c36d88b5156e1ccc75982e494b306d48f2495f8a7614d4ad1856f01ba563244cc8592e722262172ca37143227ecaf689be85470074172859523c20bcc07385d10baa11ec15182e50b023ebc2eb895e85cb00742e880e7147e0b9421596088b0f37dc51d4585867227a436f88af0fe229044ea83c31815113e4e9839714750b9622782a305ca401c2238b0085cb0a8c29d85d1003a14d42b780d50b0a0bcc7ed82f30a76174400e85350ade035409480dd0256039c2ea847b0bae0f8c04284290936563439d806f0cb21cb410182e51aae095a2c2c2a309ce174400e82f30b0a401c22395208b0b14ec29a856f01ba0354758904c854716ac00e8c750546175c073801d0b0a10aca3885872b7d1a3e73091668b0f02ec96b97a51e211616151844f8ba20074161d0bd147e27a4b9c89d4854700742d58c75003a113c16186990e460a8c8e991d50e1d0a8e00e844f05861a6415191d2889f175c2ea944307c6534ca7542c3803a039ca4a872d058610aca6f872d058651c40a79007267e10ac00e80e7209a4f843378a3f292a4eac36d42c3803a1cec151c0e70ba2175423d801d121250ec17a856f209a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d526e4cad91ffe49a408094249ac70f0c19c838b12ce0c04031926b014a3c2439e869d0c5d2976a5588f313ce27842a3854b067203dc07c898f0bfa2972615c9571f92174400e820b00fe0aa42d58a031412219e4ef893912e223ec1e183390dc622b453c8c1506420c8c11080f701f2263c8a485470d3a14549b9420b92ae00742e88fc90b56082c39d8911059e5334965866f08aa219c36d8a1b141a27ac522850b0a8e0e4475686fa90cf22bc6408b71141e4dc44ef420b8416255c00e8a0d0ba2286c2858fc913d61acc2d58c2b10be22443fd881f2246219c4e095c308aa358a433cfc913d60f0c35982a91f7e219c4eb87a726c1358e11494511462336e6ef89fc90cf0f0c4a8891305c63efc4bd833518ee275c1c6979b20ee219a615cc1514f2286c2a383c308aa4b2cae182111f8e2702105c6db19b622b460a8957003a17443598fc90b56082c39382cf05964d8496593c108aa166c8898d631855082e4ab85d11f9224443d3820b13c2358e2e888ad14f222d461485d506720f0c19082112596358c22a8a151bbe27ca6abc38d20ed082e4ab88ad182a1acc7e485d70baa16ac88984552596570c10882c92782199c33680690d021c14253820b29923cd417888ad14f222d43e28e4b1362450c6ba4cdb803a255c7e489df0d661b6c4568a791b9211546ab82cb2782166c66d4dc9a59608446d1c3c306720c826abc95712221e9c7e48cdb915a29e400e89df0ba2280c49c88fb0baa16ac1e18339064208449658d63140e336c3378d569ac71a046abd66d08e9336e4568c150a8e145436a854f116e369453c88af175a182c66d8101102a34a421f4d399a7238fa668d12317c64cba618cc312e51320645788ad16e230548899728985727aca5589e1138e32042a34c079cce26524abcc07185635046038a2f0ba2286400e8b8513d226144a6890f01ca0aa42d589fb19a226fc171895713aa0f0c6ab8ca90cde534439a870b0e1a0ecc548495785c60e2c0f7834112ae403c52083c10e6a4f9a6abc335112a22743f38c190eb20c8c1909125222631dc07b821308b629925f2c7e718320c845f291129a8300745054c2b803a039435b8b850bae17542e8864b1e765c0461594f927ce542430d93ed0e6a18dc7da83ba99a3193c8e64a59a24614147fa911508ba296240dc50b0db622b460a854b01ee03e4668907d2226298c3bc878310360344234911f1869161628b83390b0a51f269dc50508b632a452cca590be1336e19c83c301ee0c849d880089977078453e4cb181da1522640ccdb18751a3e387868f0e1531d6a8a88b4980f16ac5ceca3f169b1b6c580cfe7116d2bee044808d2e023a32546d0930261237612d826104220cac46e496f86de16424afc3e50e6524664b2914f12c1238e2d28a2c914b0b6c8b28648914319c44e148999902266223cc6711975113e04584a521c90fb6196833913ad0e6e05a816886df13a421391da853b06f419b92b28257113c4f34101896e17a2073ce530e21007600e810115f627ac07388990caa04ac1f6829d06de165c9eb8595236a291430e81e1040e080c4eb912713810dbe9b585890b16127c0a5815100de46d40fe88a4853b0fb40c1801d020227f428280e714722bec4f5898912a2244c51885f5053a4f5c2ca827f148a19c48d28a8d0df238dc21c88bf11921a7434f87ef1b4a298c3e687430be642841cd816106dd0a76073801d020228e451885f507da022c4fe8505113204ac9b585890a12566c50d90bd08be275c14e86990cba29dc6eb867110fa220c5228bb315e624243888481017a0e244b7429d91320a742c543ed82560fb453986b12eee4f5a1f6c12b07da007408089fd0a0a039c51c90bf12be286c23d845f123211e42cb93d7236a572a23cc0e711322bec32a812b003a040485f86b31d9e228452289eb13fa162cb9a95f90856238c337848113ae38ac8ca43ed8202007457d89eb113204ac5188b01011a29cc35884a507da16542c884791d02291409d89d7078219c4a224b0181ce00740808a39146217d44fe850515f6226432a8989122604ac85f895f1436117c4508a450ce2469460992170df210bc34e85b9118a4544686851727012bee080812b003a3f24856893b9e0242fa471d5f9236a05346d143d593ba27946eb89e0853b068c39941b9840e40d2080c8990256039c00e893b053a238c32a81b92f7e0bbc1ea86db116e369457d8479011614249eb852d15261a649f681011c0227da080c6db115e2dc404588b51bd22e0c080447982562264073865505de0f5400e847925a12bee095889901ce195417783d52f7e159452fc9ab1b7627fa23cc73b1ed90f562ca97bb114106e614e801d0256226447180e70caa24ec1f681b908f2060c23d8a5f07aa38044fb89192ad50f5657d83d508565d7c30f43d58db622d4614974d115a29e46f488af16e22c047a48baf0a0a4514240845f08ba1dd434f83d50d964b7433791ba960337844f04afb8db622d4614974d0db622dc6d288b5156e30a46f488af16e22bec7a48baf0a0a45145808a150ce21b2cb8d869d0ee92c067a4845f1a3216d43ba869f044618d257dc6db116a2adc6f488af175a0be449889e11a52425c4f2845f0b6a32a4b8d8ad917ae1de414387b12679297e00e80e70256226414e88e30caa297c2c344798caa) (ReplayFast.packedGroup 6 0x741728fc915ce2864740869914161b6c45788b5115a2c945b88de9156e29e48aa82ed13aa3a24520894d121e0ccc54c82cd0bf60ea437c8b872f150b36487862f0c62115458480ed173a27ec19184e1032e584a163cae71bee082c176951b07c63f2404683390dbe22d455b8cb71d021d4c34c82cd058e386c17980850ba20ebc34682a704061964b23842b16661b54715cd1b137d386e1f18e810d3202341058fc90ea6546c04494950c5e115458485590206194c09181251a363acc4df4cb785ca3f2450c4ae78416546c7e48a368ba32a44a8f42e5803a14f42e882e500fe29767e48a3e94b342dc1b442e5803a082c17285d114ba21ec5738655196e342428586010a7a0aa44c6891712aa1b6c45a88ad1bd230544768a590b6a298c31397429a9318b419246278b6a17ec2fe874101ee526448686271c55342611c8c2e996f28ec11c88af294d2b9e2e88a5d003a0b945738e012d812b9e29e86db115a22bc5b88d49146617d4ba1400d8db622bc5928b89001a1da4148828d196d2976172820b07c65062476c5b911d91746172820b1a110b962e8820b05ca195452e8ae7156b022404686b30d023b3cae594232bf22ad2573c01d0a7a1744172807f14ba082c32a86db115e22b45d98a7913d22b9c0f097b3040a5eba573cae70c3e10ac9c74a5d803a14f42e882e500fe1b6c45b8da52d3215cc154801d0a7a174457382e500fe320c28586db115a305483e88af164a2e2453c8a5d1a7601662da83c326e6001402c4d3b8a7a0ce4bcb4a5d8552007429e85d115ce01fc28586db115a305483e88af164a2e2453c8a5c9907142c36d88ad182a41f445c875914f222bc592898113ce28b47ad833907860c8c07c80f700b2151c54d845b13f12a6e5c48d3b14c529762a3977314b90bee19c850b1302279c4e983c31c96493c1c5903f15360164641854685cb3f2451f820b05ca1a645738fc90ba2386c51b850b0db622b460a907d115e2c945c488b5156e37a45d982ed1f920aa48aa89d50b7216d488089d5068a0bec744839d1e1138ae2dc874f102a48749c74e1b8ba22b9c28586db115a30544578b25171222dc6d28a79116a2adc10582e505da1a647e482a90a96151c7198a3713aa493c74495dc993f082c39942fb94f20bec4ea4ae7803a37dc2e8820b0caa283464f8a0b003a277c6cd8fd1139607845734e0f86721b8c45a88ad156e29e44c39372993f007450685d11bee277c70785b512e20aa449c85b90ef21d8450488fb140e1b6c45a88ad185229e47268c9b26e6011c64f89f09c1f37dc2e8801d1412283429e82a9103537de00e8fc91415375623184650b0a2aec2a54dc9859e488269dc00f1ac501662da85b90a160ce436f88af115a22e459287f114f230543ac8b8920fa003cb53876f14c61dd43d281471a760c841b48c9b00b21da21b4c38d080a0a041b440598ede1e1c36f88af17662c9402c8c5f20ce03440e38c6c9ac75a9c8f28743071a101269dc6df11721d6445a8de9115e2c944f28f5b0f2a1d0c8378675196d33461c68742987300642eb86489787199c9e087032b69175e21390e48ba314f4105934d059e1adc04685d1003248822e8c53d0ba117563b082e32d51174635b934d059e1924a8d8089011a439411bc42708e9082e00e85d50bae082c11b82af0022004c02085d125620392433c64b2d4117462eb85d504161744a0e85ab1c1e219c558c01d10861d6c52788ad182a59ccb0c48678416219a4abc2af259654fa433c2370bae1754353c011002650821a5c3911871082e353801d0b56174415489571f921acc10580e51562244439a834b10ce0e4400e80e518562e0c46488cb1b4a1d648dc4867926225a44f08bc308aa444c4248c19164a2dc4431905d10cd2f0e79d89e5212e277421d92a31a311a9e1a58957041600740728c2b1562244439a86b31f9217442d58a1d13da270c1e1833505c61a9c5e18455222621443f6875906420c8c7df840b042203b44ec81af0c860d64640c6e5281d2f0e558801d01ca244439a8c2b0d663f242eb85d51e765a845e194e305e2237ca64434b803a082c07289571562244461589b51f92277c39a8a0f07221acc1e1897b06961ff2615c64f2e052ac600e80e50d6617542e882cf05964b2c8f5866c94b3263451d89170db61e9e28588af115a20e460a85fd22262ac4823420b803a174410587a70b56255c7e4807f0552161c40d86db115e22b445b8c81164a2dc453c8da500725ca42328463171238cc9b98867971227b48918cc517c617a4080907719a2444240dc86714051e9e615820b1ac600e400e85ab0ba20aa44ab8fc900fe1b6c4568c15116e36947198a5d14f222d46f487a7142e23fc19c83c3064218b452c89f28f4f00e400e85ab0ba20aa44ab8fc900fe1b6c4568c15116e36947198a5d14f222bc5928b892ee61b6c45b8da50b56448c4568c15208e22bc5928b890a1600e445c875914f222d46f48bb30d663f24154833907860c8407b80f91906274c9b085210f4e28b4bcd8f5b0cde34ec40d84fd09c646fa641c039071649ac7df928519063c226b1c01d0b56174415489571f9201fc36d88ad182a22dc6d28e3314ba22e43ac8a79116a2adc4578bb3175a444c50b88ff127a0ce41e18e4d06420c8c89182211ac627349b08521142a17d43178dc90f4e)) (q (ReplayFast.packedGroup 6 0x484105801d091e0e0c7208a718d621294538859108a2053c54e4383891e019c105838312bf1ac4549438392be0f941e0848f04160484033838300220054009875b0ff200c44278a4f156222d445685b5156e29e4549869918e9257e247820b2831123e033812104161d44247941d10870f9456147518d62210c395448f8416019c4af8751091e1c94561caed15851d46033895f0d621a643a886db115e22d44568ab7182a082c090838316a23d044c38b251712142c008801500265d2c2b588ed109e17d4b78939e96a33d043ad495f8416019c4af87330d024efc33396b121b5257e10580670ea2048436d88ad0e661cac4af88430a1634842fa87d492bf257c1c1875b1087129453892930e0609c433447518242082c00e87510d62354442187d905e6020c5768aaa8ea3082c090801d12be1ccc3958843094a29c42c887031cf90e0e74686ab07ca1cac3a884a507065ddc73742c18eda1da43a282c101ee464a033c067147d2a6e0078b71164a142c7ad91e70e9a1e1c1918aa701ee0342033ca19003a019c36d88b90eb222dc6d288ad182a29e445a8ab7115e2c9454d873b141628dc2498b89130a290419c856b17c62d441e0800f266231d434f91df08624db263ac98726d92d46105872e9537019cb1680670e76082c6424627805649f2033ca3f00ce00745058a19067228dc36f88ad182a189c2b5c4650ad5189e00e8a0b0dbe22b453c88b5156e28dc54d8e89130e189c486c22307960c82313c50b115a305447688b51bd222bc51b8985129a243c5318741121a4a043d386010c4d2a6e00e8a0b0a161b7c4578a3704161a6439983c116a22a263148838921b142ca4a88388ba30ffc2f9401fa2aa2e2436686cb003e4792166c039006a4a5c49e4067947e0ce403342c18eea1cfc07b92b880cf019c166820b02423af41608d4118ea0f0c36f88b90eb222b453c88b51bd2060c7258323042200dc5ea890d0d3232dc54d85d1151226da2e8c6df115a29e472588b90eb222d46f488af164a060c2e84cb78dbe22e43ac8183178632dc97389cc996f1b7c4568a791c9622e43ac88b51bd222bc59285d1801e1742160c7510d320b0263ac06713d12a6e3268d6123762a6c2c54bc38c9a35842c5814b16f6039c5894a9b82962dea544c2e31eca085c6ec802b1aad2436090820b0e66514485547b585060daa166c2cd147d15ae2da9112859b0074033820b1d7a0484505953f030625344c28a1913d228bc19c850b07861b7c45788b5115a22e45928de9185229e460a87591eb6003c2b582cc8ba30f0c4a6890f137e5e547b282171aad15ae1e1850b1d8a2ed454d4493807200d4486893c80cf082c090801d00ce0f041f28493091e1c943a884d117860bb41af856b15121744506456b809e15ac99181bf0b3605d455581090f692a2619c8f37115e22b445c8b2514f21d6450596a7121e253450c89bf13aa3554007924f25da4d5c10b8a88987306f44cd4bc38c9a53b2573c6b52a7d2ad689c848a85cb0bcc172808694bb1154229497f844e59aa2e8ca1b13ae3c744d44493803a5d22172c01d2cce52e478142cd93f645545d78ddf1b8e116c50c42cba33e1102033c20b0e661ad434c872f0242019c17982c102a6124c2c585910ba2109438187070c420a541c342c1a17e0054b0c968f0db6141432688b51fc6431a033c20b0ea6048400e975902a6162c1768a9104fe5654013818314160b1c36d8b4d115a29e416081af0bce06b403380ed2dde2752163c9fd087628c2160c6db067222bc45a88b711722c946148da50eb23d242f993f50a0a41dc4f9910113910486105801d024203945c2934d0d6e0b2c66a872b05820b1c57d94cd0cda192c3728ea309861a5c2ad858b00d241c2163c12104160b0400e80e501121adc5c2934d059e30e4395808d129638942ad42c1803a048407286b704164d341678089170a30e404686b71b924d32090c121041650641698a9282430b941638a1b14ba1acc74081210d025332090c2c71462082c1728a1b059a27ac1e18a5d156a28e42fa8655003a1acc74083ef0e56022404697bf08ee15c4584812301fa0484092803d058256cc4e0866f0d121c1477f897e956b28c400e86b31d020b2c167872b13d628345e192cb278231d422a859b05de27f42c589d71bbe04ec1c590bb104129761638a3e91bb11546ef42cd94ba0b1e10582cd0d662a4c105808d058e0b343598ae711ba3a041e083ef0672293c4568a79064603b4c0848dd84160b1c16682e5003a2b9c32a8ab51406278450a8a170db622d419c83c3115a29e419090b3136e30a42fa9315058a27cc2828ddf0876122c55f862d0086078446e4c758112535c0424ae784160b3435982c7055200749a6872b07820b3c16583ef0c924f043338bc3010a11540af859b0cde1a040e282ef0b1604ec19c86db115e2eccafa88b90eb222dc6d288b5185237a43f885d715ce5a9c1b48f49173a018c784907726de17a25cec9c91bbe2742573c971140e27c463c89cb195214042448b2718dd175e4ef89e51bbe2772166c2c7059a082c5738089011a27a419c86db078622b453c832301da2c2423b80190bad2b9e16682c701120234105801d269a1adc1678c391296476c584855b298211542b88ae718ea1b6a573d45128ce4d3c93742cd85ca2862163c2c707c6) (q (ReplayFast.packedGroup 6 0xda4172809d00ce0034090820b217e27ac00e8a0d06de2c249d980ff094e26a4ab597b513ad0dbe1b78655003a3f7422a836f147200745068a310bea123c34c862f11062bcc66d448f86de3a041f7847686df42fc4f5801d141a3a3435583c1034e4d241f789871612166c22a93c12ad627f413189d71bbe0e2c3b1409d80ce0484105809d05ca257c49d42e580ce28fa04ec0670242082c2478a3e80ff555468d406784160034033809d041601fc03394190416535417984a105ea021a03fc067001a082c04e938900fd02769db94b71d0101fe006820b00ce01fc1b78559161203b409082f305ca007404e8123024a03f404384a114d20ce427a842b242a1b7c34c92d9115a29e4af38b330daa0ce436f88b5156e37a4715850993f2404c4de436f89e213a4a6a8e8085cb11cc35a946280ff019c006820b024201fc5c092910ea247ea03fc067001a082c045812100fe4edc1f38e8080ff01fc006820b05ca027600e857101390b9600686db116a22b46148a7905ca0f041b78b0901da5bbcb49436f803a2972172c067001a082c03f86db116a2adc329949502423a0434c84f1146e18c458485591a3608440918125282626fa03fc00d0416019c2398b0901da00740908ebd00fe11cc584808b01fa0b920b6cf01003a03fc58485092efe11da0a8c01d0ae25efa033c151001a082c090838300ce506478083ef0d7a019c105852102a3019c1058121001a0e0c1b7815102da0fbc35ec1a7302105b6105800d00ce0dbc0a88655003a3f74033820b003a0034090836f070605b49d98b53094e03b407f956b0672293c45688b714f22ea464c97a289270f0c17d4453878652c20b6c15100ce1b6c00e800d1d021a641058455116a2adc0b688ad14f230a4397812106de19541c197bf11c211dc28485710bae006400d8a910e0608c433581d705260bdc2298b451bbe238a229c35504b105b65048bd9140d05461058121001a019c1b78383003a3a34355952f07820fbc0d3819d26922c242ad8a910b321c1c381973108aa09fc225956b2eaa38842b88339016a1b7c93788b5117208cc614875902a2175c36f88b90eb222bc5d988b518521fc498d8b9c82a3277c5038c7913e2272c637850122721222033c00d041604841c180e900ce5062074c1a7034625bc584406782420034740820b0d7a019c1c1801d0926252c8ed8b090ab605b40a8814b08aa50e42b882ef067203a436f926f116a30a45e18452892704840068e8104161af4033838308e22d4c0768339149e22b453c8c9913d10e0e0088b7686df4a4c344827105ea2a0c1798e2080cf0034090820b0ea6019c1f294d3002a3882033c20b0242003474086bd00ce054c2c8836f16a603fc076801d00ff0bb4b3e8a4e80cf40845678b08801b082c033838306d2019c1c1820b003a003403f86ab0e56048439d8e8d217e0fbc35589eb003a28344c3956b13ae286c285832d10f6124a4c3cac3146121ee1c58bb3060226244a8805889271f9454e4059964a2ecc6b78522801b003403383831cfd0036006801d00b20e0c1058573186221ec4c386550b0e342424989ec801b007402c8383024215cc4c3800c8ad71a7cb64400d9862161c43d800d09270ce428586df115e22b445c8b250fe229e460a875917120b342b588ed0786392cb53800f0646088c1108a6301ee1e8452c9066801b24c44b489ed26ea279452781830bea22bc456938f16e2305421e856b24ba124c1e58775001a39e24c3c05900ce206e10585218d562a4a249c50b11e625a44f689e5149e0ce445788ad1172317c5928a790eb22a6a210c1db045901661058067070601641b4c6b12fa90bee4e590f51339016602c838313c2019c10582fb06721b7c45788ad176629e4725821106d219542908fd1139a07846e843699d1a1aac1f7922085f7016450a820b00ce0e0c090941d003a1b6c45a88ad14f20bec50b8c2913c2060c501897511fe0ce472589f31bbe10ec22e93db16650bee4f08e8d0d560fbc19c8a9c80b3019c1058383003a0bec35586551fba019c17d86ab003a0e0c21084930d3215cc36d88af164a2e2440d850b115a305447688b90eb229e419c83c31c965a9c02c8c83043a0da240dc6db115a305453c88b5156e25a44f3856b130e29c49b64421803a1b6c45a8ab70d561a6447d89711272277c5048a071cca18bc2328e0e85f70e0c03381210416327c210881b0caa29fc2b9801d0706019c10586db115e22e43ac88ad182a29e445a8c2909260fbc1e083392d4e2ac4190805902420f9c0c18b2517122ecc2b98369038a0874af782fa9563279c4f2923313b9206e033820b193e0e0c1f783c11035210e2f386d090370ce436f88ad14f211d45dc92ca8843082c0338c9f02420e0c1f391fb0b2212340c183ef0782007447d89711272277c19c8ab114121b8c45788ad14f2392c1918223044203dc40d898f0b6a15047078abb0c521084215979110852b0e3409755242a29fa558c01d13be0ce436f88ad14f22a7672582112441016619c86db115a30542b588af164a2e2453c8a710642383c111862d00b2444a538c3c31a750da65928b891302279c1e18a2d06722c9400787f10a163d6c73b832301ee1d1c16087a5028e0da2421ca07085e27c21c1c0670242082c00e8383091e29c449d448f8ea2210c85f438380ce) (ReplayFast.packedGroup 6 0x4c24381856311c2115439a853d1cba39948ad82f7003611dc2778ad501da525425088d30fce343431783cf1b7a274a250c71914de1282732ce032b62395a72ec959132228d451e89db13de471c2fa838b065a0c043ee87d717662adc53c87d50ffa18bc8d980ad00c61a747b44e2b8c9e390432887350ac638ac984943b0e06397456a855d0b563c1c22a88e10cca532a72ece2b261235e43278563016239043738201009a0bbc176943b1d36194439a84c7011206a411893fd04ae1154b7b94951486456c72e84a114de234c686862f0b62288a72ecc1f11a6235c6868da50c5e34644fc4e2b8c9e19447158e369cb73ee42ca90ee9c6f158c71b4e418ac6400437897530ca2193c1ab8e3f816238ac71bd18915a938ae2b18e211c4b022c0d48bf527f9388643781030a6e006470dc59d089902c629c94410162006456a95030ab9383e2b491729bef457c6e4c6731dc9351e1f78a3510e6284471e899112b2246c6e4905715b619cc33a86d52c82351c2934dc99c7a21cc4c88959123607a40f88dc90c161b54b2085271eb6351a6e4ce3d1322256448d97168e63343460c87e70e6135fe9568a2a9adf35fc51e4d57903e30549564d5583aa3eaa6a0c2f5209934ee28f85692392311222cc45908ba2992690c9d11442143461b4d0980524fea66dc64f0ddd32de6b38a6e993f5ab42554c8f8352177a642ca1d17ee28a22efc5df001a1792641c70d18fb13342d142b3801a0aca63ad2991409311e2928c318a1a142c5094c1d8db629125fcc8c51c7a51aa5e1cc1d143d042600c8108973b1cdc3764b7f8a26339252ccb51135a147ca0484472bc23a6c5158a5918892dde5158a598a2629625a8cce7009e2c2607083590ad24f5409c4ac7866a086c5634aed943e3cc44804ae78a1a28aa561ca010a0a28443888a3507de19cc33a8ac3138a2a6c4d681bd1cbe2fe42f94ac384660d5c558852b0a4602f42868319145608045484ab190822c94614886109162a7689c85f2953728441f78a9d153628aa54ec04f138a284451a83ef140214141ac805d153a24be4328841142214ac29185f3017a41d40d7892e953b3b846f48c292026377c34c84550cce19943249625094e55ac1574a9b938a280451a850d0a0a148c5998fe110822c945238a1f185221846ef8e5f1a3211544d685ab0ace156253fc35b248d29ce4a7924701c9253e539835706b6253a539c35706b60cac538ca2b14221434534494f84d6253a534c9db135a28444ac891b037a4744ab18b2d108a2c942d987e10eb2218481793f518fa5f8252eca11143e311498486f316d2561a4c3c9ef13b614f41c583c3130d012e4d68337037a03cc4c889591236297417689ef19361e4c73387e50fd61f9c05e85b50b722eb45d4880d1b4a1ffc08d854d27ea4fc4203877914c627141c4816b0ec20d5c6b1804b06324e8c23f81e1040a184c51a4a5d85da471a52cc53d1e623392230c2250f6e1ef43a0807b0a2a16d42308546930f276c77689ad0fce1ffc777495f8d023f744af84f10c721b0447095d492bf1994333842711c2544c326862128ce230a4a5c3a105c6497c202493b87420f3c610920911961f6c3f3875905fe495491748e385f258c243dc00d13c5206e3f392088ec70774b3586430d5e197487680128ea71c8c39281ac8ea350743ad8bff2c32144c2d68c6108be4ce235ec00d0cda077c78d9363011a02249f5403d8ab215742ec85db017200f481086b31de5148635886ab08ed13d68da8621040e07fc13c84c100dd12862ca85b113c5123ea4b942288a3062487e444f8086122a1f7ca112fe228d21b7c5ab001a5932105ce6d137d05b619b89a88243323c36e409d8c9a46ea033c6b70e5500761c889c6801b00741058121001a03945c28067013a3a3435583c107de0dbc3258f3b1d9e43a40b6905f28ce156c22581e10ace186c337844f08a2123c9b88f472e49123eb1f89c688a3277c68790cb1395113e5078edb13d90dbe006820b003a039404e86ab0e563a340338b85024247ec874816d0b16156c1b786e50c850dbe2288ea3123a199a0b6c01d001a082c072809d0d562e145bf409d8416003400e80e500ce2e1404e864b251a16242c8816d2f090b9677488c48347283c4ef8c95136905b600e800d01ca019c04e864b251a082c2c4859108a23ed40a5980d00dd05463278cbc81d30f0c196831e813b0074033809d0d3200345c294d129f6224cb29409d801a0274105808b003a039489a900a813b0274006801d170a04841f3409d801a0074072812104162b9c3994067803a0034072820b0e6a335439786ab013a068c0a880e900cd05463258ec3188e162c014887480cf082c00687350e5e0f0400e80e519aa1aac34c8bcd170a048472e9723152247fc1d9870d0cde282c0a8856d0dda1bc4327832b266e285403389a282a30d641fb83190c9e02f40a88a1513ee26ec65c90512025054687886d50a1646c44f9409d803a0034072820b19aa1aac39a8bcd024254fa033c9bb2af62a9a006c00d04160dbc172812100ce02740b690bf02a22c240d3941882db007435884a5170229cc227814d0b525d94332415182a2123c22a806706de29141058a930d3212820a8c067013a048485f848f05ca0dbc006820b02da0542250ca3908f228c2247c2e510360dbe04e820b05ca)))) (q (q (ReplayFast.packedGroup 6 0x33e495642af8026004400a803b055e35ac42d42af8d4e41b401d941d0b6e0aba353c0150d4d0abe009801500224b247f287188077004c008801500820abc82d88a91cae159cb0c92ef0a0a00ec83888670c9e21a444f90c70876397ca9f82ed103e4b2c1c18859162a2d7c83650718076004c00880152c32141482d88a90eb603945ff850d20e2216c32888690876316c2918675215719cc55850719cae1d6c2b392ef2146586201dce570ace4bbcb0c90710eb600ec86390a386763cda01dc013002a0044851803b2be1428e72b801300220054b0c85050ace4bbc82d88a90dd61ba40de907101ca428c5ff885b197a17cc78688631c7a4742851c32b1cae159c97796191e6e1d6a847cd192c31395e00a80110026395a83ac5ad19c9342e2868d0b221d41c600980150022010415786449e83086c19780f32e0e33d41924e1f80d209c49e04ded98ee4fd4abb840c92ff25fc74a80e504d65fe4989897f1d2a03944d58a0f1492270c39b8af713fe28cc738903492ff3af44bf8ded0c4a270c29e89ab066e29241e78955122e1cdc9f88af70ffe27fc70f85050b763ac24bfc97f06ae53624bfc97f0e6e48f24bfc97f1476193c5ce497f92fe2e4639b8fa892ff28cc2fa89d9065a26ac75e897f06ca2e44110822320e23d045205071865a29241e7898d12aa245c5148f03221e2d5441c8ca515a620dc0568f9b01e20e741cf87a30ef21db40a284910af53d0631290710ba63d02838c2f52882040c71b4b91946629245c887e9156e2f4a6f6ca49079e420c75e85631bda290497c8fc7088e3a6a6f6ca3b14660bb46f6506f8a7213247114ded9386086c6f68a4d0b561fa49fe8ab72dc53af675e8a1c9ebf03dc55d86350c661a7c7af50519ce244a4514504d9392266c826800d0e6a27d44ff8bdda3a22f74610503da0a2159c81e904ca0a32bdc82889f6a0bb155c0d496a0a0b30decb5081a90ab9414628f903d11ee25b449a89c9140241342b386ed0c9e26cc3bb89dd04d627d428685b1150f0d0417181ef079e307c68a88d3201e084c43987db10120e741cf8395060617dc543504d9402272428f899b241a09ac4fa850d0b6230da81ed52f13f531f67308c7c88d7143469b81510c4a14f481e89f7146a268c4dd85050b62011468c886310c238a441b8e5f091215dc21b842d09b611ac79f8818a097032c292503d8a1a34dc825843b207a148c4d68b250b623e3a825cd37133628042d88cdf0b6224d44b6850d10c6218442f8e3d162a14949828718a07b143421d85050a4621045928c2910c2397c71089c4961310ec6a144a185de131ca1c84a0924f158c1ac8b0901be249a81ac505274a397c4148e290eb222549f887172025405e1e48af5005e454c8f287750ed20e3433a91ed0811402e5029007887628a4a198e3a9e574f0c7954ffb9e764e543224fe3805205fc7f14fe7805205fc3108fe389921094847806e9fbf111c29d80290c413f6e4bc800d1321001600280a72b4a460c26ec4dd09293f2671185390892169a7e3c2f105de0bb472b844709ea4242720c563261214dc71b8e4110de174c2ac4fb59fbe235a7b5cd571e153cde1718505008a06f42f9886310ca2f9c7148de919d2122431691149e6b1a6c9ae96569e3f3cec238864b20be075412396589e3b01a42d34e8193463a045104f119b6e268a668c38f19a13c0e52485b114513c069ad866499ef33dc4244ebd9d7a26aa77cca1f16ee26b2773ce7d1492287c4d689ef1dfa4c82772cfbd2d5a4cb275eca49294a3af276fca5513c13b6e6128d1119353b264d589c3145227fc50e81bd1b6e0114079917a9d871e7408d4ebd879e1c7446987e70d753ac602281bd0f2e1f9c714811b27ba122472f90df01de10447b54e7fa21e143473f4ead90be3a8e58a910e9d2b26ac5248a291d0306f42d88db59b6a443a73fd01711a539be83a800d186339bc6188a029cfb0f3c8e34e779dea284a738c9ff087628ca737cc311ce1399666f899e99ff17042898cfe864f0f3c193409b81360472720ce3717ea022c4374e3f94925ff438c4d598436117434e8634994b307c1e78b21994a234a4bfca49135627644f68aad21ed12860d4855881fb158c720873501fa3aac59084a112fe35642ce85950ac638fc1bd85e303521574238844d0a7202d4a204e3f8ac64ff456a847101721134a204e218b623462556c7fb162a1ffc3f38c1f1f322ab26acc97f01fa3aac2b18b212612388c5cd8423089a01ac6ac4e0f91a61f9c9174b9b8aba15640d48e2092ff03f47558e410e6a158c250804d16422e6c22484471c1e388c4bf8ad50aba13bc71f820303f601bc06b8e569c7f111c7e8861d200e2dec3468e5b01ae178c72b940b01120b9a4bfd5db10de07ec4bf822701123f4435f9450894303f47558e4109422e6c71b8e0f1c4638ae712886e9c1f35e43818ed0973703f472093091af21c0c5cd44a181fa3aac2b18b210ac638fa07ece410ca2193c715945b0ac603f46bc93091c46037406a806f0996110c72b82f301cd03f639a8563094215742ac80ed01fa03fc2d58e0f1486457446987e713aa0f3c6de4e0f80d229d47078e5d831e50ea707c06914ea178c27595bb1cc9128603687350216115447091651c1e498c98480bd0e0612846d08a43292a456c43888d31a1a4bda250c06d22ca) (ReplayFast.packedGroup 6 0x442e515850d2ac5441e5e78d5122030f941f180109aa32f3c8804ac985122e145028ac90c9e336c376835b0ada3f6442f8b15221e28445e78d5122031cbc9f38c118bb60042564cb85051228245058ac916df27c45028a03186241fc6c18c6095932e141448a051fb2217c58a910f14223db46a8872f0e5a1acc01842cd873e4792144cb850b560a2450285b10b5a2844501872f1aa23db450542898b562e141768b6f0e561cbc34c82d307820f940088ac909a21ad43588c1118623d5414482cd220226842d6899ea20330c4bc08f5d0a4610ec4fa85ad13e50b3641d8841108a2b7c53c8c15155237a461487e1134e5e047ae82cd2e9a3ce451b832d1b7a58f45f0856b205e48ea144c10b051130462d59213051214342b089f5134203b47a38dbb23ea0c8a144d635108a2c943ce875910c243f44d38f47195a06f43bf8035032a102c77785f327ea0a2460850fd932e36ec4e44b6f970a0bb47988b6f1456276c90989ad23a22c9443090f794023a066dd89ac96df2e1417685b11e62273c2de85bb065a0f3c4fa894112f2240c2828b6f06b6268406681bd19a636e45df839f10d610dc9944b6f93ea1bc473d85671d022dbc4d050f1939259cc4e650ef8b62354a874c0d701052aae9b58aab010538fe71f8a3aa1cb28f44e28e4d13dd311e60c8e3d1862311caf450dfa2e21be27fec5fb1ff93acea0980891d65066e0cd8180a19b004411582730d5e0b5282ec55d20ba1562863c61d0c36081c224806e89430bc425050bfacde004285dc9ad1d2226aa801c37b2d4112862509002a15b1aac6d792caa11f023435693669fcb130c9ad8fe4a0e316c4500506d946a16c45105023a5e6241a810c6412f1e333a801c2ef2a0137960d58de498370044a849200810f0bbc178964e810b144c60d40838106021c04280109fcb19743204fcb8296163a37ac5670de93b862e08a2897032e0425285cf0b1205cc3568ee111b629d4a614f5f93ce326c4d24f4d943a267c4e689b718424a1c9024f179f06162487685df252a132cb5b4f0dab4651fc2c74aeba5362bac94f4c1b8b82306c94d4e5783d2000c95a82ff02d63d326d7c91d0cd935ae0068d6b0cce19949b1806d26b535ae00686830d0a4d6c9b1866c8063176c2ec80309a074f5cb894cf9888e51025bfc035006e0c925acc64f0eed2af62898b5892af1f146148ce91daa121a030c61d0c36091c29684c900c121d6340870b0c36132443a449785f20e2c17f84972ed259fa24bc497140d22a6a5b872d09e61cba453c4cb0a69227e226853890b710ec4cd4859934e2dfc512484f934a28f450b92c514111fe629a853709961ae23adc5051fc11a9e5ad85248c2f34645fe8aa484a327744f98e671335010630b95fe802b09448118e5e80270ecc3864011913e41b400980150022010401889570eb5137689f87428863040429143838bea20e20b4c681220d00c6218803b217e1b7c3128169007642fc0098015002200c44548041204250749688c412e3d05a64568a7902d200ec85f838325da088411196ef182a227c8368015002600440068bff109e1fe492780f7131e4aaa0b4c013002a004401888a909ba05a445344dd80260054008803b0dee4b84b14443180760ce485f43ab853e0b9a018c0150022004c1d58859113e41b40068bff007642fc19c84310a1a0e0c42787f900621b7c45788ad164a2dc441b883914f2148cb5a85790aee1a9c20b8321091a12cc3ad81cf0bea3e84ba5953f04fe1a0413c43ab802a4b8401d90bf0756491478b43ab913e41b442d86f7113e41b41b2803b217e0ce4218800d17fe14341c180150026004442787f900622af48178c3b115e22e4599883710721d642bb84170bfa17d493584b307565b1a218c013002a004444f906d001a2ffc286803b217e0e0c42787f90672317c36f88af115a2c9453c85230862216464c8321032a029441c86a7082e1d6c2d78a66886300ec85f83390dbe22e43ac88ad14f222bc5d9889f20da00345ff850d18be00541c1836509ba101c2028167031610c4934896725c110c644f906d001a2ffc01d90bf06720e0c00a80130022213c3fc803119f210c43b48ea10ee933e644f906d001a16bc5ff44dd86ca33e444f906d001a2ffc286803b217e0ce462f816b0dbe22bc4568a7909ba0e0c00a80130022213c3fc8031075616bc2184cf9802a0e7497044318a1a2c942918837086212cc2be8e43014e06443d187a10e8a298c10e832087570ce462f816b0dbe22bc5928523115a29e442787f900620eac3b492ed18d620e40e784170e7d137644f906d001a2ffc286803b217e00540098011109e1fe436d88af164a2dc441b92730a464e345c186f90dfa0a4425d87690f3e3154721841309b90e0e01d90bf067233e4a0e86df116e36941c185ab211d33e66818cf92005340e1e583cd113e41b442d889f20da00540098011007642fc1a2800d17fe144c42787f900621b7c45788ad107229e460a85fb0bfa16fc531874101ee5bea55ec03b157a42fa67cc2ed1e192d7e3439726913f00ec85f86db1a0616ac2db8383283921a61b88e63050a099a2e1c5bf0a26318422f8daf0b863d7a411c8230c69219e94f85c11f95216e353875a855f16b45bf403bac3200eca0e82af0eb6216c79a906c90b70abc3ad8505007650740068bff0b5a)) (q (ReplayFast.packedGroup 6 0x3fcc7fd965908de53e28bec73522f71cbc396978d22f313cc2ef517399ea36da8b8c2ed05e209e4212808283cf194402681e6a2431a04577870b02fe01bc1508fe72241459e335980111864f8c14490da996f32dc809515d8c963f747e8868105da4f8c30d87112a260a24882514b8c9e3aaa865c6870e162b1426481689f5747cc6dd4ae585ea020a29fc4ef0352004222bc01b1f5504564648da5135a28042828331135a38a43f387db13de0e5c17c899112b2246c5728301231e02f429d842b0916120408a845708b617c429f88091dda072ca3a4d4b949228ac37c8d4b20fd08d64f7898b13de147c8a5861b0c3a112422381e1040607ec037808301ae14dc2cf8a49219608d48ae514b93de18043378b171492465446587592295457619889aca297292467389ad1b1227ba89ac61b0c3a60044618cf9a5a613b43334b7785f228d488882f9146a147c67389ad05e60bd4041844719f2186c62291b516ee165c25391cea2230bcc7f982f5088e020a85ccdff1fe542beb3586451f5653e4b07503d8d3a5a8c36544dd8ffe2314998938d09b910ce3a084330e85402e8e583209ee3199c276866a9def199c33684c309513bd67b88c1e9adf151c2a685ad1de92b0e06e817f0a6d2a6e239837b27f908d6508856914b2276c74d817902fa18041d0832d1842231446587db0fce1d644b38ce7138a013c0f1813101da35bc3128dff13de39f411a80e8925f28044ed851f0a0a2b0c1ac81330c9e192c4e2804f07de24bc6f48825148619bc54d4ac38a0a276c28f804d135a36ec431886110ca21cc71e8be71c5237a477b8a3507de32cc72f8d430a46290c81489c50cde30ac56181e10c9e0d5c96f4ef793b6192c00a89c5013a0d5c102868d04c25b9c173401585c62094337801495db03945764d259b5a4ab266ece3d15492f4e28283cb05ba088c34f9115112a224c44d87e716e2369437e85f307fa0c825e3c9cf13b243f4286886326f62182534c9ff13ee466c4fc42cda0162882144cb850b420bb41448735059a273c4ed85b11a4640b2166c2cd170a168414487350e060bb45e38a6917a6337446089a099bb2e142d082ed05121c0c1668bc70e6a29a45e9850d19ba318c692899a99bb337441d4a69945626b4286834314d12f4e2d889a1019a2f4c511864f1dee14ac215904d1966186c5104ef7964a21846e6cdbb13e92f4e06685b1068606f44a08979120616f42dd869b079e334c1cf839d17a614944228b250eb221849fa97e097a74f6c8404bc7859a0b2c5c285a105121cd4119835b0ace3a9c9238bc720da37342d8890312f225044fa8a230d36141421d85f5236219d433992bf156221cc5e94dcd9456280451e83ef0a1a2a9428285f5107a316c0f890aa978f2e145e38a011a8e37025e3cbc7120625e44a089f51446288434d8505087617d48d891030cea19cc4398e3d17a73434b628adb038e2f4a5e3cbc7183d322e4fc861714592f1e28688d71b4a234c68c89f713f217d440442cd85962e142d082890e6a24e44b888fb140a28442d882cd06b6159c4f88c791d4e491c5038a090bea1a6c70c8bc70e3206d40dd88d51bd23ce46e342cd970a28142d082890e6a2844756899d068606f42d888fb12e224e4638850309fa0f3c8878ca511b203c43ac8eef059a102a165cb850b420a2439a82ed1e6230c41659563207a322c5018ce51339322e798911119160d946e68ef6a07b272c4cb92c513990b2e5c285a105121cd479882ed0596273c4ed9031221d1e46509879111ca27ca165cb850b420a2439a8f3105962814508910f11ae36947ec4ddb89824d6a6e6d2f111a6234446b8e3d183220dc6d28cc51532447c690d1830aee4bac5f142cb970a0a242d0873518623cc4165890312f2284c515832d25e20f3c6908b251766331461288d311ae23643f38c191b4a1d642a3911f1a324bac2f4926b09aa42e4a1784689a43234438e42cb970a0a242d0873502163cc4165886111a2443c8574791a21e287a165cb850b420a2439a8c311e6220dc16588ff127a287c1968ca51072460c2bb8d150156063407d841f039e1e42165c365170a0a242d0873518623cc416548318966104c3b48c55092a13f426d8ddb23b10b2e1968b252c822a646628b89106e20e48c18577082e12cc5f188630fce30649278b7f0a8e0514165845b10612f8e5f185e9028a134c4184cb9939a322e61b899e9593443c6858ca511a623447bf843501ee306421d8c8a91fb15b4376428995920a245c285a105da40f46909213186223f44e989c91202273247ed21306b644d44b6893511ee27e44fa89f311fa0cb450092f12f0227dc65c87e510c2493c8ec914b0bd932e6592910b1b9a32e28a5c50309fa47943fe887d1126449c2b583f520ee19d469f51359cf644d421d8b5b28d544d650a8901145934865648289170a168417691352296273c4e486171a42194443a89d4a297033461b850d13ea06f46dd850510c62efc3ed843b18ba34841c48aef144944d64d0899b1a32218c71e89a7154a268c3288fd491fb443c47e8f7e9b9b19bc6e68058a24f1f9442495a128f9442e5d68b252c0540f63278cdb0dda0d6c81e856c859720dc41c9183082e05143d1881305961d1281ecb8519b60d6c564828905da441c88583cf0e3a235c6d28d19207944464e78c371341) (q (ReplayFast.packedGroup 6 0x28dcaa689faa5bf165469185690a6a51c40a98fb901aa003417980832a4a108c2f096972005348e0068a4305da4b7cb6b856314323d2c2db8d230be14b7e2ca970881c7038c97497a4a207290c50c8a3713f63d2c8ad85b722c2440a96ec44916f64f92810c083001a242481084271e1945ce1ad8cda979b28644d391732f59019e3978bcd00ce0f940084dbf9b7e17c296cd3df1af21a3498142cb85ea0b2c9ef483f912a37a43f38ea9107d41b64fd8e7fa02626fa6fbc9b916630cb4adc483f9082219429285f3017a492a41ed2d9107a27dc510906d11ca443a41ecced107e20f44e78e7f139120fe4d98e7f137120f641e893511ee25b44fa9071150d20f60f782e3241a0e7c21d883f1662342c41e88950046031c4a089791bee32a296cc9db138a2844500891b12b226441f78a351a8e0cbc17181ef112a2cc441e8ca9019e031c6fb52a59492280471d8a34a4af1a6c95252538c4a26bc4ed908727f1453e1e782e3065e14f41d091b724ae494c90688bb15ea1c6c3ff81e1006e1a645f387db0fce417c8a7830107c23da40638a06a5a30d0449d52c18e6a54ba906c3cf201d46de1a08a6d074246dc46251db83c22b428cbc65128bd3ab675685f095972b2c8c3cd071841459e9bc8c20a2bb216c4d15025a04a28ea890d47b1359093e890824f132d44861a1834d135d44163bb89989f6b43d47df899498fb31f43474f0790c62314b188a5e9a9b149429180cd0856216cbba89a2803b43f44ec801d1a9937463f387db1c7a36f45bf8aa318c60e844b383011842029440488cb0e7a1d649344c639356318c507495b92b626aa6a0c9af132e3cdc4e4409187420242697c9b5133a27c46878f36959726ac4ec8c37141d257e35886b3002111fe4d589d9141e59d44ff80cd08fd13d63478c7d255d0e6e59a87c682070bd4340830b0c96040c072839b21961cd4372816989ea1a044708169230e199227ac5590aba06a478385e309d619921cdc10306160bb400587350dca257c2ac855d05e24bea081c30b0c961a042b18c4d0e6a040c98480b11d360bb427a41038c96111c71b80b920b6077c081866b0cce0224ab9430b8d020bd47e88acb184e158c379830b03b20e6c6a08fb92269309e340861b1fa23f74a8982ed22092b2e340861b1fa2111c22284251fba0bb48b342f581fa194475584c505ea01345658ae10d023f4430d8445084a459a565c0fd141603f43288eab098a03940268ae1159511fe0de85051b762efc43188650f2e309c23f811c8c7f2694504929513f218fc249cbfd1b750bd63288eab098a347c17a849301fa03947ee8aca9a3f1944755956c8927194475580fd1a1e124c0f0919695975b5c4d38a2513aa4744592886125810bd607e865105ea517c0414a719416269c51291d113a918fe4d28c6313a5131607e863f05ea1314a308082898b18fc26782ed01fa19441448eab003611c432086452d72131453844cf8e6a441a262d15d0d0211142629569099d29c669786bf0116385a31fc6511d5603f431f86451e765ae4565804d1fba47cc69785611c061f7e05c80828c7f03f43288eab08e22b440f082050c7e11cc6fc804d1d660cac2498fdd0fbe29c44cb8dd1133129c668f89d48fbf1f7c6d28a71159f27746dd899894e31f7c6d284930d3229c456787350bb61cbc1e090fd17661ff487a89a694e31f5c58a8e7d14de5b62249c9cb13be0e2c9ff84928c7f03f4328847115a208140f09461010611cc75582110c7e091c66d8ea70aa6448439a853d05ea02ec73e91db14e22c945d992d11f6a343c94b8d149f6b4b5c90685051f6a26845ef89cea5af278c4ef899923a2271a968cc4525935b644f74a718fca3d1c9178a709a5f513c69752b985e250e49d052b592223674959c1ab1152177a958c7970235384e22f8e1318c14abe3868e531f494a8e1e1900aa53f3e8486e52978b62281294aca230a1a2822949c9f50a1a27c2948ca210a1a281a943c9b90a1a26d2942c99d0a1a26825cdc5590aba2e6c0d4886f0a714a0636a851313ea26e44d088f51445324e50f851314552c0e4d989b718c226f2120c7e9156e1f143f28bad0bea086c64981ef048211fc5814f73942a27844e689b71ee6285a93eca0713be26d45048f73139549ee73e89e1133e2734abe8c1ea4e7144c512526d8a1a282a932ca2113ea26e44e789a1191a281292ec9cf0a1a272a92ac3c913c548ee4e7929b139948ce39681ab0e552b9e5738a10a457443c51242c3858615b2910ca170b82288a8c2d185144139d61718e74a43b54bc4df485b90b6267290ac3c5078e0e34a0d520f879220147e790a48eaf1d5c6dd4fab837a0cdc7d5517185de45c2904c3552bfd48166f5907ea403368470f84ed25a5320e641870e9f6b20142d88fb4a2433b3c8ae4f55939a3d542db800d13b5432e8659120a3ff16b448051f386ae081404e8261053e47ca020c041236947ce102922aa3db11c4a3351eb8036602a8f4c6510c96279c4d288b1137a0f0c0de927b27e1479e4cc89b113ba3bf479b51e1888a18828eac5b11f01474e7268a22a39b6004b5692d2a397081404e8b7b0e0a57fa8e4c1ab0bbd471e3288cbc9f4b1c2c7d2870ca3730bbc1788082a32f3f4450545a3801a168a005c2ed0d024c04577800b02fe13d28c7c68d2d0d462622a9430a2ff) (ReplayFast.packedGroup 6 0x26244f589fd0557141468c8a990b7a16ec6e286a307b61b3c15595a89b8b298c3d083c9028e4372677c681001a314e39b917291f327644eb90210df23d5468389c882571a04337812b1b8a2762095c00d0d0204545a3812b297e09f6524958306661b7c4568b1514f21c6c190869904225142095c66f1b1904560068681168e045409589e7147623e44e9412b825619bcb178cee825754ac5244115801a1a045a391b5022a04ac00692ef0ad215944fe8a4714723cd450d4115822a00343408b47025703945228a4713d628e44eb869b18a504560068681168e1a1433793d7260a3904006811513ce28ec51e812b293e09f208ac00d260e27bc5248a1f13b6465408a88c4a60f0034182930726190c1634d94a5143a27fc1829656a61b27bc4ee8f3513c14c1e34d8a6f11a223545b88de9232a32ac4e45305948a291c4f58a3913ae1a6c6289194a60705340415105a20a265a681c4a7088e340a97dca4513ae291c4f583d9072e3a4211ac23513b52d1e5a3930317092d1e5a385ab0cde4bec98286f9117e2c540068a472afe1c72982cd8525f54c0e8da814f0d0a4c0a97dc2ed0d022d1c8da814f0d0a291497d8a0f26074f5c97fc58f094e2b9297dc955001a29244ec89170b56057c97d83330dbe22b445b8b1514f236941ef85ed0bd21144abb52fb8b5626344aa800d1492245c0af83450dbe22e43ac88ad14f22c544578bb3079e259c1ef92ed15ea101c93581c7036a3c225a3d1b5029e2d1c572c2f315c94be646d90aca5ef5194a314817902e11a28b3c3350a1a0e8461091671b32231406780c71c7a20249c585fb21294bc625f8b12a5df03742cb8536a5d3013c924c92724914b9e05e8b2aa5c315a437952df9f06312c96686649fd717d41978fea9037206c97652dda59e0ebc5478d790e154b3e387859f1d954b261da8efea58b15a404385951f720374b7c52b983de1f54ae9517f8d5624446ce92b524660f8c85f85df09d62b327e0caf72f02192c2b483f722fe3f0485752a787423662903c7350dd944262b3873707f1440e00d84711ff540d60d59700a043159c08880e50dea365c5c08c2b002134ee07e8d3aa007365c32b4fbd81be301276dc1bb0be1365e071800d010e534416f86f9118e37a452194d122b6594a679c3cf19e534ee39b900085bf021c52040e3810e0034327862301c509f61ec8e9081c70b7c25580e30ac6193c043827d001a3af43218699148653441e787c284fb038c16f84ab0422158c006827d1a46276a13ecf47010e003469d87e704f934ee192922f1a7536061e789da9a47265c52a89cc81c7193c07186ec895715a453f42df81ca12ac1ad864f05bd1bd62b380ff254d0b7e00680870e6e1bd45208a2f05be282a255c4ab010e53444d38a411416275406683430aa909ae043800d04d65f6259cc64f0c471cdc65e44ab81ca193c65e80e3810e02de0068736810f038c05b8a91010e2ce431183b3095608041ab831905e2505264fc2ef257112ae0718b39001a021c2554b39816e16642cd8a9101c60394006826b0c961a3430d81fd16720dec667842318912ce60068b3908465e846674b39993e020c05d85908c47021c0718623001a28444d68a0113b60fbc9674623801a038c13589e9010e0034071826b2a8e16064d38a0b20922752043c0b71522188c07180e505de003417880871a4652e459c8567287215642c084289a47192c8c7462381c60394006826b295e452c311413d8ab647c409840b7816e038c072800d04d62ce48a5813d0c9604cc7018ad103b25962627c9c51ec2280209ec0b701c6039459c914b009e00341358e7d0ace290c4f48a2f137e282c4fd8335196e10ec5aa94af0d421a8c5d68b250fe20d64691813d0a4e02f49038138827b27a44878985129a1b5428785110c16183c33786750ce607943888745071204f47934b39801a038c1358623948627a47a58a190b6e3df2025ce6f009512ae52189fb0956282a261c5ab274912ae51789a7137e039e21d9034816f188c17880b70b1216ac071800d04d639f4ac792c9142102de00680e304d6188c00c80e7095613ac274858b016e158473e9383130e2ce450540e78986039a311c0e301ca188c6278d810036192c0ec8ad09b03192c04190ed0b12400c1bd84710bbd313e3118c4f1cc236043884d2380d63984b4f4c4f8c46313a273c4e70b11313e071800d04d60eea59cca19258a269a311c0e301ca00341358b390e22313c311849b010e394a627c00d01c60394135864f295e2ce407180e5001a5a7c24d80869673038c072800d0986188c327864b0d263984152870f0dce365c071800d04d652ba311c6231f7a327a35fc4710c81188e27686bf2b160224a8440e3801a1654691943b121215a4311871101c62dec34680e1189e16acaef40e38b2a2ce469189092b46188c38884c3287615a481090eb1db6038a810cd23287615a459c87130dca1654984800d22120bbc81091028c47348ca1d85691672242438986e50e0a0c5c31183110b2a568c87580e31ca63b6e8fe9746862f05ec1508317076d348e2ca8b3929ce3ee4711800d0ad2290c4f48a191db6269a59cc59505da00344ea8a431a4615a429a8fb9017a037496e8a2f25be03f44df834103de0f3c59c8b54a5bf165469185690a6a3ee406e92dd145e00345218a1925be))))) (q (q (q (ReplayFast.packedGroup 6 0x2e402081e70ace18fc1ae868505d61a043378f6d0dde23e4179822f04fa0f8c359827505a909f601891c30075079e05c804100ba1a04337827d0fee283c0f38a028fef0e5c0f38a13142e27343a8c9b711fe25d449e916713e5079e17981e6811f1a640474397947628a450e91ff13fd09f613e957903461d8ca749737118a231c46487e71c520e5c6f48da5168a3464ba685450a0a451c6548489164e314a0f3c1e70e2a39bc2d686f9118a231c4658e3d183237a43ac8b032bd239d4171834128d60e8469f842b0dca3fca2a1c543136e27cc37c86bd85c61af22a1c04f0a86079e4dc89cf03ce27d235ece691951150e2d686f9118a30646239299017a03b409a43db849e350453583a1118a23244658e3d1b4a1d64b038c65134241fc4cd42f7837a26aa091cc6113e902e602e91b50d06048c2b18e9b1c6e111c05c905b007a077c9ad85210cd9048e02086810cde048c50e89cd136e27cc0f3c5050fee2092091c681236a0174020812303ce15a406e804f0cde0bdc0bb813901da1b9c8888397118a55e4b9b94e8872f30643f392991372288c72689e285ef1a048da805d0082079c2b480dd27a5079e33781e71e990bc605c810483cf4a0486a81e72502052c2d689b91446264c4d041e7a50204b4424884d16e237a4535814d9cea26ba0a5c9f520ea266a091c04100ba46d4340866f029a013c091872f0e5a16ac34c86b10cba45e423d8c8f033e3ebc0a5817705e22b940f342f1ab3227ca0f3d59913f227244cd89dd13660e5c197821b0a861bea0bbc0dd0ad204c20a5ca3b1452270c50e89ff08be086c2898822825b582c2a58c6101e6266a091c123236a0534020805d0d0219bc1278ec9025a58bc3b186fb25020bda096c0410d025944358872b09d60dfc3364123a36a15a40a586ec81af3bf43f38c192bd631847af404185da035c02e8685236a01041ab8ae1040a079c75391c70ca2347c096812302520c64673861f02e2544c35e86990d661ac43a9875080830bbc178808305da01748da86810cde010407084470a7215a42b18efd1d921d8c94083da80830bc406b805d236a1a043378b1906b2013c5b0804105da1d8c176804f01b616840bb8b93035e314c51d8a4d23ea3212629c6f9118a2dc43f3908d16892e4e0c09479025d05de176827d01b60e240bb830f2a861bec097861f118a03b42158c1928d631d2020cb6106b246d406d804102ee51cc09786e524a12d861ac91b501b6159c54b813902ee010258cc68100ba0bb433781a3021f3bf413e8b19021e27b451d89ab149a0f0cabd410f85c61be479588c513c6279c4cc8be70fce143410d8ce9064a043c2924b19963226c247ccefd23d223e48f38b19938623f61e19417132923e677e82e323d2479c7268f2b0fd6369452f484b8786505a413cd2f14111d8e50e86ff942e209c4f0461593e633944cd45e5a23627721edc6f905ef23143f38c19168a57ac7af845f1add0aae50789df282e267213ec83b1c7a29e44628a810df2293206bc2ed01ad05362b190010297185474d40d78d0219bc39b91c701ad04ae2d889a081af39f4aa480d70df21f0c46587590d3638e44f341138d36488206bca3b149a3444812405d8d0a00345a380d70256044c0a6805c82271a145a380d7025605343258113001a1a0439b8fc111f904ae0a5812b001a035c5a386850cde0bc417780832aea16ac63386db1472291c7c089fc829b340c8dc414b8256003406b8b470d0a19bc0898d85148e27aca4792428257003406b8681168e1a145248a4513da560c08a8a3b06723de408994a4822b2924bfe8b18822746e4253957508e259c4b1293c881af00343408b47022a035c0958a45297e09f44ec40d7822a044c3428b471a064f5c00691b50c9637143b182f7029a035ca91853728ee33bc2f2412b8d02044c5a3800d236a19bc09592ef0aca052c1ed82ab29fe212c9f443db948e523c97d42ab8dbe406445689db2b9e27320a5c9eb1b1a271a095c00d168e19bc095950f1e42353a095c68502264f5c08a86830d024c643b18685168e044c68193d7022a46d46298083029a035ca9185370ade4e4498596a082271a045a3866f02560f6c0898a4513d6275c50688f91351044e3378681001a2d1c1ed81150c96044ca5f814b13de28444d689c513b60d1c06686fe82970434a9d9105138e1be406688c51c7a1f6c2958fd717bd044e3378681168e003408a83db0d0a192c6e28573236a057c615803b029639042b694610ba655d42c8858b15a2020c32e817903c202e49a981ad04220f040898a0f13b226ac704833116c1044e37c88c50fb6044c50889ad17be276a089c6f911923694b4c88bf0fde231c6f488c50fce38f41908329006a044c4cb899913360aac4ce41138662044c5c94e418e6e2bda47cc0cd2ed90f6e1ed812b001a2d1ca8783db022a1a045a386850c9623e46e2970100765b3cb7393c9219a129cb2c4dc5894a1ab46d7966a91f3003437a9507297e54142db810d2a76277411c8f8e87b704ac08a800d0d022d1c337860111f20f6c48b8a4912aa29145079021294a2874ac18f7f0e3933be8da814b1f96162c32e93911e75314e252908e87b71a0400683db18a6291a1edc681001a0f6c6298a0c87b719bc5a386f91192369445f87ef118e37a44628e3d0ae646d40af8cef12a2) (ReplayFast.packedGroup 6 0x1a0e80182b289ab006c8cb44d3801a29ca1a9cd7b15c9056e355866481b300347b3408381b2020a06ac0d5010505560aa8082817702ec04140b5816a020a059c0b30105028e0518082803300640ad4159803205620aec01902b9041600c8104802f005c0ac4351937a26945cb89f8845f270c1a989fe822b5ff40a6871a81731a040f38a45147602e402e8a29141e143433786db116a22dc6f48da5022a1c0459986cb0d325ff454985ab0201045634081e7148a28ec05c8a0f0db622b458a88b51bd201748da815f0cde045411786cd0d320d441e095b686a31a040f38a45147622d46f4866f0d9a1a7434f88b90eb222b453c91b5067226344aa891702be102c202835113b20e7449b8dbc86a31a040f38a450672017451480b9141e14341768351147508be3378681236a057c02e8a450db622d46f488ad162a0454514850d131a255448b822f0d3a479426985ab1d160f044568a79115e0ce45448320845f1a044c68955122e46d40af86010cde291402e8a2905c21db411791e50b661a044c68955122e46d40af86010cde291402e8a2905c21db411791e509a71b6c45b8da5248108be36d88b51bd21b2c40988af106e143427d936f09a6135458885fd0bf615fc2208745014e30d208aca29131a255448b8a492ffa04548c5822f0d9916d6286843716650d464568a7925ea18a43ea40b98d02079c52285b500ba19bc05c856513560bdc39d89ff06a2141437188b5115a22dc6f48b151b4a32ac9da8542817316d402e91b50d061a043378e9b088e02e401e8ae508ee14843a848279ace32aa3a8c7510bb22bc23fbceb519551d4602e868326b635ac0ef866c8e03143425b8b328b6b1a040f38a4500ba0e5c5148a1d0a260ce437188ad182a56b20f3c66f0d0246d40af805d0082052c0ca81e708ff28245028a030b5a2dba0f3cc3103ce0e5c37c88c5118e232471e8de91b4a149401187012d3216e42d685b5128211fc4fa4701942625d449e89f30b6616bc23fd38b23ca32a21cbca290b5a28720f3c1e70df20e5a0f3c3971192369446286011a32306471e89f303ce272447b89f9126a4f1c8c68a99223e17f47c94195829600c4328804100ba46d40af86811d5611fc48b8955131a27645148a0f135614348e88845164a1e743ac886105ee0d0c6568c370be606542d7850323ca37b22a1cf031c7d11fe01886511d5619bc340805d0082052c36c863f08fe272c4ce8c79243511fe7a38bc72132150c23f939b1335150e9cd89a088ff3d1c28686f922a223144648acb0bfa17ec71e87e71ba236942d985af15322dfcb4c874507961de20a5c0310ca2010402e868302963aac2b180b1088e38dc69d92270079052e0188ce700820174340866f08fe04b44e78a2913ea052c4d0447f943a27344f9899f0297141490d412d8a2616b40968c1910c641fc0a543db93c60abc4cc423596ee08d2175c9cf0eee278a117c3d323c904ae4cd812b1a31044e4dc9085144502e65248a3b14525ff44ff85b12cca32aa018c68100ba00c4020866f0172044c6c0814d045e29ac4638de9189d08be34080310cde017402080b9079e044e841965519da044c92989d2822729ac4c183a1117e03b47488b150b561c6c56a8112817302e4841822f13b6271416ac32f129508be8418ced0f86421c34d893b137902e605c814d879e292205cc3cf12b2246c4c88a3d13b627145738a1116560f3494583cb22a2031c34e8f968063010434080b9006208bc0a686f3065655e4a74962f1b3207847018ad0829b08bc018868100ba02e402091b502be19bcabc81a329d258bcb9b88c50fb6317438082d5029a0f6c29e854285ab142c23f422f80621a0402e80b9008246d40af866f05aa08bc29e82eb250e4a5492e83410ea24a1441380cd0a1a15545144751821611fe3a8850d08fe283a3a8c47f14510bae29e83db05d6150e2a1870193a622c45358e6915f9150e085847f8df2231446388c9119638f43ed87e71c5237a46d287591e9233b4afa847f247e27244d9896b05c6333223fd6990a0a32ac65488250bd217cc34e83fb135e26e44da85b321ad0bae02789d91476283c4e189ff065e0baa1edd23d049e18fc1ed89c313fe3cdc4d543db8c7e209c127904d0a0a3504535939b118e37a4789422f85aa00c405c8715008201748da815f0d0219bc737814d829a1b9c117847f21aa0f6c31f447f8a860e5c507422f943a150c7a6414d8de248f4195814d143a284c50b89cd0ea2280a0a6c04f029a26e45028a2305d627d20a6c5ad03ce009c23f8a3b1302274c4de814d045e437a23fc0270b5a2dbc1cb847f1202437c4e489b312da08be0f5883083cf079c11742e5939e28a41728a6a88ff013c0a68a3b138627fc175c21b05c6141441f8ca8829b1be446288c70fb637a403e814c85ab0104018868100ba02e433782f315ca3fcc211842b05aa043c11781e71ea60e5c530946a845f28ec4e98a0917f229aa0f3cb6f072e51ac41d8e3d182a231453590f0821f3cb42ac40318d02017405c80410cde079c2b3863f104e08bc37282d5021e2b9401884c7287900c616a8031049e1a048da866f05e62b9455783e502923fcc21186990cbe10ac2b0847f070e03b41c48701118a38f43cb8d0d0a465ec436a8d1a85ab0174341808d0d663bccb2c8ff31c06109492d422f80ba)) (q (ReplayFast.packedGroup 6 0xf6c4e388e3119236944a14acf87b63214567812d13da279484b8b60990b2b3c440899901fa31d663a89e0959f22043cdc99907b6271c1a1879a92872b3c440c9dd025a12ac4d883db138e0cbc4a189ed236e58bc6cc8c2113ca0784463864b0c3a37a44404943825a12ac4a189ef0e6a27a4a97917e928727742b4812d09560f6c4a189e9190a192c7e88681226a600430d859525de4bc2642c3cf025a12ac4d882e307b6271c19788f312d224c44f2914312020e241ce92c513c6443c2d888d511b234546f48759042e189a1edc12d07b62e4e25592e887b70f6c1ab832b0f3726640de89b105c627740228dbb10c621ac3cb8be70eb2046c3cd8ce887b7266409689dd07b61bc466d8563136227845c98c8487b704b44ee850513320f6c4d8864f2626158c4f08b9313de4af42db886310be306458a8f231d3232ba1edc12d13ba2664647800d0e6a27b41ed82e313c21d5c2b18b69212d323e4ee8c8593de0cec282812d0c4a23cc4988e7d14aa4fc44a18eb10ffd1d263a48e5e98a70d346744bf98ad24ea25e9c30b215d255e28281bd1b7d250e350894312ad2dbe35089578b765994b0649438b76141438a812d0c9e12ac69d899913c206f42e4939890f716f4b55454d8a0a47946e386d30d461dd46e444dd8c963f7210cc34d008a1f144ab8fd7172d04b626e89c7065a277409689df01ca278c4f3850d043214148ff89e10a9a4b5c2918c530ace10ac4d8804f13d2086c1718031107e250c368454d93ce04b407289e313ba47544f784dd138e21045928e3d1bd221844628dbb1a32238c4cc85ab13da314c66a86992c1913764ee812d13be03944f189e70a1a08644798969126215344f7850516de314c4d8804f04360cd48ff89e10ace34dc39a89ed17a601e443d85b314c604d45928e3d10c2231426e85f307ea1bf209ac525017a04d203ccd1910c6218471e8b71106e01e209ac35928e604d40d780ed23ee17ca5b7c21913ce013457091e68a9b277409680e513c647544f3412d825a279c5fc89e7025a26c44e3854d166227ba2a6c12d1362271c19789e70436153439a89ed2c5e0b8c37e8b2b118a232c05e87e70eb20c9444c840d009e03b42b4924a8a9b04b44d889e7043608642a689e113d20b8c4ee800d13c6271c62689ed2c5e22ec1e0872d15fb1a64902454d8a9a15a410c812d13d200c47b68e0308ee15642ae8afd0bb65c7435995b28a9b08644ee812d1362271c4f389991e8227842b1923c825b2dbc1ab812d13c203f44f6962f06b626642a686fc98eb29544f78b93801a0abc4f14b6f843219445b689e1025b086429e8b6f001a278c673812c96df14f498689e687ab360c9564219972608644f28c5313320f5439a89ed1b5215364648da507e736ec4ee43d59726086400683f313ca0f5407e856316de1bc41ab89c687ab08645c989dd18a6279c00689e313c2557c289845f0a9a213455b83d50d321cac959872c98cf4ac44624c658b5a317667192ac972726c410c800d13c60fcc4f389dd0cae2e4c39a89ed26762fe697491e697271bb4800856913c23dac4cc46bba59e34249804499885602c210cc9ef13ce587434d89ed0432278c1f989e709322fe407e8edf133108664f785b113ce1a6c38c88d30fce58744f683f313ca2e4c4cc821901fa1aec4f04b9393ce58744f689ef0d362e4c24c43f381ca278c4f289dd07e626644ef849388761434249852287e727744ef89e513ce592c4f089df13ca277421d8c530cae04cc1f989c698ab60041224c5397f2278c1ad8c5317261cd490990c91cf627744f089df0eb62792629c9ed18a6231460d4c5397f2278c4f689e710e638f460c8c5313ca425c5b789c71ffe277421592ad154a2784a2989de98a719447558c46983758c437c8c43040a19bc328861c972727bc5fc89e313ce2e4c4698c1918360bd4623c9e1255a277260dc9e713de2fe44f18b9311a6343434d89e5183603f44ee8cdd13bd306e1ea89e697f30d6c00680e50ad253645e3c56925de021c962859528763ee4b248a75062e063c7e88f82973f29440724b938b6253ca5b7c9e70c0227b484b8a6d118a21cc7ff842b1192369460c89dd1ab6277c4f689e3255a36ec4f0899925ce498a5b0c9dd138e27b453588c5173e1b6c4f588c91b4a38a41d086010c9e141473586990c8211542eb84ab1b722662593c1e914e6467a43dc5bb0b5e21ec4f742b189ca0ac43ba4b19887619d41708d43112632a2273d69f1a5a127c27341ed8cea07b482b4b1193ca277c36a850d0c16278c8dc866f094e11c4b3694b90851086634d89b105c623cc498871911a6235446b88d91a1a37a46d2875904325edc368906927e219d4b0d407991e6143429286fd02d6148c37c84bb12d20a443b48c550f3e15dc209850d0af215dc002814500f2125257ec5d90bb64dd2578cebf27592b2e13481d2952716f4b6541db83b6199a544c0c7060529ce36a902a94c31ef41124a4d8f2a183430581e90865189e1718c770056189c3ba8dc91049264e0d49426930728b44fc8a3b277228224c0c7350e5925de2fa8e128137026c292494b806a25da49dc71524f5161628a8584860b0c14524403d801a00f2398c3370e61114e22989e6926f2e246614901865a483247cc5f5207922c600d8c1a906317d4bf64813801a55c23a8c6ab25f1) (q (ReplayFast.packedGroup 6 0x1e416292130aaf34dc217c9d5071652b2167c9bf208a269a162c6830d32290c4c08cd5159e0b1416787351a1207142d5804d0cae03f46e0835704ae078450589fb145e525456d955710ed07164fd86830d32290c4c08cf50e6a342491981c523da323a0e2c6830d32290c4c08cd519ea2b3c16787351a121764327804f0c9648cc3478dc10ac61674378832b06ba192445284710aae14e454680bd038a275434187350d1e37046bc827f00f21a644c083c1010e0e2c3ee8fbf080a26e4362842e8fbb01e43ff87db1ff110be4918ff90fba1f5c5548de90f8a1fbc8119689123210bc21c8f6112524a7a491c9bb29ca0e2c6548e111245370639a808709e933d64fd8a430d321a0c39a923319aa177c6f68683010e28943258cf5145d2a362b48a8c99eb1a0c521869913021cd49198cd50c9e192c2ef8a190a2613bc1e089bf13aa0cbc0f78cf52a7a084419092110fd133d63418699148633542d588091b812a9e4e789971b6e33d45534ded85da22a26e8c683010e27ec51b8cef941628945a8d1ff14311af61c5900e8d071a0c32594d10c9e290451789fb137e1af46d44683a2b629044fd86830ca2260c0068a370a0a013c4a6890f130a26fc51290a3134e30344ea8b51141614348ff8a190ace0cd410d813510822c9471e8de910c22314412913f0dfa0a444794c0d937e0b8c61083a10682231c4658de90eb210340dd81b519dd2d462b4835916a23ef24c1d16f14791a0e341949529a227ec5208dd1130628bc51289a70df24ee48d288c5141610ac60c92ad181a28624c1ca4113f653446e89495145a288c4d289830df223248d28da5085641fc50b8c0da4c6514c6064dd1a43e28ba6e2d7fd14753636275866c9b0b192c8814d838c96186a6bdcdbb140135ae8dc8c9f094e11c4a7184289ab734b429c4d419a820c622e2c6a10b8a2ec26a0cfdf23712e2e6888b8b16f60384697c53b1a5b111c8dc4b8b9a5e34b45c54d2f8a7634b6224969e9a23167c6bc8b7b040e46e4391c4470c4113de2d784f70bd1027e036868b013d176e2b38af716d2156c2ed8acf0e4637e478f822b151b02d45464d098e561cb41f18ace9a0726bc6768997139201140de90fd10c621ac3cb8be70eb2046c674831d27e10f4650589bf05aa0d041d08a250dfa232c3ac9365031223143ed91b7117e14344a68985121e06ec595807d12d61f5406381e30bf60f42677c9bf05c627ec8368ca90d3a1a7c33b867923bd0f461d096c70e821df41e84ce59492338e6718a34913f21bcbe1889e99c746dc4e24cdd82f60e1a14cc299070d33364e989af19da56e23bec69f0ef9330e94589b6995f399c4d54cad8ce24dc21ccc32d0732402c41c88090faa088c11087fd0fe623143eb8c6f06d629ac180816704ce19dc98e4c8fa96e0f9c16d86b70c91321600590ca98eb0cbc19d89969823108c7f94be99fa642ba5edc9a1019a28125b9c21b25452dbe2d593fc96c327dc4d9932513912c4652a8a188c674aac50c413dae3a04f215dc633057618ba567c5d91821191e5528a2e8ba70b6c32345cf8ba6173c0084ac99a222e6204dc0cd0135271e0868078802f271c0d08016938f588c0d0815891e71a743618bdb225d184e3b48dc903e2184a352cbe90d4a4982440c64d0565175e36d8b7307510f6e19983e0825b171c1e9871c80f30f6c4ef812d0c4a23cc4b4893100f2192c32789e51362277421d833505c62c642eb86d50a4620ec4208845164a38f453c8de90eb221848098c771a3213947628881111d175e096807913ba141432589e507b6277c2eb89ef001a278c7f08c5913c2425c56789ec8baf04b403c89dd07b6277c32589e51632193c4d888f312d224c45b785d711030f3c19a87ff112a404c35186268baf04b403c864f13d20f6c4ef89dd0c96279421d88731c7a183c662852322862c444f041d589d6472203cc8810bae27b456481d500f25d144cc83db13be04b49cd89c706ae440c8dc41d587b6277c4f2978313b901e644089ed07b6277c00689e30a1a01e44f28e3b13b901e61ed89df001a278c564888113da04b44f486ab13ba3cec6fc905f00f207542d58d6b0e652b262eb8c75133122062eb899918ea175c096888115922b3e39a952f13d12b264cc89dd1b7621ac3ac88631c7a0f6c4ef8e7d27e227a44d8810306ae279483189c69103175c4cc83370dde1cd44f78e7d037a27740268dbb10c621ac3f3875927e2102c4d882d72462097a2ebc5d7138e04cc1fb89e113ba1414440873513de381495e488187b6277c4f68737001a278c2d680788deb08e443045d7959222044f6812d0ace1bb439a89ef22960be41ed89df13ba52bc18589e50876342c4f186f517024dd4b5086af2d9e115433385d70cde4772564c3db13be27844ee8ac90a0a27947f0843b13c633140068b25159e27ba564c3db13be278444089ed025a23cc4988fdd1f82021c39a89e31e622b244f748818dee22044f29097236e26c44f282f916c204b2567c8612579220617c83db13be58bc19686fd1b3223140f08e3d0c3e1874215866f1102159cafe488187b60be4b1786fd11961d644638de913be2cac067832d1b3223cc4988111136207ac17182d518ee0f2c83b88248f373c7c6fc43db91020f6c3cd49439b76238e10c886487b72b3c440899907b60bd463a43db93da) (ReplayFast.packedGroup 6 0x2c5c1858e5d02d11af610d832f03de3fac83c434d938a0b8c521892713b60cbc2b3823503de0d3403c8e7d0d790d362b392dd244a0bcc23893fd18824e840d486e7212642fc09c906101ba29d20f6c04f0232079450889272a0e07b4027811903ca284449389db0ace338c6c2922483db013c08c81e51422249c4e28a3d0436276c19781ec8573047c71b41ed9656308405e88c524c61f9c5f841e5823228044e289911236256428f81ed1492079430082b9170a2b9c1a68a3d17d644244ed4beb866a2cac61083a11b32033c46281e303d638f43ed8809271617ecb63434d83da147c4e28119066a0794524864b1b0a04cc56889db03c24a9a15cc9c50232147c19a81ed03ca292403c8b83118a1f9c872864b1b0a04cc568943f13b507b608c89c50a3e0cd450085051486159c02781e50616192c51e80e504362b9c0b482ed026a373c87241698616192c340816883cb290c28f83ef03ca148c5738b8501ca35aca8341e58232280451a856710822c9461488611bbe34640dbc4551d05046608c89c5135a0d340de8a11140201144c8891b12b2290c282886f020628d41f793a51cbe20844148e29175a2c943ce87c90eb222540f681b7090e0474ad38ce9172e4fc480980a505720794272906690df0b8c52490a30eae28f43388a350e93192c4a14487837a0d3408d4119935a28044e2833b02321d2422a886f147a086c24389c5008a290c28280310912188441481e117d521be08c856315ee290c0818736890f1d2422a89c5085628044d68045090e30a44328d7a8e93158c50089ad138a4ff42ae85ab035221bc29c842b0a0a1d2208cc56302322fbc9fe855d035221bc8374bef8232271451a89ad06762804022845517de4c242ce8a490a0a38b46d44bef88aa28044d6842b0992121c7118829017a1e745f741198232227e2b193fd0aba06a444f4119938a26b419d85631402011422a85050912207c4148c2915be1e744328d7108e2113429c80bd023203b49de855a91eb3fac43e45818b0228f211ac9db146a192c11a4581943e160436a88f48b03287c22f821b18fe21443f68580981b199c33584ed09510b1634c82c51e0219025f8cea91c6d2f361ab8ea6973b49dc44d4b118856360a554c08d0112177ca8d4a8d99ee444a37accd5206a2602135c9f3143a280c71d8a14838b09ac0e28a18859f28a460c886320fd07164fd8699059e1bd400681c5151a28942d6907f10c6306474b8546951b09ac37a800d24e62862538ca1f19263cc46df498589de33522c0d771143d09ae16782c5038a1a642c0826b152e26142a982f5140226b44a189c4930b0b3c2c0826b038a2a5c34c804d26fa2db435f8737001a2b944c28a291356283c52f89ff0a1a218c4a18e3d1386318c8f9801c930b0b3c0e286990d7e16045728a9713075204491c8c9114b3694aa7426b8b02071413586f28ba71904239855b0e66069cb80426b838a159c2c08b6d0dde229413586f50e6a53442e98a70914b0b3c0e2883d8d321afc8dc46f5858a290a2e9cb251c7a218446286f914bd154e903873519aa26049198bcf0aa6174a2c0c2cf058a0714521858106b60d642b389bf13aa481c52088a52bee0b522c0c2c514860b3c34c89a70dea27544918a411302133c2c083c121ea01e237ac9a706ae26fc1718581214a0bb4afb4581907a269a167c2c5038a1a644c186f514821cd44c086ef078228dc4c28a8d2002342403c82cf06ae1602546ca19130a0b144c1800d0d321bd45208cd50b5621624c2ca37058a260c37a81c514821cd4376800d0ace15a454646f5946e0b144c181c5130a275437a89a715524b841ad8c0c955327ec1628983001a26144ea83d114161bd44d38cef2f06159c0888a2e930b0b144c1800d038a26144d3835902664b84546ccef13f526161628983021626140de86990be617b436386c30b561be439988cb07821d6419b840a930b21ac3ac89a7130a362403c498590c22dc4a6249238dea269a452c699038a190434c8aaf08e60044a8d8553038a1a6435f92248deb275461083431192232c6d287590d320e840de9435081a0f043638bf10e651a0e8868804858b1c540e282c50d061bd4505856917391bd637a88a5137e147c341810b058a29048ad81c50266453c4ea48a58d0607141ad8a970deb28641628a41038a27ec2829783257a1bd45174683934e1a0c4df83cf27e220f64018da51e9636e2341c715058a1cdc520915b038a05444ea939b1416400458842c5810e28942d8949d245507160e286a10d46456c32789bf107a0b1434180870c9628bc02788a5249227541a081ef05c62614487894d24560f3c46a88d9120237a43ac839d0c4d20f63418087038a28948ad864b145e193c02786d50a1a144c50589bf1432158c452924913aa48ac19681ef28910b16162883d13a9229651285b1211120f634182ed00f207140438a250b621f767a58f7c8aaf398464142c5838a456c327864b14161c5417c8683010e20f20e2c1c5146e290c34c86830e6a48cc66a82c50bbe07144c083c1010e52dc17689d5144a0cb45e68557154626fcba98dd08aaf1a0c34c8a4319aa0b140438a19144a144c2d587eb101a31844fd42c5838a1a0c34c8a4313020f0439a8d0900f20b1417a87dd059f155c16747dd838a28da162c1c514861a0c34c87351a12)))) (q (q (ReplayFast.packedGroup 6 0x12c2b690f710c621846a38b7105ea522a67bc9db140243dc2b38a1f15ba31fe02580c901ca2e143278a432e0646e45bbc4a721da22c2198ca3d135a246c4c8851f188a2804198885f1d012b7683f8a2a8663117c079833114f230541928c7f23225b3456e9750853b157c2b489ad0a3e3114328860121c627bc5bb8a42817f02fc14e455f8ca228442af8a1f0742308419688c51b3238f4be8455f94220be4328855e99eb2c540174cef8ce2281a672c5f5142929964a8891314c9338e1bd903498eb0be463a905298c71bcc29b832b1d3d313e3e782b4961b16dc4ba4415882a4192283c4411f9a11a2200c6db115e2c9454c8b332c823d8a064c00d00c228d402584010b2a292433880c914a215a425589db147a2c344398fff085614e405e8506961b00340308a350802032452889db0b2a29243388d9e8193003403084010b2a4f5c2c985731fb62c3451a89ad1492147c02580c9188a287c44f94d922ca0d5c05840c9837a0cdc338827f12b203cc87189ef05da276c535850724325cfc46288c7019213f428183cd10e61f9c6f49326961b00344d68061146a10042ca8a490ce2012c3278737037a32f44ed8a010a0a4862200c401001a012c07284d3170a27bc73e89ad1422012cb6c904902a21cdc497856c8803003402580e50c9e2e144f78061142228d48108a1f07de28042828cc5107621045928a791bd230a44308ddf08aa191432082110d3217cc58684011c9501860068061189e318c0728a4327ae0174101824498c700342714c4f801a012c2714061801a138c006804b0ca2358439b8a431c824df402e8060981b41840084beb89fa16bc2f44b17a1da177c2c44b0b8db62c2c36949098c364fb434a44e389c6292452386db115e2dc448489db14bb2e0c4e2c2ed13dd242652386db115e2dc4a4544e38e72291c27189c50c02242450883ef14864d1c9b08a2a92131ce448484e294b3344470649c5946a002c52149098d76290a3bbc5b3248117562fc87d489c7280439c85d513b6291ca7f8777142227bc36f88af1766290c6268a35259e394c1c58301017a22e43ac8063116e369445a8c291bd22eb44c889591266138c4848d7b1a5226b42b28f3089c71414215852d09021c2c3378fff237a32ac16e84e3111d24ce29b85391fc611323bbc9ef0716291c28f86df115e2ecc636830103c2031c3bb8a35148621be3408aef18e61c2c7f38c488eef27bc52386df115e2ecc81f8c6d1322246c4ac923903d22f0459297171a85175639c8a431a3a4b745738a11148e1ddc36d88af164a14944e289330baa031c43749c5a5ba28440af80cf1d960eb44ed493385da53fa2eacd1d25ba2b9c51a8a11166628ac1b289911236256436e88af164a2ecc41b8f5b18be21bc91c8b270ba921be17689da8eef290c39c8a4727be2bbc005838927c6276ca7f86df099222bc6398bb30e13078417f45e1ae1e1c2a2eac74d0eda1e943a284131c85123e2ea876c86fb127c343859906f911d606a85388613006c6064247854205ec03741d7848a123c0eb800d03b202d47dc85390e6e063c37641d78ac60c2438982453002129424784750ad201e424f800d03ae178477387771a06081c0ff82468bc307ec101824780de4c0ca9141d7848a6004252848f001a17842ef81d70cce1b04325937d0c8a55ac123835c861315a40268079048a600424f84a50a3e003439b86e90dca16546a2979f16261c442f081d9061201a433382090d323acc1088709130e2972384cf471cfa344a248c5f702863e843ca849114c51af695d8c428b832f0c8c292210b82466c51443d187a2288a2c0d1a90809139e7e886811186186c67c866a823336a438488c480971af44d68a01138a21bc2c089db0d7a26b45008119143e27145218933146a4e94798804b1402271451a93a50b56165458b85890cde3e0c2734933948616044ed82ed0d7a26b408c8a010d0207b452c90c724ee192c3f590e483db290c50084dd03d9160652189c50d7a26b41a38a01008a24cc2c08a490d02313c0de88290f3a1f243ac811d172e0bf47f445819266271435e89ad068e0be4500804502322fac3378c4f10521f242c0864b215e18741089376989f1af44d68a010232287c4e285051e16313c72f4beb8dee24cc4e28a010d7a26b408c8a1f17d62bcc2828d4b1e16397c02e8c4f962228f25f5c6f712660be408c8a1f1402226c6a58cab00ba1a64a4482449267271435e89ad140228d40f78932962f28045ce8c4e92672e5c93b87c68d7b2c5c97489db138a0cbc2b481191402287c4c8891b148614141718beb147a086c22f86bd146a00c46318621048a10ac79889330901323e2238ae498c727141718c2783c2230c11e866717ce1a6444a901297d7290c58b92e913b627142b48119143e280411a860119ca043403c8beb1456309c5f88ae4984f35e490286991c3d2fc629b853501ba2fbe53a93e097d715a42ca92ef258a50ec53a837d084a2b9258bca110232280450f89c5066a290c28281ed15da079451a83ef1fc228ac5c280790a8b331441d8841164a29e461488611932377c2a28d1895db28040f68e6f14221cdc7e092a483db07b4508434d947a03946bf41ed95da28f20f2c64b184d05a606f8d5a8233013c08c81e51422249c4ed8567138a07b45248a4305c60d3451e86bd146a) (q (ReplayFast.packedGroup 6 0x134e038807300a601d4028805502aa25cc34d915510fe225211fc09701325a644328de90da2134c7148be700e201cc029807500a201540aa8973012e024c04c969910c221945b88de91b521b4c4be866f12da426c244842b0c5a08fc31044d380e201cc029807500a201540aa8973012e025404c87ff10c6225436886990d3626442f785ab0e660f0424cc3350815100e84d84992e990d3e1d09042867b20a43e4831180e201cc029807500a201540aa8973012e024c1979690847f078411f415580ea01cc038805500a2014c0aa91de841b07641064235888e29620aac155067a26241a78235062225f21a6c75906990c4604b809906221b740f088b50c3a37a43484235867a262411a898d012e02646f888b51bd245da19ec235131a025c03a807300e20154028809900a60cf48708671233a1b4a19ec33d02aa08cc4b6804f080625c4924894312b9100e0aa8235131a0cf44b689432d3225744308133047225d21a6c3cf2d4d0cf611a898d012e01d4039807100aa014404c8053067a438433886d312ca0cf444a8be7194d0cf61a6833d046a26340aa80970132100c30e86990cde38d43674403867a055430e805d1fca19b21a6c15504665b3c1a684210c850d3619e81551da50cf60f08235131a259404b809507420d042068ee90ffd0c4636e8aff20d508d611a897d02aa1a0430d8311231e45c2198cfd1231e1a0430d9801097e544c6bc969e862308cc0aa823512fa0a7443a84e7001a1ce214ec29d0d02186c7e882ed1b36473214ec6811fa2230c33386af19962f4a11ac3350406262404b8095046a0bb44b483110816410c1e48389053a3f6a188c155012e024c3ff880117ce37a41218bfb22a90a761768969012e025404c829d0cde1b4c44e87590786102a14ec2ed12d2025404c870d0e6a012c2d883c90bde44ccb53423582aa180411980970132259448c87c10f8a2f9c5d98801112a24ac82186d322aa25a41c4866f0d32387c38886410cca2a446ed4203867a1b740fdc8b71b4a5a620aac33503f626244b6805300aa01c4039807500a205548708233012e0254101896512321f043e387c517ce2ecc5798da51002225484d843b12e20a744c6892b12d208d496e420383f626244b6805300aa01c4039807500a20554870809701260264101821104861f1c3e28be715e636944008895213610ec4b8831122ee2632188c097012a1aec11ac7350816455471987170095080e4b680930132080c3e38be715e6225424484550c921a648aa420383f62624029805500e201cc03a805102aa4384835820312da46e411a8821185238a44328895053a263418887350dca38cc02581ed16190c4638686bb0cde2c244b8429d812e02648bb423585da25a44b680930132426c244860908aa1924965804b0d323962101c96d0126026417691b9062225a4101909b091210ac21d845511be25c432484290a7614e432e86630dca4fec56b4203871220a43ac8097012a0f0c20141fb82aa1b64119865a83db11c43248559132615720aac64b12da05544c480970126026437088b51bd21f14614906b0916078421586910c410556325833d1311053e60894da80c3138c025c04b03da290c19880610956193c98982350dda26b469d86010e6e06f4500850514e250ec7c18e5a80c30cc452181ed009628f414e8a1f029e28d4328814b0c3a186c50081fb040610ac223844900de37848748c290a6e21940308adc829f0a7451e8331148607b402582330c0217d41a68a0109a60324a1d8f830b12163cb248f05029e2b345f7815489a7287c22f850512b226445158c931e6215149568e15036a06f4426869f0d3a37ea1a6ca3d0bea0a745248671069a324c8a8434d949219c451e85f5053a287c19881ed019214d4215860b10ee2bcc6f08a00853b012c1988d3b1402194451a80fd149219c40f68d7d10c236ec14e433183da012c1198a1109a628ac1988ae7069a28f40888a3514020fbc2828aa518b62c64855434d80960cc41ad81ed248d0cc64d6833103da012c4a786f286630cc402586511402351c4318d7a866328440f6804b13b64c4c5e680e507de2b9c2918b2510c235ea14ecb91135907b61a689db03da15a44d681bd0662280428f8c450ac6012c52185050abe1ba453880c90e26292414e90e31e2e27bc29d8ae5094e3c32389d2dd0e25157e198804b148630ac0f68a010a0a15a44d6834d13b60d0c0de864f009a147c622856319b6504c39b821101e629c419289870fd62b04a018da517e50d3602583310c9e07b42b48563148630ac1768ef9237203245bb433183da15a41a6833113b50d360f68569135a06f451e8a010a3e31142b1834d0a8b28ac7988c5c869b07b41a68a430d761b942b4804d0a3e31141778a3d14860bb46cd8a350bea03244f7804b06ae26b453e87931936078405e87e50a762eb4742434d83da15a44d6851f188a292487189c483db07b44ed8cf710c6218471e8b71069a15b42a28a5d1491151602582f507de2844497852301ca2b9a1a6c1ed19ee218c60c8e3d0096276c1ab8a011422159c50f8c7f069a2bb4a35917323960fba0f6ccf90ace157c43188c52916287c5008a110a0a47645158b8513de07b451a83ef065a15122afca1f140228440258e3d1832351c1a6855f149207b45218b850d022c44a354cf99402) (ReplayFast.packedGroup 6 0x46e0198035124a06f47a488290f3a0cdc08d42e598523d22167c2cf127a0c9c1728625006e00e41a685f5129a25140ca834f0c6a1a641be869b12b10df6396872b299a2b3a1a6d585069e251444287ed11062bcc1a68935059e24f419382e5006600e45b5905512710d3e44287c9064e0b9401b8033069e24b48e3892919d20b94167893d064e34dc49291c7067624a21a7c8850fda0c9c1728b7f06560cbc73d8928869b0cac5bf432792a20c9c4ac86db05ca00dc01a8039116a22b455b8a790c6a1a6439683c106510c9e19c8037006a2d3c19342e585ca00dc01a834f069a4f2c456434f867225421a6d0b505cb0d3c1a682e5128a256401b803917ae22143f68d8a869f0d341728945006e00e44968bd712b200dc01a88850fda0bb496d8930869b0b944a2803700721cd44aa8da9118a34345eb42e585ca24a401a83352aa6207c7a442e5859e24f43288eab124a0bd44aa8625006600d40de8d1f125a30841a18c66859f0b944a085130c4a00dc01a8039059e25442d685511092213441b8ab717ae18d44a28699129a079ca148664859f0b3c172c00d12b24e7400689590b6e00d401c854e859f25042898d3320f9080e2098f3e812b3b8450e40738c825dbc11b894680e320cc24a4055915658e4333401d803a193c3558643044e30ac02a401d80e6193c3558c2b0c86089c00e8715095639bc038800d0c82115404a8ecf05da4d6c0ad866f047e0784167820305c90b3e50e839713fe0b3c2a3423f8c3e108c56842038c9e00343558c2b0c86089c00e8073095601c404a8ecf05da19049ad815b0cde080c38a8e6f08aa1be44628c192551080e50189cd0df20cb41d088c51b3238f40f0908b28d5025638a8e6f001a1aac3208455012a09ac38a8e6f0d56190422a81fb0b563a341f2801119f62b920fdc547109230645b88863023b34646d489f6812b28741cb8a0f1ce22a32039c64f0d5601c46158643044e00740068073012a28741578a28812b01cc32786ab0c82115432182111856089c00e800d012a284c73b90e300f204740aac2ed139d04760de8eaf069a026e2d5809987823a3204ac0730c9e1aac3218c2b044e00741578095012f36ec4f94095855e21844358b710eb230846c489cd01270bb403c40759b522852039c64f0d5619043218c2b044e0074006899f1342144c2d684551ade30644318d19133501c632089850de9015635586430c82003478d8fe526b6199c036891c803b1aac320800d0aa61afc567941f1d1a174c55783c123f606741f5856700f255ac2d08f4712b602d41c8801d1e0e0ee40c09237055638f46a6850d17b5014e56794568043014401080330ed5014604d8fdb00a2025c08e405192ba025c4ba807100e6014c03a805100aa024c4b98095013231944b64099812607ec4c48979173e25947ed820303f6262404c809b12f2021c2ca871302aa25749628569178e4f8c3828fb917e24c5c06a4155812e25d404d8a551fb5026e04b897500e201cc029807500a20154049897312da0f5411f409983f6262404980e512f225c4038807300a601d4028805512e6025c4ba91ff12d9025e04981fb131205544b0809706560d5c1ad896512ba02644c680fd01ca026c4bc409982aa25840fd8989069e025e0fd898902aa258404b807500e601c402a805100a602645b680fd0ca226344b690e10ce238d46544099812607ec4c4815512c225c4072897912da0264b4c897d10c20bd45b8898d170630841be8968813310ec029805502aa02645588aa48127100c38a815512c207ec4c4864f0126134c311896489a7100c0498203931a0254101434d865a5cfa101c3cf065a0e8493c4093880605544b081fb1312025c03a807300e2015404a805100a60d344b8809312ca0bb44b483c9040625d417a914b21c225b44ae843b066e426c718840a8407025404c82031db22f42049c34d12e20cb4049434d88061c540aa896103f6262432784ab1a76257408eca5512e9024e20180950132024c4ba82030be20d34435409382aa25840fd8989012601d4039807100aa0254028805305ea452c870896d12ba10ec066909b203e0472201c15512c207ec4c4864f012a02644c88fdb0806263439a9173197a1bbc4ae89650656026c80089750406144c6df434f86560d5c4b2925f069d100e0fd898902aa258404a80990be621845b88c2118360df61768964868f0f04190433d9a2234ba188cd790e2108fe2d68e32840716b42db8fda83f707ec36d415582aa080c4c4415580e201cc029807500a201540aa8973047e26344b6833d12e203944bc834713221cd48ff90a32d3225d44ae88631a6e2f9c1888964868f01c4039805300ea014402a815512e60cf4072897923aa25b219ec96d047e2634038807300a601d4028805502aa25cc19e89791fb6021c2ca869b09a632dc4be896921b60df49f1433d92da01c4039805300ea014402a815512e608cc19e92e92146257219ec965067a25741a38402867b25b4038807300a601d4028805502aa25cc19e89751aae5d3219ec56912da01c4039805300ea014402a815512e608fc4c6809301320cf484d848908561154931855d023e1bc459887351321100e4b6807100e6014c03a805100aa05544b98093012a25747b589750ac602c42018e37105203b4761409b812602544b8850d0135))) (q (ReplayFast.packedGroup 6 0x2da62648b53a2ca227a5a7ce23261202f4b4e8e36968f2a540b4c56902d120b6416849496230f240254b0d8d321a6c4c0804a9613393c2f14affa2fa1cd45388f512465156e2ec855a95e7037c6bc870706a92bc60368f1c95db017462a4ae793ee25ec708901286ab0d54a2c4add810614da250c9270ac61282568c08d01125a3a566c0fd06ba2db2560c7032c2e29d2153c711054e35e23aac5050eaa32aa55dcf1114412a1e2b2805294e3177c008955d0e5d299e4b28690905b20b43484a6594aa0abc025800d1441298e2388fae94bb037c1aa82051a8129664d282af14452936707910e88af00745204227844e115a51ec20526260d5c59485311a8125c6762888e92df03847d3806e92c3600431048818c9a027a3ecc3170c41173eb6889da893703740c0436f8352131a159c925081625842064299836a24920d3c1c5147d054e070833c824b0bb424d8153024a1654043836f0b15049624d81a7056604942d594e10fb10496044815309360acc2e7800d0096069c572808b0b1616442cb8d5f024a2904a6e88bf053215a40e1920b03590a6600694dd117e2c540258539017a0a623ecc00d183e012a092c1050ad20494a6c45cf8b9e25bc9fe42b38936069c0a980890566173c4b7800d16a603b43ec8a4f115e22b45b88a7929ba27640a696ee8fb329144eb957f1c5d126e57287d9094e43b49eb82711b420a9472742b3801a069c51f83ed056652945a094dc856728fc24d8efb0565126e4ec814d1d6e2922159ca3f07da2cf460f8d7713b50496092811f0a710a666128970834f2b940d38b4704f72a0cb36827127ad069e223801b0566069c0a982ed053209eca914299a7da220414c427b803602249eb827b21da14ec727849b27c63fb2159c15301120bcc15993d72a4643b4647853b15ca126c253806f04f605ec72742b3991e0bcc0a982b305da4fb4328829984aa18841528298856700340258153078206ac1f5858b27da165432595cd2ef229045c688bf2989069e0a981ab2a46323c9f682b30356054ca918a3d191e4fb4440853905da069c0ce8a4d24de15ba526cb5308e22b9251ec1530356162ca9182ed0a5e14cc9f68a3d1102013c1af976a947b054c2c585972db528d634f913a943f286caeb85ad001a289a4a9c1bb036a254c2a44a019d1227163b58bd88f231bd431a45458db2012c7988c1f11a6306461887910a9608ec40488d71b4a57a42a3812320fe2fac4e488d31c7a24dc2a241238246288a3c8cf310f21264e7af8a16932336ec4cf434f869e27ca4c7c41f0e7e1e92271caa309c526361cf8e1c9313273428989ce930f3f543288c84930b3a94504497d99ca285a4bcca791545251e3678548851f10ec56d860b051e251a4bac6230a9125ce51689bb1662274236bcc750dae266c4d1899508be17d460b46d781e625cc2fa86d710721fb442483252d9a086c4d9497393763d044fb4971943a2cac4e64401942e288c4d280f310cd01460288a64806700cc0288400891f014424744918066014424848f380a200cc479461380a2184a1ccc05107311df601980510ef9153601980510a9925b6028803314990ac602880330561189e02880330c4d25a6028803315e125960288cd092c300cc90a495d80a237224acc03300a2442a219c051006610ca4aac0511cad25460289126929f0144019909488b300cc02884588b87014401985c2911f0144019888e929b01440199016929700cc0288f6288c300cc0288460929301440198a868e63014439842ad80a200cc15647a780a21e9a4a3c051284916160288584928b01446ea42c18066014416049418066358a02cc0510066016200fc033003d24f60198c9c927301446c84935806601446e3493180663e8a497c051129524b60198f929253014401992be911301444444925806601448f2491d80a200ccaec491980a200ccb86487f80a23e7a1ebc05100660f5a434c03300a23e82426c03322bd20a6028803322811fae02880331eed1e5602893cc8f2700cc7cd47798066413a3bac03300a22f023b8c03323c51dbe028803323591db602891448ed701444c74769806640523a7c03320191d3601987948e9700cc0288f088e8f00cc02890668e8b00cc83b4743806601447b4474180661d2a004c03300111cfe01987468e7b00cc3a04713806601447ca46f580661d12367c0330e7d1a46019805114c518d601980510ef1188e02880330ee9182601980510e9d174e01980510edd01ee019805100f51686028874c8abf01443b8405b80a2016a2a9c0510ed9153e02887428a9301443b4454580663dfa271c0330e79134e0288aba8807014453343d59786295489043b9869a234a1a7ca5513350d366868c192d9a375c4d1424d939a26dc9688a1c849746e432486bf266609341258318864f19b42758ef6802f005c2ae42e580a200cc3f88a6f1e1e0f647db923507c213947b4807b01561f4c43442cfae3a156a08dc217044626f201cc01b04f100d61b5837102ca42da019c03312a20ce45a7803312a20ce45bf4033806624f408d8959006a00e42db8f591e91046e019893d006a00e400689410a2616b42a482e5109900de1ac8b690c960fdc8f98b29237608148e582ed0252544c26593c5047e1cdc856869480670b3c4a48037006600d408d914b12520cd46748bab0649) (q (ReplayFast.packedGroup 6 0x29544d084ab13ea553451141238432288c37b8122843300c45108671036e273c0478a0514d623144638b7110e634346f4963d1ffe10ac4fa8031144219c437b890319560864512869914264c240f58af129860a3e2608664843317d484692fd1bae06d40dd854f0ef907ae2b1930903cb3a6c2d341b7811e28140188a2106ae27d40db80fd16da28a40f28dbb13424924a2980df10f2094c26485a702fe0c620f2c671200906de50981b713ea14140f28a2905da1cd403c804b1e623df20f2c6f703ca288c0db812382461cda0f2c08f140a27d428281b706ae00c451089030bea55340258735145219c490b8c130b72289434c877d03ca1bcc0f589a12492037c129831905da2b0c1de41eb8ce206f43ab908d05c22eb45b892fd1cf20e942a741e5806228840db808f140a27d4aa6804b0e6a28a433883570ad21b944d0804d037a1d5c84682d7175a36cc13041b7811e28144fa835716d6336c5098a23015e28a435d8a24815f00c4510954d009617d43389217198229da047c9f5011e147c01882cc811f023c4d08031144227d421d80af0e6a012c0db8a23229651ac7988b5a836f00c45108505120617d4b25869b142646c42b38673125238a46ef81b71f0102be04789a113ea00c451091732426288cb258a12811f023c4e780af14520bb403c80311442240c0f281510e6a012c4fa80cb837a10ec2828dbb177e218442f80cb1a862c54339894c83cb023c4e782ed00f2288c4fa81e500961a6c6488dba83cb023c4fa81e50b5602bc514823319aa1a642828031144210ec51185f5120606f46dd8bbf2362218c065867310e63434680828e83cb288c0f28863202107960188a210bea023c4e782ed00f20d5c48188731c7a38a44fa843b15b632cc6ef8fff03c202f4065845d0ce619d418c854f07120f5c7d540af815e27d2091c01d144902be0188a210dee401a047c0cd0062288491189f480ff24fc6b39152806327d404789cf006205a4026807f15c201fc511808f139e00c40b489a1214626e203fc08f139e00c40b489a1009a192c8f989b9008a08643cc8487094239da018c08f139e02bc091804b0e6a04a44dc80311342428c3a48a22806302bc091804b0e6a023c4e7812913720b8c5148a250a0a07943258a23006201fca89862103c2086c19a823d0f821efc3e38b7114f2369437e832107ea17ca03fc0af0246012c39a808f139e04a44dc8a2503ca192c0188a230dca013c50285050cca1a6480988951c7a086c19a807f0daa04d20f2c1230096023c4e78a25140a04cc50981e30c3610aca898cc502b62104b008a2283c701043428fe50d5637e41768dae8253194426a8357040a2f340ea804d025200dc18c91b906ea187c152844500821a520bbc651003a052c647861a802b141400a408f815e048c025873514520e8419681e51342023c5098567022226e417181e31842231446587db0eb247bc651840d017a01e40d7817683c702bc091804b03ca26840478a130ace04444dc82e3065a1cd451483a1120628146108d9916560b5446288c71192232c0f081e303d602f406780c707960f3471e8de91b4a1d643a38745081a17a40d784d728e619bc373861c82ef159c08892631f920bcc02784472e3a05da047c0af0246012c39a8a290742131446287db12ce078471e808f140a3314215861f0c421944325803107a1023e057812300961cd451484c5119236944638de903ca268467389b913ea0b54809808f1a311316057812300961cd46108a2883cb048c02580af0e6a28a40f282c59b4a37320f2c3a111921bf2089c3cf02250756102865106ae47cc53e412382461c5439b80ae8247048c0ea8651040a3f4451241d582460bb492a81e514262f4446c875900f226e49f889a125d227d40ea8cb683cb048c176807905ea26e44fa8cb7038a07540b4810283ab071434d81e51445048e4e7812305ea26e40ea8b311445075609182f503aa26e44e789f5202622743ac900900f2361457241d5838a1a6c511864b09cd048e0918a230c96075434c81c51d9e1a0416241d58246288c38a8f311426273c0ea84c5095630c41e7832d1a62374c46984550fce2ee4a1844c594aa26820eac7151e6226e438c88d51bd2404c4fa4123939e37dc34d86250e2a3cc45098a551a6226844698ce7183230c409140af83aa012c1e7881f098a288c0578c170d360bd48e3871b1cee2c844e740af83aa012c51484c51446207c4d08337079e1a6c38d88d30fce2a8c4dc91c7015e273a262c81f1342075402584c514aa284a262c64b1836131414e8a249837192c8008a0513ea4df440f89a114524e6c4e78357128626e240fcc1b103e288a60dd78103aa012c60bc62513720cd45fd8b3100f20bb4666481f95ee159c7e0427d866e4fc44bc87fa83ab289460881e71446261c51481d506fa3db435989f5159e09f4397807907820e447d5881e9823192c6088d9c83ab284c4c38a2914460754395872f0d6229c41f280790722438c40fcf4313425e044dc41d583ce288c50985ab03aa1a644fa845f0a0a45a48a482e305c2217c40f8ff51c91075639681d50cc93046671891097f70f640894bf3a58e31824c3cc4d130d2fbe2148ae497b7023404485de97a7355430e4bc19336438c4f94bab8b5616347984b919c5638da5c6cf0f1f323eda5bfce251c6d) (ReplayFast.packedGroup 6 0x103208cc3d100e63cc404883291e9e1a6401885af0b6604643008d0d17ce0a6c17182f907ae0e8c1f8821b1d120f2c11e81f70f5e1a421ebc9f3202639a437e43d180e63cc419480911e9e1f9cbed829a865301cc7988091053616ac39983c105aa3d5419480731e62024414d85ab0e660f04171927512410d4e4c889f286530e44049411980e63cc4048829b05c616ac7ae86710df2231c4658de90eb2331c41286990e660f042f3849881230d4c03981191eba1944194839503ce46ec0488f54865301cc08c8f5d0ca20d4c0f08395050f079c30e411986a60c2403980310bea04647aa867114da0e8446288c70fc621cc6f48b9517c24dbc0f485b30c6a1e4c404411980e600c42d682f900e600c42d785b31e6219c41a983090c021bdc03a88c71bd228d431a87b10f1e232c3ac88c51a1a1f9c08c85f5046616ac1e886990e660f0419483a3050e1b4c2f38408865307cc99e80030652567419043d18c624e1499e4399947a04a21a9c0731e6200741ca40b7818e033c4a3407380e61bdc05b43098692285a14dc349136d09163a08a6080e716ac1ca835300e63674798407386a60e541a4807300f20c2414d800d00960914a5083c907221bbc19590d10226267c8b989b686a70e541a480730dee0d4c7988bc303ae03921a9c349142e23fc039807907220c2414d86f70b560034397803107821d8c9b88cbd118a232c7aa87db0fce1d641968555288a366493580a70aea138c1cc424580ba360c1a9824483af01740eb407386120a6c37b85ab07a200345c2804b0dda5b541ca940305e601b4555852d27da52848cd86f9293e231c0398de90d3232aa1e8c5ab1e621cbc39583e514e21ac41cac34914310d4e1a985ab07290c26337829b0b5619c41a48a19142a0c2430e861b06a60e56798872b30021ac4969435383ae600a1a4c5b70b5a012c0068030861316ac50c83531e621cbc39583e50d6229c214dc5ab05363cc402585b7061219bc3388a192942192c1a986548613012c2db8f310b560c2403c86550c9e26dc4f982e327ed0c2602585b71e621bdc5c28349142e2f0c34d83088693193c176824c8613012c2db865113e63e2c661889b1eaa49dc0b4899e85370a6c03c800d006216b42d589f30a0a32fc184867114323d7460886510dfd0c269dd93708537003401885ad0b561cbc39583e51b1e29c2137c0671e61097e28289f884bb4d6c23b84f10cc908362368e7283df16746bc859504de0c220d0c349034101d603a8a1c834307bc59d41998332068409b408f84ba0a6c12f4031944a023c4dc82e300fe08345148735006228841ca86bb25ba4b3c4e78079071244f21cac08f13720b8c03f820d14521cd401883d10e1a1c3c641868902fa0e544e782ed1dfe01e41ac83c31342429485487ff14261f9ca9791d2872b0834514807f0e6a0f44641815f0e1a19bc502808f13720b8c0188a21120607bc1a083d7073a121c4398be70fb60e5482b8bdf091d121e1068a2900fe1cd41e88c830062288404789b905c61c3433781ef06820f5c1c58079073a057c48187ff112a31dc66388250e8a1a6434f8d0922fe288a1e8c08f13720b8c03f820d14521cd40188a2107120f443378687238a273c0f7834107af46ac3ff88951a7d0f461c4808f13720b8c03f820d14521cd47d28ac502b6288c1e889cf05da22f403c43d18062288403f820d14521cd47d28ac502b6288c2fa8389011e26e40f7834105c62b1c80783c116190bae2ab870c841b023c4dc8031144246dc4e782e30ce2083465489f4841b224c5b88cad0125044e33882e3251101fe04789b9006228840898a29236e273c17689f50a0a023c027804b006228840898a290ce2039c50289b9120601e41068a131e6235a403f86a11a0e34643b6885f19ea188a106c031144219c404789b9124e26846be820c85d31a84348420d808a14144108861091211545b78d188227023c02589b9066a044c01883cf144a0b8c0738a0507a235e434483d727e210144d0838925d20bac138906105d2083415343d7879e023c4dc83350ffe1fec3f38b15184a1c6c5098699171a387c03c43d1811e012c4dc8335079e039c50283d10ffe1fec3f38b15184a1c7450985ab2612388c5c693fd08463fdc03c43d1811e26e451282e301ce28149f8840513420e242b496172df10ef67608fcf18ed039e025851f011e26e41de82ed00f20f44618833501ce2fec2b389f523da14142ac85ab1ef90f4604789b9066a012c1de82ed00f2023c0188a2117f627d421d85231076210458a8a791852237461143bd80960f3c1de808f1372273c1978031144207bc28f8c3114e62d542b39264877b023c4dc89cf065e012c0188a2105d6044c0f7890312922cb42d58f311342159c1a1cdf515c9039e4d0808f137200c451080e713e90b3658a8c150e423a648894219a5be4c220dbc04702471d8431a40afa6122e44711408f811e28140919753134227d410c864f144606dc4e7803114420d0c6dd81bd10c61e5c1668a132a9a02bc02542cd8c9e5d4c2b180b116d22d3a057cdbb10d61d644318d0d006228846eb80af0d3207145148981259e0f0494e4219811e281409189f52ea626840db89cf120640045098a551b76012c43187e70e623b7451183c112222892091c08f140a00c45108123145203f439a8a130096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94498983570de21cd4025884f1e623e041a7425180f20f0c77e8251133e27cc4db8dbb22664fc2128c079078614341a48c07055e094468c91ff240a218c4d2869917c90d060ad8efa865f4a5c7564305932e27244e5849313a10b2616489c913964974b5f89d085930b24166c99b133a268c94296be85930e2c7a382c913e20f0c7d542c98a1a03348cc424182ea070a0f5c9250809069e37a87ce80ff234441b88d31c7a14940b1857880bf04b41ef8690805b00b44ff805f00fe069c2b381eb170a0d0403c41eb80be00b418241a7834e28cc4ff802d141e07ac4e189ab191a276403f856d05920e6c07241eb80be07ac74a802d03d6090402f8b851672256a120c1eb005a039416441eb80fe27fc0168a0f034e28cc02f8567143a52940f58a9f147507ae03f805f0ace52940168a1d034e283c4ff8a331492193c2828fe114522e14ac182cd1b5501fe0f5832f00fe29fc4e1407f80be29240d3802d141e39c41208b851a1601fa120c2410466017c4c5807884830cbc4ec8241072e28a21cdcd6b14810e5e0168b8500f2017c11989ff148235ac1a0ca1d149252944728b988483017c0168240865f017c01680e5060b01fc120c1a7141e39c46858a4883c71a8c10b9080805b078c2b1802d03d7017c4bf41e3805a078a0c7cac91f6d02562fa88f51a3500b6016805f0e6e5d4a016c02d25d2270c51d821b00be29240d38a3313b2362c12089fe805b4ba44ec89c3065e07ac0d38a332a6e017c5248569122e053452082e32a162404572839d073e02543e087fd112623446ba8211042e07b450e802d0c4d02560d38a3300be292448b8bad176620dc48283030daa02f429c842b189640e431d866f12ba07b40c7884d00fe025410cc0a70af107ae2b486ed00be1cda0d3c1a700be3af40d3805f03d628ec39b8fc083d7017c18281a793fe07ac10c864b034e3aac1a08b850732256a1a0c9ff03d6086432581a71d560b2602f8e948433017c5248a3b01ca3c0c7c041a780be069c2b38e40834f27fc4e18505135601140d38de91852511c245845508563cec6c1869927dd069e0f5805f13fe219446a8219170a01e402f8a490db229bca5f8d6b034d08667818d1883d7158c4ff805f14921cdc3768af70ca237144e18cb7202627b44488b151482150c572805d031e204a0f1c05f1d7906566378ba3193105de164842082470cd44418885101a1f243ac88b318ee048a02fc17713fe017c282800d00620bdc0f18a1d0a2606520f1c00d00be078c1a081770c4a27fc4d5850503d6076c5ce86ca83b7158c006866f29a2076c35886b300222b3c5bf93fd261202c44708af105de0bb413c41dba9a219bc0068219051e076a1a0ca0f14be2ff482841eb838a1a64006821915e2530c14781c50d3200340edd2df03d506561cb8bf3143905de51d8a4100be26ac4ff817710ca297a0bbc01d1386011428287c51852122422a92cb0422314a02fc9ff001a00c448b805f1476076c507850d068205dc519905118b62c64592867310c223ca0bbc3410d32290402f8a3b13fe003401881db141e47fc50e85670a1a14140bb81951386013c333866505c60cd410d95130c420784461823d073604d21a0c05f147627fc006803103b6283c8ff8a1d0ace1434282834102ee270c0279013066a086c41f434193fe28cc8288e7118b62c6442086731bd2404c55841db9482017c0ed834107770eec96f8b7f12bd0eee00681eb261201b426094c30cca57543588acf002203fc56a434183b615a402f800d02ee05a40ca89d929d22b94179844721222bc454a41db93fe017c51d800d0062377450e405f93fe1414006803103b612ac02f85691386013c519924913b254dc52086ab25be0d04412866f02b614d400681e5898207921a0c341112a2f9c3ed8c191aea24ac10889ed0c92115411583971d722872115d42d2449076e0ed84571385076e4ff8a0f001a1414119822b0bd216ac1dd90511ce221046f48c29104a404c2408a410cde1a6422a92cb1d1a076c72243bb93fe14140068a0f045617a42d5823303ee2902115c0310a1a218c4328e3d1bd2148c8288825085619bc6c141e382ee270c4ff89ab0e9227fc8518a3a80bf192c115817703c642bc7f8844715a227fc00683971386332c171861d0cde32a402f889a8457078c4ec864b02ee013c2b18a9b20ba1154238922500f20e2c46785db00a65c7411586b71bf1078e3258177138627fc0068031128626ac1ac81330de628749028699038a3cec0fb81e32722296c6c1417782ee0eec09489d8877719441dd8eab135600340188177141e4744592886114bd0eee006803102ee283c28689ff072e115c6d695ac82ef003401883bb143a144c1cb86511e5232bc0bb43bb8ca23ca452f865116da0d5c4ec8f2905ee21ac3ac8c6f02ef27b40bb8a40874b0e9473689ae874b429c4498f8a8747006c2379462872b2f6c399432981ca192c9468b8523762ca431b91b9088a16a41dd411985e6192c85c40738232231444a87ff01220a6c0398f3105c600c42d583490b6616bc6d488ff1eba1be437e83950cf219dc1d281f70a92153c1848623066a1df442193f4823301cc01885ad023107de32586ab15f63cec6fc8ecf26b619949f9822c8233024414d82e306521a6408c8f5507420d0461088c7119637a43ac86d10bce) (ReplayFast.packedGroup 6 0x369422b8e64847318040f581ab031601cc017800d0062340c105c3a1065107ae0d5818b00e600bc00680310a1a1bdc327820b0c020e640f58bdd1842267c46288c91c7a30646d282a91011082e017801d0356062c039800d29ba23246d281dd90b239920c5c1dd035600bc00e818b124653720c5c1dd005e007432781ab001a00c4286851f0dee01348f9928d03162b9435f847108521adc215940d0a4603b4422879d2cf1062e017800d0062062c03c41dd83ba0714105864b0471077601781ab0c4a0034018871503ba192c77e851f0a1a0f7c46288c71192232c71e8de91b4a1d6429183d717d61ddc44793f5037a45720eec02f0d56077435f86412722102211cc1dd005e003411c86ab1c8e07da11cc02f035608e40068031047e41340c58092847f553c4d388e3137d08e601781ab2a5e441c4c1420b9df6537446381fb9bd23e2a0eec1ab0de6327c1ae41bf872a0fc20d5c1ab005e0034018850d037e192c32783410d563a341ef85ab117e23244038da50aee346424689b31c4e32540498b60837f00bc0d5800d037e00743558e8d0c82190c1bd81dd0d7e2b3cb67832683bb0e545ae41bf805e003401886f703ba3aac03981bf073211b411c88611f0d06fe312850d1df653740fd81bf21be232412884db083236943c08d19102d07760e281ab0a3e07741058133152e1e6c210420b805e147c1ca820b1e7637e4665823e83bb00bc28f86b703ba06bc1d28073041617b44308be905da5cf21d2c02f0ace014a0eec02f0d6e1ad4008804f03ba147c1d28567026603fc0988e9d0ea50e9601786b70d6a013c00680310a1a147c37b807304162fa41ac82ef27421154a7c823f29661be418988c5025e286460c8cb08417147c03981c5005e0034018850d0dee3bec0fd826b04160fba0eec1ab005e24446a893cf1a7a3f041d241bf8a3e143437b81fb04d6115432086ab1df6537486f918d118a232426d8e3d1832369449b82a8835700bc0d58725001a00c428686f7037e077475580730c8211540fd839908da08e442492a888db01cc4f991871399115e11c8849222507ee28f86f703f609aa0eec1bf005e06ac392864303ba3912210cefb2b322d82204cafb07e34ccc32141bf805e06ac393800d00621bdc325864f0dce1b94027976b06820f7c46288cb1c7a1d640df80790722328c2f28aa5137506fea8d801107e249c40df805326450fc60ad84a315c90f7e62182ed2dfd0f5e7c5867113ee404c4dd43418c9e192c0e294dd1cd20d021d2cefb01cd06ae0179173035632fc03383d7118e23244658de91b4a1d646ce834107ee1bb4b1785670bca01cc68c43418c960f7a0d5c1ab0b5645cc017800d0062143428f86f7074a0d941f1910700223f04275826b03f60fbc337834087df00bc00680310a1a1be486f88c5117e232420c8e3d100e369429285230af2448c05384b317c50e960d58079296e177c2b3952f1a6e2bdc77d81c507490f7e77d8f8a87af0034a4081f718850f4699585228737341c37e43298a1a1bf446288bf119238f44038da50a4615dc5f581011a32104c7c842a9a2262e245c791d884fb079cc03828684a3143446288bf119238f44038da50a4a15e466f9123014e0342073c75513f500be28f802f04a2039c02e8b8500f20394325804b0dee071413e94b324cd09f628f802f04a2039c02e81c5170a01e4025827d18a2559213ec04b04fa01cc2d5851f005e0944073805d038a039432586f7251a2e1403c832923d636147fd844b189211cc257858d2b9200441548a6f0b7a16ec4688b710df21bf489b829123bd09f628f802f04a2039c02e8b8500962d8c78a405d80ba0392128c04b04a223445b886f90b62143441b8577096a1bf4148857902ca235c6d2802f0c0209f4013841300b6205468c844084fb09444698e3d225104760538163028900be02586f70a3e04741cd80e701ca2e1413e80791cfa232c5b88bd10eb20f440178a151b12268c2b38b55066a0cb44dd8b3913a10f465c28e7d00f2039402586f713e636244cd856716aa0cd419689b316722722017c04b0736039c13e88c91b4a22fc3f788c51c7a147c5c28e7d00f2047421d847d10e200bc291852b0a220e441b6836b02c60adc0a3c1470f421a421cdc251023b23445b8827d023a00c213ec51f170a310a08ec04b11a22dc446b8da50b620472128d10f009507ae4cb89cd0472212466c405d970a017457695131b05062e1b2851f0786062c77e825103d6505c824802d1a06040c18289b304fa27e47d98d8523d6519c7fd4305838a36ec4328de91cfd07ae1b2899503d600b41a596e883d7040c4d3418b87860d9428f850d009a03bc32884d511ce266c0ea85051e8e265c1c59199019e0c1417a802d1e0e446485392791c7a062c2d787fd271607aa182c3c306ca15b49c18349223232bc7be9207009503be1e1851f009a0cdca0b802d01de0abc82484d505ea07544e640ef866e147c1e19417005a06f48248305018227dc07789f902a21cd402590711b6903be47b81bd066e0f0c28685f51072202c95187e50ffa218459a822304420c8c203877717d603bc1c6838f0e8d030619b851f0786505c016850d1b763eac431885f1b4a0e341c78e3d162a148c2928ae9154a443c1f7842d086e030439a855302a21bd451685fd10150e5e17685730ada)) (q (ReplayFast.packedGroup 6 0x21743b38609008e0b6420282bd1bb1139e0188a27068a1b7c45b8da5055b06ec76641898062289c1a286df115e2ecc4818cfd0a0a1b7c45c8759116e369445a8ab71bd2157c2a78887031219fc156912d1a51136e0189245144d048619c80f10241135e28286db237a22dc1ff8da683ff1a040f781ff2d3e112463944d589e657342f141b189f61a743654117836203c408b44c58bee24ba25acbf101a912861d0951d1035126603584490a764ea405a449596fa2b72249d1530c461db2247c5230a5602f4bf79028890f00c419c8a2688e703dc3b5446d879a1a4222bc73b122110869d8832088334ec41124409934206f408b80f10e8a17ca0c8c3c303210ade01889f50ca63a3c6044191871600c4513834507e222e43ac8407115e2ecc180816724d631b43f8836b160e43720a3c38b0ffe1ff43ed87f106020dac86e82b70322029c0b1814687e300c461d8a2687df17f437a43df915a305445a8de9176a4dbc72a91be87af00bc01643d1918a22fc3f38b150e3a3bb21d5d66d15c90e9619e85310c410e66399866706fe199c332975503be238422387df0ac10e564548afe862b2db42b180b10a720c5430f4367a7e20d9c7f4437b8a6e14d406e844916250d063d0811c86531f443c9432791721d644568a79079a114420341898d8a1df42028189081909f60b480e513f2288c2d882ed13ce09ae2828f7c84bb0ce44578bb3060222e43ac88ad14f249acb778eef0aa602943c24237802a00345118a09046e0c246454237941200bc51d8735002a484c2b38657240d082e3598ace802b0034511890b002a282494a802f14761cd44c381c504162694bc089bd13f20b8c8099205112a226c50b8e3d17ce1f6c6d28d370a4a148c3bb8beb13a6031c0678437085a0cb43ca894f0d22046c11e420b805e003451d8735130e071410582f513f226f46f58dba841706f4006802f14761cd44c3830922f617b461b83c110d6274c3ac91c727e226f200ac20b134a005439a92d9189a07144fc8dbb10c621943f38de9202626f417a899284170034511871502d2339c4e989bd041628ec61082d513f2231c46485051bd236942f4901317d616cc15e888e8417339c4de816913a61cd496c8c4d13ce07141c591c10a11005651d80151b7627e200ac86310c221945f38e2916e237a461089d3146e079c1ba89f9002a26f20fbc5031b7107ae45b8da5115a2c5454941ab964a1b5450585230a4a105421b80b70bfa28da0c5c8d1183d052e2248447001a052c12e803c826b294c5724129879e206a060d6ad046d024e02a866507560982024c9cd142a46dc4db402f8252012417c818b005e0034018850d0126347c09a978303d628b4483968300f2310c0608391118a22fc71e88090fde14942fd85fd06da050c09f80d10e7e1e1a09ac9f703ee27e2049c129005e04d410585ab0092062c28f826b0cae04cc77e81ab1096024a135c1e705da09f48dc826b0ac215642b386e51bce131a135c8e10846258209ac1290092062c017800d006214340e289fb1e9628dcbc18a2f1a3e013c4df821b2026428c19a8895134e38f42b3813484a3009c0118528847f1254721420b80920bb410541f78bea07da105c04905f200bc0068031041617a45f58503047e143445f88070aee231471e8523082601c43c48250847f2e0c03c420b8a1a218c4308e3d16e220dc29186f92902310c2bb842b0cde12344b041298dee00bc00680310316012403981eb00f2147c10581290ec634e44fc83910735082e286851f0dee322c69c826a83d70bb4024c18b0092274c10581eb005e0034018850d047e159c08889af19da086c17189c913aa079c1938c270c410c9e28f842b2a26148c33288410d3237a488a423f8092082c0c5802f001a00c428689d503ce43f468188630ca238f41e84049864e082c0f5802f001a00c4194810b0ace0444196853d184214344628be70fb61f9c40495f50bf617f41d08b2b018e1cf43af823f073626cc0248cea86530c9c105802f001a00c428686d91e8e426461088c51c7a1f6c404832923a2148cb208a9900fa17ec328899b086e253c4ca4329831600bc00680311c7a1f6c8e8807d03c20a1c4d34327841607ac0c5802f001a00c438a8c2107420cb49cd88c71192232c4d28de91b4a1d642b38111137a581416a81b5079614245f5888e841700bc0068031031607ac29e820b064e0ca4bc189f8865300bc0068031031607ac29e820b064e17d4017800d03ee00c2193c50d145a241cb7f832d16564e6c46288bf1196031c3f38809100e1d642fd85fd0e7a1bd43c687a3047e15e41938451079a50d2193c0fb2366047211fc78d0b5e16cc11cc69101f6464a105c18b005e0034018979913a207de28697de83d7062c017800d0062143437b807303d607dc10589d3234e2742105c50d1842231445f88c91c7a30644038da5179615dc68c880922262a644b182a883ef01d44be91f883d711b43008073005e0034018820b031600bc006803113a607768ff89c8837f2aec50a41ab93365e0c4d1418b837e06ac28f818b00e600bc00680310a1a1bdc30a826b2f0629944d141bf83d6062c017800d0c9607743558c1103ee1c9c0df41dd805e192c11c81eb0356062c039800d0062143411f842b0a462c9443081dc847f1bdc30f94b303fe1be49d088c908aa) (q (ReplayFast.packedGroup 6 0x28142b2822a8203045c07ac031144e0ce40188a27015a0f2436f88af115a22dc45c81eb162a29e46d2875914de3c3c5e8810101e9054e1e4877907fe153c140836a82030f2448181bd187e102c2f9838d071e0ac42a484ff13e903d657a82e500061d0a056c0ad02010366b8e8c40815b03d44e780ad144203644f18153238a12bc1c48031144e240c19c8a4f03230f0c45788ad11721fc453c875919320dac1b68407080a0a040558952831346e418791e082a728ac8dc81c7134206444dc82050312054c5bd8722831326840de8031144e0f0c19c8903149e22b445b88b914f236943ac8c9908164fd420380ed1cee03c4170838f0e8a06242f841c7846a071c4dc820524122dec3888621088a168a0e3c031144e28141e18339081e240c17186dd216622bc45a88ad1172288c5928de9185229e460a87591c9625ec63b802b0422085c109838d0e8a376434c942d0c9227d45098c3108aa451c16041918062289c1e18ba4815b00c451380ad1342335c16288b6831316ac86941558daa181c61a40ad81ea273c08b81550062289c05686db11721d644568a79115e1fc45d6833907863264203840506da0dac21081bb01560a040c2416ba4662f6c1f340ad8ce600c451380ad140a1b6c457816b0daa48b20b5c0ad140a05540188a270db622dc6d288b90eb2121c0b581890a1e142c28888ad14f2042c0188a2712060c9c33a85530f1e1bd407d8325038e2afc4fa4189837649fa0b5c0311f5a289a0aac031144e0ce40568a050062289c36f88af164a2eb40b581551eb61b544fa8673150905ae4578b25140a05ac80e4155815a28140188a270dbe22bc07a810b1206406c5928bad0a4614ac36a851101a21e1c2d0828d05221842056c0ad020328a40188a270db622bc5b880d91706278a06cc0f502a902b60188a27145603d44e780ad0bea03645118a250d760bb419c8a4f2372278c45683c314f20c841918211285a4b2c73b84270846037c52b815a815b00c451383390062289c07a89cf12060404056811785da278a056c6dd115e20e445c8759116e36944568a790fe22eb41e18e4b193202b408b860f082a0624364840a831319cc33a81bb12a625741b881cd0d9d045e36e88ad14f232640568e4b11721d6445b8da50a3e071c8dc840f0d9e06244ae811703764fd20c4c0090a39045e0568515127a03e42a0873d12ba1a4427e8eda820300c451380f5139e1b74457883911721d6445b8da5115a29e45d6851f120632d4305841505da278c1e18c9924d2108405686cf00121eb4407851d03e61504a2e8101087d03d65158031144e240c1a284db145203d4511818905b21b7450288ad022e10243ea41178062289c1a286dd115e2ecc91c88b71b4a2ea44568a79116a37a43008a2b144606444f180d9144a387c5728d79062248fc08b8423290a27d4965864106fe46f410882b707f64bb208bca250062289c1a289030a7651bc05e8389073e5be406e89a1037a045c3a291bf0be2139444744098062289c0c889e312060b6450286d5062228940188a27068a1b744578bad0c1610ac45a8de9115a29e491f8bb3247222dc6d28ba90322278c48186ab1c3e35e429d946f017a0e241cf96f901ba1022188c66f144a1aac70f866706f20c4216cc3450dbe22bc5d9902f2472139c59382d90e9e2572273c3450dbe22bc5d9902f175a48e459382d90daa14444a5860a85b32c9c019418989b628a40c48a210d02289213bc711071251ba0c4ca2b05f206444f184db145203d45118a21144a1aac0ad90610cce09dca3184e926b64b4c4408ece81eb00c4513819113c60d14515890303121b7445788b5115a22e45d98de914f21d6451a82d907820f8c1f2898d17fe13446de92ed24d603b411080f509c220e42c28a13287a2b92270c5fb0c521b3c36585030a9103d636e88ad015a03d43ea87450c5246fa16cca2b0062289c0c889e309b628a45128189068a1b7445a8de9146a22dc6d28ab7115e2eb448184e705e614a416c839d073e138434086870d1228842fa860b11f210ac41c84150aaa145c28880a3142628141068aaf0a622ffc29d82750d720e1a2aac5f50c1a07a4305896d12321b3c00486910a3a15242dc810085b314a40188a27068a1b744578bb3175a430c2aa8557140a031c48c8a210d020b622abc031144e06444f183450a62436ca378a2108563ffa298d2dd0e0614c22aac031144e06444f1834502be40bc53a8a050a871c44298c66704e235e2294c031144e06444f183450dba22d46f48a35156e240c34c895f0d961b3457281830a0613f4492840f0d220e7c86180c31d121cf2273ca2b0062289c0c889e309b628a45128189068a1b7445a8de9146a2adc4578bb3175a240c1c493e3095e139c34c895f198e32ac36586cd030613f417089250d221ebc4088b4b1d1207d481785f50c16105421f44e78322278c1d8819113c60de4545418989b606244fa42d985b2199a270c3890322278c388866704e235e450282d98062289c0c889e304ea0d1436e88ad14f2240c39985ab159e24343d38a12831300c4513834512061b7c45a88ad116e37a46148a791b4a06241ce85050be60fd41ff911511e64bb425d82a2831300c451383450dbe22e43ac88b71b4a22d46148de909ce062427f84bb274636e42f4848b090206d422f84e10b9a) (ReplayFast.packedGroup 6 0x9d433181350856111c084814f805a01cc34c804b0bba06b401d86ad0e3210045e183b914d104d60b0805501662fbc278847b00221aac1f840ff82c2015457280ff084a198c38f853a81ff01a40b0805515ca0bb4059866b2baa0f441bc803101fe15a40268135090e056c4af86b1005a11ec0398faf085222ac2968181033e1cbc17386e90dca09840a741358166058402a80ff0ad20bc433583d106f2575434c804b0bba3cc409a8181027306bc5e441358a5a05e45f781ad09e200ea07fc16100aa2b9433583d12baa01a417680b30d323a6c29b8135085635e40bc802d00e603fc084804b0bba06b401d86ad0e3223945344109805a00c434c813881ff0bb401680310166015434c80ed0212041404580ff0273056cb7f88c510e65bfc46388c91bd2369408f91750ce23ffc12f411f942a41fc4fb40ff8d3203fc3798139009e193ca5140ff80960d6c433824c8167015408f80b315ca158c74d806b088e1094211889f2baa15742ac92ef021e03fc27985e281672b94179811f070201bc22280b300aa110c24e82ed17de0834aea9387275211c400880ff15aa082c26a40b381661274a884381823e158c1c08535075f2b942128da0870305842b1811f002e0ebc138806d15ca2a0c2d3401784e20e1c5728da11506109c00b411f8ac601540b082570cbe1974a0282ed15ca0e1c049806f14ea46d4016811f07022fbc29c8471017a43ac1dd8b2b256d0e062b184230ab2160c578411f8ac614d4711842321d615742ac811f04165362049c0690e3e1fe202ac38104e22b9402a85630126095c0378e9b088e108c44f80dd1f7635e496f4257899a229a049c66514b6127474d806e80ab0e041c2837915ca0bb40b082f307a209d413880930cca296c54a849d084e128c02a806f00763a6c2b482f10a8600b403982570bba06b40bc81750a75095e018802d009a1cb437486e505ce0984320814f8092340c28986d714b1024e1c0838515ca05841e8827504ae00ec0498423029e26042988a750bba14ec1f3817505e206b20a7cae50126108c1c0827504ae00ec1c282ed02c20bcc1e88271081214ec29a856908f60bc49d48241035a01ac2ee872d003a053c34b440995ca024c211838104ea095c01d838505da058417983d104e21334147806f0ad205e423d82f1035a1774396801d2986053e372814e81270e043308ae51f5e10a404992de87e317740d6409395ca0e043308faf04e210a4221806f085609d412b803b0cde0e14176816105e60f444c092dd0a622eac02585dd07ce0bc402681ad02ea14dc37486e50126536c4b98c1f11a621cc60c860b1ffe1b54b0543e78ad22fc212bc2570cde2b941c0827102c20f9c21184ef0a761ccc6bc804b005a01cc96143e787021984572816107a23ebc214844307ce1bdc96f43e7805a26042ee951684af0e04330838515ca0bb40b082f307a200c413a8271017a0fc44c092dd0a621a0453a868705ce2eac2ee804b00aa0374a8b8455084611bc02685352e0a307c37488d304ae306475d83e687e30e04330866f15ca0bb40b083d1005a312c78c8bef0e6611bc02581e70b8233cc95b43e7939a285c50a89b712fa2b8a147c5351de2133414743e58a265f242a543d184ea09c409293d700220e148fe438187023e34572438187a20e040b082ed15ca19b421285350ad24ea48758cdc87a3058438f83e50cce29d42d3438187a20e041f2c4cd098219a21c0c16107a21c7c1c043d18a76323ca42438195ca4f0462585a70a7505861c0816086e7272480989ae82c30fc4572837f02c20fac204866d084e128c9fe83e30bc50586572837f06e60bb41f8803107820d941e892dd090e3cc4025948d0e3a234446a88d9106e37a43ac83e502c21c0c6bc94cd0cce19ac90080110d321b0424684270306360c2bb857b0a26146c4c488ff142a0cb4526898d04220514322879f0c9e25747c54161890e012c38e88d71b4a234441b88d30fb60d94b7c8181093602f47a38d2306020c0c14683e70cda1a640b08e6487cf12341f3857687cb0674849856903810f461bf83f1006200b41e8866d0cd61a64204866f07ca43bc02543d195ca0dfc17683f100620f0424e842509460f8c778804b005a0d942b480731e8e1c741e888d70df2369433786671a461a647328b8702c10f8e1f283e30075121e39a92dc888b158c837440992be49621f8c125001a496497f93d72d762b921dfc17f077d05862d8851310aa235c41a85770af23694469879710ce1dfc2f685e902c23e24258879f0a910f9e2898e6487a7404c4fd4311805a00bc505430f942a280c30b89f2860f4f8c5478ac50cc90b9661895e885b30504404952c858b06d41e98406856f008c0128306856314d45fc853a83f707ec46a4235924a0cb420693f5073a25d2115c07913d5084e0258a4683e712d429b41eb83c231ca0e3c3452471045e1cf830082034bb407ac211259502b63118fb0806302b408089cf07e222b458a8871015a00c434d8a22806302b41e78031144e02b408089cf07e222b458a8af511721d641a2898d1d8222dc6d28a79115e2ecc481923524d6188c2a480f5134206f483d89f481eb02b40188a270202273c1f888ad14f2362c10888b90eb20d144578bb324d62c5491a8bd114261c6c34c8af5131a3b0407a89e31206042c3a180030e96)))) (q (q (ReplayFast.packedGroup 6 0x4261968117021231c40de850309fa08d2084c10901a5045e0dd81630bde10342bc84fd0d8e1b5428c84030c6104263c08beb0c4503264e5832d114626347498eef01a602ce9b480fa814f11441e692788127078400e86ab2cfe417c503407f804a00b4017802911f62e140188365186201cc50182ed139630841d0832d1656231445f8d990fce2024403924f039615e42bb80a7131e047202ad07f13e100ee012802d005e00a45c2804b252e307c4688b7118420bb44e5402580520094049804b05e600ec02a80b301921c441448c1f11a62b94084906100fd04265c282ed0fce012c1b286d9199a03fe018808b0a1a4d0c94a40c980762b949f1849d1b2502ce02a8029004a024c025803b05da178438682890712307c5c283650db223643ac8031079e33b420282e3135e4a1c04540938e6a3424059820b0e5d015636c85ab01260154109409380522e142d8803080ff08b423881ed0dca4e82012c09300520bb401282890bc21cd40258c1f170a30c401883650db2235c6d2808b20590096049803b05da00a45c2802500fe1cd40248fc502b501fe03f809300522e14618803106ca1b64025808b865a307c6528ef51a2a234c468823b039e1f6c41b85790aee02ac0c6841f0dea1e8c08e8117028901fe0498029170a30c401d82ed00620d944e589cd135e022c39a804b1b0248ec0428aeb1a16234446b807f01ee104441b8da51a41022e1768029170a00c4386830715fa2722012c09300522e1401d82ed006200944e581dd1399009604587350e1a3e941c484af0049024e0148b850b563cc402accd50e6a02cc39740259862022c39a8987004a281c02a89b4811718942a240258c4a30c401889870a8a00944838a1513765394196821b20e622ec06383c1079a0f2c69e882308ca1dac0918214804b17d4012832d00aa26dc728907300b21f943fe88491126243492785bf0c4624944ae8d3e80ab17d495c4025804e0094b6f40499412285c4e98237154100ee53a803b0bc205cc3408a8f00aa197c1c382d30166024c064808b09e613c402440c98cba2b9401481250d81024e0148b850062015453a803b0bc205cc547865f070e02cc02583c10cba2b943408f3101260c3c22a808481671ac41f14055807600a41768b8500aa02cc2a2872d19aa0dfc6c683e28167015457282f3151e00a401d85e1051229d40b980b30d020bb45c28649084e19b413a837f1302032202acae505e62a3c014803b0bc20a2453a8173016650b402a40b382ee39141c34055805200ec2f082890d020bb464486570dda159c1ae403b85e61a041768029170a1cd4572805500760234064886d041901565728029170a00c439a804b14ea057c3408a8f0cde0bb434c865d0cbe015458480b3024a573408480490b8e115438c88d311a2235446c8d0d106e37a43ac80ff21f6281a092c471012502ce0148b850e6a2b9432e86990062012c3408f3110e2234c60c809308aa3aec187409390da10a202ac08b09e613c43568054807729d40af86810cde0bcc014809304ea00ec0c18ae50e6a0bb45c280c9021211c405941098062012c2d88c1f11a6234446a88d910e61f9c41b8de90eb203fc47d89cb140e2824196890d2c7a1a6c3a286ca81ff1f6c43980310a1a2024bcc8c8b006217f460083cf194a0cb468a857924d602ac27040c9809600c479885450166115467f830e812700a45c280310e6a012c54782f305da3bdc584866d091a109c0498387027654646188f310afe20dc0c54093970a024c0448de50a8a02cea7a864081270b6c32480558a8a01262ac85610ace131a014cae5005205841c280490cd6109402a871f21cd01560148385009219ac212849d091a09ec176813b056200c405980550d32169c243804b1e6215ec987871880930584014838500921c7c53a84cd0cde02cc02a8699005a01cc2d38d53019101261768029009214ec29a816f17f10126337802905da0bcc2218447084658e40498a7500de0a7c0248537017a03fc1768029027602cc01680730e6e003401886f9117e201c2bc8b2b131103fe17693a9005a02cc02a869902c21bb47d486570d5a1abc01d812500e603fa024c2ed005a00a417980b300aa1a640b0856900e6012407f812522f22aaa07fc02d02b2069437c872f117e2de40254049809a00b437486e504c2340ca6d804925161be45b089bd069a2312049c0550cba19bc014838501661a640b091cf012605242b4895f00963cc438c88d51bd232ac1a7402980aa058457282ed01fe197c1c382a500522a3c0848443088e1a5a084c53b0a6a05ec5fc40ff82c22b9417980ff026a053c29c853b021215a409c410982124b720a7c443075e01ba09cc27b005a02cc03982f105da015434c81610a5a169c5788a95093a57545f784f108f61aac0258139029d059629b85390886169a09ac2f302c20154572827b006203fc176840f01661a6405e93a90ad204d4016807302ea05e4138866300de12bc2218bef152a11540b286ab1656274423c89d282cb115434c804b0a2600b436c871911a623446a98bc51832202441b8291297a15442bc85f9047603dc0b2894682f30e1c3358ad7084a14d20bac0b305da27340b08569026a2cac0164135a5ba2fc4084c7071d0e35e207fc16100aa2b9417680b301fe05ec0be80dd02ea0e1c1d5871105e2) (ReplayFast.packedGroup 6 0xb439a92cf01630e247d540af80e619c4075407f801a00942b1807f01fa04640578af10246047ca61817d0a66169c05884c105de09e2091c5630ca2052c18a411981fa339c1dd40a780ce286405389fa81ff158c5b5900124260d5c07f865116d202c2053c0a701fa26fa07fc5630a6e4c2415c80ae814f00b40e289bf014e009403c83c3005a158ca688d1f19ce02c44ea90b11c6d029e012807922ae4dc204ac0250e6a0e52033c233004a01e4033807f1e861d8c1c48735259d01fe012856300fe079c0a58e9b0a7218840ec8fc7111901fe2b18657240e2db41dd8ba7023d019e11981c5004a01e4bd7940113f5009603f8601004a03fc6cb8031038a029c0338d87012a286455e89fa81ff00940e280a700ce01fc6c38601012a03fca68808700622864289813481ff00940e280a7004a01fc41889be814f019c0128a3680ff019c36c80a7042602fc04a802514321b640538213001a00c403f80ff005a02540398d25004a27ea07fc0250e6a4b64517407f8db2029c109800d012a019c01280bf00fe00bc01682ed22fa0f0407f9495120e28544e88f5d065a1faa07fc02f005a0bb4006802500ce1cd40e280310596049401289be817f005451640a7812a009450c80bf005a029c04a8025010e1c54798803106ca1b6409840a785da029a05fc0ff11a22dc405f8c21014d02fe08c8095004a286452a80be81ff02540398c1e817f28bc0b489a6812b02fc01281c502460bb403380ff0ac628dc4df809513a902fe05f8025145d04d668b89be824703fc07e802d017e009477d86f9118e37a405f80ff01fa009401681c51df6594a07fc07f170a00c40338025017e52542868a2f10162cd455289fa817f048c07f80bf170a00c40338025038a0bb431f8125137d048e05f802505ea0c4207fc2ed0ace044405f812300ce00940e28b8500620d9436c812513a6142411b889500961f9c2d880fe824b49b450583d3112a224c71e87db1a1a094468d89fb13aa25ac0d54123804a04444df4119805e01fa05fc0250ac62b9400d844721223a6c29c80bd023205a46738ff3009e048c05f808725b22dec39a86e70c42012c092819907d60952092c067004a333400d8159222e095407683c11642564a091c06d04ae2d1a05fcce702d200b42d3800d017e012a08cc56315ca111c29c8e9b05da4ea205fc06716563332053c02513a9019e053866f017e019c6478d82820f2a6c1f5970081cf2f4c8578ad1045902fe07380a70cde0bb401283650db23bec01680870e1a27540188735009616c405f8131143102fe0338025014e3bec01680e70cde1c442ce859f0e1a02fc2b182f3020e14e408c86e716d2013c60241198ac614e422684232741041e033856301ce029c33787110b3a00940438533244a11c4a15855881cf029c3378067004a039c77d802d27c6167438581190dca041c98484432449041e05f8119009e009405380e71df600b4337806727c6167438586e70dca1cd402581c5010e00c417685b10e32234c3ed89d507620e240838c05017a33b41804119804a029c0738efb005a19bc03393e30b3a1c2c39a804b038a021c01880bf05da16c438c88d90eb2234c3ed89d50712046408392e106560f3c2c041198ac6318a073c0a70cde0bb405f80670c96360c30e8449088e091c150820927c62f4c1df8e22814f029c03382ed017e0462053c025038a048c0928087026a1cd405380e6826b00940928087024607140258f311b621c62098c5130115049601682ed004a071405f8d7d1126589c94589be8247048c0188025010e0bb401681c52ca6224c5b896fe824700940e28123099e00b486086f88247012c01281c5017e16c40fd8718821326546db89b6817f0bb405f40eb9afa218408b40bf80ce03ac05f802d0956009417981091df61be44648da521fa4b9c08fc563088a2d4c29c41178bd217b42828c3881d7009408b80e300ce12ac05f8025005a3bec37c88c91b4a231403980311cca306407541178c9e089c084c0bf0c9e019c25580251bfe360c48484cd093102fe03384ab01fa02fc083c735009600940e2808710e2234c60c8031143203ae6db89a6817f0094043803100ce03f42558f47014e286428980bf1392255c4cb40bf80ce12ac36c9099004a021c01882330c4a269c0798db707ca21443ce87ed15ca464c192840f039e08943db80bf0e79029e2d5826e80cf01fc017802d014e133c39a80670b5603ac8b982ed170a0094018850d10b232e2075c0a700fe00bc016873500ce16ac26782f3155200941768b85006208b404982eb076247c4075804f13f6041c05e8109026204bc3758a19022e11549d04117951a444c21d8c1910c6047a084c5ab0a1a03b429f81a9282254f41f289cd142a17ac4db41078a1a1a9a075d1f106ba041c07582c30de1029e03f804b004a0bb45c280310a1a0d9436c85b101162752049cfc106ba4df203fc025141500eeacc802c804b0bb4012402988661a42012c029004a00b4017803b00fe14f447d8b8500620d944e58c2107420cb459588c5118e22fc46488cb1b321f9c6868de9100e36943ac80931412243405380c9078204242d585af0e6618d434886990f621e8408e811702463a241944123901215f40e5841f0de9045e3f3832d0006146c0528809064a17d410d938503e90426084851b0431)) (q (ReplayFast.packedGroup 6 0x4d60bb942d2371049e079800f006e20f432781c5020604e4093873501e6003c01b883d038a040c09c864f026a00c40128079009616c47bd8116806f003c079803705ea192c64f412b806216c401280790e32235c6d28b23025504e62b182ef023e2e6c2388082826b35ac0434037801e03cc0128079006e04d469b914b0e6a012c53788d311a2235446b8e3d106e37a46d28f8b026e35ac018813913e232dc4da41398b62143468c91831eea094487989f7028621344ae4137810e27ec7108030826b04dc09a89fb060a269a09ac0f3026e021c018802500f204d40a84137801e01340128079026e0d5c327801d1856012ca0991b914de084423888d311ae1f9c6d292db01da15842d58116826f003c0798037004a01e46b58031024e04d639a804b0b62045c42f8b1518ad049e0078d6b006254bc025846b0b62524a084c55906de157201bc00f01e603f42b18b93006e05245cd863d193d00de07980370e6a012c00780fd1726021c01885b11c0e27ec28286d12112539201bc00f17262dac186811e801f03cc36c803704261cd40128125001e286201bc02500f2003c1e480f3006e26dc47f833503c6049c4cf8359172627cc5018cb70d32071435084dd142a10ec685803116be471408487ff112a25ec1c68626821310ec0844127804a01e419a83c903c60b8c1de93f1241e1ffc3fe87fb17ce1f9c3f88b151f6e2bd434887a10f9a00d44f990a1172d038e19b81bd27ea299c61f4037801e038c50180f302a21cd40259313004a01e44f9856d0a0a00dc50a8a1908763df4615864f044e054439a804b06ae009403c85ab1e6646e409c936b14de1c1c469810990e638f424740e381e6054439a804b001e2e4c51e81090b563ccc071859526d646e2084c02500f23dec73240f3801e009403c802d005e03cc501807317260e444cf8e6510c221ac5b88759195a3fa450a8a3d136d03ce079864f009e192c016802f004a04249248a070ce2068a084c0f30c9e0212079c02d005e009403c813301e60d5c5b6899d0786343ca0b40f3826602160168efd004a01e447e834b17050156016802f004a01e41e182aa801f009403c810901e600c4007802d005e2e0c4648da500a9003e29e8109010a049c325856d0de6481c00741278a7a0424042802500f203cc01883490ada4c4ca49811710c621844358e3d183220dc3ac946b23062aec42d843b06ce26ca042c53d010a3f048b9810901e600c41a4802500f21b6409385ed10be2c544028135024a084a093c53d010a3f048b9810901e600c40128079035e04d40938125162104d60e28a0b13f614149028fe11375049e04283f922e6042429e835901e600c41a4802500f204940258f7d1e1e2bac63c88d301da38f4b6e82c2810b042429e835901e630c40188349004a01e436c8735009639f47878f75010a2bac46988d111ae107422a80ed047603dc07c87e70fe236942f681af026a19141088081024e333c26883fd25d6398c1b581d10dea21a41328634824f03cc0188735009614f40128e7d15d603b41a480791e1e235c6d285ed035e021422a83e90bba0bbc09341358c9e3202093c359004a46e409a93130c9e30ac32288b1024e04bc0d6824900320ed418c412781b6049c00c81ac826b0d6402793a10dca480c09b40f382120034079804b004a01e41a4853d1e1e23445b88135005a1cdc01786f91f8233ba09ac349001a012c01280791e1e235c6d288d3183238f408480f3010e4d8429e82ef2372052c0a78c2b026a2a443838fd92dba0d520a7d3a108aa444c7ec414b810e129ca7188df083618e458b88db152103ce006804b0692009403c8f0f11ae369446887f111a630643f38e3d0a7a0424006804b0ae60d2401280792e7600bc5c4850b208e33649759123005a3dd407b84c5010e268c3258330801f012c1a4853d004a01e436c832b06ae0d6473e8f0f031e234c46b88d9047623a407980f91c7a1f9c60c8da50eb2142c8898995001e3dd497593dd12f610741c682c082130424006804b004a2e4c1a4853d00f23c3c46b8da51a320d3a084c025172614f403c80310296053c51e864b053a00b45e0907f10c621ac60c8759194604220a7c14b0062144c0128b93069214f403c814f0d761cd40258b9911a6234446a88d7183220dc6f48da5037e36dc87988e7069e3fd492688ed0a99053e0a5802500f22e4c016814f003a3bf4621834b11f9053e016802506921af4025414b97263c940188349253230644318c7a8293158c0f691b8828b03f42b194d88273009434c8c8701823c6a09ac02516ed04c601289c6824b54bc95a41238e6a261a05fd3a5017d046601292ae81d71a6c65b40a793f226f401280790db20f0c0538213002a195c51680eb0ffe1ff440087db16e237a4a4d8cad0a1204cc0168699134a130c66a40eb85c6009403c8fbf214a274c09989a4814f26f419a802500f20f0c17180a7201242944e989a504fa02be32b8132814f1fec5568b1501ca443c0184075805e009481d807880cf009403c92e51f6e292caf5403b80ce029c03f89b7001a009401d81e70ca20a1c30d980125a613ac1b4403b814e01fc4f98067136e23fc0128079001a00c44be8a15015e5d4c39a802d00ea19c48d288c718d200ec21c8de9028204fc34e8925195102be50a802500f20f0c4f9899f015e) (q (ReplayFast.packedGroup 6 0x22fc01180bd0fb61fbc2228539023e302c22684ab0286103c4988a2c826708cc053832d004a01e41c583c30db23efc3ff87fd0ff61f6c3f390a7162a24ac0168b8d15ce04c610992c1038904ae2fa838b078636f40ca87e503762ecc41c8ffd0a3624c2071c00d020600b40078735023219bc676802500f208dc07189af2f3249745b940e387163d0c47589b513764a1c2fa915901c620e495184350fe622543f2887d11f221fa081c02500f20f0c007802f13960b544da40ef801e274c012807929621ff4853802d01fa029a075d7e31405036e00789cd1eaa0034692803080cf009403c975309560c244fc850500ce02fe7be804a80cf009403c8735223200b2020c00f021900a6098800f801e019c07280290082009403c80bf02660fdc23f802f005a1cd40258f310fb902fe0338029062200a44fd800f017e195c03380e50062010407580db1a6e1cd48ea804a81d70104007823704fa012a06dc067001e039423f803100522d4205fc651017e00a4033800f01ca00c405781c5004a01e406d804b0b62315c46b8da5026d036e007806701ca00c402080290e6a08dc69b8b5108fd02fe01489fa815f071401694d1005e56644f8406780820d6492492e10ad2037c528804f04a6036c18c91b915860592020c029001e009403c804106ae019c0e280bf015e03ac07e802d03b643049b840eb8052282c0208029017e365c00780eb0b560d5c03380af005e00b439a8cd5279e0bacbc682d3199103ae01480bf0082365c505803113f634644318e3d0c8d02be0a280ae817f010402682ef03a9021604882df1e65019e0208029001e019c01680950109019e0078041009a2b84014802500f200bc0398efb00ce02fc501803b2486012a05fc02500f2003c0338029008201345708efb178201cca4a845f0dee0f0c1c890e319c242ec289807f801a00c2033c9a521c6285a020c041005a00bc014802500f20714505806700961cdc05f807f16d60cac73e9081155a086c6c4899480ff0104033800f00fe00b205fc029001e28da033c00f00ce029c18480be80cf0104016800f005e00a4505802d001a00c40128079007614f41a48d2517810106014800f1dfa010404a80a7004a01e40e283c300ce25e444883d280cf265418289b2808300a404381c50256012a01bc50d004a01e4071885710c615dc2bc85e90bda2fac2588141218a17d43d58f85156e10d42b5882c805300a401b804d0082003c072805502062b8464287351e62019a014c00f006e0104072803101de00a402a80eb072d03be16689a481d7009403c83c30a1a03bc05380e30ffe218c9f88dbb1365038e3f388090bea1692014c041006e003c0728055004a01e401886d9141223ec4ce89f118f20f0c68781bd065e084c39a8fab1b76261c1c4838d071e218c432885f140e261438688730fce37a43ea866f19320c84486851b03624ec430580f1005101560168055005e343a06bc5b1009502be0728031009616c401294f30272235a03fc07300cd010601b800f008201fc07e81030cae047c1868b6c80ff010435d8735006e01fc042c025009601340078ae11cfa0d3ca6788d311aa235c46c87e71bd236943ac89930d3602141a68e64810b009403c83490b7616f4a5088ff133e3ce4071407f804a01e402086bb0e6a012c01b800f00ce0d3c14d80eb061101060428041006e01fc057802d001a00c4039800f004a01e405f8bc11a4a00ea05fc9bd13f202fc4d240af805a01cc01291c7029101fe0428041006e003c025807f238e0f52042c041006e2dac1ab80848083010439b407f805a01cc007803700cf012c0128e7d1dfa36540334041805a00dc007802500f20034018804106ae01fc5e0876300e641fc28980d710c5010600780af0082158c0a54041804a1bcc0208657040207e418985390a6e3e0ca6182788083003401280410c3260040f28534829700dc00786e50296010410391710c35052e0168073004a0522057c02d004a00dc00780af0ac61b9403982870293310c46481399b4a045a057c00d006e003c01280af0482038403f91b905e200640938c4b051d049e3a9895e815f35040934037804a0d6401b80af24924b842b480df02d2432439a804f04a6049e18c94c7126502be01b800d001e02bc39a8d37130e30c423f812706923d744f9897d2d49049e01b80af0e6a34dc0068c31130e003c0188237061e349447b89f70bea049c70a846508c620e443e83e509a64e7a093c0370e6a34dc0128699161a05ac65f40af804a01e40068031001e00b40178a0911f627c41c88b83118a231c45f88c910e630646f487ef1b4a4ab4501856700ea2f3463c8a07130a2e543f191750ce24bf434c869d195201c42f785ab0b661ccc348892507821f3409f90a106e101c60dd8298806f0094007804b006e05a4020837500ba00c42d89540806f009403c804b001e00dc5cf80310b62307c46988d111aa235c60c8d0d106e37a46d280af01b603cc7ba85190a3614349499291252a23ec34d856b1d12386479c8713001201c42bd40f3930a346464585f513ed036eba98af310f102be025800f173e00c42d88359005a536401785670ad20b9201bc0251cfa003c01b804b25d2533c07288d311ae3cc4a984037815e003e079800f006e1a640e2883d0c9e049c3258359026a4f0403480db2591) (ReplayFast.packedGroup 6 0xbfc0f887e7249e48bc941898d0e8a0d247be4037806e00a4196802500f20e2c1e180150466010450a94a1120e2e640c78d1511a6234446c80f901ee30643f8875906d64a0c0e689f708c21a6c8b04037804a01e40258f0f006e234a025c0410e2a00540488f31010a00b402a805c806f00a4196800f004a1f9c91782110fb600dc03c838b078600540208f0f127623640258759254100de014832d004a01e41c583c3002a08cc02086d906922e640c788d311a2236411d80f901ee34543ed87f1214e1d64108928306d600b420281cd05ae012c03980550062144c60c803680e72e6446c8759065a0e2c94188d31832063c07b80f9078603ac2858036809719441ad870904b100a600a8041001e009403c8f5500520cac7a3807313a2272473d8ce70a0a272c017802d0e6a02fa014c00f008227347aa802500f20f0c00a802913a201d402585cf1a4634544698ce7042230644e590f1222646244e94075801e01044e68015001a2a9c673978113961cd41eb4073801e01044e68f55002a08cc0128f4713921414039804b0b9e553446988d511ae274c7148de91b4a12ac2f889cb26be10ec7fa8675156901ce00780151392141402089cd001a01cc0184029801e01044e6802500f20f0c00a86d90052084c0068031154e272428280739fc2272c25580db13a500a600780411eaa009481896d0802b00540144055804a075c04340379272118200ac0370082003c012800d0062015400a80730c02192c04990af0e6a3fc401684472c5e039c3378d7d0ffa21842f2907f01d22732039c015001e0104676807313a226bc089802d0e6a45fc4ea4073801e01040128079001a33b41e18031071601cc031897b080a26dc14d89bb11d60b8416e851300ea00b4450815718d2437c2fc849080eb010400a873522fe26fa039c015004a01e402087fd1006429c6d2802d0e6a45fc50c83491f0d005602a800f004a01e44e983c3137a3efc00a8bb680ab003c020802500f20034018862500aa00b4abc87632c5e01cc8538d250ffa446a02ac625004a01e40068031001e010401b851f0e6a013c04a88a9259e29c41c4818324664b8c34c83c319da3d0c4db829b137623ac28988470bea04ac41c92a301ee21f4110811b138900de02a8029006e012202ac029020600b439a8041001e024c014800d0082003c0128735023245fc63e40498082003c1848048806f0094014800d0062010438a8e6f001e1894057804f1ee649f41a480e3006d013e006804102460252020c00f004a01e4020804f0219010605380410ca20bd47558054809f029c020804f0c4a0394007802500f201d40168735130e189421740a7809e189400780a701ae1cd40658c890cae0d742b392068197035c05380cb001e009403c8041009e189407282c90061035e0128079008214f4007802d005e58bc37e83c313962314465832d16561f9c3ac80630191032e39a9212814f009403c8041009e18940728031001e012c2d88c1f0d36234c46888d710e61f9c68687f11ffa36940798631101218bc949929124ba11745f0887e809f0104007804f01ca2824053863f0062159c088823701ae322a027c041019603bc2b38029009e192c90380ae809f032c020804f2a5e1cd4057c1030059013e0068041001e009402780ae81df003c0658d03049e0104012807907860e2c7da87ff0fb6125c4b3864b1b0a476a065c02500f2003c02080ef009639f407e802d22963d1c08382f52ade047c47789c90196265a08fc02500f2003c02080ef009639f407e802d22963d1c08382f52ade193c36c838b213241244cd885b1a1600c46cb8b81185600440c1811f11a6234446c87db0fe22c9c3ac8301205e49ac86e836b018e061208fcd0b004a01e45378f0f15ea454c64381470c4611544c6895d2dc9041e4e589f105f626741c58803037a23043418ad31b4a427407fc14714dd03f6025802500f239f4020853d001e00bcb1789cb065a429cb9787e50ffa23441f080c881df010400e80ef22960152077c00d0082003c01282f5009f1cd427a40418a7a013c312803b008203f439b80fe8083009403c804f0a7a189401d8040809f009403c83c30ac6047c02780a7022203ba027c107023e18042b1853d001e2bdc3258a9b20ba11c4074802d01fa2b3459b837b009e14cc6bc859f0e0607f409e40e9804a01e4196838b0786429c42592790fca1ff45958d992a9606d44bd933103920a0c0fa80e90f5a1e2c88e4107823e158c00789c913a62bdc3258131135e041c012807906161cd40e28cb70095041e007864b0262340c027856315364174238810715ee1cdc02985db01125b9cb8e90cd13a904c600789c9004a01e41e180fd229600b44cb962f1f55047e007802500f2047c4e9813101fa452c0168f471096265a098c00f13a22724012807919da340c4d78113005a04c44bd83890266380c09b80dd14ea5be40f780b48267003c4ea4131804a01e436c87ff10021fec3f38de9162a404c5c681308227009403c83c3001e58bc089411f804a01e41c5832d0266047c05389bb02720c0405e81368273009403c86d90fae1f6c58a8a79118a2e346568213005a1cd490e41378ac6003c01284450a72380c226411f865a009403c838b0786158c28f86d901fa00b485387fd16aa409c4c68213001a00c437e8b2b118a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c180419f880e06660dd81b512e906563f8813f06d904ae09589aa831705dc96541859392275403c800f005a1894477807f0e2a141437188af116e22e45928da50eb2061404b86f7031616ac2d985af1eaa3a341e0818f0cde4d5c0ca89cb154a16d42f981bb1111065601694cd150e43f20c7c6e3116a37a48de8cab031b0b74447418b80f2003c5dd418580f2003c37188b71b4a00b4a978f551a3105d623480d10f1220720b6c4b7036a179c34882030aed00ae015816c82e7141460481731db606d40ba416b8b5a2512016c079001e1b7445b8da5115a29e445a8c291bd2274c03f816b005a06144e4417d82fa119a0c2c8ef1a9205ba0bec819103a1cf410f8608805b00b44e88079001e1b7445b8da5116a2adc6148de913a65e644778bd905761a744e48ecd0a0206d40dd892502eb188c0b6c95d195105ae03f802d2f3201e44e8800f0dba22bc41c8513139a14344e589d3116e369445a8ab711de03b40b5845517ae0c74024416b8ac231042d58fc280931b7445788390a3614347fe88b90eb222dc6d288ad14f22eb419082210d9e203c0248ad90c1e19cc4ae82ad087d0126190822124d20122043c9d11ae62762016c07913a623bc03f800f13921b8c45788b5115a22dc5b88de9185230546d292ad139a05ac0b7869913aa05b49de86670cca0e6439980872a2600b4baa416f8a0a376436882dd02de11740b985b30c6a1d842f98071037a44acb5e416f8a0a0a2c6ec848902fa12020b5c079001e272437188b71b4a22d46148de90a0a05ac1198175091212040b7828b02fb44ac54e416f80f2003c37188af16e227540b6869902de05e6470866482eb11540b741738a0a17c47fa807082df01fc4e489d300f2003c37188ad182a4ab44e688b71b4a4ef42ac416b80fe27244e98079001e1b8c4568c15255a273445a8c291bd214144d7816b06e65174215869913aa19bc240845514b6199425f803c82db19bc37c80b882d726bc4128dd90cde1a644ea866706fa230c639809682d322b42fd8c1515be170a0b2c50d23f21bf20b1c339066a035a020c6d5008105862d682a8811b1ad4046415f8e524bda034c0692be500662b9801882b315cc0ac415d8ae605720abc573095905462b984a88063163c018414f8b1600c20a5c593006105262cb8030828b166c018413d8b2a00c209cc599006104de25280308267129c0184131893e00c2000c00112a9016602c9198825f03e4239412b845e029a05bc58700cd023604683a28047008c05b4027804e252a091c0271259047e19691ee82371a14b43411986720052089cc0f019504462c48030820f16440184103a22a0252055c00f045601e4787838b194a345446888d90fe21d64072836b131a10140558281039a0612007c00f07d903fe0078a1e80a3003c02840fd801e0b1a079c00f283103be007957e81d7003c25c40e9801e42f2073c00f2a4d0396007950c81c7003caf240db801e0d8a06bc00f1381032e00789128183003c39c40bf801e0d82057c00f06bd029e0078a44812f003c39d4095801e27f2049c00f0add02460078a1a810f003c2b84085801e283203cc00f13ad01d600789a880e7003c32c4067801e28e202ec00f0ca501560078a30809f003c32d404ba18a17ca024c8391ffa2a8c28d86cf206d01062fb85f9058100ee007833902d900de95695ea805f2e0c7ab402d955e378c13a8011159e00b2006c00f001a00c450d8513143e15da016c4a309d25c742b04029a83e518a012c00f08ad00760078c1c802b28fc007c01500821b6401b8213001e0074085804b005a00bc50184ab0076285a00ec00f0082009403c802907160f0c4cf8eef1006369404b400f80520cb401280790716003c3ed82b70fce1b6401b8213001a00c41e183491dba144c190801d009226941108938809300740128079078600a4196800f0fce0c8436c80370426003401885130082005402788090c56019c024404f869237ca00ec02500f20f0c014832d001e1f9c19082110db200dc109800d0062144c1a48c19002a193c6f7400f804a01e436c8037042600a41c580150ffe231463786fd005a1cd4007801d22e65b5a007c6d9006e084c012802900f20e2c0068031001e010446286fd005a1cd44548a7124661a641e187ff21ea012c289832d080a0b743f990dd0286018c02780551346239c22985f5107221f450040558db200dc1098025005201e41c5800d0062010446286fd005a013c39a88a914e248cc34c83c30ffe43d402585130692218c19680152ea601240798e1510720f94232823b12a1012e020899f001e01040068031002a1cd4ba991732f0204644f98a03142a25f43378c58806f00a4012807907160f0c02080370fe6234c1b594cf14de098c5ac8699038a321c060866c806f00a4196802500f20e2c1e18041009600dc2d885bb00aa267c7778ad301fd01560208015006e024401687151e6216f42dd85b10096009403c83c30fce00a4196838b0fb60c047498fb702162f1c3a1911d14063d143c6902f2b5500de020804b00520cb400780250fce48bc03c8fb701da00dc1c587db05fe07a40f883c306023a4c05e82b71c520054787893b11b22b4c1ad875900c626346379283223a1d140d7878d025e27cc219844e809700a4196802500f20f0c1c58b9911b21d643ed82b7006e) (ReplayFast.packedGroup 6 0x4d6434c93c08113022400a40e981be030403080e9259e1c2c53a817b02e214ec7c18bab01ea0254135822a81eb018473e8e0a81d300643474089801e022206fc0c100c2006496e8015001e037c10a813c81bf018400c800f042a006400786df115a2c540608061187a076a058c095045603fc1354089967a089a01fcf830cd500ee7f78110803300ec00c8389016247142ce81ff007e02241d680df0d0e0ecca2a917101d1037eafb945514321b8c45c8759080e10144568c1500fe4a640dd81b513d228bc03f85130dc622b460a8a79115e1fc42578bd51f5a037c1b540898412022206fc2810081022600c83ad1cfa02c401d8089003247142ce803f0162037c0ff84af075a0e2401d853b1f0604442d586df115a2c5460f891b032227ba038c4f90b5e17c201fc019075a041401d80b1071247142ce81ff030201c401f86e3116e36941e183f280e312bc37188b717521dfc45c8759115a29e445a8ab7185210142038f6505ba0b840de81b5037601c4862913913361d140cb84890642269422a80f4820b00641d68e7d071202c408281171cfa4b52082c105003247141d68e7d0b3a0e240588131022216ac7058116820b00ec0588019075a471425783890dbe22dc5d4877f11721d644568b15115e1fc473e8105022f061c4d6410593d2101420381bb02a501262fa83c30091036e03f815709d613b4bea40899dd6290a041c4030641006e0ee8060803302c401d801b027a35e42ce8d1103361a2410f801901be088c103804f0dc622b445b8a791b4a0bb410181c08033020c01d801b0162344410f86e3116e2ea43bf8da5115a29e445a8c290f8a37a42cf81c3009a066c6bc868903de1aec09e82ed23720064082811700ba08b40448231024e1fd406d831903c20a541a886670d3205bc5a24127915a29e41498667024e03b4191803f045e32644ee422fa4ee22da116c4c712be50f413693c0822f46e43558471278209b412541058126041429c812714b5020e058803b0036344437188b71b4a22b453c88b5156e37a4026819b1af21a240f7852f01060bb408b831317360c3422a842708e2199402e869914fa2d14282850917b2012a10fc2090337006c688859d016200ec0c0819b28a6159422684230ab216ac100cb010db9066e00d8d110302037c6bc8223009e04f4058803b0dc622b445b8a79182a369417681c105de066c9d041c1abd641fc5a2419b88aa18ca0c0c0b10076079208bc0b10076006c37188b71b4a04f408b85ad06a505762018b0e8037006c116815d28aa03a400d90db0e2219bc058803b045a515437188af175a22b460a807f085606040cd8fff13f2370c50b419b93ee28549568a2c8303436c38892cd08463e0c176875082bb01fcb7c80e121b60804176821f0a76108c0cd940d011207040ae8180845b006c104c0c10d75006e058803b003651540f2401b85da08243888b8b00fe02c401d822d01be03a437188ad182a29e433784cb259a2864349801b084616b42898223009e4e845a2945d160508b637188b71b4a28642d68c7a844f2864aa3929a843f024c29b42158b623412100c7112df24b34070853a83ff47141d6868b08921f6429d40b1802a1aec0ff80c1016208046bc859d0e062bcc06b807f012a013c10380911bba481403386991dca056a103d4530aca3e0c22684231e5e043a100c0df0d7608041d9870522e214ea101c15b0d563b92100c7110cde01fc06f8fbb0122144c07f80550196025428282ed237214ec207842b1f06108c3a880670bea29dc22f8e130d3a134c89840b1802a1aec06081ff007602c46bc87070e0601fc03a82af01220bb411583c3037a02540268dbb10d61d649f8840b01ae0b5c10082a704da2b3c8dc82031d1a385c2388de484070174b82825a8163005435d80c103fe00ec176822b078601d40de809501625be438880e10cde14ec21592cd1f06108c3a8853700ce024c10185ab0ac2066e429819b098d080e04a85050be2080c43187e71c520a8c1904203812a141444b8caa83ff344400a90db0d020cf40ff83ad238a0c5c1d2849480770ce401d8207042500ee19c82030076058ca2d8091042a01fc79e8c1910c6087a101c03b02c6037c1118d790a76089c10191c4844f2e2c01d816328b6037c1118d790a763e0c10a82ed0e2246e42658423040e0ce4037821300aa024404a807f0636144c73089770ea2019a111c3b306a9087e04a8219a0fe01fa10ac33901fd081e38a803b02c6037c10383551af20826060870e840f47142ce853b0407110c8dc41978bea1a745824193832e064a0fec5b1176107ee74980d283f316cc34841ed879611b20f3c34511721d644c6825c82d7305453c816a83cb1b8c45288b683c701bc6bc853702f61c420eecb57027a1c540608b6703b71c2c38782a50222053c5629636834b41642ac403182661992008c137026209e40188111034a00420ecce8903b217ec37a41d99d1218c4317822308b1075e35182e8826f1ab409b4011802209cc9e440f981f203dc02840c38196188c02880c30a910756053809501fe485a0e5c6b70e5104de09b8664838b11c42144045808a0cec12141bf9a5a514a0acd2d900fe167c2ce870715ca023439184472202055c46183871ada05640d28732835b4f7c386813927c506ae223861a8353193476841a380f2)) (q (ReplayFast.packedGroup 6 0x13402a801901621f943fe8071002a17e42fb822b030a0e2c05986250196380c4bd8e4b048a01ac05140b3878a45aa038c04d003200ec0c28017045602c43fe87e5071601fc1e1897b18de3bbc202898d035e01d416e8015024a1aac70180710fae1fbc072836b0276098c33393c10e065132038c0750c4a015428f830105fe02f40f480710122144c80581fb044a1eec3c340b1803200ec0c2804d00aa005c115838b17660bfc0f481f10fe201fc06583c301ca0dac13180b1002a17dc30286070d5621a43368503091a12f2058c7f1003200ec0c2804d002e08ac1c5807f078603945d980550196147c41c8089827e050c1e1838b0a3215d443489310a0643d48998c70809b005c00c803b030a01fc28f800f009a02244f28a2d07161b7486188af115a22e453c875913ca2ecc63689072d0602a49358e9309c502a61c58bb30fe23ff441c8c6d060243741b5851b0aea04fc0e48cf10e7e1e1c054408f8bea05bc34f808e8113005c00c804d001e00ec0c2807f0a3e1b7445788b5115a22dc45c8bad17661fc455b8a791b4a1d6460181c7011220e428d8519017e02c44f340898bea17dc4f3845307860e2c085898d011102c648689dd011f14140598197024d01763a085fe809b006401d818500ba005c4f2838b009a003c03f851f1c065a0c047806b016a01c40c389a2811f241c50a86df0b5a22dc0f38da521fd01760268019002e00ec701808f00d602d403f85190a26146c36a8625001e061428f86dd115e22b445b88b9175a2ecc3f88a791b4a1d6457c81c700ba01c405880bf871631b486181e90f261b3c3e78781056a15d4678916c80bb2be44f0838b18da24ac72581e900b9023e0268019002e00ec7018625001e061403f87150a3e01ac051808e816327744cc80b3009501c69318e1b1f75012e28281bd27ea01c4025408f8dba22bc5d981c715f222dc6d287f1233e20e42fb884d0e821cfc3c087d30f4a023c4578bb315f220dc4ee80b1064e0c04302818f023a1fdc2d7811081630e7c4ae84d680d71aac03f81df29764f04336806b09d20542047c38b056a0c0443481f722d901769418244809b006400b803b145e061403f851f001e1b7c02685190a3622bc5d98af911721d644f495f7071626347778930809b1b7c4578bb315f222e43ac87f1107217dc4f495f7071626347778088807f01fc2d68200802f00ec058810525ba0bcc087803f0aca2b0400b804d17ea108c2ec82ce809b159406c85590416296a022c56b1572243200bc56525ba2b04179891508ea3a6c6bc8707041a440400b403f807602c4082810f00ba00fc1798095003206140268075017e011493b8876808b015403381170cde36ec4318be7011e035c10d82e30089023e53e93d1041e023c11882d10a85045e03385f51a4e183465d80d6820b00fc00a404ba45217c42a781f8807f041401d8019001e1b7445b8da5016228bc01f804a820b041400c800f016200ec0c2807f022e00fc09889fa807f159496e82f3158207cc6bc859f0e0e09c400b803f2202083423a41318dba22bc5d68c03116e369445a8ab7185237a45d99495038e02cc2828a3702de065c34f8127833217ca08bc03b0032003c36e88af175a041460188b71b4a22d455b8bb3016214f40c2807f022e27e40e385f50ad603d4074c5b30b5e03a208bc6dd115e2eb460186dd115e2ecc5d681c7116e369445a8ab7022e17d40cb856b0166066476641178dba22dc6d28dbb1349012e4fb850500950416058803b020a043e3558ae5155e11c435f942d009e08a4567810f0aca385a082c019001e02c40f28565068616ac5a641018dbe22bc5d981c7116e36944568a79121a03d62f685e917d6140c0cc40e98dbe22d455b88af1ffa3eb428d817d02b902c601d8019030a02c404a800f01fe01fc048851300aa032c10c886310ca21ac3f38c191012468c6f48759249e3cf42a3912501ee116c3a686cf00a207b4750802a816719cc65040b18032003c05880b3177627da059c0190076003c36e88af01622eb40c280b318061b7445b8da5115a29e445a8ab7115e2ecc07489f3142e3fd460481c7032e24340cc40e980fe144c7d685f5177627e2059c03b0032003c058818529e202cc08986dd116e36944568c1514f222bc5d9807f0a264a640c9919f01be2b9420781c7107203dc1e580410e7a13dc34840df83762fda059c6dd115a305453c94f100fe4aac22a8101040102c600c800f00761b7445b8da5116a30a46f488af176622e41b2818500fe16b42d985af11fe27cc50a81c7016225f450b816f0efa1a7c3e6863504d23ff441c851b0f26100c0f4877a816301fc2d685ab01620f047468a1881631b744568a7925da084450c8e8d15ca4b2c2379100811343740a189308077018407a8089003200ec058800f0a3e006429e85b104560f2403c838b183e037c34188d311a2236465287e7032a1d6405281fb00c602ca058c0b100770064044813d007616ac07a800f1cfa03a403c822b07163c3c56988d300ea1f6c74f8fba81eb018407a81048223137c2bd4105802a34ac2d880f5148603d4074801481eb030496e40e98112006409e803b0b5634aa01dc03b029e04442b290eb1f0614ea06fc1a31d461f5a058c019001e0852044c01900c2030406f80e9027a35e42cf8089259e0a5c058800f167a) (q (ReplayFast.packedGroup 6 0x230ca898c7280e330b4030807110e1017e36d88af106e027c76088050b624d448c1834100bd01c603086a30d421a6404c80130182293c45788b5115a22dc45c8bb3185229e46d2875900e20f3c8878339013e27446c5926b131a084432489f708aa1414240848910f610dc010407180c2004c06086a30d420f3c8878339013e01c433a86730d8a102c0cc80a1822623ba038c339079e2eb431292f3084201c404989c8813f4c040a28139238a3b2a04cc06110e2005c503801700c21a8c35088fb0c4a0f3c19c8a4f115e22d445688b711722eb46f48a791b4a1d644f88c7910f6188c01586c5084201c619c86a30d421414a2e887b00f61ef4112922e8027004c00a403da24643fc2a440138db6018400993971159004e52788ad162a01c401e80c100c2551c4f48b570e3a16ac0ed8139028a01bc5bd81a900260432038cc2d007a01c4617806100ca3b0476b86910f9a03045d987f12a8e27a40348b5713aa1c343858139238901c66168017007a018450580c10db6046445c8759115e01947608ed70d223984337890f145e551c4f4801b0e3a16ac0ed84cd1a8601bc21e827f12ca067a01ec0c100e24f7c17680990e1a4f8c26482f300790266060807105da4f7c00b8b7b028a282c286800f0dbe22bc5928523116e36944568b15106e018476b85b108fa17b40b685e880e303040308017013201c40078a0b13aa28bc36f88ad162a22bc48780928133005c33782ed1416003c36f8a2f001e01844ea88ad162a22bc5d692f301272ecc0e38b251dae3b040328b270d221d2c3b4964080e30eb4386406ba7be06b40a28b7a80d30e2c8c08c6c80a71434b20404d802e282a021c6910c46153c4ae843d1ffd00fe25d8cc4807b372c04f403b846601ca014c92512ba1b3200dc50d0dba22e43ac88af164a00644b28941080e059c62f40198a1a3d6a00bc017007600fc0268019003600a4029822b0d0201e470180430aca01a42ce81ef007a5c74ae04069809a006c00c8079007e005c01d80290456010c2b28e0300a61a0486d8fbb1ca603540f1803d11c256c2026c01b0032005c01f803b00520134029c22b0d0201e435580990cce077c7018043016a15947dd805304da35e2014c6810052013457284470356083403980a100d23b8c86d849d27c50136033809500fe37740484029a0821aac04c8aaf1bc600a2021c3c3071602547d58074807f005c01d80c1189900ee00a801b809a006400d8185001e005c01f868100d61b7445788ad11722ecc53c87590076010c1c590c31566111c2248071007a14840bc4071830a2ecc636800f15f201fc28f856507863a4c22980a924d6138a021c6dd115e2ecc57c88b71b4a22d46148de90d0201fc4f389dd02de1a641cc85ab177500ee36e88af17662be445c8759115a30543f8807f01260e2c636803b0166430c0f08fd118e601cc215823300e227e44f985ad0a264aac84f8043107101c636e88b71b4a22d4614850500e2122c2408a1708ba36ec0db4093988e279a035c017007e1a0400d804d0032061400780930716380c59f8bb30fe22acc224806a81331aac333815b0406458c326818a81270064007801b009a00fc00b86810d56199c0ad807f13ba1b6c03889e10126380c0ef8d790b3a09b40a884e928c501ae03f86ab02b6199c0a8826309d602641b5403f809a006400d818500fe003c28f803f13d227ec1c590c30dba22bc3f8803b17662be445b8da5116a30a46f48a3702de1df46dd8f270f0645b2021c5fd0ed500fe0358017009a006400d8185001e00fc4fd801b002e00640c2800f0db6141445788b511722ecc614875901620e2c63683011566078405e842b0c3a1204245864d08aa010c05780bb0b3e14b4602810881773eec1e18fb4816301344f4409391721d644578bb3002e013400c801b030a003c388838905fe0c040f080bd0c3a3eec326889905c626c201fc6250c021b7c4578bb311721d644568a790fe200fc4f0838b18da0f0c190897b0f6901ae00b804d0032006c0c2800f00d6380c4fd866f0c4a180436d87f728ba22bc456869917661fc453c809313620e2c63683c30f6a0c82049c68d1af22dec0e5864d02be2b3c6fe941f0e561ccc87480bb033a512a035c6df115a29e44fd866f0fee517434c807113c226dc64b9450809b005c00c801b030a003c035804d0d56024a026ce1f1af20132035c9fb0032003c00d818500d61b7c45a8de9115a22dc6d2807114f230a403f8a19146e2ebc0b78d290d3216ac399954f078215948678dbc80e3370c03f406b80360064007801700e2006c00b92d90e062dec345806a81270614026806900e64442026c681009901a6340807f1af2167413880692efa3dc422381508113372ca444071830a2b9422382771b960562035c07f15ca111c04690910a76055c06e81c50125013638893e3089209da00dc01700c2030462692d913d20f2400c800f167a006a01dc1412c3d005e026806b00ce006401d8185002e08ac1c5805500fe147c00783c300e2024470180890fca1ff464c8eef01da01d462085650ab611da044c22b078617d41c580cb175a2ecc3f888392c7a0bfc07281e9011101c6033822b008a0f0c2fa838b0196144c99a87d5201620e48eb82d90ff61f5c110887d025e03dc4c6830117b2034c3c1877c80d70064007803b002e) (ReplayFast.packedGroup 6 0x20e2038c09300971b7c45b8da5116a2adc6148de9115e2ecc5d68a07130a2824035808f1072040428980e880530fec1ff81e68003003c36f88b90eb222dc6d288b51bd222bc5d98bad115a02840c2807f0e2a189435580290a1a281c00081bb131a026c2f640018a32146c28686d514f22fac00085031e7217a42d98970800301ac53c85490a9e1b3c3b781ed000207a40788071084100a60c2807f0e2a012c014409f97d6148c2d692ab20fe447c218850680e319bc3338beb04c6188c10e87728097003c31286df115e2c9402988b90eb222dc6d288ad14f220dc45a80a100961ddc41c8c6b0a462fac4b884171bd244ac4928935046a1b44091816d039e07441e582be80971b7c03888ae8083008c0aa83028053003c0508a07030a189436f88b90eb222b453c88af0fe201fc41c919f0bee010401489de808301fc0c286df116e3694355871518f22d0c4f88c790dbe22b453c8c15116e36944578bb3038e010450188b90eb222d4614809f009616cc7fa409f8dbe22b453c8c15116e36944578bb3038e0104501862511721d6445a8c2918f227c4025867309ee063a025c1c70a92154c025884d0ec2027c052832505e60844a1680a2813f068418180470c0e122a020c5ad249e037c87f8040809b002c03f804d003606140078a2f01271b7c457850d00e320e45d98b250bf217dc00c81c70046501a035c1f1073a259a014c38b078601ac725401b801601fc00b801b010a00a428682ed04560f0c049806700e2027c0b180d71546086c17187e50fd22c943e28523047a02a621581ea813f006c005807100520bb4340822b078601fc00b80850a1a081463980952a2610ac282866b0cca148c13186991076210459287ef1bd221841b585d12229024e014800b00e21a0402e4029801601fc00b801b010a0154286802900ce5afc04a40298036002c00b8085005201c41768093009e327a049c23300fe015404a80fd154a141458c8841164a38f461488611bbe122c2f9845522721d44339848d0f51022e2d781f88053006c048800b00fe005c042802900e21a0402e806723fe0252014c01b00aa00a404a407180360052014c01b001601fc00b80850eb6024200dc00b003601fc014868100ba01c428682ed06622ccc2158c73010708140394071802e002c00d80290d02017403f88fb14120ce436e88b5115a22dc6f48c2914f2369417689df0786368cbad820518e631e44f8842b090218b40b7405d8d56056c04e866702ee4b2c21391b880531b6c1768029001601fc02688af115a22dc53c8da50a1a2c94292852315d204644f495f7146e1ddc5f58e4b1d26105420140298052013400d8c3305da002c03f850d0a4610ac8dc81c501b61a2c26081890e2100a6176800b00fe013400d860105f2293c45b8da5115e2c9457488ad182a29e419c8029143227a4319816b1b4500a62868b250a4a148c574805d0786392c7498029107101764f085ad17d641fc88f80928037002c03f801705da006c4838a072d06293c2868339115e22b445b940710722c9453c8da51d26148c190877717d6020c014c415039e017200dc2ed0016006c00b808b001601fc2868a4f115e2c9429188b71b4a149457488b90eb222b453c88b51bd21fc401480710bea027a038c339086a29e428689e71b4632641e1805f0baa01ac052838d004d00a619c800b00fe1ddc2868b250a4a148c5748019175a1c543128beb013e180c303923f00e2188c44780c50051027e2868838812736dc955929901be03dc0ba408b85f201fc47d89df0db60ce4456804914f230545048da304224b2c22a92ab23da280a041c417010501c6306874d0115006e517800b00fe1b6c45b8da5115a29e445a8de9115e2c94026850d15d201c41b28beb023257dc3bb801b245a022e91f869080e30bb44f4406b816625ec1b681430489017e0dd838f080d004e7aa8c1e8017005c03080c10026017c0428071001601e4049836500d614342d8808a8127004c06080710d021c2c577817f0016005c0494071813e234c71e805f00aa005c04280af0162017c0388013018202a4030822b079202aa058c05f00c216c4058809f11b21d6446887f111a61f6c038807900aa005c04280130182003c054898d04560e2c86e81a324d60bfc1b580c72c85027e02f809f00c202d40778720816b027c030871b0163017c03085b1002603041e480a90455027e02f8055002e021400980c100c201c4007809f0162234c0778e3d00be005c04280af00be004c0608061015202aa058c0610182004c02f8017010a027c60f8060813f01e435186a1019616c42de87170152075c311822b0eba0e2c8248f9d028e011c202898d12821b1c362843d012a350c5b240718026017c0308055002e0214060809f00e2234c71e80af954a0252038d10f013d017e060801300be01c434c80170016003c340870b15de05fc03081fd00d6024e1db82a110dd01c6340870b15de05fc3338665052e2b14037405f80c2017c038800f163501c600b806100e2017c00786dd115e2eb460188ad162a40cc843869b012628b2054c5e1028a04e49f18eca80bf01c400980c100c2005c04f805f206634d202fc6db115a22dc58a8da508fa017a038c0130182018400b8071001621d4007864d0dba043445a8de901321a6469a806b2c19026634086670cca)))) (q (q (ReplayFast.packedGroup 6 0x9c00086dd115a305453c807f143a4aac22a8020804f025ca9740258002115435588ad182a22bc3f8818500fe28748b1866d1d72098c2d58e8d07822d241bf89ec804300049658211068e009200dc061002e009c010802b00521b7445788b5115a2dc48538de9162a2e1c1d489e500ca27dc2828bbd003629aa015d469145d006e337867721c2060c00d4029802e51a4010c0010c4a245c51986dd115e22d445688b9175a37a458a8a790eb20194010823313fe3b5c760807b0c461ef40a6922f00561c6c36284188043000451986dd115a2c5403288af11721d6445b8da5116a30a46f48bb3122e000c00b89c32a6e27fc0278505127e4af450e80290aca069422a850109120b8c0e38ec1033210341cf8020805300044ff89c302563b54a234027802e009c36e88af16e20ea45c38da90dba22dc6d288ad162a22bc00e89070a9e16c40fe8d7d03ae1b0cb574027800228cc36e81fd0b8a22d445b86a31bd2369400085b1122e05cc4ff401d8cee353a00dc137181900661e784a0802f000404340038002000c02a80a7010a5e0c04a4009874e07c48d540038006272c19980010006283c6b98a068007000c4e88001002d000e00780030012006a001c00f0002007445b8da5115e245c00d801900fe000a00ccb27106e2ecc592850d280e014c00c8beb18d62ccc019891d086a0bfc37a83930f4620bc11f40038002006c00e88af164e22b458a891700c201947608ed70d221da473880028037000470089d880175acc51940098dbe22bc5928bb316e2468400595f50011005e9228a3280171b542fc85f71eb60102004c6e1115e2c9c36d88af16e246845d685d717da15243a78fac800f00045204003975a2c9441c8f5b2c82149c30980c710990006004800b00fe005c042850d0196006c0c2800f00520004115838b078646640038cd30fca1ff44308c9900c602cc2028beb0c6a188c170878f007a16b488e400180520004340800b0036061403f801700120214286800f2082000c8cc80cd018e001c3f287fd10c2224c01382e1080a0f0401f8acf0e661a64081403f80fe024483f8094804f0024005807f002e02145f587770036061428680710002180437b804b0a7a009c033890d0c6a1e3c02680fb04420c92003c00b00fe005c00480850a1a000400d8185164a2ecc29180a912cd000e014801b001e01143f287fd10c2224c004800b00fe005c0428beb0eee006c0c2839d0a1a01c406580010c021bdc01f8003000e012c29e80270086019c28184030be60fd4976403f8012002c03f8017010a2fac3bb800100360614340839d0a1a01c40658601009a2a6442287e11512078401f8c730a0617cc1ff82f30da20164051404d8012002c03f8beb0eee009c0338ae5121a103c028404b8196024407f91d901ea140c7508ec511121b32022c0010016006c0c2800900520e741b2807f002e0214286800f00e2032c30086f7164a2a64291852508560bf40228067012a10dc216854f0abe22242a980230fa617f411081d304d201dc3be8cab1aca0762021c0030a9e08d43c681ed0d2206f407d821d063d00fe2a7855f03da1a443d98321042e07d2014c0150013006c0058185001e1b7c4578b2500fe00a42868523085622dc6d2877723a22ecc81795f5115a29e445a8ab7007e00043008715001231cc0f082ff073a010c5f5839d280e031c3bb890d0e8a1d2c8ec85f31d120fd43a140438dbe22dc6d28beb115e2c942868523280e031c8e888ad182a29e445a8de9013e25c4021912b0a9d002636f88af164a14342919407018e22dc6d28777176640bc45a8de917d628dc0048838805300fc00b8a090036002c0c2800f0dbe22bc5d995f511721d6445b8da5115a305453c88b5185237a4000807f121a282c340802921860c9c02580c9009a0f0c82089de8097037c025404d80fe280c0648acf07821ccc34c804c80b31a6452d404d82de27c2025c5ad0b7e36dc84f80ac8053005c005807f0036061401f800f0dbe22bc45a8de9116e36945d995f5115a29e4504890d18520e7c1ce8beb01ea16cc3a280290c6a17cc3b081bd07fe0fd487c8b0b21660c8425d80470c5a120c4f840438f1a08e201fc00b00fe006c0c2800f0dbe22bc59280430a1a1c54291842b008a1b7c4578b2500a600fa022c0010036002c34086ab011231ca01fc6df115e2c942868523116e36943bb8ae9115a29e445a8de90c4a2fac4b8912b126a27ea00fc03f0dbe22b453c88b51bd222bc59283df12e2007a01fc03f11120e747634043802e282c013c0010036002c00b86810d56056ca898dcb0131000600080550096002c03f80170036061403380850a1a032c007804500e2009c430877717d6188c026854900862cbc00c404dac7a2c7c0354027810a143403880450bea032c5d68b2500b22564b1e8a990a460e2c4ae80270eea1f2c1108aca8097006c007800b0002005c00d8185010a012c3f28861112601fc042850d009a01c6067839f2331013603f8beb0eee189402a80cb0e2a25c479c89350129012e03f8055164a02ba004c5fb0bfa1cf4004877d102a44ac49a84408003006c005801700020132014c745116e369445a8de90a9e022c3be85ef00521b42000c00f030a01fc36f80a1115e22b445b8a791b4a0004025850d00e228b43bb8beb121a31ac31a8ffd07de) (q (ReplayFast.packedGroup 6 0xfc022801f00661b8c45a88ad116e37a46148c151b4a05bc9568699000e00ac05c837c803f002c01f804f001e01fc01486dd115e22d445b8bad1bd230a455b8da500661414466808e8017000c007801f004201cc36e88af115a2dc453c8c150136008c8f586f90cde58ac08d82790c3612fc0054023800601fc0df8037168900867b786dc803f000c007807f0dba22bc5928b711886081452e86f90cde004e310842b1706004a00cc995067e26c200bcb410135004e89489de801f003c01f803d00b22c72007d61100ee39f458e400baa2600e4225400985f2000e007800b009a03ac009821300fe006404286fd119236944628c191c7a00243008079000602440b081648007002c022804d0026084c00b80eb00062f3c04a9101279e0e6a00cc00b001202540098213002e01fc03c804d0a0a308459588c9017a36946dc907f00ea02442b29263088e489200bc0030016004c1098045024a0052009c00b00f2013400c80028017003c0058013135e0b8c0c289db0dba22b458a8ed711721d644578b71009623bc6c095fb2662102c94780648027002c0c289db0dba22b458a80130006002c0c280170c9a276c36e88ad162a3b5c45c8759115e2dc402588ef1b021c6cafd93310d321ca40af8dfd283e060c032400b8156003c010802b0dbe22b458a8c25001e02ac0118041004200ac36f88af176640bc4568a79249e2c94044804f001618040018625003d008605580230082009401e807f001e002c30086dd115e22d44568bb31bd229e481780330b6a00844b5804f0a9e222c11980030c4a222491f8071104a136435440218156009401e800f0dba22b453c800b004e00b4003800303961aac01082f3155e507a016c8ad14f222bc3f88bb30156003c00586010006189400d809900a20e2c016402581560f3c00180230082013c00786dd115e22d445688b9176630a458a8a790eb240bc93583db0e36362c34c81d70422153c324914d0065008e05580070156008c00780030dba22b458a8a7900de00f40128020804700ec007800b0156000c011803d00fe028c57282f3011a111c53181570982245424c403b8156003c00580030dba22e43ac88ad14f222bc3f88bb30c02189400d809900a20e2c4bd802d8f6a31b2011c0030156003c00586dd115a29e458a8715079e362c38d82110d3250b4a288ae500a5000e045807f005a003c034804d019603ac033803b000602143008c2102ca231446388cb165636642fd85fd0fce37a43ac80c70d9e1cf43d680230bfa01f40fa84e3008e4a2a03ed331270a011e34e81ec804719dc33c80228077022c016806900ce032c026800f00fe02a40488513015a02bc46288c70fb61f9c7148d0d101237a403e811f121a493c2fd85fd012a117c398803b036218d407c87b10ee20c940fa8629270900ee04a81e100aa019c026866f0cee19e4310803b018610ac3d98d5909f61d940238484807707840fa803b0c3902be034808b009a308401640ad8bea5ee2054c08b00d202a40518014815314f428f808b005a01a402680eb001e08ac85383c3012a1f943fe8407236611447d5898d165607ec9b4911c80d3003c045807f015a013c01f8069005602a40194069815a022c01680690716006c051800680d3003c056808b005a430c003800f015a00fc045802d187622b453c890d00fe22bc7fe87f11766013c051801b013201440348e930442069a056c08b005a02ae1d0800f16e9028e02280a2814317d48fc8cac81170184045804d01d6019c34d80ef274d022e030800f0156357404580a08157274c6c08b1c80cb0194348913f0a9d00762e2801d12e902a647881690dc1029e2e583dd0e3902960278699000e3b1405c87452e9e0e62050cb1d007d027e0a187908033189400486011842231446587db0eb20062037cc25005500360a4806e8013002c02a809f009a36a446280790006147c00480eb235607a400a8045009a19c400680672a5e0002006c07f009a36a44648da5117e201c3f788c71bd2231468688730ce2032c2fa87e31ffe23e4050822b014603fc0068d190966104c415891e81473db468491010416021a050d1510f261c4c627409f8016015402680eb00f20134109867114da231445f8b151dae232c3ac82c5118e37a443991b72336025465586a10c6a1ee420c8128800300040ea409b80022a0204cc0012d35025e00092de8127000417b408b80020532044c0012acd021e00080f280ef000405b407180025a52035c0012dd1018e00080e680b30004ac14053800252fa028c00125e9013e0008916809b0004053404b80022762022c001012d010e00089aa80830004507403f800228ea01ec001149100ce00089fe8057000450e4029800228ca013c0011385006e00089ec801700040058001003600cc000802b030a01fc00d86dd115e22d445b8bad1bd230a455b8da51806009cb1e808f13fd009e00d86dd115e2eb4601802b030a01fc36e88af16e20ea42fa8bad004e429c4568a79116a2adc01485530abe1f4c1c1879303d20884744832103a60af4134402b8002006c01580339ae628ea015c00100361b744578bad180622b458a88b5156e4adc03085f50d4a3b0408a8b7123420ea44b440298cf6353a013c67d0df60a34306401b8002006c51994bd16e9006e36e88af16e236a4000801b000e) (ReplayFast.packedGroup 5 0x22fc3f7850d045600943ea8c69003e07442fd809e802b0074004c00500ce000c04280210cde002406b8163004601cc171821b00fe187430d81e1085608f43e08b25225100260028021002a19bc00180090c42544c3358263000e0096002801304560e441e195351705008e002806701ae086c0b1925704250076009800500ce084c077869b0f85000e0028015002600140128005004600840018075000a02540138001003a028c1154027800a019c10980ef0d36209c38d4023800a004c0118025800e038a011c0210cde002439180108043001400a80210026001402a867100010086002806301460014009801900c601fc02a867100ce08ac6568391078631a405088c5118e22fc3f188731a1a37a43f78ad911f20dac0e48712803f004c1c883c702820db200ed75d0025006e0028014803300140654013800a0132001ca5d000500468dc8002801f0274001400da8a6000a005cb29000500261028002800f0bb4001400580060bb419c8005001201fc003802b1b8600ca003c0050016002400880068013001400d800b007a01640048eeb0079002601e800d00561b8c45788ad0fe22c5453c85c922a6029c0408fb70ba601ec3d287d30011003659e8003007a47b43718a7b1845002601a81cd04ce0a1402b8ba0800b2d0437c800300160014010866f013a004c1bb40058dbe22bc5b886fd2d1a000c005802100121b7c4578b710032003c37c866f013a19dc37e8291164a14341288837001a001200ccd4f0dbe22bc5b89481000619bc36f88ad162a01844388699006246e2004c0091cfa4b54b08400d8dba22e43ac88ad162a20a44d88ed705c646bc096801c80130ddc0018021001246d407081491a5d0026001800b00420024696800c802f0174001401382b61aac333801302ee458c965400d800606e44b7800d0a75003e47d800e8027000c09a866680230114a97400f942220a44ef400980da052c008400580121bf437c82910a1a4e3462f85a100b61e1c419800501a1002e007807f0016004c027801b00861b8c45788b711722c946d287590126005c020850d0eee412c5f585f30e020aca00bc0130016003c00d8043012600fc37188b90eb222dc6d288ad182a29e445a8c291bd2013c03f8017013236dc090840700be00ac1c680a502de00ca00bc0090026003c00d803f009e01fc02480288027000c007807f0042007c36f88af164a2dc437c866f002e08140094017801e01fc00586df115e2dc4a4086f90cde22b453c8017008a0064011837d04162a8c1e0808680471b7c4578b7100d600bc678401f800600846a7866f237206ac04187228017003c03f800b009e))) (q (ReplayFast.packedGroup 3 0x4c00c80050456000406b821307b2058c65187ff0ffa1fec3f38b71162a2bd41f084928017001c0028013045601543388001192a035a000c003002a1aac000800b02be108c00840018026001402a801500fe0004042850d0039000600180050026002400a86ab012e025402a807f0e2a003c0008da90a0a566400688c7119201d46f48da50be632a45f581b30319005600980050426005400790d8803b38ec04a4015800e00141098013000a08ac007924318d216ac09d810702660042007c013000600143378671001e0152004c6250007005403f8007000a004c00c8067012a002400180850df2231c6f48a350362) (q (ReplayFast.packedGroup 1 0x1c00280130012000406b822b001a1c5403f80950006058c65187ff0ffa20043f387f11bd2007c4128cc709f625c2001c003001600343378016801b) (ReplayFast.packedGroup 0 0x36))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h27 h32 h44 h46 h48 h52 h53 h56 h58 h59 h61 h64 h91 h96 h100 h105 h112 h113 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R Z4112 u100 100),Z882,Z882⟩,(R u32 Z1604 32),Z2541⟩,⟨⟨(R u71 Z303 71),Z3789,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1060 6),(R (R Z1820 u44 44) u52 52),Z2784⟩,⟨⟨Z513,Z3920,Z513,Z513⟩,(R (R Z1292 u25 25) u58 58),(R u56 Z2023 56),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z682,Z4003,Z682,Z682⟩,(R u89 Z1466 89),Z2304,Z3412⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3653,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z913 27),Z4133,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1661,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3835,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1100 70),Z1889,(R u56 Z2814 56)⟩,⟨⟨Z557,Z3941,Z557,Z557⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2126,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4023,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1494 32),(R Z2376 u112 112),Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z975 u52 52),(R Z4160 u53 53),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1716,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z425,Z3874,Z425,Z425⟩,(R u71 Z1139 71),(R u70 Z1940 70),(R Z2857 u120 120)⟩,⟨⟨Z596,Z3961,Z596,Z596⟩,(R u32 Z1386 32),Z2183,Z3319⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4045,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1534,Z2394,Z3509⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3759,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1003,Z1757,Z2736⟩,⟨⟨Z466,Z3900,Z466,Z466⟩,(R u56 (R u32 Z1178 32) 56),(R u7 Z1976 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z635 6),Z3981,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨⟨Z845,Z4080,Z845,Z845⟩,(R u27 Z1553 27),(R Z2431 u112 112),Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3623,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z4117,Z892,Z892⟩,(R (R u32 Z1611 32) u64 64),Z2560⟩,⟨⟨(R u71 Z311 71),Z3817,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1071 6),(R (R Z1824 u44 44) u52 52),Z2788⟩,⟨⟨(R Z526 u91 91),Z3926,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u89 Z1296 89),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3204⟩,⟨⟨(R u7 Z694 7),Z4009,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,(R (R Z2323 u105 105) u125 125),Z3420⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3660,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z4138,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),Z2607⟩,⟨⟨(R u1 Z377 1),Z3841,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1110,(R Z1900 u69 69),(R Z2832 u53 53)⟩,⟨⟨Z568,Z3945,Z568,Z568⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R Z2142 u46 46) u58 58),Z3257⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,(R Z2381 u112 112),Z3479⟩⟩,⟨⟨⟨Z163,Z3718,Z163,Z163⟩,⟨Z980,Z4167,Z980,Z980⟩,Z1736,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z433,Z3878,Z433,Z433⟩,(R u71 Z1148 71),(R u70 Z1949 70),(R u56 Z2875 56)⟩,⟨⟨Z609,Z3967,Z609,Z609⟩,Z1390,(R Z2192 u44 44),Z3324⟩,⟨⟨(R u1 Z798 1),(R Z4051 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),Z2399,Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3763,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1028 u5 5) u53 53),Z1769,(R Z2750 u125 125)⟩,⟨⟨Z472,Z3904,Z472,Z472⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z1997 71),Z3097⟩,⟨⟨(R u6 Z647 6),Z3987,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1449 u25 25),Z2265,Z3372⟩,⟨⟨Z854,(R Z4085 u53 53),Z854,Z854⟩,(R (R Z1582 u91 91) u96 96),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4122,Z898,Z898⟩,(R u1 Z1644 1),(R Z2566 u58 58)⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,(R u6 Z1077 6),Z1854,(R Z2801 u120 120)⟩,⟨⟨Z532,(R Z3930 u53 53),Z532,Z532⟩,(R u89 Z1301 89),(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4013,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1485 32),(R (R Z2328 u105 105) u125 125),Z3427⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨(R Z950 u91 91),Z4150,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1698,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3860,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),(R u6 Z1909 6),Z2846⟩,⟨⟨Z575,Z3951,Z575,Z575⟩,(R u27 Z1378 27),Z2158,(R Z3261 u125 125)⟩,⟨⟨(R u32 Z745 32),Z4034,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1517,(R u48 Z2385 48),Z3491⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3724,(R u6 Z255 6),(R u6 Z255 6)⟩,Z992,Z1744,Z2688⟩,⟨⟨Z442,Z3882,Z442,Z442⟩,(R u71 Z1155 71),Z1958,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z619,Z3973,Z619,Z619⟩,(R u32 Z1394 32),(R Z2196 u59 59),Z3331⟩,⟨⟨(R u1 Z811 1),Z4056,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1543 32),Z2420,Z3522⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3776,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1039,Z1786,(R u56 Z2764 56)⟩,⟨⟨(R u27 Z480 27),Z3908,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 (R u89 Z1252 89) 121),(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3993,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2275 u100 100) u112 112),Z3378⟩,⟨⟨Z863,(R Z4102 u100 100),Z863,Z863⟩,(R u32 Z1588 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,(R Z4127 u53 53),Z905,Z905⟩,(R u1 Z1653 1),Z2583⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3830,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1093 70),Z1879,Z2806⟩,⟨⟨(R Z551 u44 44),Z3936,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1321 u122 122),(R u57 Z2081 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4018,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2363,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3706,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z963,Z4155,Z963,Z963⟩,Z1705,Z2626⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3864,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u7 Z1127 7),(R u6 Z1921 6),(R Z2853 u120 120)⟩,⟨⟨Z579,Z3957,Z579,Z579⟩,(R u32 (R u27 Z1382 27) 32),(R (R Z2167 u105 105) u122 122),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u48 Z752 48),Z4039,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1529 u96 96),(R u48 Z2389 48),Z3501⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3739,(R u6 Z263 6),(R u6 Z263 6)⟩,Z999,Z1749,(R (R Z2698 u100 100) u120 120)⟩,⟨⟨Z457,Z3886,Z457,Z457⟩,(R u32 Z1168 32),(R u7 Z1968 7),Z3052⟩,⟨⟨(R Z628 u69 69),Z3977,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R (R Z2217 u105 105) u123 123),Z3339⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4061,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,(R u27 Z1547 27),Z2425,Z3564⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3783,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1051 u69 69),(R Z1796 u100 100),(R u56 Z2768 56)⟩,⟨⟨(R u27 Z493 27),(R Z3916 u100 100),(R u27 Z493 27),(R u27 Z493 27)⟩,Z1269,(R u48 Z2016 48),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3997,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u89 Z1459 89),(R (R Z2299 u46 46) u61 61),Z3385⟩,⟨⟨Z873,(R Z4107 u100 100),Z873,Z873⟩,(R u32 Z1593 32),(R u57 Z2497 57),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4113,Z884,Z884⟩,(R u32 Z1608 32),Z2547⟩,⟨⟨(R u71 Z308 71),Z3791,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1063 6),(R Z1821 u44 44),Z2785⟩,⟨⟨(R Z521 u91 91),Z3921,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1293 u25 25) u58 58),(R u56 (R u48 Z2025 48) 56),Z3198⟩,⟨⟨Z686,Z4004,Z686,Z686⟩,Z1468,Z2306,Z3413⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3654,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z916 27),Z4134,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1670 65),(R Z2593 u122 122)⟩,⟨⟨Z368,Z3837,Z368,Z368⟩,(R u70 Z1102 70),Z1890,(R u56 Z2815 56)⟩,⟨⟨Z562,Z3942,Z562,Z562⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3245⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1496 32),(R Z2377 u112 112),Z3445⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨(R Z976 u52 52),(R Z4161 u53 53),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1724,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z427,Z3875,Z427,Z427⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R u56 Z2862 56)⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,(R u32 Z1387 32),Z2185,Z3320⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4046,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 (R u27 Z1535 27) 32),Z2395,Z3510⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3760,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1004,Z1760,Z2742⟩,⟨⟨Z468,Z3901,Z468,Z468⟩,(R u56 (R u32 Z1181 32) 56),(R u7 Z1977 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3982,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1426 u91 91) u96 96),Z2252,Z3355⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,Z1575,(R Z2432 u112 112),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3625,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R Z4118 u53 53),Z894,Z894⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z312 71),Z3820,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1073 6),(R (R Z1825 u44 44) u52 52),Z2796⟩,⟨⟨Z527,Z3927,Z527,Z527⟩,(R u89 Z1297 89),(R u57 Z2067 57),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4010,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1482 32),(R (R Z2325 u105 105) u125 125),Z3422⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3661,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z4139,Z937,Z937⟩,Z1693,Z2610⟩,⟨⟨(R u1 Z379 1),Z3854,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1113 7),(R Z1901 u69 69),Z2843⟩,⟨⟨Z569,Z3946,Z569,Z569⟩,Z1375,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1506,Z2382,Z3486⟩⟩,⟨⟨⟨Z164,Z3719,Z164,Z164⟩,Z981,(R Z1741 u100 100),Z2675⟩,⟨⟨Z434,Z3879,Z434,Z434⟩,(R u71 Z1150 71),(R u70 Z1950 70),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z610,Z3968,Z610,Z610⟩,Z1391,(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨⟨(R u1 Z802 1),Z4052,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2401,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3764,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1032,Z1772,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R (R Z1215 u96 96) u120 120),(R u71 Z1999 71),Z3098⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2270 u100 100) u112 112),Z3373⟩,⟨⟨Z856,Z4087,Z856,Z856⟩,(R (R Z1583 u91 91) u96 96),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z900 27),Z4123,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1647 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3827,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1086 70),Z1857,(R Z2802 u120 120)⟩,⟨⟨Z533,Z3933,Z533,Z533⟩,(R u89 Z1303 89),(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z703 7),Z4014,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,Z2360,Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z4151,Z951,Z951⟩,Z1699,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3861,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1122 7),(R u6 Z1912 6),Z2847⟩,⟨⟨Z576,Z3952,Z576,Z576⟩,(R u27 Z1379 27),Z2161,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u48 Z746 48),(R Z4036 u100 100),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1525,(R u48 Z2386 48),Z3495⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3733,(R u6 Z256 6),(R u6 Z256 6)⟩,Z993,(R Z1745 u100 100),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z443,Z3883,Z443,Z443⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z622,Z3974,Z622,Z622⟩,Z1395,Z2201,Z3333⟩,⟨⟨(R Z814 u25 25),Z4057,(R Z814 u25 25),(R Z814 u25 25)⟩,(R u32 Z1544 32),Z2421,Z3524⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3778,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1043,Z1789,(R u56 Z2765 56)⟩,⟨⟨(R u27 Z484 27),Z3911,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 (R u89 Z1260 89) 121),(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3994,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u89 Z1455 89),Z2276,Z3380⟩,⟨⟨Z866,(R Z4103 u100 100),Z866,Z866⟩,(R u32 Z1589 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z907 27),Z4129,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u1 Z1655 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3831,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1095 70),Z1883,(R u56 Z2811 56)⟩,⟨⟨(R Z552 u44 44),Z3937,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1330 27),(R u57 Z2083 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),(R Z4020 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2365,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,Z4156,Z972,Z972⟩,Z1707,Z2627⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3866,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u7 Z1129 7),(R u6 Z1924 6),(R Z2854 u120 120)⟩,⟨⟨Z580,Z3958,Z580,Z580⟩,(R u27 Z1383 27),(R (R Z2168 u105 105) u122 122),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4041,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1530 u96 96),(R u48 Z2390 48),Z3503⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3756,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1000,Z1751,(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z459,Z3896,Z459,Z459⟩,(R u56 Z1170 56),(R u7 Z1971 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3978,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1421,(R (R Z2219 u105 105) u123 123),Z3341⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2427,Z3566⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3784,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1053 u69 69),(R Z1797 u100 100),Z2770⟩,⟨⟨Z496,Z3917,Z496,Z496⟩,Z1283,(R u56 Z2017 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3998,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u89 Z1460 89),(R (R Z2300 u46 46) u61 61),Z3386⟩,⟨⟨Z875,(R (R Z4108 u53 53) u100 100),Z875,Z875⟩,(R u32 Z1595 32),(R u57 Z2502 57),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z4114,Z886,Z886⟩,(R (R u32 Z1609 32) u64 64),Z2548⟩,⟨⟨(R u71 Z309 71),Z3792,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1065 6),(R Z1822 u52 52),Z2786⟩,⟨⟨(R Z524 u91 91),Z3922,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1294 u25 25) u58 58),(R u56 (R u48 Z2028 48) 56),Z3199⟩,⟨⟨(R u7 Z688 7),(R Z4005 u53 53),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u89 Z1471 89),Z2311,Z3415⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3656,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,(R Z4135 u53 53),Z921,Z921⟩,(R u65 Z1673 65),Z2594⟩,⟨⟨(R u1 Z370 1),Z3839,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1103 70),Z1892,Z2823⟩,⟨⟨Z563,Z3943,Z563,Z563⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3246⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1497 32),(R Z2378 u112 112),Z3446⟩⟩,⟨⟨⟨Z161,Z3715,Z161,Z161⟩,⟨(R Z977 u52 52),Z4165,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1725,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z428,Z3876,Z428,Z428⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R u56 Z2863 56)⟩,⟨⟨(R Z601 u5 5),Z3965,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1388 32),Z2188,Z3321⟩,⟨⟨Z792,Z4047,Z792,Z792⟩,(R u32 Z1536 32),Z2396,Z3512⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3761,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1006,Z1763,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z469,Z3902,Z469,Z469⟩,Z1190,(R u7 Z1978 7),Z3095⟩,⟨⟨(R u6 Z641 6),Z3983,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,Z2253,Z3357⟩,⟨⟨Z849,Z4083,Z849,Z849⟩,Z1576,(R Z2433 u112 112),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3629,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z4120,Z895,Z895⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1074 6),Z1852,Z2797⟩,⟨⟨Z528,Z3928,Z528,Z528⟩,(R u89 Z1298 89),(R u57 Z2070 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1483 32),(R Z2326 u125 125),Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3663,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z945 u91 91),Z4147,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1695,Z2613⟩,⟨⟨(R u1 Z383 1),Z3858,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R Z1902 u69 69),Z2844⟩,⟨⟨Z571,Z3947,Z571,Z571⟩,(R u32 (R u27 Z1376 27) 32),Z2154,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,Z1514,(R u48 Z2383 48),Z3488⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3721,(R Z189 u100 100),(R Z189 u100 100)⟩,Z986,(R Z1742 u100 100),Z2677⟩,⟨⟨Z437,Z3880,Z437,Z437⟩,(R u71 Z1152 71),(R u70 Z1951 70),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z613,(R Z3969 u53 53),Z613,Z613⟩,(R u32 Z1392 32),(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨⟨(R u1 Z804 1),Z4053,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2408,Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3773,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1034,Z1783,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R u121 (R u89 Z1249 89) 121),(R u71 Z2000 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z3991 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2271 u100 100) u112 112),Z3375⟩,⟨⟨Z858,Z4088,Z858,Z858⟩,(R (R Z1585 u91 91) u96 96),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4125,Z902,Z902⟩,(R u1 Z1649 1),Z2579⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3828,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1089 70),(R (R Z1875 u5 5) u53 53),(R Z2803 u120 120)⟩,⟨⟨Z538,Z3934,Z538,Z538⟩,Z1309,(R u57 Z2078 57),Z3211⟩,⟨⟨(R u7 Z704 7),Z4015,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2361,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3672,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z4152,Z952,Z952⟩,Z1701,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3862,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u7 Z1124 7),(R u6 Z1915 6),Z2849⟩,⟨⟨Z577,(R Z3955 u100 100),Z577,Z577⟩,(R u32 (R u27 Z1380 27) 32),(R (R Z2164 u105 105) u122 122),Z3291⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4037,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1526,(R u48 Z2387 48),Z3498⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3735,(R u6 Z257 6),(R u6 Z257 6)⟩,Z997,Z1746,(R Z2695 u120 120)⟩,⟨⟨Z451,Z3884,Z451,Z451⟩,Z1158,(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨⟨Z625,Z3975,Z625,Z625⟩,Z1415,Z2205,Z3335⟩,⟨⟨(R u65 Z821 65),(R Z4058 u53 53),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),Z2422,Z3540⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3780,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1045,(R Z1794 u100 100),(R u56 Z2766 56)⟩,⟨⟨(R u27 Z486 27),Z3912,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u121 (R u89 Z1261 89) 121),Z2005,(R Z3104 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3995,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2289,Z3382⟩,⟨⟨Z868,(R Z4104 u100 100),Z868,Z868⟩,(R u32 Z1590 32),(R u57 Z2490 57),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z909 27),Z4130,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1656 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3832,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1097 70),Z1884,(R u56 Z2812 56)⟩,⟨⟨(R Z553 u44 44),Z3938,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u27 Z1339 27),Z2086,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4021,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1492 32),Z2372,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z973 u52 52),Z4157,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1710,Z2630⟩,⟨⟨Z421,Z3868,Z421,Z421⟩,(R u7 Z1130 7),(R Z1926 u46 46),(R Z2855 u120 120)⟩,⟨⟨Z583,Z3959,Z583,Z583⟩,(R u27 Z1384 27),Z2170,Z3317⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4042,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1531 u96 96),(R u48 Z2392 48),Z3505⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3757,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1001,Z1752,Z2729⟩,⟨⟨Z460,Z3897,Z460,Z460⟩,(R u56 (R u32 Z1172 32) 56),(R u7 Z1973 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3979,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨⟨(R u89 (R u65 Z832 65) 89),(R Z4078 u100 100),(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1550,(R Z2429 u112 112),Z3568⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3786,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1056 u69 69),Z1800,Z2771⟩,⟨⟨Z504,Z3918,Z504,Z504⟩,Z1286,(R u56 (R u48 Z2019 48) 56),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4001,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,(R (R Z2301 u46 46) u61 61),Z3388⟩,⟨⟨Z878,(R Z4110 u100 100),Z878,Z878⟩,(R u32 Z1599 32),(R u57 Z2503 57),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z4116,Z889,Z889⟩,(R (R u32 Z1610 32) u64 64),Z2551⟩,⟨⟨(R u71 Z310 71),Z3816,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1069 6),(R (R Z1823 u44 44) u52 52),Z2787⟩,⟨⟨(R Z525 u91 91),Z3925,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1295 u58 58),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3200⟩,⟨⟨(R u7 Z691 7),(R Z4006 u53 53),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2317,Z3417⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3658,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4137,Z928,Z928⟩,(R u65 Z1679 65),Z2606⟩,⟨⟨(R u1 Z373 1),Z3840,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1105,Z1895,Z2824⟩,⟨⟨Z566,Z3944,Z566,Z566⟩,(R (R u27 Z1347 27) u59 59),(R (R Z2141 u44 44) u58 58),Z3247⟩,⟨⟨(R u71 Z729 71),(R Z4027 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,(R Z2379 u112 112),Z3477⟩⟩,⟨⟨⟨Z162,Z3716,Z162,Z162⟩,⟨Z979,Z4166,Z979,Z979⟩,Z1727,(R Z2645 u123 123)⟩,⟨⟨Z431,Z3877,Z431,Z431⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R u56 Z2869 56)⟩,⟨⟨(R Z602 u5 5),Z3966,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),Z2398,Z3514⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3762,(R u70 Z276 70),(R u70 Z276 70)⟩,(R (R Z1027 u5 5) u53 53),Z1768,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z471,Z3903,Z471,Z471⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z1993 71),Z3096⟩,⟨⟨(R u6 Z644 6),Z3984,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1431,Z2259,Z3359⟩,⟨⟨Z852,Z4084,Z852,Z852⟩,(R (R Z1581 u91 91) u96 96),(R u48 Z2444 48),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z4121,Z896,Z896⟩,Z1640,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3825,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1076 6),Z1853,(R Z2800 u120 120)⟩,⟨⟨Z529,(R Z3929 u53 53),Z529,Z529⟩,(R u89 Z1300 89),(R u57 Z2072 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1484 32),(R (R Z2327 u105 105) u125 125),Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3665,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z948 u91 91),(R Z4148 u53 53),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1696,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3859,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),Z1905,Z2845⟩,⟨⟨Z574,Z3948,Z574,Z574⟩,(R u27 Z1377 27),Z2156,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1516,(R u48 Z2384 48),Z3489⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3722,(R Z190 u100 100),(R Z190 u100 100)⟩,Z987,(R Z1743 u100 100),Z2682⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,(R u71 Z1153 71),Z1952,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z616,(R Z3970 u53 53),Z616,Z616⟩,(R u32 Z1393 32),(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨⟨(R u1 Z808 1),Z4054,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1541 27) 32),Z2419,Z3521⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3775,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1037,Z1784,Z2753⟩,⟨⟨(R u27 Z477 27),Z3907,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 (R u89 Z1251 89) 121),(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),(R Z3992 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2274 u100 100) u112 112),Z3376⟩,⟨⟨Z860,Z4089,Z860,Z860⟩,(R Z1586 u91 91),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z903 27),Z4126,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u1 Z1650 1),Z2580⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3829,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1091 70),(R (R Z1876 u5 5) u53 53),(R Z2805 u120 120)⟩,⟨⟨(R Z550 u44 44),Z3935,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1312,(R u57 Z2080 57),Z3231⟩,⟨⟨(R u7 Z706 7),Z4016,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2362,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3674,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,(R Z4153 u53 53),Z954,Z954⟩,Z1704,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z405 65),Z3863,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R u6 Z1918 6),Z2850⟩,⟨⟨Z578,(R Z3956 u100 100),Z578,Z578⟩,(R u32 (R u27 Z1381 27) 32),(R (R Z2166 u105 105) u122 122),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u32 Z751 32),Z4038,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1528 u96 96),(R u48 Z2388 48),Z3500⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3737,(R u6 Z261 6),(R u6 Z261 6)⟩,Z998,Z1748,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z454,Z3885,Z454,Z454⟩,Z1163,(R u7 Z1967 7),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z627 u69 69),Z3976,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2214,Z3337⟩,⟨⟨(R u65 Z824 65),Z4060,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),Z2424,Z3563⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3782,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1048,(R Z1795 u100 100),(R u56 Z2767 56)⟩,⟨⟨(R u27 Z490 27),(R Z3915 u100 100),(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R u89 Z1263 89) u91 91),(R u48 Z2013 48),Z3158⟩,⟨⟨(R u70 Z673 70),Z3996,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R (R Z2297 u46 46) u61 61),Z3384⟩,⟨⟨Z870,(R Z4106 u100 100),Z870,Z870⟩,(R u32 Z1592 32),(R u57 Z2496 57),Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3652,Z35,Z35⟩,⟨Z911,Z4131,Z911,Z911⟩,(R u1 Z1659 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3833,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1099 70),Z1886,(R u56 Z2813 56)⟩,⟨⟨Z556,Z3940,Z556,Z556⟩,(R u27 (R Z1343 u25 25) 27),Z2117,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4022,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1493 32),Z2374,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z974 u52 52),(R Z4159 u53 53),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1715,Z2639⟩,⟨⟨Z424,Z3873,Z424,Z424⟩,Z1132,(R u70 Z1938 70),(R Z2856 u120 120)⟩,⟨⟨Z590,Z3960,Z590,Z590⟩,(R u27 Z1385 27),Z2181,Z3318⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4043 u53 53),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1533 u96 96),Z2393,Z3508⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3758,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1002,Z1754,Z2730⟩,⟨⟨Z463,Z3898,Z463,Z463⟩,(R u32 Z1174 32),(R u7 Z1974 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z633,Z3980,Z633,Z633⟩,(R (R Z1423 u91 91) u96 96),(R Z2221 u123 123),Z3352⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4079,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R u27 Z1552 27),(R Z2430 u112 112),Z3569⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3787,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1057,Z1803,(R Z2778 u53 53)⟩,⟨⟨Z507,Z3919,Z507,Z507⟩,(R (R Z1291 u25 25) u58 58),(R u48 Z2022 48),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u70 Z679 70),Z4002,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u89 Z1465 89),(R Z2302 u61 61),Z3390⟩,⟨⟨Z880,(R Z4111 u100 100),Z880,Z880⟩,(R u32 Z1601 32),(R Z2511 u53 53),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
