import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 139654889193596) (lf 6912548903) (lf 6912548903)) (lf 47834058006599) (lf 69826572574823)) (node (node (lf 1695889) (lf 12080685108) (lf 1695889) (lf 1695889)) (lf 15906349229) (lf 13893198023) (lf 1153058409375531192)) (node (node (lf 118208171532435) (lf 12482723857) (lf 118208171532435) (lf 118208171532435)) (lf 4228276247) (lf 1558295504352788506) (lf 3326223)) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (lf 516155) (lf 196819964190758) (lf 3277117))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (lf 1333091880732508196) (lf 1477224663142154308) (lf 140203907735759)) (node (node (lf 1712273) (lf 1917061) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 131955422757008) (lf 8523735103)) (node (node (lf 119309428007063) (lf 16107044881) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 1135028616763703452) (lf 3522841)) (node (node (lf 1318945) (lf 16107044936) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 132506789388457) (lf 3227975))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 1342104577880981547) (lf 129207314800843) (lf 1657386792662171696)) (node (node (lf 46730922074131) (lf 12080021511) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 1531270608053633044) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 126454038577176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466155389082) (lf 12913288354633530064926) (lf 3424553)) (node (node (lf 3422871587) (lf 15705227350) (lf 3422871587) (lf 3422871587)) (lf 4765294659) (lf 1071986469458493610) (lf 3342673))) (node (node (node (lf 1679505) (lf 3408255) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 14832771277) (lf 679987)) (node (node (lf 117108525703317) (lf 1916935) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 119311441649815) (lf 3211529)) (node (node (lf 4093878299) (lf 136350717116456) (lf 4093878299) (lf 4093878299)) (lf 68723570810925) (lf 195720318328868) (lf 3424565)) (node (node (lf 95119098552483) (lf 138553766936676) (lf 95119098552483) (lf 95119098552483)) (lf 55531042021443) (lf 132507057873069) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 56630687948871) (lf 69826572574767)) (node (node (lf 1433759) (lf 1089608) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 1712209) (lf 25502392380)) (node (node (lf 1253401) (lf 14227767313) (lf 1253401) (lf 1253401)) (lf 170428463464470) (lf 120960977551514) (lf 3227925)) (node (node (lf 2080595991) (lf 126456320278586) (lf 2080595991) (lf 2080595991)) (lf 516143) (lf 16040927463) (lf 3440961))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 101716705222821) (lf 1477224663142137864) (lf 140203773485231)) (node (node (lf 3422724115) (lf 16644087928) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 5704933395) (lf 140754603065534)) (node (node (lf 6789122479188201341064) (lf 16912449553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455804051482) (lf 745551) (lf 3277083)) (node (node (lf 2214830105) (lf 117661971955796) (lf 2214830105) (lf 2214830105)) (lf 139650796044446) (lf 1080992019110461608) (lf 3408201))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204227498147) (lf 1679437) (lf 132507192107185)) (node (node (lf 46731190542357) (lf 589831) (lf 46731190542357) (lf 46731190542357)) (lf 1080961229026295952) (lf 119311307415701) (lf 3227907)) (node (node (lf 120407060603027) (lf 138548666662936) (lf 120407060603027) (lf 120407060603027)) (lf 4094124061) (lf 1925349) (lf 3195179)) (node (node (lf 1368227) (lf 139652339056726) (lf 1368227) (lf 1368227)) (lf 11880072519325024026691) (lf 62129722662957) (lf 3375445))) (node (node (node (lf 1417373) (lf 3539327) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 15906611405) (lf 3080313)) (node (node (lf 7822122132367603810436) (lf 16643981319) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387141674136125460) (lf 118761685827734) (lf 3326217)) (node (node (lf 10805813403) (lf 12080185396) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 15906709733) (lf 3359031)) (node (node (lf 99517413531813) (lf 136354877866086) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 139104396091621) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 118211393151171) (lf 13503584177088541343790)) (node (node (lf 1187857) (lf 14362386518) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 5436448841) (lf 141304224653501)) (node (node (lf 18143619751945) (lf 14630469649) (lf 18143619751945) (lf 18143619751945)) (lf 101716973658265) (lf 139103053766869) (lf 3227927)) (node (node (lf 516127) (lf 138550948364346) (lf 516127) (lf 516127)) (lf 8523341855) (lf 15503777959) (lf 3547567))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 128105521225897) (lf 1486237360290627659) (lf 9372026984762365821102)) (node (node (lf 5570256915) (lf 17046741118) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 6107586627) (lf 141304359002361)) (node (node (lf 7969822190145161576584) (lf 92369177608216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 1040471) (lf 3195173)) (node (node (lf 88521290514576) (lf 15705210964) (lf 88521290514576) (lf 88521290514576)) (lf 4228259873) (lf 131407546245323) (lf 3539273))) (node (node (node (lf 368657) (lf 3391869) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 7315529805) (lf 141303419314385)) (node (node (lf 83418980732527781374738436) (lf 14362001415) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 118761551593620) (lf 3350935)) (node (node (lf 120409073901723) (lf 11274879016) (lf 120409073901723) (lf 120409073901723)) (lf 68723570860085) (lf 1892547) (lf 3391789)) (node (node (lf 55528088969251) (lf 131956025983066) (lf 55528088969251) (lf 55528088969251)) (lf 13624729795) (lf 68726792429613) (lf 3490133))) (node (node (node (lf 253969) (lf 1187845) (lf 253969) (lf 253969)) (lf 11611234469) (lf 663631) (lf 141303956185305)) (node (node (lf 1677910035) (lf 17046683655) (lf 1677910035) (lf 1677910035)) (lf 101716973625493) (lf 136903762043033) (lf 3260685)) (node (node (lf 10805813397) (lf 125356405981236) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 15906676901) (lf 3506487)) (node (node (lf 8412490009117514285188) (lf 16644915320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377182403) (lf 139104396091565) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 1035941177349128326) (lf 132507192090799)) (node (node (lf 663569) (lf 15301910628) (lf 663569) (lf 663569)) (lf 7449600047) (lf 101553901283135817486237712) (lf 140754468831420)) (node (node (lf 1261025489527668744) (lf 15435874321) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101716906541208) (lf 139103053717709) (lf 3408153)) (node (node (lf 10671579287) (lf 14630469704) (lf 10671579287) (lf 10671579287)) (lf 69823216705583) (lf 136905372803303) (lf 3195205))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 129206375243971) (lf 62129856946225)) (node (node (lf 10403111059) (lf 10200743943) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 46734814781461) (lf 141304291885304)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 104466222637226) (lf 6107619407) (lf 3227943)) (node (node (lf 2617548835) (lf 139652204838996) (lf 2617548835) (lf 2617548835)) (lf 1441185969645944864) (lf 16040943819) (lf 3342667))) (node (node (node (lf 630829) (lf 3506557) (lf 630829) (lf 630829)) (lf 1417261) (lf 13758980293) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 15301640199) (lf 99516339626131) (lf 99516339626131)) (lf 3959840803) (lf 5839151175) (lf 3514795)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 4094074909) (lf 1053968771944300706) (lf 3260721)) (node (node (lf 55528894308389) (lf 126459138850916) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692867) (lf 13429788191944442740780) (lf 3473751))) (node (node (node (lf 647215) (lf 10201636888) (lf 647215) (lf 647215)) (lf 12685025453) (lf 909391) (lf 140754200363224)) (node (node (lf 5838725143) (lf 11274616849) (lf 5838725143) (lf 5838725143)) (lf 101167217803412) (lf 136354006220952) (lf 3211535)) (node (node (lf 14832345237) (lf 136351522422836) (lf 14832345237) (lf 14832345237)) (lf 1135011022429913244) (lf 1062977070777794724) (lf 3440955)) (node (node (lf 2751782947) (lf 138554572243056) (lf 2751782947) (lf 2751782947)) (lf 1026937276495052932) (lf 9298240007368016167084) (lf 3424613))))) (node (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (lf 3154436131) (lf 56630151028807) (lf 62129856897103)) (node (node (lf 1302663) (lf 12482723845) (lf 1302663) (lf 1302663)) (lf 8707709976289488486564) (lf 16040714443) (lf 2072701)) (node (node (lf 711652314142883974) (lf 12483436602) (lf 711652314142883974) (lf 711652314142883974)) (lf 3422871575) (lf 121510733373595) (lf 3522835)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 196819494158374) (lf 3350935))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (lf 1333088032240467976) (lf 12101424440460528091144) (lf 140203907735727)) (node (node (lf 1204243) (lf 16107044869) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 5839167571) (lf 210015244632126)) (node (node (lf 119307280490633) (lf 16107315312) (lf 119307280490633) (lf 119307280490633)) (lf 34638710399027) (lf 1135028616763637916) (lf 3162395)) (node (node (lf 2214846489) (lf 16643981384) (lf 2214846489) (lf 2214846489)) (lf 140200551866527) (lf 136904835899561) (lf 3260743))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 129207314768067) (lf 1657386792661942320)) (node (node (lf 46731190509587) (lf 12080701492) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 186922681532436) (lf 3187075)) (node (node (lf 10404369013426501156891) (lf 15704719384) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1548349) (lf 663585) (lf 3457321)) (node (node (lf 10699336765825203077155) (lf 131955757547606) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 5033730115) (lf 1941613) (lf 3195219))) (node (node (node (lf 1286277) (lf 3441023) (lf 1286277) (lf 1286277)) (lf 4094042157) (lf 15906513101) (lf 24830951474)) (node (node (lf 117110136316053) (lf 1917063) (lf 117110136316053) (lf 117110136316053)) (lf 29140480991253) (lf 14497276102) (lf 3227913)) (node (node (lf 2214830101) (lf 138549740404776) (lf 2214830101) (lf 2214830101)) (lf 68723570810909) (lf 195719848296484) (lf 3473717)) (node (node (lf 99517145063587) (lf 139653278580836) (lf 99517145063587) (lf 99517145063587)) (lf 46734412161093) (lf 139104127639781) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 98530627489893313900199942) (lf 69826438291535)) (node (node (lf 1695903) (lf 14227767301) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 5436465225) (lf 208915598770236)) (node (node (lf 18143619768341) (lf 14228267092) (lf 18143619768341) (lf 18143619768341)) (lf 170427658059798) (lf 120960977551514) (lf 3277077)) (node (node (lf 4228112411) (lf 15704997946) (lf 4228112411) (lf 4228112411)) (lf 516127) (lf 15638257863) (lf 3473729))) (node (node (node (lf 1351813) (lf 3506545) (lf 1351813) (lf 1351813)) (lf 128104984289445) (lf 1663051) (lf 140203773452495)) (node (node (lf 5570207763) (lf 16912449541) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 6107619411) (lf 17181958334)) (node (node (lf 7969714099905612644488) (lf 16912621692) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455803985946) (lf 1040475) (lf 3391779)) (node (node (lf 2214830105) (lf 119860995244116) (lf 2214830105) (lf 2214830105)) (lf 139650795946142) (lf 1117020816129425576) (lf 3424585))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (lf 129205167038635) (lf 5167996997) (lf 141303419363561)) (node (node (lf 46732801155093) (lf 1105992) (lf 46732801155093) (lf 46732801155093)) (lf 434227) (lf 121510330671253) (lf 3260675)) (node (node (lf 120409073885339) (lf 139648178307096) (lf 120409073885339) (lf 120409073885339)) (lf 8389107771) (lf 1876163) (lf 3244331)) (node (node (lf 1400995) (lf 125358956118106) (lf 1400995) (lf 1400995)) (lf 13356277955) (lf 68727060930637) (lf 3391829))) (node (node (node (lf 1679517) (lf 1105925) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 8707854109071898132676) (lf 3080313)) (node (node (lf 7822230220957683957892) (lf 16644104312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387137825643986964) (lf 14430027926) (lf 3178765)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 15638241477) (lf 3408183)) (node (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 132507057823949) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 127008023044291) (lf 13503584176538181550126)) (node (node (lf 139273) (lf 14630469637) (lf 139273) (lf 139273)) (lf 7449468971) (lf 62127843418185) (lf 141304224522429)) (node (node (lf 1261025489527685140) (lf 14630920282) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280873) (lf 121510733455517) (lf 3277079)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 4228341807) (lf 1071984270166769830) (lf 3391811))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 120410416455883) (lf 9372026984762097385646)) (node (node (lf 82814444134824463330082835) (lf 1187847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719401) (lf 6107586579) (lf 141304359002353)) (node (node (lf 7969822190145161560200) (lf 98966247473176) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 712735) (lf 3227941)) (node (node (lf 88521290481808) (lf 131955623329876) (lf 88521290481808) (lf 88521290481808)) (lf 4094042145) (lf 15906726091) (lf 3162443))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 7315497029) (lf 141303419314353)) (node (node (lf 83418980840616371454885892) (lf 14362402902) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 483379) (lf 120960574849172) (lf 3416479)) (node (node (lf 120409073868947) (lf 116559507521576) (lf 120409073868947) (lf 120409073868947)) (lf 68723570860077) (lf 1892515) (lf 3178801)) (node (node (lf 55528894275619) (lf 136354072559706) (lf 55528894275619) (lf 55528894275619)) (lf 1630403) (lf 13429788193594314358828) (lf 3539285))) (node (node (node (lf 385041) (lf 1089553) (lf 385041) (lf 385041)) (lf 12684992683) (lf 647243) (lf 141303956185273)) (node (node (lf 2080579607) (lf 17046757502) (lf 2080579607) (lf 2080579607)) (lf 103915996881045) (lf 136903762026649) (lf 3293453)) (node (node (lf 12684894365) (lf 126455917625396) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 15369543845) (lf 3522871)) (node (node (lf 8412526037914533249156) (lf 16913350780) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377247941) (lf 139104127590605) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 1035945575395639430) (lf 140203907735783)) (node (node (lf 1187977) (lf 15435874309) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 132505178595533) (lf 140754468700348)) (node (node (lf 101715094462613) (lf 15436226662) (lf 101715094462613) (lf 101715094462613)) (lf 136351858458792) (lf 139103053717661) (lf 3424537)) (node (node (lf 12819095707) (lf 15301640264) (lf 12819095707) (lf 12819095707)) (lf 69823216705567) (lf 132506789404841) (lf 3342661))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 129207314784459) (lf 62129856716849)) (node (node (lf 84672462880915) (lf 10201653272) (lf 84672462880915) (lf 84672462880915)) (lf 7583703081) (lf 186922681647172) (lf 141304291885296)) (node (node (lf 50031738740763) (lf 117657945423896) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637210) (lf 8523571287) (lf 3309863)) (node (node (lf 2885984291) (lf 119861129461846) (lf 2885984291) (lf 2885984291)) (lf 175926021586976) (lf 16040943787) (lf 3391821))) (node (node (node (lf 9887797121271134814212) (lf 3539325) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703019) (lf 14832738507) (lf 9445818464107209818288)) (node (node (lf 117108525670547) (lf 15301927012) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 5839151127) (lf 3547567)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 8389107765) (lf 1876069) (lf 3309873)) (node (node (lf 55528894341157) (lf 15705342052) (lf 55528894341157) (lf 55528894341157)) (lf 55530236715075) (lf 132507057873125) (lf 3490135))) (node (node (node (lf 9961593105864873607174) (lf 11274616837) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906250925) (lf 14027448523) (lf 140754200363192)) (node (node (lf 84023517438318590189256710) (lf 11275477032) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 136354006204568) (lf 3244303)) (node (node (lf 14832607389) (lf 138550545711156) (lf 14832607389) (lf 14832607389)) (lf 1135011022429847708) (lf 1892455) (lf 3506491)) (node (node (lf 56627600613411) (lf 139654083887216) (lf 56627600613411) (lf 56627600613411)) (lf 1630279) (lf 8855504637150434525356) (lf 3457381))))) (node (node (node (node (node (lf 548899) (lf 3424615) (lf 548899) (lf 548899)) (lf 56628003266595) (lf 56630687899719) (lf 62129856897071)) (node (node (lf 1433735) (lf 12483338298) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 16040714439) (lf 25502392428)) (node (node (lf 963857191877664902) (lf 589841) (lf 963857191877664902) (lf 963857191877664902)) (lf 4228177943) (lf 14765744330) (lf 3178773)) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 1612349146650951718) (lf 3375425))) (node (node (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (lf 1333091880732508168) (lf 1477220814650114056) (lf 140203773485287)) (node (node (lf 1543675923) (lf 16107217008) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 6107603027) (lf 141304358887615)) (node (node (lf 119309428007061) (lf 16643981329) (lf 119309428007061) (lf 119309428007061)) (lf 94902964506261946789871642) (lf 1135028616360984732) (lf 3195163)) (node (node (lf 2214846489) (lf 16912449608) (lf 2214846489) (lf 2214846489)) (lf 105015844126878) (lf 136905372803241) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 3473785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129204361732267) (lf 981897982156300482) (lf 1657386792527724592)) (node (node (lf 46732801122323) (lf 12482723847) (lf 46732801122323) (lf 46732801122323)) (lf 797232803100295312) (lf 121510599237829) (lf 3195139)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 4094124085) (lf 23622975520) (lf 3522857)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 68727060930661) (lf 3277139))) (node (node (node (lf 1417349) (lf 3473791) (lf 1417349) (lf 1417349)) (lf 7315267629) (lf 14832738501) (lf 2039929)) (node (node (lf 117110136348821) (lf 16107044871) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 14497276054) (lf 3260681)) (node (node (lf 4093911069) (lf 139649252048936) (lf 4093911069) (lf 4093911069)) (lf 95509714816837451367415836) (lf 1603340847750348836) (lf 3506485)) (node (node (lf 99517413499043) (lf 15705358438) (lf 99517413499043) (lf 99517413499043)) (lf 55530505183301) (lf 139104127639757) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 96218610196643) (lf 98531217785703672605851654) (lf 69826438291503)) (node (node (lf 1695919) (lf 14228168788) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 62127843434569) (lf 208915598770236)) (node (node (lf 13745439023113) (lf 14362001425) (lf 13745439023113) (lf 13745439023113)) (lf 170428463366166) (lf 14698496154) (lf 3162391)) (node (node (lf 253979) (lf 131953878499386) (lf 253979) (lf 253979)) (lf 1040447) (lf 131407277777095) (lf 3506497))) (node (node (node (lf 1613957) (lf 3539313) (lf 1613957) (lf 1613957)) (lf 128105521160357) (lf 43435877294147) (lf 140203773452463)) (node (node (lf 1812127763) (lf 16912523388) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 5839151171) (lf 140754603065534)) (node (node (lf 7969822190145161576596) (lf 17046683665) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584825526706189451290) (lf 745503) (lf 3522851)) (node (node (lf 270365) (lf 125358553464916) (lf 270365) (lf 270365)) (lf 4228358193) (lf 1117024664621465768) (lf 3457353))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (lf 102816082649251) (lf 7315497035) (lf 141303419347177)) (node (node (lf 46732801187861) (lf 14227767303) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 120960776315076) (lf 3285391)) (node (node (lf 102815008776339) (lf 98967321215016) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504365) (lf 1876131) (lf 3260715)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 68727060930605) (lf 3424597))) (node (node (node (lf 1679533) (lf 1089543) (lf 1679533) (lf 1679533)) (lf 90673421238059478307651620) (lf 1695823) (lf 3080313)) (node (node (lf 7822230220957885309060) (lf 16912449543) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464594523139899412) (lf 136903762043093) (lf 3195149)) (node (node (lf 12684861595) (lf 117659824472116) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 15638241445) (lf 3424567)) (node (node (lf 125906229469349) (lf 139653412798566) (lf 125906229469349) (lf 125906229469349)) (lf 97926681079912863791333380) (lf 132507057823917) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 127008023109831) (lf 140203907735787)) (node (node (lf 270353) (lf 14630821978) (lf 270353) (lf 270353)) (lf 4228243495) (lf 7583965261) (lf 139104127525053)) (node (node (lf 1261021641035644936) (lf 15301640209) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280857) (lf 139103053766861) (lf 3293463)) (node (node (lf 10805829783) (lf 14227767368) (lf 10805829783) (lf 10805829783)) (lf 4228341791) (lf 132506789404901) (lf 3490115))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 129206509478091) (lf 1974385)) (node (node (lf 10134659219) (lf 1105937) (lf 10134659219) (lf 10134659219)) (lf 7583703087) (lf 102157552558725185994768402) (lf 141304358969585)) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (lf 103916399583387) (lf 1040463) (lf 3309861)) (node (node (lf 88521156264080) (lf 136353669906516) (lf 88521156264080) (lf 88521156264080)) (lf 175926021685296) (lf 15906726059) (lf 3195211))) (node (node (node (lf 368669) (lf 3441021) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 12249124497688531386436) (lf 9445818464107210014928)) (node (node (lf 99516071190675) (lf 14630469639) (lf 99516071190675) (lf 99516071190675)) (lf 417827) (lf 990910679573102740) (lf 3449251)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860061) (lf 1925315) (lf 3211569)) (node (node (lf 29140078370853) (lf 138553095848026) (lf 29140078370853) (lf 29140078370853)) (lf 1663171) (lf 13429734148748914294828) (lf 3359063))) (node (node (node (lf 647185) (lf 1187973) (lf 647185) (lf 647185)) (lf 15906218155) (lf 647239) (lf 141303956054201)) (node (node (lf 5838675991) (lf 10200743953) (lf 5838675991) (lf 5838675991)) (lf 103366442524836) (lf 136354006221012) (lf 3326221)) (node (node (lf 14832378013) (lf 15704948788) (lf 14832378013) (lf 14832378013)) (lf 851282596235411612) (lf 128108474179749) (lf 3359035)) (node (node (lf 8412526040113556504708) (lf 17047568510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 954875284410613892) (lf 139104127590573) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 40136939708425) (lf 132507192058063)) (node (node (lf 1319057) (lf 15436128358) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 114912791199888) (lf 139104060407996)) (node (node (lf 119307280507029) (lf 1916945) (lf 119307280507029) (lf 119307280507029)) (lf 136351858458776) (lf 1135028616763703500) (lf 3473689)) (node (node (lf 12819095703) (lf 15435874376) (lf 12819095703) (lf 12819095703)) (lf 8523341871) (lf 136904835915945) (lf 3162439))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 120410416439491) (lf 62129722499121)) (node (node (lf 1220629) (lf 11274616839) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 186922681647124) (lf 141304291852528)) (node (node (lf 50031738707987) (lf 119856968712216) (lf 50031738707987) (lf 50031738707987)) (lf 855787295844155546) (lf 6107619359) (lf 3375401)) (node (node (lf 3422855203) (lf 125358687682646) (lf 3422855203) (lf 3422855203)) (lf 175925887369248) (lf 131407411765419) (lf 3178833))) (node (node (node (lf 1286289) (lf 3359103) (lf 1286289) (lf 1286289)) (lf 3020251173) (lf 15906480331) (lf 9445818464106941382832)) (node (node (lf 117110136283283) (lf 15435874311) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 5839052823) (lf 3383707)) (node (node (lf 2214830107) (lf 15704850472) (lf 2214830107) (lf 2214830107)) (lf 8389107757) (lf 59930162274341) (lf 3375413)) (node (node (lf 88253503491431971867082756) (lf 131956697071716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412128323) (lf 139104396091627) (lf 3539287))) (node (node (node (lf 1302673) (lf 11275378728) (lf 1302673) (lf 1302673)) (lf 12684992677) (lf 14027448519) (lf 140754200232120)) (node (node (lf 118207768879251) (lf 12080021521) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163456660) (lf 1794139) (lf 3260687)) (node (node (lf 8117414157133615939732) (lf 139650057355316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022027194524) (lf 61029808136231) (lf 3522875)) (node (node (lf 3154452519) (lf 138555109113976) (lf 3154452519) (lf 3154452519)) (lf 47833655337027) (lf 9298240007367613317292) (lf 3506533))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912532515) (lf 56630687883331) (lf 69826572574799)) (node (node (lf 1695879) (lf 589829) (lf 1695879) (lf 1695879)) (lf 3288719403) (lf 1071971074416656582) (lf 208915598770236)) (node (node (lf 963857191810515078) (lf 1187912) (lf 963857191810515078) (lf 963857191810515078)) (lf 170428463464486) (lf 14765744282) (lf 3195157)) (node (node (lf 270367) (lf 125356808634426) (lf 270367) (lf 270367)) (lf 8523341883) (lf 1612349146650951718) (lf 3408193))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (lf 1333091880732491784) (lf 1477224663142154248) (lf 140203773485263)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 5704933443) (lf 17181958382)) (node (node (lf 119309428072601) (lf 16644186232) (lf 119309428072601) (lf 119309428072601)) (lf 11584834534455804051498) (lf 745559) (lf 3244315)) (node (node (lf 270367) (lf 17046683720) (lf 270367) (lf 270367)) (lf 139650796044462) (lf 1117024664621465828) (lf 3375433))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102815948431523) (lf 1053955576194228418) (lf 132507192107241)) (node (node (lf 29139004497941) (lf 12483354682) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026328720) (lf 121510599237781) (lf 3219847)) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (lf 4094124077) (lf 1892581) (lf 3162411)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 5570617411) (lf 62129722662989) (lf 3342675))) (node (node (node (lf 1679493) (lf 3506559) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 15906480325) (lf 3080313)) (node (node (lf 6641530511650192507012) (lf 16107233392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136125476) (lf 118761685827734) (lf 3293449)) (node (node (lf 4093878293) (lf 102266661453876) (lf 4093878293) (lf 4093878293)) (lf 103916399665325) (lf 1603340847750348836) (lf 3522869)) (node (node (lf 125906229436579) (lf 131956831289446) (lf 125906229436579) (lf 125906229436579)) (lf 55531042054213) (lf 139104127639725) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 98531217821735768159698950) (lf 13503521126143398363182)) (node (node (lf 927837191354318982) (lf 14362001413) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 7583965263) (lf 141304224653533)) (node (node (lf 18143619768329) (lf 14362484822) (lf 18143619768329) (lf 18143619768329)) (lf 1396149972701069334) (lf 121510733455565) (lf 3211543)) (node (node (lf 253975) (lf 136351925076026) (lf 253975) (lf 253975)) (lf 8523341871) (lf 16040911047) (lf 3522881))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 128104447385737) (lf 1486230763086635074) (lf 8855513644349823500462)) (node (node (lf 5570224147) (lf 17046683653) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 5839151123) (lf 17114710206)) (node (node (lf 7969822186296669536392) (lf 17046839422) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834533905444192282) (lf 712783) (lf 3178789)) (node (node (lf 270361) (lf 126458065109076) (lf 270361) (lf 270361)) (lf 4228358177) (lf 16040960235) (lf 3490121))) (node (node (node (lf 237585) (lf 3375485) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 5436448837) (lf 141303419347121)) (node (node (lf 83417800140907063963435012) (lf 14228185172) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 120960776315028) (lf 3326211)) (node (node (lf 120407194820755) (lf 102265856147496) (lf 120407194820755) (lf 120407194820755)) (lf 33539064504349) (lf 1925351) (lf 3309867)) (node (node (lf 29139809902627) (lf 15705260122) (lf 29139809902627) (lf 29139809902627)) (lf 1614019) (lf 68726792429645) (lf 3473749))) (node (node (node (lf 918828892453732484) (lf 1106053) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 5436465223) (lf 3080313)) (node (node (lf 1237015) (lf 16912539772) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 119311441764505) (lf 3244301)) (node (node (lf 14832345243) (lf 119858847760436) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 15906676933) (lf 3473719)) (node (node (lf 125906229502117) (lf 16108044400) (lf 125906229502117) (lf 125906229502117)) (lf 117111747289283) (lf 139104396091597) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3162479) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 963883583311200390) (lf 132507192090831)) (node (node (lf 401425) (lf 15301640197) (lf 401425) (lf 401425)) (lf 7449468967) (lf 7583965257) (lf 140754468831452)) (node (node (lf 1261025489527685128) (lf 15302008932) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614182553) (lf 139103053766813) (lf 3375385)) (node (node (lf 12819112095) (lf 14362001480) (lf 12819112095) (lf 12819112095)) (lf 8523341883) (lf 136904835916005) (lf 3178821))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 120410282221763) (lf 62129856946257)) (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 1744981) (lf 141304224751857)) (node (node (lf 32437673631771) (lf 10201137176) (lf 32437673631771) (lf 32437673631771)) (lf 105015911211163) (lf 1040415) (lf 3211559)) (node (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 175926021685280) (lf 130307900137643) (lf 3244363))) (node (node (node (lf 630813) (lf 3473789) (lf 630813) (lf 630813)) (lf 1053944579064422562) (lf 14027432139) (lf 9445818464107210014896)) (node (node (lf 117108257235091) (lf 14630838362) (lf 117108257235091) (lf 117108257235091)) (lf 417811) (lf 1761367) (lf 3482023)) (node (node (lf 981871590655615122) (lf 119858042454056) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094074925) (lf 1925283) (lf 3244337)) (node (node (lf 55528357437477) (lf 139652607492186) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 13429788193594314162220) (lf 3424599))) (node (node (node (lf 385055) (lf 10200743941) (lf 385055) (lf 385055)) (lf 11879686309) (lf 7449731143) (lf 136904835801273)) (node (node (lf 5838659603) (lf 10201735192) (lf 5838659603) (lf 5838659603)) (lf 103366442524820) (lf 119311374647448) (lf 3162383)) (node (node (lf 12684861589) (lf 131953475846196) (lf 12684861589) (lf 12684861589)) (lf 1135011022429913260) (lf 130307497435301) (lf 3391803)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 1026932878448541828) (lf 9298240007368016167116) (lf 3391845)))) (node (node (node (node (lf 73733) (lf 3342703) (lf 73733) (lf 73733)) (lf 26940786647049) (lf 44535120453641) (lf 132507192058031)) (node (node (lf 1450129) (lf 1916933) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 131955422773392) (lf 2089087)) (node (node (lf 119307280507017) (lf 1917073) (lf 119307280507017) (lf 119307280507017)) (lf 136351858360472) (lf 995415378645057692) (lf 3490073)) (node (node (lf 855771900802187414) (lf 1917000) (lf 855771900802187414) (lf 855771900802187414)) (lf 8523341855) (lf 136905372803301) (lf 3211591))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 1342097980676988962) (lf 129206509461699) (lf 1657386792662171728)) (node (node (lf 29138736029715) (lf 11275395112) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849709) (lf 1531270608053633044) (lf 141304157634800)) (node (node (lf 10404224882845128286226) (lf 125354526933016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366643761306) (lf 8523571231) (lf 3408169)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 15772246187) (lf 3211601))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (lf 4094009387) (lf 14027432133) (lf 9445818463007429755056)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 1540278906820018198) (lf 3178761)) (node (node (lf 1946378261) (lf 131952670539816) (lf 1946378261) (lf 1946378261)) (lf 8389107741) (lf 195720318328900) (lf 3391797)) (node (node (lf 88255274378863047984037892) (lf 136354743648356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530505150531) (lf 132507057873101) (lf 3391835))) (node (node (node (lf 1433745) (lf 12080021509) (lf 1433745) (lf 1433745)) (lf 15906218149) (lf 16040730831) (lf 136904768684216)) (node (node (lf 118208171548823) (lf 12080783412) (lf 118208171548823) (lf 118208171548823)) (lf 4228276263) (lf 6107586587) (lf 3293455)) (node (node (lf 1302559) (lf 12482838586) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 196819964190790) (lf 3178813)) (node (node (lf 56628003282983) (lf 139654620758136) (lf 56628003282983) (lf 56628003282983)) (lf 56629748359235) (lf 1957999) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x247a5f9c125024202ea5f8c015002e15625f7c54f123d2fb610088fa97b72f6c48f4beb945a247a530c8b710ea15445304b05960a21025f4c3430d112f9e15d822497cb01fc02f830b061208041bf838d0702246c49789030d520d04312825497c71f5441e4be185960ba25efc07f00fa2f761b583a497b7028404f86150bba196a5ecc2bb0c812f5e25184ba97ab2b2c1844bd38bfe1a9a5e8c3130cf52f3e298892e979b128c25e4a5394a615825e5c4470a192f263598698978f1acc34b478f876e1b6e36d878e978b13c448388f7035e2d9a5e1c1af02252f061698308941b28343fc4bbf892e18fa5dec4970c892eee202858297730c1c10c83b4976f0f942af4bb587b60ff42124bb381ea2ec61c08308975f0f5c2694bad8b861a725d5c2010b052ea625384a914512e9e2cc86b70cf52e963b4885f0e2d2a36546871a974713b448383e712152e860d480c702251b1642686c4973f06bc1de4b9d835a28c6518807a97370fec26f4b9981ea137a5cbc26704c20ef25cac405092e18fc4108a2190be28825c9c2cb06112e460d3838b07752e3e189823a971b128c4874b8b818e0ba25c4c345076d2e1e166834505cd1bae375805a8d8714ac3614b85941e21025c1c4a31703032c25e4b7f87ce157a361c50512251b0636186c096f72dec4234b7d90b22dee55a84bc96f3032c1744b7787ce157c55784ba8f6701ec30786ff0fc620721bcc84b0f650dde1bc806906ed2dd634d86990a362bea5b9c68916e3213c5b7c6dd10ba286a5b6ca5908892dae23283f496d300ec01f84eb11a52d9e021811896cb272427689b896c714ac4e94b618a1a141427580b90a2e055251ac51714692d7e1a182f696bb13bc2734b5b87020eda5accac1097d2d5e57986668f5b20a43d64b55954a20fa5a9c38d0d452d4634d86990a2e287a5a7c3150cf92d3618a867a96971a145a4ca99109d2d1e278867e968b18545314b4390be1fd25a0c35b0d111f5e42187d68fab217c3ea4b3f8576089a59eca6b0fe92cee2cf8b2c9673169435d4b37880a15fa59ac0dd02a602ea593c02300420b2c55c4a97804a007c54b471f804a00842614701964e229c010801f0cd6211c36c871f16491b4603d86d10e012c9e07a8b2696670d441944b319002217c3d34b2f82a61432596cb1b112d2c2658484c296571f2c42987e896530f2c20c4b27911e03bc0128021003e06bc08c87190da61f2c53384c311152c960d7811896470dac34e4b2182a60d022f5c5eb00dd1d1636d87448e83210c3a04b1f96321a2258ecab114d12c6e01280230ac52bee2f78afa963328343b04b17941a1f3258ac6010afd2c4e3008580962318ac3534b0f95321f9a586c75f0e312c2e154808e96131f34583c545160b1b543f54b038b3219e2580c3fb0afd2bfe3c3875f90a61d7a57ec8530fed2bee2f8806e95f31fc438f4af794d61f9a577caef0cd12bd63b4885f0f092bce36a884095e31d4c391c84b0e452bbe42088430f112bb623c86a28df301ec0a086f90e4b213439246c780f61be436387250a560502575c5c50ac12ba61b5833a95c700940108ae295cf2114525858095cb0fcc0374ae3894612fa3a1c34b0d111b5e36b874295c311042864adf8bea01ba56ec61b0d512b6e3368ad98d122b5e41f8ad590a62142569c6d310a21a22568c4ed0cfd2b3e276867c94eb00940108a74959b1ea42144acb94461d72564c6d310052b1e1838a87950e1da2562ca5105cd2b0e221850c8ecf1b6c3b34ac1957a1f2a55fc6dd10ba1a8a55ec6d3157720fc3354a9b953619aa55cc66d107e2ade429875f05d52ad636c87d095670fec2734ab1897e2abe3fd88290f9d2ab61758aab8fa22aa63f88764954f1ea4552c8530f952a8e189867e9543290c3b14a9f8c022a7633786a3153720f454cc85f10b92a5e24b8428952b15fc549ca6b10792a462b18a5394a619b2547c841151b210c4124a8b8d9a0502544c4030afd1ce641d87388eeb1b743ba4a878dba2a1641e866c95070b34540c02300420baa53fc5970cf129f630386a28f5f1b643d74a7b908a19b253cc5e30d3129de20484790afd1e8641d87a094eb129425f4a518cda29443af474d894a222a366c7290d9a1d3411f4a738e52206c3a64a71859a0d441734a6f85960804175858314db1d74535c85f100129a61f3856294b3116c52c4a6789da1392085c2cb10ba218c36e86d50eba1e143b682e9076e042c1844a65890a0ab40474a638d6a1a9a530c5530035297e22e827500dd29762c082211002296e42f873c94b3117434b4a578c42295635986a694a71fdc528c853107d293e07c80f7142929363b78a4b9052201a524c0bd0979291e1d186ae948b054c2834a438dae1fea520c0f5061128fe1f384ba947b08041834a3b8da61d7c1744a398da61f2c25e4a37818a12f2513c00703b6289a51ac51500dd28ce1b78a1e94631be4517c05b0ddb1b1c37646c18d82001a516c5550aae006a515c0cd1453001c513c05b0d82212c3754a25907a288e42f8768944320042bf4a1f8bce17940374a1d8882141250dc3970d4528662e28a1786b61a1a50ac2070412284e003807b0d8a213437c4a118df201ea507c685141b1b5442a4a0b8cc619a4417885f1079282606e84d0940f078c17c4a0581c61342501c029016e05ac0aa807d00dd) (q (ReplayFast.packedGroup 6 0x248c49780ef14c20c243b9879110d2325a530c2cb05a623fc481831514c1201e4878827124e2fac27284e3071a19f433c858b07f603bc03e88b7123632740818315062e23fc47d82cb04020c243b78829100e16146368c7e993b22dc04080170831326e0ec8a6e97d72fac4138927121e017403084ed0a4930d61c08a9c97f70e3454e4beb8da6243c2728bfb10ea22dc61a80fd17d530d6272807d10ea22dc0408061020602d426884e5002e2d842a483f6960f16fc2864a9d8596304c5a048518cc212f2420c42710aa1eae42187aa904f243c54e8b07125e24ac4138923186a19ac050809f107e2104429884310a2218c34285c30cb617fc5a94c35960e30d2609c8550eda0c2254ec90f104e248c583892f182613ac077838d00fe01f443a88b7153a1a4c1d5866b107a217c3b48309123e0b4c4818a2d01fa298254ec92f18da2a7260fc7910ee5304e41389231826307a64cc84310c61a8a60fc8b70102247c2aa84189827162c2c78c12960f209c4918c1f160d321e1fd8c5181de13aa583c827124631045834b61802e02e45e54b079256199c41f885310a21a9c580c743190d2a1e62883a4904f2a1c4138907092e13bc47b8667160e2102543c91f150e2fec03f807d075622dc2a7855501022c0420c84ea960321d445b8a2d0da601fc03e80b90a1a0e942dc85bf0d4e1a4c19f4a878da62fec33388411086218c4228829100e314c03e8c97125e1abc54385ff123e153c2dc891b16022d8264bc6a3192b18046174c5398a60e344974c938c760eea648c0170826040c2754c8f8c4a1a9a645c5c516fd209e4138c2e952b0f9c261482789ca03bc41384e318de24bc334883d152a217c2ff87690d5e1a9c1bf830905a6321e6288902952b0fec54a4c859052201c2bf4c6f8c0231a633388411086218c5a94c6386fe1a8a413c827125e0e3454f8c2e94c301f445b810301720cea413c6d30a22242c333884110861fac41e885f0ed220fc42987cb09c61394077882701fa29841848c5386fe0e043558c531205298643a88b70cc20b2c16984bd11fe240c05e836b05f60f4c0e3801a904f31a447b46d380ba018428f891318de318c5fa887500c2138c27286d31236104c1fb84d1016a2982369cc631226321441389270a5624bc27183fb0cd2211441488070afe17fc35786a70d261b4a62fc6b30c361a9a615ca4b0fb12f7e1e98418904f32145fa8c63190e322c49786a7188201fc04086a70d5619f462f862f124617fc1bf887500c2209c2e1869906862f7c2aa88ff19121e2442182cb0ec20ba405e8c2a904f19e433e8923120e16a424b83170c7e23dc41381af10521fb42a24c8d98f61e2a645c52b12252fb62d28bec98db028404f8c6c99130edc1da81af057623dc18b88fa990f321448986b10a5624ba642c05d00c2148a641c5ff0d45320655e874298ff18044914c7d90ca190c63dc829104d2fb65f6858098f3101463bc49708412d5603f80810a92151c3174aa98cce2d5425d47d18fa22aa41744c7594461f22639c309149e0c1a37dc6fb00f531c654a866698c7244c02e80610a3e148c63184ef18dd31b62ff8c6c98c7318c49384ed18df149c4874c6d97fa196a635c5e91791318e47b8c63124619ac42088430fd631a64838c67892e31960d7854498c714ac60f892e98c317fc32d4c5f8c4a247a583c1af160d2a1e62986aa8fef2a1c18447ef8a8a1b763f887ee8da70dfc335883d107e1b7436987690fee149c48784e501de0c2416588ff18be134417d83d7039a15cc2b1891698bf01f445b80e301ba040a628c06100ba148c62986a506fe314453189270cd6247c41f86d310a224ac45b8875145a054c28685bf17d20cfa628c05d00c2149449588b700be21d449186bf123e28b42a48153122e14342e285bf067e0d0c1be868d18a2214447b86d3035e1e1c1db4c57802e054c5e54c5398a6247c62ac6150d5d1b5636a80bd0ec20ba2629cc5500fe01f402f805d0d5e0ce419d8c5702ae00546294c5782a6315a62ecad70d19316e077830898b317142af4c558d260204030805d0a46315435a86af18ae005c0a9850d068216f42234c57810201fc45b887514c228b43174c558d2624ac1a18adb124d314e2dd825498a3027404d831509e630ca627cb1f05cd313661e858298970d443444c4997ea245a623c8010dba213c3424c458b86310432d4c438da621443424c418c2a247a52dc6630446296c4174b858cd217145c24c3f86862b6a55ecabd10a130f6535884e98771a240ec8c3990b61d9c1734c378c7e217642e882190be208261ac6650d7130ce071813296932d243444c31970a19a2617c91f0a9e246a616cad50fd130ae1fb84d0956703bc5594c2985960b9a60dc0bd18351b6636c87ee98470dfc6118640984f1ac45e98642984b16041bf8c238bfe1aa2610c0dd05f5307e3598bda983b0c6c071831e98370f5c2684c1983b215825a1cb430ed1305e2dd8340982b13c45a74c138142027c32e868f0cb130462e1855e981f29ac3e44b05960a199a606c0cb05d5302e100858098131b7441782cb0cc5301e10086630b022b265648830980b0c1c431876d90861db2601c843100930060ec82e717ff2a845344b7b96f619b25fec5dd123d2fee030805d0a492fe6103858097ef04a427b46d9977a1b644154bf58a92) (ReplayFast.packedGroup 6 0xf601e801a807300e400d402f805e006a3c1c86b0035021e043801a807700ec00d405b8f06016a003c783000d1ba63c186e880f71f8c03d47158fc61c52373c7e30dcd1bc640d86f08d9f206c36746cb90361b2a3d1c81b0f451d6640d87588dcb206c37246c990761b22399c83b0e651c4641d87108e1320ec38446e390761b8a381c84d0e051f0e426880e8f6b21343da4749909a1d22398c84d0e611c1e42687068e8f212c3a3470d90961c323a8c8430ea11eee429883088ab214c22a43c990a60f22136c85304d9070e42981c28f23214c3ef477790a61dda396c85f0e591bd63c886f481671e44059477d8f221df2390c7910e411bf63f886fc8f2b1fc43ed46639072198a3c9c8370cc51d4641986628e5b20bc331472b906a198a25ac7c509691c0e3e184b48dff1f1c25a44558f7611521e4c79307911bf63ca83c884db1d4413641c38e56070a37ac72d038502ce38180b280f71bfc03d46f18dfa01ea02dc6f500b51bbe377805a8d9f1bc402d40078d9e001a365c6cb000d1b2636480068ff317143fc4a4f8066293a50ac035142932460098c9081f700cc07d42bd812e0af2068c02101a1034e01080d283bb008c0ee41df8046077a105c0350415102e01b840a881f00dc207440d806e10321f6c02507d90fae01283ea808f007c0234045803e011224cc0990931012600f8048819f00840674ce984e233a25b5c09f1a19118e0508462965300fc59444a1805a2daa24fc0a1093d105e01f8416883700fc20d4419807e10621fcc02d07f1013601c804c893b028425042c981421272073c02901cd03a601480e881d700a407542c5813e0b120d9c09f0591027604e81b2836b02740da404b8072012a532c03f14c9040e01d8102820b00ec0824213807a084a083c03b020d0fd601683f481db00a407642c7813e0b1a0d8c09d0361085601e821487ef00b41fb41f5805607d20f8c02b03e107ce01581f299d700a46754c9f88b2327a5cdc30d061207dc3308b9b0b25343e16a81dd0ac1343613782c69a1706bc1db4d0982f61494683c06d06f911fe32b847f0cbd2d465a889b09a0b11042434c5d98ba19aa681c39d0d4516de2db850a8ec3210c3b04d01895626a267fc5df0bc201ba67eca1f0d3133ee12583388def1bdc03d4cf984ea095267bc3630d1133d614c8297060d33ce063836305d11bce02d87e30de53326664863e99e303bc1854cef8b4619fa362c6c5000d1bb602d86ed0ea933b61458289060d1e66426879899d702dc0b580ea99d307140fa4ce78a921534672c2550671338e138833899c318943574cdf8bfe1aba66ec2510671336e1eb856299b30ac466bc1f7046533560a8819e99a7168c33d4cd18b8a1a1a667c5c51995208631f880190422002666c4ab1355332e3208cc98d0e17e656a88228bd717b42f545f78bee01b42fc4cc780f61bdc3a9479d90961e72662c2d3072e0ca2661c06b00d217ea660c5110d3632662838505050205b452c806e8753067453343a7875202241d34c37986e286a402cc99100932fe28d851900dd32f6035806d06e932ee3348a939526160a65cc2f905ea05dc0744cb78696262a231c463093932d61698cb387020c1a5efc5a517a12f6e42984a5106320c43314b6998be295c35a8bdb09ae1aac3538b690c462f7c0474b0b807a2c2a658c623195f0e843544bdf833a2f7a323c6470d4d32b6014802d09a128fe2528a3e9957167c2bc4ca993b632844ae4ca789da133a5edc6b517b532860ec8ca1183132960ce84ea97bf2f7c2754ca38a4e273a564c4050cc62b242bf46f790961bda650caa105cd2cf62028b3c993f0f342234b3d8afe2cf42af4c9d805205dc57d4c97805200b42694c898d7e1a9a40bc84b102d1b4e369891698eb128c63a46d38ed21b4c288890b09461f2c4938c7599122aa2623c5c905721912620c2cd05cd309e25d8aaf0ac528b61f38421154e12ea3e5ca2d18ea1ac436986ab06fe310449187690a22242c48f84a3188e200c402885310861f2c6138917097632261f38906988f31044918a2d18ea1ac45f7891b14c2311a613c8250f121ac42f186990686322433d85a3120e23ec24b82bb184d32162e4856098ff1ac43534c75979e1da2636c6b50cf128b6516892318831da4298892f1882298a5f5c5c30d0928b65f7891b00fe01f45f585ff0c0228b45304c53857619125f5c76917de246c483840517d63122623c769166e241a5f5c92b0b8a2fbc48d8c470afd2f962028906945b28b44974a87874a1aba530c5ff0c021a9c4974a2d950e1aba414c5c51051283e58b84ba8f9b210c3e6482987ce12ec50787cc904f18fc3fdcc4310451fe63428a0d0ac11dce42187f88ed3247c369890f17d6209c4938a6109d603bc3b9890709e223dc288890b10ea22dc51685490aae02e405a89171746314c3b48a69039a1fec47f82cb01960c2463a84c28ff7243c413892714c213ac077877309e223dc5f582fb05f20d0c349836b0626240c47d81af076e0b4c57a8be48ed31fd43fd885f10521da43e784bb0cc20c22530c8b701020f4c5f784188ee72fac41389270ee61ac44878081116e1a9c27186790b1a2f7a403c8630e37210c38d4773925e243c413892717d6138c1fd84e500fe01f41d5838d100e1a4c35b89230ee619fc2c58c97192a246c64288648ee7))) (q (q (ReplayFast.packedGroup 6 0x1c9c39487330d921d6436781df07c20af421685c7092a11526dbc4a30ea136d6166834f1b6303341744d1d818a06ec5454b5190d21b6c430877710c61d841668387068a0ca419382e9076a029c0a082871a39280e6928b5114062dbc5004d8b8026003c01e4b6f93fa362c335883d14460b345b786a11b6136ce174815f065136c64b183070402151c4f54b6f93fa2dbc3354d8b8a6a14dc4b189fd0cd620fc3af8d6b15fa22ac49488ed13c236a41a78b6f1b1627cc2a789ea96df2dbc41e4daf8e4a1d2411f832d014e05026d3c4911a97010c2144a039a96280c6d389b49b5b171c24a863e9b17076460c860d1b15369e4a988cd121214dc29a866b198320fc424875f0eee1b6c5eac2cd070e0d146d34a0397aa144434d869705020d0c64b83211982141c28280610102249c5018da909a6245c2f18c9e9b5307645288c409b4307642b34bd58a22325c47d8c9896a334945a889b712c6280429889c71af6299c0778da117aa27842cf859713f2365c4f54bd5859a2f526d0c2cd10c61db46a74d5390d21b6c430877710c61d841668387068a354a5a8cb511a9724bc6d189b896a30b3427e8da1121622344a98909119a14dc29a85311352326428a8a3516a226b42fa8387068a36a46a586a30f121e1c3b0877705d20ca419380a71b57057c37cc2930df136a61a282cd10c6218443487610eee1b6c6d3c2e906520ed468583b7014e05741598da581a21c2437d4b519216223429889a9193228d428b851516a21e244318da51a971a641a18279070e0ed468586a3057624e42ff89b309e2196c6a584e299331a6c64c869696a30764446890b0ec231041a18b509b4b287c4d84d51814e35426d0cda11b47144434b8c9719813686288869b0d2e0a04190805d06e934966928d859b0a25f26cfcd6112e135be1f389689a8f1df44344d25859a351c68c8d251372275c2528d6f141627fa6b7c9b9094a25941668d2b13c634d44a580cb17021f4c3b38d6e9a6b13c433c85970b3e27b469a89fa9b0727b415d859913f534966a38d191afa360c29589ab1a4a363a6b5c2cd1ad53496335883f0ebe2bf433282cd03b234946cec2eb1b3712e42b14d838a5626ac4e98d831b1d366627886790b2e167c4e689d11b2f180450d4d838a560b346cb893d09e2360c2724acb959622526cbc1d901960bac3b28ab51b2b130c6c9c3e713312ab60658aad1701364624b8d649b1f357c4e54d8d894e12a43604d7581de299a6a3cd751a8e3616295896e9aff12cc3644d6992d2125c4bb4d479aea35a468c8d7f1b0a351c6c34d8b8ac628442298a2e9b13175c02d88149b0b36146c3c52b13953616166852b13a6299c6c1c0ef17ab0e1c5ea88949b030f042074d7f9aea35f629589569af713b433c4d79923223745184d7783b2306a6bacd691a32278c4b2897d059a22543ae87671446212433489ff14ce35ce0778bb098372bf43af856318360baa6b8c4b10f7535be1a282e89adb15244f84d6b869a07541734d699ab214ac6af4d67896612c409d8a129acb0aec3214d6393de125c4cf4d618a9225d26afc549139d35762a489c09ab705ec28f4d598a9227d26abc48b1461355615d83b49aa70ba41948d0b076e057405381811aa3050406887090e4d353e1cb83089a9b12ac5054d4b88fa0b226a4c39b073228c26a3ca511129351606886cb0e15350e2cc867a9a831b243a5823e9a7f0b4c3a84d3d892e109a69dc2cb0f7534e64de85271395244e4898013001e00443ed4d378946282a692cd2513a534d61a28d33857621aa3cdc3ed000e1e6a698c72d0f9134be16987ba9a5b1c4437d4d2b859a198c3b388949a53001c3d24d2787d212ea692c2cd1415348e4b78d218a4e25b268fc9ab0a4e26a268ec7251421346e5088707019d22561a288949a3334542958d178a6226ea68ac9c91a27149c4eb4d1185a60c1a687c2450b8134361c0834b076933a624a848f14612dae4c58381065123ce01f803b09cd23be4a28c531261236e46d89ee91d7252c4b289a7092e010c21348e7872e0c9a471c965175627b246fc1c705e9013604d804c91b717144ed48d781ea24f2469c5550aae006a467c4d102f2133245bc015116d232e62586850b8a25c2463c3510b8a22ec461cb190d0d22fe18a8945035e2d6a45dc1d914e122de06e88b585f20bdc13e81f0915b0fdc2664895859a0764173486f87020ed2435c2d307020804183885f95ea0ed2429c1d70ac121361658d0e8037229400d48439122210a41dc88d107520e64568838906f22a441b4835916220d2419c8a1106520c64448830905f2204417481b90f2206a407c89d101d1fc644c87f08fc721f43f147df910a1f7a3edc8950fb5023e43a808e8f8f21d43e347c590e61f1201cc027007100be436802e8f0700743c1484b805633a214dc29b16d50136013804c8097009c02540478126011a022c093008901260498048808f00c4023404580620112024c0310091023e437808e8027004c04740118022023a007c00f011d006e473801a9087234c00d483b919e006a41cc8ef003520de475801a906b23cc00d483391c6006a418c8cb003520be461801a903722ec00d480f91be006a3f8c8db00351f8e45f801a8fbf231c00d47db91ae006a3e3c8b700351f1645a801a810b021400d40838106006a01fc03f0035) (ReplayFast.packedGroup 6 0x28a26fdc2cd1ad60ba436780a71bf31ca40a04df594a235aa3acc0790eb225946b4cc4b10aa2bcc3b082cd06a219ac17488bb13fe032c4f1894b1a6a36dc4e4475980f20e5c3ac4d25859a2afe3a888548eb3312c4278a990a6a14dc3518351059a1dd41938293065221543b087cd09fa1c7c1a6875911f222f43788a110e52050406682ed097a06ec6f84a37819a0bb23acc5370d460a4c3b084fd188235ac366c759039e1b323acc2cd1b6a0ba40628140869b12a451b40799a4a01e44be88ff12f60d346d1896a869b25ec4a6834d12f20e1c47f88810a6225b464c8517146a1d6449981af1bea1e146b48abe9beb23fc44083bb076e0aec1a1897715f61a626b4c5ff1bea1a641a18279076e1e3436e85450912196c6b44df792ee18044b94df58bce25d23acc8ff1102326428b851506421d626f7c0c90231374634d86990bea28d21a6c97b11fa230443f894d06420e1c1a68667107e20f45528a2315321a8c23c85371ba207440eb8dd7052e34426ebc6f7142237c45bd84bb07d20f8437580c30d8937466e889689b7b0f9c2124a0387ce37c45544765814a0c221a6c8ff11022534335883d10922a6436d86a30bfe36f434c8697068632f451a83b504e609e415d89770cb60b2423d85c112e901e66928a0300f2258c5008dd71292032c455892911da0b341a682e90eba1d943ba8a99156a37bc0e785370a6a37cc5088399064e0a4c3514df3970237c625384a90d8937be06582cd09fa0d34174876515f21d7454c8775125223b41cb8329064e1a8c0c682930a6a28443928def16ce26926f7c18d035605042548aac869b0d340ec89e11bdb15244f9434d81960b341758765156a1d7454c8a23069a0d3c455892911da0e5c35185370a6a0c241838cf501e207e46f4c6f70df61b2421686ea9baf258c16684fd1bae27f41c383451bce22544f08de91bd714c44e34de989e219e42cf859713f234cc4f54de78ebe14c44e38de589e2378e3b58de18612377e07784e49bbb1cfc1104dd7925223b46e6c66b107e1d7c1c38d839b9a2e1a03cca031a4a01e416683811b06252c6e9c3451b71360e1c089651bae27fc49688f1115e0b3427e83451b0627242518ddd1b6a35ac62082e9039e03141a282cd0ea21cb43bc87890f920ca422a8dd29bbb0d14166875d0eca1d7c5118775156a1e1c1848307065211541db83b501ee07e40ae82b71ba7374c0a04d83868a0b3469a84f10cf2278c44a875d0ebe288c3c3830710de08046c14ddb894627226ecc7d11799375e49688f1115e0b3427e866b107e2124552875f0eee1b6c6da8d6b068a2e1c17481cf018a374c1c084551bab05041944dd38e4e1ca4364842d0d9d374657e8a689b9f0a3414b82209b8b19ac41f8aa51b893736335883d153214d429b86a3107e1d7c6da8777039e008c1668d1d1b9a129c3dd4dcd8d961b2439486fb02820a4c1974dcb868604d41944dc78dee1bac1f484c29b8b1bdc37d86eb085a1b2468ec4a9018a2dea216c4a707ba12ea03cc2cd070e0d146dc84fd00f210b468e86a30a6214d429b8dc718821d9c4248dc49b8f13f403c842d0a6e14d429883871a3a1a8c16683451b722ee46e2c66b1b770b3447489251b761d745118775061236fe69680ad065136ee1668db505d203146dd4bb9907a212451186db177136ee47489251a5a36ec3b54d2d861233d469680fa9b771ddc19486f9064d347643187611ad636d416688690db621843bb8387068a11541da8329064e310417482b31a3910b616684fd11f222f44b08387068a10b433586a3107e14dc29a875f0eee36d41748329064e031437c407980f237146dd83211b7e14c43508dc71b7a170c16683451941371e19085ff059a1a6434b8343197a145c62083750eba1d7c13c87750f0e0ca409a8dcb1a160ed415d8dc69b97196c164847b0a1937061f385669b7707641908dbf0a6e36f46dd4dbf80ba017c3e583750d3536f66de8dbf0bea28d464c4dbf9b7a326428b8dc09b770c8434c8697197a145c1ba869904f21a5c28b83430d4214c40ec85ff0642372c3af87871a160ed46dd82bb1b7e371a6e5c69904f21a5c28b834303aa073c0ec85ff059a13f41908db505d203140658dbb1b7e371c15d8609076a1e1c3bb832915160c9a6e3c065128a1d644e14dbf8b3e195a6ddc065137a1d6449f439b9b760e6c6df4dbb89fa36ea6e2cdc51b8e286a6e4c0cb1529371e4318761170d371650d80790a6214d429b838710c61d846da81d909fa371443486db068a0edc1da809505762d4446c85e911c9371643187611b6a21843bb876d059a13f434c834305d20ca406280cb02821c9c6e1c71101f60c226e0ca1f13b536fe43486db08a936f644c85e3114136ee43188610eee21a436d87611b6a0b341c38345076a31041748329064e0acc15b81cf018a2a2a03cc8fb10fa14c44aa8c990a2e1454166832100f21a841a28759126236e60658d0b11cf2bfc174475989e2139427180ff01fa0554286848107a2111c2ab88f280f321f447d84fd11f221ec45e8537193228d412c838700f21a8a216c8690db621843bb88630ec20d141c388bd10f623e427e8c4108aa10b403c4455868a069c1db442d869a0b3412e88e680f3218c3b08db510d21b6c4308777059a0e1c1a28b51076a0ca41938c4105d201e405381bb0282)) (q (ReplayFast.packedGroup 6 0x14c44e38de709e236d45a88a1b1bc61ddc37c46cd859a1adc3668d53070e0d1415d83b50f121e1c3c287610eee2a641748c411ad60ca43518aed02be073c0c6852b0c1223544888dae8d9b13f462d8c9710c6218443487770db638dc3b082cd13660e1c1a28455076a310419483271ad60acc3664c9789fa0b3464b8537070e0d1415d86a3076a18243c487870ec21ddc6b582e918820ca419380a702be073c5454c9789fa0b344d988e5124225141c383450a621a8c57689c309e2378c3af87771b6a1be262dcc5b192e38f271fc4970c8538f61c386a30c0238f43b08dd3112a26bc2a389ac9c7b1e247194c5b9b7626ca5eacbd518b638ee29589d49c732e2c6b58a2e9c6f0e1c707c3451aa9316e03b839b0d6e0b346a98387068a0aec1da8d190f12299c3b68c5a9aa714ac4e84c9790d21b6c7194bd5873612dc27e8397192e354c49488ed096e0b342988aed0a6e271c2768a6701de383c4a483091bc6379c51187770f0a2f52707c53715da1a8c49488ed09fa0b341a28e331b9a1e243c387610eee2e2c1748e0f064d325e1cb839b064238dc2888c970a6238042828507099e13341e68b6f01c2035c0aa808b0106155c64f4e378a22373409a85069c6b0d0c174439b80ee0e6c34186b8960b03345e6439b9c6a2c1454d89b510c20b341cd8bdb13a50e6e5828e35153625841cd89b48307060c1844e35960a12dc2958d529c670e1c718c3451a1533062858b6f82d602dc0734b05960a0b34190852b16de27f44e985110a0e04d41cb8cc11b9b0b341a28d0b06521ddc3c34cc18a56274c29889c5128e13bc6e6875f1bc52dbe5b7866b107e1ddc2958b05059a33044ab85110a0e04d41c38df4998319ac41f85350a6e14ac58284b7072e38c446a89111981360602184271b0210a2718c777059a144428381351beb0d141944d3d806e00c469e88c89b9b144464b84cd099e141c28280bd02d602dc0aa83cd08b20ba4045807d0686111c50f869c80f3026404a80788df30b341748329064e03140c686f8960b2c1429588d51222255c4d58dcd13a535f62f1869c960b0b3429b85350a622c1447c887b117a25844a9866b072e286c68e883f107a2a943af8a231a5a344467a80cb1702284417581b91be12c1629a853709fa0b345828dbb121223344da866b1bea0e5c50d883f107a1d7c3bb8a2317160c246888cf501e207e450887250e9205046be4dbb872e374a582c5310a6a14dc1668b05121223344da8397143619ac41f883d144634b41848d83815e1eea582cb050a6214d429b84fd1b060e5c50d83451b75360e166866b107a288c1cb8d831c5b00cc01a830e9b0719ac41f875f1b052e2e166834f1715384627d84e49ba70b346e94b05813202544928079960a151203bc07900ee378645d88609afb08fc197407780ee01e44be8de11c2225ac6be88550eda38b2717c5d110a538b6298896d1c57299c0778d4f85a6353a712c3871c1535f66be8a1a9bc301dc6f0886315e6199c4bc4de180ee25e403c897d1c4a3782714c4511461389e193832b05b60502712c5350a6e253433588450f5a1b5c41f8ad511fa230443f86890d0a0d4c1aa83970d46385c5088a2f08a2114c6a589689c2f0a3414b8225008625a26f0c93312f238444b5853112da13bc16983970cd620f45118de0958f08045634d7d8d121a141a983551af9115e22b82c89c2323f4460887f129a32044bc83970e8621544278ad50f9a1db454c85310d462bb44b685371b3e24cc16983091a2233d407881f914221bec6f886c912d20f6425d4e0b8696342a6cfc4f105a6378a6ccc8ff001e004c008882e9afb14d429b88fd118221fc6be8a11145e173c6cf4d7d8c1a35a64b98d358a9e25d2475c83f11772b543a1407780f201dc6be8965189635a44dc885515e61eac3b088bb13c619ac4ff89651a3234d42768d7b09c6167c1fd88ea9afb01dc6be807700f20e5c2958e0b0cd6274c711852b122223546d988bb13963664708893c9b3314ac625884f153214c46cc89ba96c72154579866b16c51d664d78601136501de3ac8e1712ca13f403c838100ee388e3b3885b1895369e0c480ad028101de70689ff1b6624b445782cd06a231046b582e91176073c4f18c4b10aa213c3b687ab0eea0ca41938e231b4e01da711c0a701a21c14391830903120502475c8eb13f5369e05e89b91b4e2d944d380430922109c202854713d9369e26883d71b4e269a200c48b0802109a70ec1910a5e2842148c291047d294652882e89c2f13f403c83971c2e3872710c4f30cf9387e00887e29c3b36cc45e88f9059a0d4429b85351896215442787610eea2a641748329064e1a8c05386f89c37004441b4e179b66385a03bc6f300ed38663b58777065136ce16683511b65385e27e82cd06a2385c62540779bf61d3c03b4e1790aa213c3b08775153231046b582e906520c9c35181cf014e0a4c29b8a8a80ef01dc11f4e158cd623a2709c2cd06a2384c6d9ccf710aa213c3b087751b65384e466890909fa0b342988c4b1c2226a456a8de51271384629a8537059a0d446258855109e1d843ba8a9905d20ca419386a31c1f02fc37c4e0d8cd6382e41f8e0995aa312a703c1bb04ba08fa702c00101a1380e2458a109c0313b4279893a8e03008400f8701022936be6d78a109bff10a44824dfd839e) (ReplayFast.packedGroup 6 0xeda77dc6230c42023a77cc3e7092e286c61b88630b921dcc60187510ac62fe477bcd8d1deb1cbc0ee4c61840234443b5876f15fa1b5c3d68a4b0abe089421485810b860ac42448c609de7018c01480271de304cc09780ff03612ffe0ec8bff05d53bbe0328027005608dc11d829d058d3bb624b8b089dd707645344ee98bba2282773c4f11dcb0c5c33e4ee3857608041104ee186b60ba276fcc7b1779230e46182e89dbb21543434ec78b3e3b1c44c486f857621ba76dc4050f261e545cc4ed983b20aec7488ed78f120ed276ac31510f13b4e099812f032a06c2768c3e703b2309a767c6250d513b362e284970d0a216436e8c64985b0d6c2a28c2d0d193b2e0cd850c9d93171400d4ec7801a002c00485a50fc630044444ec587d20f845144ec385761f8a760c19b07493afe0cb86aa9d7b1ac4014802718fe1aac15683a5033a065c0944ebb8ba20d743464eb981c60bda75bc34305f530ae26f8c2b0b052cc659884268fbb080407a840500862e643ec87dd0dae1c8460f8225022e0ec41864eb5880e10245094eb386e20dcc0374eb187023aa41844eaf894a2e02756cbd713713aae42a87730abd3aa63dd876a9d4f03d44a54ea582de0cfa51dc30914761daa751c38113253a8619d827306813a7e165835b19413a761a58d32951f18fc54786689d370cec19f82a519f13a660ec8e909d2f2bf44114e918ee61582747c3e7094a398e731855e944f074c513436186c217443434e8d859e1eea744c5c50c023a3c3518e890afe200c6018ad5104a1a1c1d686409d1317143fd8e889d1700dc7454e898c023a3c23a8e8d006e1a8c74481910b8a397c36887a51d223a562af8e939486215c3424e9188ea0f04298840a9d1f17145a54e8d8c0217145df85c50ff53a2e5178e7e9d1318042e2829505162c4c40086409d0f0d44555c2e9155612f2742c19902053a0e2a88e818aa620ca73fc4751cfb06445084e7b86120a5418543fd895a0ff426f4e79817e0b441744e7786b61d843b982ef05ce031c05f82cf0ac2158c2e785d107b628a2572c4cf09a205ec5724e758022004c01d4e7390aa312a738c029005a13526ffc099012637fa737ce07064d39b60658a509cd7171431f45d58de617523bec77d10b539a609e813901a1399e14083749ccb0f2c1fb4e6394861caa730cc7b0c7d397e04c80970c8536861cc86090d452b7e2f98ade9b3f0f8c2104a37806e00cc26f434f859a0d3c51b4bb987d2171c6d04b5b912a272a03bcb5b12fa2ee403b83870a6225b43a1885b15aa1b6c7128d9f126539762cc867e9cb7394c72b86eb1cb3172c3424e5786aa1a22729c3530b9a1a1a6b4cc2d0d0901de5dc86830d7201da63ec3530d0d183e40f860e97732d6c4be894d00ee25ec5dc86b712ee0e1c15d8969092e35a463e86a29ad31adc4bb897d0c0235a2724c1af07752ee65ad897b12fa23f4460887f129a25e45dc896b1c92199c41e88471092288c54c86dd0db60e1c57686a30a6214dc7298e5585a60c2469684a9014a2dea729c387035e37ec1dd8349068e0acc5088a2f1ca312442a24e4f8402344270bc1fb0b012ee65ad8979129a2ee4724866710921b6c4238af9107a2a6442286d712fa0e1c57686a30a6214ac29b896d12de14442828e17126613bc726c4cd1c970f3422c83f69c2f12dc47e88c1008606bc6fd8e170232045c1a48a11014a1c1c0694e4996b625a25dccb5b12f201dc335883f0eee1af44be852b12de14442838bb9026a391e1a18cc49c732dbc2694dfb870e342a5dcc5e90d392d6e0e78bb91c462d6a6e6c59f0d752d6e70689ff16b626e462588550eda0b341a88b7912963924166875096b7259470689ff06a20b344d384b7125a23c44578b5b09e62d944a585270a6614bc67981af1b9a12446258c2d0a89373671c8dfb14220e0c6e64b5b94e20d4416682e9017a269c4b284d118960f5c42a885b0f561b6c437821f0852150c5ad4bb9839e259403b8a0117721adc4fd8345057635647234e49894627242788d739ae61392723c9e31c83390444a4e458dc61bba721c1af01a139063af878710dd38f636d87f29c5b061c2a24e13892a114c31f4de7894a12ea5dcc1cf12ca27fc16683450cd620fc3af8b8707022ee26d9c0a501f5354627784ce8d9b144426741cf859a1b343418351039e23e445e8d511896215442787cd0eea2a641cb852b06520c9c57686a3031a0a4c508872512ae04d44a985070a1a116c292815b069a05026d7c0ef1539325e56a876a8737125c4a841cf8d9a0d441cd82cd1aa20e5c2958daf18962154427885b0eda1dd454c86db06522bb4351818d1c5a073c04b886e839f0b344278775064e0a4c19488550ec2325c3788a110e5234942548df10282073c51b4daf8a56384c4d54b1996320ba26a8c6cd06a20b3425b852b0a6e0e5c6d78db31896215442787610eea0ba46a883289b5f312c674c85b0db6382a64bc02100460bb262dc49108412f5604c8ce88bab204c2ea4b518ba21baa366c39b059a1b3447c88bd070e0d145a889530a5614d429889551ba624c427884e501de378c184875f0eee307c6da86f910d21a8a5a8c39b0d9a258c190852b0a62255c4aa851109da299c28384cf033202e45b780e102a91b361cd82cd00ee2f5436688ed125226dc1c383451ba6252429585370a6a)))) (q (q (ReplayFast.packedGroup 6 0x6845014f219c5221e41d880ff0e262234165800d001600247ab84f1106e19ac41f875f1b62212436d883d144621145258c7b111205fc35786b3033e17fc312801b0342203c24b83bd17f23c847b84f579c5221e41d880ff09c93d360328063001a002c004833b06fa1ac47814ef3801a002c00483b717120d0c7ab487589de13421d8ce2910f20034005800907621c4c41d47f7871a38a43fb43b1876222c41c68e290fee0024005800d076222c41c68063036238a443c82cb0052009c09580ef06121dac60f88491e062bf471488791de60b2c006800b00120c5c27187e307f61eec41985490a9e226440781d91b3629ba3fbc4d710f20b2c439886d001a002c00484f1106e19ac68e883d1532288c29b86a315da34b23d1c33b08471ac41be43b19c5221e43fb8063036221d41d883431eb6108c45484f10d6231fc3558a6509c5108e1ac83571c5221e4389888d05960b74014802700561994211866b056220f45118309060e03bc0fb812906361e8c11a4e459c8a01123d1c0ef059619ac41e8a2319da21cc436800d0016007400484eb0b161064407846d040e063c6e2471389de32b2211c66509ae38a443c82cb05ba00a4013866b107e211441e8849154a1eb451186db06120c1c1dd80ef034e04a418d8889042e3474207c87310da007407d870f0e2628bc37287a309220f8c21680450d8a108c1038475081d0ec63fb80630362003400580091d860dfc7a686ab0d5e20dc35985ff0762006a7b8c669108a292c439886d003a0ae46e28f6f88ea15fa1d8c6691112125c1d84ec39c5221e41658029004e003400580091d860c24077812b09e220dc33588490db6280a761c00d001600243b68c1f0f1221241da8f03001a002c00484f116d23bcc00d83171d85280e1db81a7076a135c714887905960b744368029004e0034005801d001203bc095812909e213bc18d88371112223410b866b1a3a20fc41e80fb0ebe288c38782e7060e1cc413081b91406077a3fbc063036238a443c82dd00ca0034005800910720df47ad87f709e23ba441b47f79c5221e41658029004e003400580091de604ac0778f6f0fee20da7b7c35b1c5221e4165800d0016002418b87e3061220cc3b68b450f12355400d4f138c563c4a7adc065001a002c004837f07021f7c19c8f5b0d5d3db63c38f6b95aa2d027b4c73904153d9e15683aa9ecb093c1d083409ec71d443c44f6184323d7e1ad83b49bfb0b2c1c580f906110756439886d003a07546fe4db186b236c27a3c86d003a0c140dc8f469ebb06840954b8987022e227adc2a7011e189c12a4f5989ae0b2c006800b001203bc0838199061206741c08f5786761f7a7aac029004e002409781331ea706540834f518b3a19fa7a3c3fd0d893bbe1f086c89dd32af45a04e29801a002c0048ee9106e0b74084831d0596009c01581af0cd620f4423884914462be436d8e2910723bbc18383bb03ee0ac411987e30576087410088a502322274065883b1e621f6c2958c5f11613bbe004800b001a38a441c8ee9106e19ac42386dd035e0dfc1c688b10a8a1aac3598889092e006a714c00d0016002477488370cd6212436d88470dba20fc3af8ad5035e0b2c1ad8cf305ce342c5cb8389071606bc439886d003a1a342a284711c513ba6165800d0016002477488391dde3d3c1c6883b1e8e22c27a7c35b01963d027a3ceef07120024005800d1dd220e41ad81af1e5a22444448f470fd6151424b8833168a22927a3c0f5059621cc436801d0ec21db43eb8e7905ce0c2c1fe81b90d8a3872777c00900160034774883906b606bc1658db9076e20ec3c48f2d0eda29044484ee9821221d4006800b00123d1c4218f2d111a3d3477488b10d62374c3ef86a70d560e8c532810309d53ba6004800d00163d1c4218f5311123d34796888d019606bc1658f4f1b7203cc078834306ae0d6477786991ea23ba44524f51892e3d442a24eef801a002c00486b70ce219d400d8eef0fc60aec5b383bb15f21e327a9c009001a002c7a388431bbe3d3a7a8c2cb10e621b400e87eb0fce1fcc3e687610eda2a6436d82eb060e29f41dd81b9056a37a2776c3e71dd93d3e004800d00163d1c4218f2d111a032c0d782cb02261c5c51183091e9b0dfc1c688b11e971ac43554f47801a002c0048f4710763d2679885270fb53d1e07a81af0196044c38c8aa517053d161ab8e8a9e87169418c47d181961f445c14f4185d21d8479fc85516812ffe0658bfe9e7b0c2c79dca230fcd3ce66f88a10873f0e7c0c783089e6f173c3424f35814e04fa799c39f01e60c225f1c66b17c6137a2edc5db005a00ac2d085789e6300b40148f2f8a22134a3c0c6cf0f0139561cb887310da19ac41e8a99144614c429b86a315da3952796c4ed19593cae44c8a7f11393ca660f830a9d0f12947434f27883213aa743c0cb1d0d3c965f482fa95cf2b9c3344f2386fe1aba22ac38508a905961dd816507693c8615a8cf50c853c7e2278bd69e3b3c6c1db816317993c6e0b38bcc9e33125c41843b1908e1b744228c7b0c860ec42a24f1783a637c278ac2b519ea1902789c62d011d3c4624b85449e1f0f9c5544f0d945e063c5084f0b83b60d5c1734f09873a33d43514f07835e206a782c38d060d3c0e33588368bb7176c4504f0183b2294a75fcebf03613bfe0d78efd95de) (q (ReplayFast.packedGroup 6 0x24031878915e63c0c0318307005a2204014800d0016002401582f905f60c4c18a83430fc6206c100889d11121e3436e800d001600240d781431072064c788801a83271adc581414395a61e1a059c8a905f20bec18a83431a16206a031c30901de00b44408029004e0034005800900560bec1a18063076d023e25284bc80c706840958f06805b00b444880630a6222c2033c7cd17ad01962a788a080c700b4714887905ba00a4013800d0016002403387df0166050c031876f18f601941d18107025604a418b867511121f8c353800d001600242ff8efb1b22006a032c2dd0012003400580670fbe02cc0a18e2910f200a40138065011e018c60f88490012003400580670fbe0b740cc8f4d0d55023e16e8009001a002c03387df0166050c0168e2910f200a4013810700cb04ac09486750d55018e16e8009001a002c03387df0166050c7148879059600a40138063025604a433a83170fc61aac1bf83a107460c1c04782010d4e18ac44e406381660024016889105ba01940318107033a3d6421186aa8287019403181b1032e064c3d18ebe81670024006800b00ce1f7c01688911c5221e416e806500c600a401388370cd620f44248a230db60754207837f016620ec0a187f70255050e0ea8009001a002c059883b1ce220dc01688910cd620f451188490db6103c1bf82dd00ca018c7ac837d0d261aaa059c009001a002c0338837005a2244335883d1446212436d81d5081e10343ea883f0ebe2a94165887310da00742518db102860c2c26f80b31c3a2f340628bd71e8e0f8c7a282e6828700b44488009001a002c03387df106e19ac41e8a2310921b6c0ea840f060a050a207ce2910f20b2c0318029004e0c24077840f025510367148879059600a4013838919da39ec1dd83b181de3d720eac02d03aa13d218dc35705ce086613083b482870dfc335884514960194006800b0012149c26e87db0b0622743578f130c5a18940a88255068102ce165802d112219ac41f875f1b62128c41e8a231bfa21243ea8aa510e621b400e830b09be149c70e852f0e4a1bec0a187a101662f5c1e08a15081902ce06280b283ab00b4448800d0016002441b866b107a288c6fe87d51c520b2c439886d111207541c4831b0432000425780f70616137c29784051ed21bea10cc66b10921b6c42386dd108a1eb441f875f10e621b410c86e10762284210cc4b710e621b438386e50a5e331c10c46e5835a0ebc06882e884331c1c25b800d0016002437280d104320ba2372c05506b20ef478882bc86370b7410b831b0012003400580670fbe07541bf802d112238a443c806500c600a401386e501de04a43fbc1b103260cec7a4837c8dcb0024006800b03aa0dfc0168891106e19ac41e8a2305960c2c100889d0a4e1aac35787db0c363cc435f41d5801a002c00488370cd6212436d883d144638a443c82cb05ba018c0148027061203bc1ec81d5042e0c6c094840f834206c40cb81931de50f661ac81ad1df907560168891096e0034005800903aa08661ad8f49107107560168891059619ac41e8a23061203dc6fe88490db621143d6883f0ebe38a4439886d05d20f641da4067805a22447148879059621cc436800d001600241c0834500ce20ec0ea84f3106e22243358efd107e211441e8849035a069c3af87ad14461b6c62082e91a220c241da80a504320f6667680d10e0a1c2c37b86e50763011420041d5801200340058067195a20ea033c381005a22447148879059600a4013800d00160024251806703aa20e454e8f6301de3d745c441d5801a002c0048e2910f200b40338f5503aa22a418b87e305ba0194031832106ea0d141c082cb0d621a6433c85c31d8e006c15d886b1db23caa0eac2dd00ca018c1908375068a0e0401688911c5221e401480270cd63bf441e81a114463d640954067805a224419083451c5221e4165800d00160024033866b115222241d8876b154a2b543af8db118820ba40628c4b10723af418b87e317ae0f8c1ec81d4876338a443c802d1122019c33588a911120d141c083210596003400580091a220ec441c8ebd062e1f8c100889d0a8e300444c43b18946086e55f8c4a80cf0e040168891001a002c004883f108a20f45528ad50ebe1eb45118dfd1a22019c444821b189620e210dc345188206e416582e9018a36c40168891064238a443c887310da0034005801d00123af418b87e31ad607f410d84011bd1019e01684b709e900b67148879001a002c0048713111a3d5c27888370cd6212436d802d110a0e041a28e551712383445881a11d8620e2016c00d0016002471488791eae13c441b83b10e262234335883f154a2224044808b05ba0194031802d00ce00ac3fb819b032605443ed851f094a12ec1f38899081e0e3445886ab0d5e34741be86910d6615e42a485890c5d3476032800b067209546be8a038c2a1afa207c00d0016002471488791eae13c441b83b101fe1c4c4468d1d05ba00a401381290636085c165866b107e1d7c6d888490db620f451188450f5a2a94444817f09ae0c2420783068fef38a443c83b10e2622347ab8f2107461fdc458440f94060d5c2074f218762022416e806500c6002c1a0833b04aa0d0c1be8f5b071a22c479086aa9eb738a443c82cb001a002c0048f5709e220dc33588490db620f45118ef30612) (ReplayFast.packedGroup 6 0x35fa76ac36d0d313b1e34d869706de2bea761ca1f06e61a6a75fc5cf176d3af63518aed030e0a345084eb7996626422b3c0250046159a759c06305aa1b2273ec0dd01ca055a73ac8f70022004c007881a9ce30b2c1834e55929a25cc4bb8d3312cd393e4df8e4f130538a62ab82149c47027c04d8e0d846a19dc1194df3857228c2004c0091d6537460048e7495bf002456f4cfd801233f2572c00915c932660048c989b9f00246e84d8b8012362a042c0090109020e00480828077002401d40878012021a01ec009007923ce00488f2807f002401f4cbf801232fa2f5c0090bd533fe0048cfe9973002465c4b7580122dd257dc00915f528d60048a3494bf002452f406f801201ba50fc009143d28ce0048a329113032c0d78889023237cc37080489ad705ec0b7833c9a3b119c1fb4ccb87ee134a663c459088932b613c82c6986f09c41294b9b82de055a562c2cb15892a3e2388e7c9163177400d88b1106e170c5478009116220dc2ee801b0bc61fc43e38a1f0b8619a442486db108e2be441f8aa515fa0dcc0ad802f0f8a1e0c2a7880f0ac2180c0e682fb017a037c072881b107606bc5cb8605022603cc6e34a8f9e322a3a458c0090f8e287c1b985e30bce22c4358869b15bb05e4558c2f705f60c4c0f848b1801200f43e38a1f06e6177400d85e70bc6170c0418085007220d41d582c7071a22c417b82f502d607c457482390fbe167440788310c02125c61b48b180360c54189881b0fc60aec724883111533b7c3c548a587d20f8451348a188ea137a44cc1ff1b9e1602448c187022522360eb81d1145122260e982cf05d5221607a811290e7032c43948819c4629c243ec6b30d5121ce1f38ab11dd50bbe1ab81db05dd176e02185da90db185435447139d12006a363c3db0ac5176e1ff8424881f3d3c3308b8083830e44518410f8d661aaa059c4a309bd019631386ae805b1abc32586aa80572004321402985760d6c6654027876a1a1c00ecad50f0d002e14a800a801b07040dc82e680170a241da4009804e229400e88990012176c43e4009801a00240058065101e00b4440802900560bec1a1820101650076006800b00120074418406385ae12a43dd401d801a002c0048063106e19ac41f8afd021e103c5db801c881f0034005800900c620dc444810f0d8e19ac42486db076a20fc57e821d84c21582087c6c7001a002c0048063106e19ac42486db11120ed413283b7107a288c42287ad005a2204014802b016600741f284510b9e10a441c821d081e21f417c888506220b4c40d810f06110076006800b0012018c41b888901661b1c33588490db60edc1da88450f5a223400e883a81670034005800900c620dc335883d144620fc56a86c7005a220468880b2803b06b414481a7005200ac016888105f2009c031887310da00743758a2f0dee1d5415e8217043a0c7c389840111212236006800b0012018c41b86c70cd6212436d8889076e20f4511883f154a2bf4439886d003a0f9c26184bb02c6198425484a71b361bbc18381b90d9122260168881005200ac75b487983720c1a211c54508e21262013c00d0016002403188370d8e00b44408029004e00ac335883d1092288c36d842306860ed41db82b1057606840d7887d10f20c44094823301de07dc18646c7805a2204014802b1d6e0034004800b005a22041c087df081e20e40318adb106d018e031802d110200a401582f90cea1b1c1bf838d0d5622c2363c00d00160024363801b005a2204014802b05f20c5440d82fb068622243f7c1af092e0edc372c7ef0f191b1e37288b10d8e14c444846c7805a2204014802b05f60024005800d114220e41b5888505a60e3417c831510360c4c3f1834310e621b4796888d111206bc0218dfb0f121e1c3c2871b0eda1ddc54c8117023234441cf832915da03c406481fd0d8d22861c6800d0012002c0168881005200ac17c831510360bec1a188a08dcb018c014802b005a220417c86750dca0dfc35546e5801a0024005802d110200a401582f9062a206c17d83430dca210c5b48839114306bc3fbc143076d1b96006800900161b94407802d110200a401582f906261f8c1008315103603d4186876d114102ce3ef840f01651b960318029005600b444082f90cee186c3728891001a00240058315103603d433a87a30fee22863c482fb113b0d0c68547f78eda1f5c5cd47a386fe2b72372c00d0012002c0168881005200ac17c831510360bec1a180630cea2da441c81af02862b741bf83b681671a2441c40638012002c006802d1102018c16987df081e20e4014802b016622c41c682f905f60d0c344885510b62bcc36d866b076e22a40d78ed481670024005800d005a220403182d30fbe103c0598838884700b4440802900560bea207c029005610361b582fa81670024006800b005a2204014802b081a215442d8af30db619ac45482f905f60c4c18a83430fc6206c5cf81af05760edc452837f016510360168881005200ac79241d587c212ea031c02d110200a4006800b001200ac03183810fbe0bec1b5883917d200b44408009001a002c031802900560bec1a182f9071a22c41bf885510b62bcc36d866b11520c4c18a87e310362e7c15d88a501671ad43554063805a2204014800d0016002401580630eda307c3c488490cd602ca031c00d0016))) (q (q (ReplayFast.packedGroup 6 0x22ce1c788ad8c1a1a8a438c043167d1f2e1a586868f8f0d741da476988e211e431f46d388861412361cc23076916ce15d83bc8b5f0dac5d6405d80ba30ba040c3e7152101762d9857b0102018402e84e280c30f4c20c405d8b6615ec030805d0102247c27d85570aaa16bc3e345b397ea245c02e892700c2242c63a890e812309941da407d83920852030c06117ea3d5403e892b17ea1b4c26984cd123e155c2aa87c701ae017404080b50f9613e203ecc4900ba249c03e87690a62199c497883f15aa0244342436382a60cfa048c07d0d0617144918b01188901fe560808e80fb2fd402e892700fe01f40408917123e153c2ab85550f8e199c051883f154a1d7c1b18d990b66242c048890f0b5e23dc065808f1226291448182cd06a20ba22d7c0fd1e4d024602e89270cce20fc5528bcd019a128c459809110e21b0c45285ae8d872bf477d85628b67020403f807d06c6366448f85570b6601744938667107e15543e384d3016e02d428389130f961b0c48747cb8aaa153c79346c3895634ea2d9c0611ea90d8e02e8927123e199c41f8aa50aaa155c3e3806106c603b42aa85570f8e245c485805d124e199c41f8aa506c62b542d781cd1e4916be02e89270cce20fc57e8a69120d0d8e03f807d010202f405b80dd0a0e242c047891281431efc24c409b894a2aa202fc5c51d29017662488ad0f9601fc03e808100c2156c02e892317de246c02f84ed01da243c48380bd123e10142ab85550f8e03746cc80a10136169464d88fa8143020403f807d00be01843e588ad0ab603b448f85570aaa1f1c05b84ed121e16cc285809f8a4e244a04dc0a1013e16bc32c405f9216241c48f805d12460d8c45686710142027c02f809b0cb516be30a8bce86c7017449180a1013e247c02f86590137170c2ee8f471255017e02e89230f9618542dc86c3125d01762ad87cb00c2017447f8f5500be242c269891f01ba155c2aa87c680bf017c49585c51e8e241a02fc05d11fe18d42ad87cb00fe01f402f806106c61a5c34d85fb0b5e0dac04d892f100f0e94354409b80ba23fc3e583630d360dac481809b121e2fbc48d8c951436218c6018be516290d8e04d8b8d121d026e61788ad120e13b4485805d11fe026c3fa8a9906c63a5c5308bfc86c71f2c2e185c512561a5c34e86b106d624bc4818c951435026e45684ed1216241c5d1805d11fe1f2c04f809b0abe158c64585c3039a24ac34b869d0cea19c4358836b05f208ec4978903017a23ec64a8a1b100e2f1202ec55b115a1f2c04f809b00be0b7402e891f0a9e155c1b181f509da2e8c483890b0abe158c64585c303b224ac47d86970cea19c411d4363921e246c02e82dd0ab622b4459809100be21c42ab855503ea1f1c0518907080a2d545f6892b0b8a3afc575855f1832076c0e983db11f61b2471186ef03ee0d8c2c18c3d0d192fb63e58697171b1ac45e74b558aae017c16e855b03ea22b403f85c318322d5447d405d920e01843e588ad0ab60174076890b0ffa1ebc1f38b8d11ee13c44878497084210146174b8d80c21f2c2ad805d01da242c1f387fd0f5e0b7424b8d4b11f62fbc48f855b115a01fc02f855703ea2d5610a8e2281db3d54269405d8ffa1ebc55a87f514d60b742ad88ad00be247c2a78557123607d4483805d09da13cc48788f7080a125c2c1842703ee010c71188fa80bb017416e8907017a242c07683e709e22e3425f48ad80c21f2c456890b099a0f3c5fa83f6915b22b43e58b5512461ad45f6892e96ab2fd448b88ad16aa241c6178e979e8e2ff449586010d6224ba5f6c07f00fa02040308531121e138c272852b0d860f4c48984470a0e155c05c87c696ab2fd448b88ad0f9601fc03e80810b8a24ac48f86b10a9e155c2aa892f12361f1c64a8b55162a292c4328a1b120614ac522891296ab0fec5f284e3121d2c0e0a9850a915b2fd43e5805f00c22c0c5f6892b0d2e17ec2aa8b55115a242a5aac9171606248c3e58bed12561a5c2e18b55125e32544838bfd892e0f9c31f8e970abd2fb65aa892f1606248c48b8e89185d2c0e48b8b55125e19e43e580a1013e0184581891b120e3d54266890b17fa24ac7a385c30cb617fc1c6880517d92ff63e58bfc96ab19e43e5806116aa248c2cf8917120e3d54266890b1eae24ac323c6470d2d3d5e7a38c458142027c6224f4787ce3a525aacbf516aa3d1c495867d0cf23d5c47f8313062a23ec47b82bb035e23ec48b85c50c6a017c48385a900862ef42a9882515621c6c05e81189eaf245c7a3892b0cfa1f2c0308f4d11f60c5c47b82cb1e9e242c2668f55879e0fda7a6c5c51d3d3d265218857142d2d567a386350cfa19e402f805d1e921aa42c48b5506fa18d418985a89e930d0c495867d00be01741bf837d06260c5447d88f7057639243c38ad519a231227a3c6350cf21f2c03f807d00be018434d86970ad217ec2d786a917ba1f2c34d867d0d2e017c31a80610cf215a42fd85af0d520dfc48b85c3068601fc03e80811b323b6416588fb062e23dc68e8db91e8d34761e78d1c9e8f13344854bfd97fa1a5a7a2c7bb0ed62902798c131026602d40834f2d81c6133a795c36b06713c8617a8f1986ce0da40374f138da2207a783c3a11e0718a43574efd8b3a2a8a77dc2e30f753bce0a785069dd713b42664edf88d205ec0374d7f8962) (ReplayFast.packedGroup 6 0x421607e80ba941f0f9c507508380b620542ec508186a23dd483fc77d065141f60d7835b14320a2a83dc4d1119e039a67cc1cb19f11046009841109d541e66e98940a0ef004c419507586b60eda839c29f0cb541c60078013106941be10c82b7044d37be0d48deea0db197432a827b058941ae39986eea0d3004c00780111085419e815858b09d5419635f86aa95df2bbc82741438696050c7055063847208dc13b82c6a0c3154c2a8803a9e3f32e4074806903e105a609481690361367e78f8d9ea0bf128c5f146958d2a0bdc06f8afaa0bb194c3268282a0b7141c282814b087601ba82cc3b515fe0b9a82bc4ed09c541561b68cfaa0932dd482490538d321a5c28c8008a0a32ef42fc87ca86570cbc19582d905b60d541a98a28a09f0aec724504d83c60bd2825c69b0d2e41262f78008a08f0dc417d50458702260a821c33f0336055a820c69d207f0dbc81ec36d00dd40ee34d869706de2b7a81cc6b320662dd481bc36d197d40d662289c2a0671acc7634c1d85ea307417d47b38d462bb43d9409184d6024210cc267043107e616a81f91e0940c60ab806f03360db412383389fe30cdc7f84edf8c2e1864007405d80ba3b7a790c05d1e413b1e02e8ec6801301740044adf80ba2b7a67ec05d19f92b9602e8ae49933017464c4dcf80ba373a6d1c05d1b45004602e8010801f0174007401380ba004a65fc05d197d17ae02e85ea99ff017467f4c9d80ba32725bac05d16e92bee02e8afa946b017451a4a5f80ba297a025c05d0095299602e8a6480df01740374a1f80ba287a519c05d14652e6e19f833903362e6a817c4a709522852816c1db0ac209ac173502b80ba362c0078013002200fc2c950298bba1702813c05d0a26143c037502582e63ae209bc6ef026e1bea811c27d03e9408602e80090d32407e13f82fa9c3701740098e1aa03b119c23484d2a0370e344fd501994d62eaa80bc38d06113c6602e8f18a02b09f4809c17b06f54046712801d0f95403e02e806f146a10dc282500d80ba0dbc1b6833300de28d421d85089c3f01740098e1ea01717e431f50098906401e28684eb0a0a40160b78fb0a0071394800c0b502053ffe1d08339054e1aba3ffc20103b2158c3fa87ff14461d143b3830704420eb4173473f857639244a48315076a0d0c0b2892911da22ac1008eb905ea26dc0e682210e7e1cf457e8a6b144615842b18583060e171c2e483c11d661bba7fec05d001e004c4584ffb80ba004400780130fbd3fce7f985c09ff30e046394ff78e0e1c3a7fac6150b821aa47f9c5571fe30a941294fef80ba145428b800919f93b0e02e8ec30d2d3fb60bc82f69fd712041e88444887f006421f82549fd318b43574fb183323ec27f3c14b067d3f960cd85069fc7080410381dc9fc30d7415c83b48927124c1f284209fbf1bac37786f70e66213478a4fdd8e8e1baa79ac501031a3cd27edc6210d4d3f6611e82829faf0404041406780ce21527eac19d01753f4e2e184890ca93f4623d8456861f0e5c169830e9f9f01dc4b34fcd9d1225da7e5c1a717a93f2610782369f8f2b543e54b3d87ce2cf27e2c2d31f793f0e16989669f83116c2234fbf89463ef655f86849f77261c0ec894e9cab259c1a58e549f7306741d24fb78a1a14140b781549f6b01a42924fb3931a17144c34fb1817205527d7c933192a259a63bc3e718ed3eb64bb896b191625a26e8c05d001e37427d5c973081e2502515c4a703a628aa7d4c0cb17853e9e0bb837c9f4b18544f94fa38c4e1a9a7d0c2ad0c5d3e7e16580f5019606bc5208ba502253e7602e80110026003c41c4f9b9ba625227ccc29f04713e5e0e68aea9f2b189c4e04f939e9e24c27c8c9bd138625541ad85c519410aae1558d8a9d6b3d3c49d4d8b80ba362a743c2171d0d073e16e81ce8a4301740b5806e8a3b147403585209d0f1a7c03b488d80462232452c023114939fe01b8eb4839f1a7c0e74d79859a3a1a44dc89b1af12a3e04c8a8e9a3b00dc73f49278902249a2b7c56f1a3930de0e28c369d0b02e47424e838a9e3a0a7c7c05d0022003c009880e961701745854d8b8022362a7c6c7210fa52c7e58f8c289f171d7c6204f89872e34427c3c0bd05ed3e161ad8c289f070e341008e709f0310142108a210f4d2e760d38b9c9eff0d444614f7d869621ba7bdc5a31ed13de60718f7786220be25c7c1ed171d3dd61a886869ee7329c7b8c0b514cd3da62798f63862e19fa7aec38d1ce13ca6794880a9eb7208c56a8a169053128c4144f5989462dda7abc34b0f963c9600e886e9df707140f84e978b8615823c0c78106c93a561a18c5c9c47038c17d4df387022f02681cafd0ac1326e0e68a52992b0e04705428b876e0ef414582bc98eb16a433d4c498c7a1512622c5c50d0930f6165830a985f0f9c02f4c2383721582309cf130c252fd605e8b5e97df18345f6c6a3052a16025f2c3d70abd2f3e41f8bc595fa157a5d6c2cb14812d265a486a2974713cc72e4b8d84ca09ac1de4b6788a215125aac26305792cfe1a181cd05e92c062e486ea95830e341008a61900a1602497c2b30ded24ae42a8a16924f0f4420c49238bba1a5a376c6ed0579247e1ad8be092372d9c15e4917852e2842487c4a31551242e1af8688920f0ad46f949038b9a0ae432048ff83ee39c247dc6091a0523de1ae85cd18b9)) (q (ReplayFast.packedGroup 6 0xc7a74cce9910a9489e1238340a4230f3c9085221a44225ea912c4f31e59488e5ec8962a1f32b5487c89f2a44326944db896313c22ffc4a4521f93b6267c4ae89c112ea26c44a184a310e548761c08986a43725ac0ec8952a07b1a741f7903ca43325d44d88fa91285485e35a8cb0a42b1bdc67b86eaa427155c389420d841a0aba908c56b22e9483e282850708b2052c037520da23a2d4a905c36d0d391ffe4f189650ffe25f2866c9f112ea276c8668ac4a2df45bc4b145b393de16cc4ae520984a20d02671cf1919c644a2903c3f3225148162a79102a4072fbc5185201930e253c3ff8988a3ff0b4c4c54713810a021c0418712a3fb27ac4fc89630c022b028fdce89130d47e64b288c712f947de4f18a0100be27ea8fac76d176147ce2828507193e47c60459100a3df2794699895ca1a343444d84f49930e3eec4c68fb312ce3d2457551ed93b2256c44a8972a3d7325c3a151e99d3a25628f3c381131547964a988c712d52a9e4bf8989130226345538982a3c726cc74e8952a3c30bec17a831501d1477e3a191dd90aa476e3b691d0a3b320fc8ebcad5239947564c78b7196e21d0a8e9d1490a4947461008cb4a39f27ac4e389f918f226928e6c68923970d2c1ad8966a39344bc4f951c7957a44ba8e2c38d1a1545ee4f2898b22f625728e1c6db2383262c4f98e25128546fe1c3897ea37346e44ff51bd868646ee05e82faa373264c6408a00a36f26340e78976a36b02e401d51b38f5e20aa8d8c3871311462688e8667107a2a648c451afa16627fa8d6d0b513e946ae0cc84ea9bb7376c4dc51a99436453a8d3c4ef1d0a13aa8bdc2d322f5062e1968327031605028d2c04b063a08ca8d1c64304ca18fa8d0c5b312b50a46196829106512a9e24b840517ae2a9c210519f94962eaa8cec4051755393e4c183811c9d466e6408980a333460c356506ba0d607728cbc2bb12b146562ab9193816a00ea8c8c31f11691c4e0078f9d1f1e0044389907084a7170404682528c670224319518f931a312c4bb518d829e020a8c5c6af230614128c4d1710d45461e0f482f4a30b0bdc11682faa307120c64f518184e60bea8bfc6bf0d5145f61a8832ca2f70e5c5635177829e45da8bcc20115cd45de2ab80829f870b2c7e14f53826622dc7a9812ea2eb392c1fb84650a0945ce1c38990a2e30e1c4c5516f83b225ea8b6c00f02a945ae56a9169a2a627ca855d0ab1361459e0088832a2cb1a942435163854a0a7c14151619362270448789f0a2bf2d044b84c5993c627ec62c8a00a2bb16841fb515ba2620eaa8acc9e5214a257289fc557227d455e2718a650d4d34163138d04a2ab2b548a9cb4112e9454651a836d1b9d453e29889829cab39544bd514d931e312c4bc512b802e110c895514b936e128c4e34af390aa213c5798a990cce1a8c4ff514982f205ec17d514792ea312c4c55145930603d449a5143932225ec8a0c34522711df61a88c4b0efa0c9a89fc0bb010544f63a18986a25b11948965073855a41ca896ce4b225a0fda89dc4651ea944e64c889eb13f234cc4b1513782560c62881c0130022440a89ac46507ed44ce333883f15aa1a2477f8948a263022c0cd8c9f0a1944be65b8688a25b005c895c50d02de066c0aa51299e320bea893c5c1066e142a892ca1d001d43de4ef89ff13fa43dc4f451238cce261c47589e0a2430ab46878ff2a22329148888504a23f41a4487883aa23b279430089eea1030b34840511b89d6138c2788e849c9f393c4aa5119931e25e4166832890ef3e6c4bd47018e0221da6fac2cd1be9438e8718974a22f01dc4c94a839506220a88ac6b90cb6169a889c4ed11e5444664f83cd010d3eee7dd8966a21f440426750f9996e43e2886c31105ed442e725850483e707cc1415109879e0fe2883c76d172544160099103801e20ca880c0b721c143fe2af8e631486433c42b87caa1fb27c487dc667107e2b544f988db0d0943e646d8686a1ef3a244fb50f5932225ec44a8962a1e701ac036837aa1e30d6c4b850ef86b63172876c6bb0cf943ae03583f6a1d30e841d18010a1cf236c4f950e58d4642f430090bea1c7073c4c550e182d6055286fc07713212eee4e489ed1776269a599c2cd16654376046808b0749436e4ad89891c1e25ca86cc98912e638c44a050d7931a25dc6e98944a1ab26cc25189c2a1a701dc4c550d189462702867c98309462602866c1d912b9432e4f890c98cd62bcc4f98f3f12e9431e6858942a09b0c4c82650c586260bd23ffc2cb0ffd430e6f58a00a18314c44de50bf8a6226fa85ec9fb217714c44e150b9880a267a85bc9e7080a2682756cead139142d629889c0a16714c44e250b1811a022c1d550af8d7a1a5a856cf4f127d42ae5eb89c0a1530bd417d831101d1429e199869ca14b0b2c56343f588be0fd2851c6011d06203a850ca15060d1c4e38987f09fcf3c647f3509f833202e4083509d880a128c21087af0f25426e0998cef00990e560ec822287270e4c1ca8a10834b06940c78116a0e300448384a2b94d20d342618a2b097542661b885f10d31425e26980bd14a142565eb84bb094a26ea7e4c1e31f910b6e16d872ca1270404275509189de422c07184cf08ca32fc004908f83d20bf2722c1ad035e3912846c4ef1e59422e07188749f973f2c1dd508981fa13aa843c6b32091) (ReplayFast.packedGroup 6 0x4b6e3a18988a5b31d0c4bf515f8e861f7a115cd6d0456170c2f092c70cce20fc57e8ad517d627847eac9a516fe26da641cee912e108ae6b6822b13c24b24333883f107a2b5454c915f13c2155496986890686416c6418251049e1fc40a9850d15c23f54839c43b02f201ba115d2c904564b1c969907313d63ba44b950738aae4b1c96982c3049601b412c855525b2054c93b83630a1a09f422086b9059241cc7ea80d7042a469296cc82f005e1e0c3e288390a6a14dc333883f108a20f456a92a514962a646cdccf7240508ae333883f15fa2a9456a822b133a26bc4f583e70d1212ec2618343017a366c0e68dd785ca0bec4b9422ba592199c41f8ad525b608ac82d8667108a292c951883f15fa2c6c41e8a9915aa2a942aa92dd04a2093c96c8525087614340a9882f107620c43e288390a6a14dc0408bef06c2074c6eb52d982f2052c286844125b23f5693b8fd5001d4b76333884514964a8c41f8afd1636155496e92df0a494b760a5817b067d08ae9648667107e2b5496d855520b64b24333884514964a8c41f8afd16362b5496d92dd045608c497092e508760bd419a850ca5cb01bc78c817905f9320e7f3833908760dfc64185c0a5bb4b24333884514964a8c41f8afd16362b5496d92e1049e094435c92c90cce211452592a3107e2bf458d8ad525b64b9421d84610a1a196c30b92dca5cb01bc972814b0a194b966b684410b7a4b8e1649114a5c33f9c96fc43b0aae170430b86190a1a4b760a981511f3a1f1495a4fe79fce01ba96dcfb525a61b4c522855725b320bc5a08838a5af01142288428a5ab0a0c1b181cd03c2020441852d386ce0b0c12581e905054b461658750a59f25844ef897903b227f49208b1e83830e3c0e052cd8aae054c41b4c63a57a318c49288e9114e18345088a2f02b614942ab8a45106d3a4e2e78e9325314b2e3b591d0941b38bc5068ebaa59335b42d552c7a04e416a113d27d00dd011e0238226a58b025404b83baa1c3141c369929309a645dc87052c380ee261a70fc00f1c3d11be237857ea583002434e52bf9cae352295ecf1906760ce40a592a8a5774a7c125836d0aaa0d8c2ab880ea53714dc29a8a110e0e212436d883d153220fc55292b92536015c00092b7019e371a95cc6a30c1a284437b8a2f0ea60af40b252b7908e1b7441f8afd035e2d9c2a2844f0abd4ad641f8845107a2b549528a4b15321a145f785d125594ace24c8544a56303bc08952af813202542a252ad8a6a14dc508890b145d07fe0ff860d0b014aae04b809304020892954c24b00dd4a9e41f8ad512154a9656a8f36a54700dc01a8582a5434a7c125836d0aaa0d8c2ab87f0a53f28d482d529d887611aa3e3c2b70f8d3bee1388efa8383242c0e0529b8a6e375a94cc3e90b9e157a94bc1ad0a890f1e23a84d9078e102a94ac0ef022d35b62a48d6d13e94a4e06e84d29adb15246b6529194362602947c667251b2114941cc7b231327bc6b1863ea2f7286c4b34d6d9ada27c2857c2d31bea2ec40c480ad142935b68bd91891ada42bc56f85172373052c283517b8a9227c46b685e9215e16848bd50cb8a92434a6b6cd6d219646e26b6d2831ad94a2e00386fea50715248659283231138e692e90271c714a0e2a49282a4fb039493e52898292141a943c7251b4d4a161a882cd064d4a0e4fa90cb0b4245ec4f84e618d0a215c24b8e60a4bf0e344ff525da04e141a8acc54d0a961684016837f22b2386e1d183a1001e386a8acc08702a61434493925f13e219b48ac884512e625344b68a4b24ba2b1a92fc4eb01de27c43369159107a25cc4a68a2304020c3292ec2cb12d246744a64e1b86fe0e841d18e1aa14b49742824e1b9f1e386c70f90a51b3142be2a490aea2a3454434b50af93ea27c492f911d219642bc51a836d0cce20f454c8c630676054c92c528193de35544ae525f93ea27c42b690cb0b42497c591836b081a0bd42a6854b2502021c06a831ea503145462b9258a4ff2c8c0f78a34a197152486589f496972d2c351527da04e134a92ac15324aa291293cc1eb204d432e865927913e149ee2838505029610dc0375279a23a31a293bc153148a3a8419d850d204e05ec93ac45b0a4949ce0779218a19715248655271801e386a937c0ff09f549b649384eaa4c7004c6e88f26a19727d42d090cb24c549ae26684d301c613e2931d19f13e1495e30686f6a197432c931925724d300540a98a4501ba4954287926783de44a292bd2570a1e409c78c81ef05f6131c93052658a1e44a2931c9f124bf168492f5261a492139292fc975071a456292ec43d010d496e21e80129f6b01b47da50cba19627c292cc54b0a9a20ca865c5a1233e432c52292578a0a249c92484eaa197432c2a5854d0ada4524292806d24aa054c924803f09d54956286845b1e32494e19d833f054a0952928c6c90e95467e4f2899f13822574202866d233e2112927cf3f13e549364f5896313fa42944bd524b905e203c41b90a50fc549262a5854d007546ce8d98d4aa48f004c0a8850ca48b269c71f89faa4870e5c579524186b625e291fc531135148f61cb8ea2a3ab47544ff523b892e265291cd11d13e9447e70d8011223d48de1008952a17342e42c2523583d20be2919c381132148c649384e2a45f08044ae522d80863182915c97f12a247444ce52298256))))) (q (q (q (ReplayFast.packedGroup 6 0x141c09a89811bea25aa25ac667078e42144228a4b254620fc57e8b1b107a2a643d68555096a0646351857f0b02064414a847525220f9c0408dff155206e479c44b58cce211c36e86a108f218342ab8537255e28d412c8667108a292c951883f15fa2c6c3d6883d0d0618d427e86f10da2284438588150222260441d80a3215225ac166872d096a0f6c1ff855f084212442eb50a9946a096428a88490db620f454c82170c6a00240f482f506224ae495b89388223199c4228a4b254620fc57e8b1b108e1b743d68aa507ce02045bf8aa90986175c2548df100ae12445b381d30852044406743c7a10a211452592a3107e1ddc41e85dd120a26544bf85350a6e42a4282843b258225a4166872d222a1a841cc857f0da21e941e351158a0e441e09a8df4a15325fc41e8a99146a286c12c85370a6a24144228a4b254620fc57e8b1b107a1a0c31a860d0da228443d28815215225a4166872d078e37c42c181b91846158c22985d6a15318343508259120a085c31a82dd253542162ee8555253e0db4161824b04924b541b1883a9a930264049890d080a109a631c1d305212bce67b81d30dd63634396822b85c612fa113c22b13e208ac4fe92c918c6089c6a48af3204e49743698505087601bc0a48557106d2bce4c789791ada277c4d1914d10aa1dcc75f884f0eea21543b085370a6a09644f4892511d2229c57982cd06a20e5c5b98cc5250a18340af807b05da1d3c7034eab81ae42126a4c97913fa4b1c2f082c32422155476f834304fa0b2c92f8f3f220e1d843b6875109b60ba473889c5017a07dc43a91a4844f318c6b68d49204e1b4c28291750876089a6a4c22b2592318c755898f13fa35b44ef89e91346249447488a704b217841619211235e14d429b908b128e42a442a88590ee61b7475f8af30356490c2a285ff091235b488a4af38dd6352437b860d15e542a679b8e570a6e14d449288e9114e42a437588630dee300c30692bf84121602755d215258d318e11589fd1ada277c4d189b507ce318c95f8979259a0d842e88eaaa59b229c4748925131e0b3496688550ee61f343a88ebf14d212a425381d30d921bbc0668a94a59b312c4c752bf8456318c4c789b513fa4b244d18d6d13be27a449288e9114e085c27e82dd24af0f9c7498f470ba24afc8548855109e1dcc3e68c030eea495a95fc3e710c621843b987cd18061ddc92bca6924ae12ea95ac5ff16e5495e77b84a7037206ec2c086a108f20cac0c68df898c708ac4da89fd134635b44ef89e9124a23a44538c6312f22fb61f385350a6e3a4c7a38bed0ba22154515c7730f9a28aa5f6c36119ee1bac37b860d237a200c4308beca37b0f9c57e8aa514552ea626184bb019a2ea2631c22b134635b44ef89b507ce27f44f48e931e8e1744631886310c21dcc3e68ad514d2130c34481cd237948562f092d2a15314d429b8e57257e1bac92b86a29dbf092c1b18249106d318e2aa85350a6e318c21d8d9ba59a1432115cd6d0456276c11589f31b3608ac9648edf0ccd3f561b391869dbf484476f883f15aa262c7ea8c7d8ba231f27eac83d15322114525883f15aa2474470889f13ca262c9528bef0a6a14dc72b8a309dbf20f454c8845149620fc56a8635123a238444f89e5254a2fbc7ea90271dbe25d41b090a89dbf20fc56a821709a602f40718ebb1dbd3f5631a8fd504b220f454c8845149620fc56a891d11c2227c4f28975254a2fbc854c5350a6e48527eac06d04b2085c0f49129017a038c76fc8490db6211c57c883d153220fc48e88e1113e27941c68943254a2bb495c8891831e22426cdc22b1ada276c115866713e620fc4d88aa50e3e247447092b513c92e2e522806906ce07a48544811810e111a115cd6d0456170c4088c3113c120461158cff0bc2170c6b68811204e4974282816b11d7392c26948118cce20fc57e8ad50d0a3f52115c811045635b489148119716484411592c9042e18d46cd88eb134a26dc0408667107e2bf47ea82691dbe0b744084edf936e26944f580810cce20fc57e8fd504d22114525877707ce264449488ed115613f429a8537155237e633084a91dee06e40dd85810d42183419783270de205846fc4d9ba04e4974282843b0a42134a475c667045623ac6cd422d82f2452411682f69b37220c4628901256a26225c5c22b1ada2e2c8914c5b8cce20fc56a913c97170964908822b25923b7c6cd89eb134a430c29885350a6e199c41f8845107a21243af87ad1532288c36d855525ae25ec2ab883901462644166892911da22ac8b98a1b060e34b43068b8b0afa285450883db18b628ba96bc1e9211625242ab883901ba0bec8b9889c9b3708ac76f825925924b5c333883f108a20f456a8a4b15321a2434285cf0a6a14dc6cd8c4b06aa25cc47e887f1182480a6cdc88312ce23144808d9b13114b5e0f48667107e2b545f48c210586155496b4edf80d208ac7da8667107e20f454c8a231dbe23b449489b72186264429885350a6e141c2828fb1124e13a427d917302120b4c50d80631a593b7e333883f15aa3ed436992c9058601b46b692d70a0e14140a784411dbe4b8a96bcbe922be09260f082490505204645588ed134a26dc4bd83e70102199c55481d3107e211425484a70d9236345528bc50f5a204436f84c30bae032c96b52df808a10a296ec0d51eed) (q (ReplayFast.packedGroup 6 0x4bbe21d8504a2bf4bb42ab81e90622155417c80d5224f457c41c511f845a0444976861525de01ac0ad806902964af47f38f6506fe0e8c8938251148a110422188391076203c01787830f8a1fc401d803f0cce13ac41f8845107a210c88f8ad51496288c1f483e11d7629dc3778eb318e54bbe116811125de48542d552efa4221854037843b253a449c32886a8845b044411692ed8d663fba975c3a321d2004c007883a845b044411685aaa5d34b644d24ff1938e382c4c1422d9fe205ec11652e781fa00ea7f8cfb50c2a14942ab843b0b8200b47f8850ca5cb45dc19b83a4a5c7292c63d86050b020a2432052e18c0a18dc7168a10a5af031445252d58b8e2ea2969c6611b614b3650f8517259328cc34d52bb8ac222942af52b9899e2dbc28352b384960d8a950c515207e1a6294dc153010d35b628a8696822335b408885a6a48709f413c8232a22b287c34e45b7829616dc7f34fef9fde3b0a83ecbe3080e28541854eab82a63aaa807c06314293c5e6d88a309dbf05c40b982f69b2f24d46cb89449cdb24d43a189489c0b26cc74489b69bab270c74489c697d302ac0684af38952033a3aaca4b11c50dbe5a0897c85b71bac6c682db0d81062e1fd8582822304446b689e303161d541b78af313260d0c4ff8dd512fa0b343348a51107e02f457e875f242240b42698be89bab1d540c581111ada278c1b78af31baa27d2579c9ff0a22145451a800904b22fa21b7c755031604441b7836d201e28d452288350aae27d23aac18b0eaa2bcc34d864d0d392bce0888d6d13c627fc2888a3504b22bcc5f44da98dd628bc37b87bf034e4aca5f4c9b90cce21143d6883f0ebe2a944c988f1115e24b44be8345059a0d3444a8b871b6a39b445281d3134e3c5c76f8ba895e727fc4dc8667107a288c12c899313c623c445782dd0b56269c10b83e701022aa47518ef7037234423aac18b022227d495091151469062e0888a01253621545f4818a85b32fa4500418ba53621543c48779022228046b689e313fe22bc49692432572264c1a587cb13ea173c2e8818b096e141c09a8e570dd61bbc51787470e121d5416c897d1b520b34528907d1c0a0a4216cd21121c1062e6b6811113c6280494d885513261f2c2e885cf06961de44ff88f1115e24b427e89b912161bac37787230e6616ac4d3821707ce0204333883f107a2a940c58af303b9062e00082d90376062a95cc1112536215492189f52543291436985571069490e50089f50e86490c4c9529b822249d65ab89fea487155493a8557248620d4597c441165d49d60a89275096a497293ac15106760cfc0ce8251106a02ec286817924e9490e2ab9071106a093c1b15115849615542ab8363106942ce2b18aa1185142a6152833aa10b0b343964e47817a2f326ffc243067137e62888b750d2e2bec0b685069b3b3ec4275422795fa1d7c6ce87ba841b00540744111822227c4088820d1ada4b241138df91316141c64c81350cce193441f869d0eee391a106c2271ada4b240888df9148a141c2828c9902a2193432586530d3a0db481f8335066649ec2198833041a00426fcc217146a144412c86672152276c10b84fd13ca267c4d8884514961eb441f83e7010237fc554866125462bf458d87771316421429a853705ba37e2854c66713b627944cf89b1108a292c951883f15fa2c6c3d68aa507ce02046ff84c31552073405e8661081a421655283e7098625d48de80cb1e2e3b7e24886e18dc24b7a6eac5dd24224b04761865125391dee1b684b584960cfa0c8c2e316b1044608890b31ada04444ef89e9044e4b240c886d30a0e14144938557106e02e42754191934606444da83e7124a23a4453821709fa28d412c85350a6e12d44c7877b072e2056351886310c21dcc3e68c030eee158c26184bb0b0202ac33084a71bf206e436582e5019a1ca46ea477b946a06444da89a30a6e14d412c851507ce249447488a70d06085c31a86a10c1a155c37886d100f62844394870b102a1d3c3ad82bd1dbe1de43bd87730f9a1b742b1855f098612ec2eb80ab1be2015c5b381d31e7306bc0674edf896a263c12c89a3032226d41f388e9114e13f476f8979059a0d1478b83270f0e08fc00083451bea0ee40d681409e2f2bf43dd8f170ac53b7e25a898f09fa002484c81e920ba08f412282d3065e0c9c09a834915c214340a092710886028c04144b5858617742aa836d1dbd04466b6822703224b2408889ad13b24a844c38667107a14dc29a84b49baf0d141da44b59446245444b82d31e0a40bc3964111822206462ee92110a22141c282869d0da6134c21d852122ee0db48804111a422064485f84b502210f1e29889968223199c41e8a99108a292c3d685dd0d0618d484285051e720f1c21d86a30afe16046a48b3725824a4414a896d010234740ed87070f86044225ac531096906462ee81910a22141c28284cd09a610ec27792c116dd06460c8899d135e14dc1f392bb1312199c41e8a99107e1ddc552863501022d4c46e89190d421ecc14981cd1552130c33080bd064e0d0c6eb4191a10a199c4228a4b254620fc57e8b1b107a2a643d684d7078e12d40c88f398a0a10ec2ee92c10cce0f1c842884514964a8c41f8afd0f5a1ddc34186350d4211e430685371e720f9c0408b7f1bfe09a437886d114221c2c40a81109e73) (ReplayFast.packedGroup 6 0x1a241a18c1c9d9708b408892ff0bd21acc9258bc71792201c51a85150a2e09e4164865b0a96188c0168bcb088e3b2a980c1ef204e49aa97fc22d0a9227cc8b5822ca5fb116c28652fb930248dc6885251802241da8b5c549238d366e6cc83511ff535ce28384d30336440262ac54d04ad091651a85f11da908b6088802d022208b412283a1074649c44f88837888215546cd4245845a0914088864ba49627c2122c22d131e27f41a589df022209144da8689109e192c9728c548c97192c41b86ae98ab271445dc4a305a61cb241bc9fd136a263c1a5892511d2229c1bf89a305b71a2442a87732532213c3ba87cd07ce29a47a384bb0986174433084a706520c9c0af81bb05b50916088822d13e2315411689fd13e222ec6b988030ed648444c789e9048a20dc8e88960906f27c489590270aae20dc4e292111346101459b8583052e45ac0f480dd1eee13e4268516b931e25e4166837f13e223a44539027225645343be82590aae20dc42a81bf01461d4411f84ad24a135ce3c3921102221854116898f0d5e0dfc6b989792116382c4a34d738f0e1dac71882cd128e13bc6b948bb931e22ec4fe512785a61eec2568ceb895e1ab62998a14882324646a48904845b1ab4088841125ca08b45ce46ad8222104435692e519d608b4333884715f248444e085ab24d6409c28781e91faa44a418880bd224d45a600880130fe11ab60888ceb0d5a45868198a350be20db45e44b9d93b626c44cf83e722c11ab6088841125ca08b433388490db620f45118845149620fc56a8afd13b627944f98975133e270459b85ff06c21ab41bf852f1739447e52290cd9f6a49525c5c4d3116a0be40f290268ca725d41ad90cc88230444675864b0d664844329822d0b56447c8b4916b0cce2e2c41f8afd154a2b5420852f98b060c0c396516b822249ac5228a470d5e14141d0892724da498c2718103214a048408f81c7039208ca8b4c111045a45a4333511f82221acc3258ceb045a447c3338fb5107e2bf45528ad5082245aa97bc207060d21e643c8ef688230b744ed89f3123a238444f89b1133e3aec94c890b07ce1a2437586ef21562aa426183431b1a1c2452384a9036e033c7ff925524a620cc0848e850821447e2d592110c9604443598ceb045a409c287911f0cce211c57c916903d23f548948311017a4bb297ac9bd224a24fa979c9c7224a2522976d127138145a641f8ad50d6645a288fc50f204e16ac0888a470d5e0dfc1d0911f211607a489484c72005447e931846d04b219a441f883d10922bf451186db173b276c4f289f312ea2474470889f133e41d475f8e7104122e72842c89512a541764ca899712d2128c8424ceb8222447c97285ab20ba37e41168647146a17c484c8fc3100e33ac2ff8667108a292c8b68d37138145b64d789a9166e2652403c08b011a18844034bcba2da004c5e552e58d4e3f6c016927d8c46476693191c9833a066c936850ca24f250c892c1af1109447e08886b320bb08b456cc66715b220fa783c99112f62bc61a282cd212d2b6656a91c88c9b155c042422d845a044430a864c8ddb285c4b34651a21613d656c8506845b044488f86ed09ea484411682458da63c1c283422d8dda08b40888667107e1d7c56a85ab042e1acc1bb865109ea18d427e902704b2155c122912523b226444bd8345059a2e1c2aa81cd224e4174051823d005a05fc42486db107a288c41f877706fe0ed41db832519da06b40a08af10579476611686ed22bf476433351258cce20fc56a86152266341422083d30b8214349728064848b13d481386ed045a0444333883f0ebe1acc1bb8245039a475c4c88b8712f50916122905c9e0f45dc56cd10109a51bb608884f5045a2b6410b86b30c2a18d49638f070aaa09642ab824b0b823154220837f07463e743338d991f1e498c834800f07b220fc422883d10922c9c1ad88310f8a1fc457e8a4b14461b6c59b8ebf1ce20ed414b86ec95b313d41168ad9258d33ae51a851505860b2432d44f58222447c088802d0aae044411685ab22be1acc329927d0da61944908929d06fe199c41f8ad5107a288c1bb8fe5224a449c04682a50832141c7e18ceb02923ec403781b109d60a0c7fa84f5045e04ac97652f194e23eba976ca411cd949f61bf8667107a288c41f8ad50c2a3ed42ab912b224e3fcc21d850300de05e405d80ef1f860c228afc11122be492e359911ea2bf08b4333883f0aae15549258a4522bd492e6848b0722bf457c41c4b0782a62c1c1b1515f9ed620ba899c01322bd4496369802d224e3f948924ad9822218542ab824b0aaa1704220802d06fe0e841d1800f249508b61168ad919fe15bc8704ad9845a48442d5866715b24386034927c95b348440888ad908762f06287850495b301bc90a90e1242a18542ab883d144620fc56a92ed22660d0c13985550b82449c28180dd01763154077837f15b22f044c8513383d2155c17d80dd2265457e0079126845b044430a822d0c9b193435351338aaa449a88fc6150d4d3fd64e38743130508b688f8ff50aaa08b408892ed0aae199c41f8ad52512449a7fad11f045a4844088913300de10ec94e86511fe944ce08892ed22be447c11685570aaa16ac50e81e9005a199c41f8ad5224e0dfc7f2800f22c60d0c899515fa23e08b408885ab0cce20fc56a915f00de))) (q (q (ReplayFast.packedGroup 6 0x42e2015c497057600ac2c251e3a3c6260265bc04d133e26c44e08cb7094610143448d6310aa21643e687d70dba2f3426f8545017a03bc0d081290b594d4e7e289f31f8a2cec8fbd1f713e94c6698c898aa3ef44745b8898a96632cc42bf4fc58a923be67e291f7136e4d2c4d2821713c22cec4fc93531402180447688ab13220b741698ef8a3ef3f149a98b3b23f647dc4ee89e30c024d4c5b889e2a6a708c459d9351a61219c48e4c6ab262a1a9c8e48fa3055a498a9a6c9f51d1238147a389a0a3ef4d2c10b8b3b23f613f49a68e8923ee26e49a7c3e7134d4d3616e89fb1146239449089b324ae26829a5cb3b0b514d265ec93479002302a8fdd1fb13253f1659d8fc5268b27844db9343938e128c4fc89a52683101424b8a2ca5971db48b14fc5967608c4965810d130225fc4c38aa787ce2a9a086c3131f8a266c4ee89ad137a10142518497227a215442c87cd0f561f5c36e84bd084e137c2a280bd008203bc08681a1025224fa8b4c00f22d13f16189933b19b2128c03385c51f894cee4e18997185e26a2033c9a107ce019c9834cd99366265424b85c5080a1f2c42a88570ee61eac6018c7b15d6109c2c18bbd039a010466c52cb96764b2c4418901131a260c4a78981118a261c7d982bb26821dcc57581d126754d0615d8789104a21545c88bd918a6334475d860506be2f5299dc68500be3efc42a885710b60f8416b8c0325c61b6c3628a7717222842965cb3b259647a44ee52cb9676478c96585c50f9621543b68e4f1a7f128c69f52cb92be3b2c96551fba3f62632934d0c10d3e3a2485e4b3b84622cec5a2926913da4cec99fd2e5217d4cee934823116762d1499d89890462169403b533ba4d22cec11885a50b3e4cec1188b45267b42fc4f6526984622cec5a292691402264c2d291dba3b621543a151dba3b62592934c23124d24cf49728deaa67b49a4118859f13222cec5a285a500ee37ac99dd3090cee0dea934cb3b04622d1493492e50b4a167c8a7804d00ee3d4c29889551276389499ccaf523a13d4e071831509e63d4a972c4ed2611306e60d880298c30f9c6304b1d87ce0bdc17a80bd039a2c72934d26925ca453c1e3834b070e14c4447890d11a20b6c4d452e58462167c59d8b450b4a4c2433b84f106f601dc4418901118a25fc4b38fbb126a473473b885486f7155c97289270a1a14140b78fb506f607c417a5309a6121392972c55709d6446c2aa90050a0e464c21d852502f60bda934c2310b3e16944ac898723bb477489e4b3b93ca4b944fa82310b4a2cec85a905707f649a259dc9e513e608c42cf92e513ea26c489788550ee6300c59d92a313b6267c4c5891d196e45c416d4c6180860e5c6305337868a3002934c98b24d2257299ac39713014c26271892720094b9611885a50d6a4b9435385ff13ca2704984933510aa44ba99ac76d18064cd2984c991134a4c244b15335966e48aa98ac6a7266a1aaa6b6c5f31ad908c6118931513e14cd68048fa0a00b1414802850ca6671b4c8c68506a6630ad410483b50b0229ac3c253278702374a98bc4bd25af033496b4a3b81ee031451d53118ef20ca2863c3e117ad41fe1698fbea08f0b4c1a587cb070241fa6dbcdb71389333e15a8605199d31563a58e06846308c498a898b0cd620f45119162850f2e1c4ba4231845a4c54988823122ee156c10b90470a0e04d4880828703da479c62a5047845a4c5c98a9311042e08c48bb855b146a14540f5854b0ad2143409a9101208e0a1a2b4c483088d08c698b8111045a4c549888231218e15a2989c9e7250347444af516393ca47444ae45698cd6212436d86af06fe15a4940869ca18f04441188507262a4c44357855b026a085c14381ed06fe3f948808c549baf2704520894298ab3ddc17d834316af19bc42486db218d16b60d78942850f262c1c0866716ae20fc4c587790f121d7c4ba82cd068a2e1c6eb8219064a06ec14381df047e1d1c3974231822208b498b9315262216b451a85f503d61a9c357869306fe458c62a82b104624c4c5ab898b0f124c9a997c51109e94cb67d086aaa657081c77b53298116005c21e81550a194c9e6eb8974a64b09f4991c16d00dd2a2e0538181876a0edc1438181151529ce5398140a643260469b89829fb30b345c383451bae073419382b11fb14c7e1a28976a63b262c98dc9ef263332dc8f7528186864a028bbc08b011218ba8a3d1770a194026242900896c302e45b0850d08b6141a2b6cad50906022c2b6850d22021a241a182fb228d4c5e56c93158a924c42989c56d05e931562a48c5505054c4611685a69ff30b4c7fc530f9e6204c60cb819d02614c3641f8ad5260f1a14344834b1f6545661e0857e9d93003c0088ec90fe145464f38c4513b13b2e86a8d2e917726444db88bb138d192e2348504845b08b4765864b022245448ac8549260d45660889151106e4562325cecb0222192c76589fd131e08b42d089610e8621543b6930ba3a227a2984c40524d347445268baa9d9708b40888ecb24d245462f49150a4d308b4765854924d24c1e088854b0a9a00b498183a1220949a61168ecb0a92456693481110a9615348ac911f010d4c0e1d19277010545463599150a4d304442a4854d22b200b4981926907420e8c83b53058bda17ac0a5925ca60704442a4854b0a9a45649348086a5ff) (ReplayFast.packedGroup 6 0x257c4c689e713ba25dc5659280a1af25d425e80cb1285191e86b89b281d7432c0588231167631fc35886ab055a2da4925804d0c8e145428b83a51f72065c0cd930f01d62fdc33b913697ef2fdc33e530f802e15a428650cb816208c459d86b10daa3fbc77c4fc58a2a28d4004827f0d312cee05882311676168c7dd93090ce2365c8654fbb8a9246b26cbcdcf1ada002259dcb3b016208c47e28fbb0b4a46dc9848a350cee19c427890e11b764b0c6cb930ea0f326bc83c89729b2f4b0c3008d97263b26044b583811272286c1a2810aa1c326cc80d90d69f7708c47e28b3b261213c47dd4fc5967608c47e285a5267a42f485c8f8121c136ee4c3897113c626b46dd893ea61f26244d78973128246c46e952c392fa269c4dc894b25170f9c8bdc497019606bc5844d978096365c8a1c97f12d246fc6e989369b2f180431a83e717fa170c34c924303ee2c4c4018a4b154a2194261917b0196365a7c0c601247e47a48a183c70b92171c1f384971f02260c447890d11a2286c8de8860a3d314c44b65143a47e2ff41e3514180ee26227ddcfbb258543fe69884ba9f7701dc7e78981129e25fc7dd893507ce2ffc3308c269f8b2cec7e2509987ce309a7e2d11700ee453a59dc0b104622cec7e2933d042e35066a082dd21724264870c9c9134e376c9a089b8a133453c3008a1b10c61dcc60192a322da160458d83c70ee60f9c534855f04d206e41698ef70ea13f161188313016246dc28a8a350012461a6a0c6d521792cee11880b10b521b5635b9099146a412a058cfc5016115b62a489e481633504118856d016227ac59d89e7131227642e290e112e60b347ba885718f6267424b863f0bfe1b52870c0b113ca2cec2b685a9242247a26a0c0b113da15b499f8230944f26fc42fc99d135e20a44f5456d816227942a480b1167627ac4d789e713b2454442a877319162672058cb3b046215b405885a3228608c40588b3b0b464c742a480b08d5b217c73840b18462289c972856d167602c44c889f913c226944e3897b092e0d143568b3710062024601875f0f5e209461491cf0aba18fa356c56d016225ec1188b3b144e1ab44c882cd068a0e044d289c713c227e449488ed115617fc30186a70d5e19c47f2912d09a202f417487630eba1eb45118d41239d02c62b680b112e226f490e8987059a44f466bca9d10aa136c3a840b1a1c208c451386ad167616a425b856d09fa17147e18cd71306223c468896d06a21a1c42a87730ea2411c575855f078a02c4857c1d32515335e7e185c519ae25fc4b384970daa17fc41046d586b61a9c35786711fca44b466884d10daa21527f2cfe50ca135061ed8c7299af3f0c2e287cb10aa215c42787730eda300c3a88c7b25c61dd42b392a3095a12bc66b8b370afe160472f896908120e048574cd790aa1dcc57585c50ace213c3ba85ff0d4e1abc339837f19ae4a140e981db1a8120864108b3699af21543b98aeb039a215c63d8c030f5617144b48497177a101421382b10b06010466b50e18d5a15b459d89dd134225dc4e1898d07020d4416684fd21c217fc59b880310162b543af87770f761b6c67b8361185237d494284af03a60602870c9770462270c4c68381059a248447288a30d4e1abc339867121c21dac3c387a9175a2e244a281a1261e01045da840118e5438656a918e8d5b430c2b68b3b23f61ab485cd0c113c51ab67e190bd0b8a3a24457892d12fa27244d38f7510aa300c3a88b37177612b425786030d59289e59d90b920ba289a440c881154d42b68a0899091033f0c7a488810b8a43843e5505da6a208c2553ccb713b9289e59d9345167616a42b68fc30462289c4b889ad1a4a0c5c8564a278ada2cec9ac8a2713022a9c4bf4a27a0ba17147e1888b121223344b589951432411c42a90ff1d223dfc053815f07b60f9451353599386019c4d95357931a43544af8d2b12ed4d5600787f0a3f325b41668f90910326344af897703b222028f2c9b323ca2602692d1f9135a261c4b889bd227a128c69251f9a676336403385c520ba47d67a3897ea0bb17143e58855109e1dcc645905c99b333644c050b996764d348fa8b3b046246dc85c4e6387ce398a8dbc5070a0a249c88d41cfa36e437c8fd81cf23f2278a8dbd1b713f5073e74481cf12e14d3687389f3269a276a9a9c2a904294d2e4fc8601140118ce0458632a3eb08c42b68b3b1f6a42e42fe930909e2094c49384eb01de47d4934c991136e280491ac94912f645cc6e951f59f8647ec8e690e1a3ea2152129c557200a13ac030848504a53eb67d689708bfb11a42fe50b9a68a49a44fd89b913c6269c41489c89f8b08c42a485a316763f122b6cb3b0ada08c42a485a31f8b27bc98c89f28adb15b411890b924223f142668d730ce21aaa7e2cb3b0ada4d2c85c8231062648448f48fc521c2143c8138ef90ce228140259213245e484c8c383d52486143410a808902a948be0418087010a2f2a909c8df0392490a8f4c2310aae0c4c7e28555010600f401c84f5204e490c8c350b984624d2c2b690b925ca46b285cd21104620c4c59d855524263f1694980dd246a409a77cc6ab0d4e43747d04cb7a3d2261a2b6cef91bda4d4c77c8b3b1f8a15b411893090ce24c522b6c2310b462cec2b68673196d15b61188b3b0b461a9c2ff86ab1f4227042b68803245e)) (q (ReplayFast.packedGroup 6 0x24ea1bdc1cf130226cc49c834b0b8a1a1c171c85b0db63252118c1cf04620b8c1bd87d11102289c25c837a9103073c11882e309e20c5c27280ef110112e625c897712ce3ebc00e88ca89733f0c25c88c79e9e24d225ccfc30696312c7cd88550b8a1d4446184b900bd0b8e4c489e713b225cc17188c7062e256a3e8c37b11fe27744c389bd12e20d2c16687d1127e0c5c65b48ff86f623fc18b93571f863d242e28fbf23f123fe47f897712da17147e18fbe91ff0d6c34488550f9a103c49a82cd1d690dee4c089ad12d626cc8f28a19062e216c1c088ff12710b8e4c489af12e63e7c4a042318462073c98484f105c60dec513c98712e23e7c49f437b86f621548c78c2f25b10dee3b987cd1f5a103c4a28c8b126d0b8e11884d7039e13f44c0888b119a26b44b589b30696171450c82cd1ec6215449c87730ec21d4473c8aeb0abe0f148574231839e08c44f38a2713b108c60e7837b239a21543e68773046219845f6898d130e259c57582e309792fb61668fac86f726b469291e48463473442a875109464cec4de41cf839e1ad43558fdb14c6188c05891d9046226444f589b713c2271c25182d30e56292c1bd89a48463073c35a86ab1fb6298c31180b123b219ec1bf85ff168a08c41898bec99d30b4c75491d097db27948978855109e1db46018e4f25f6128c39682d31816253a118c1cf0d6a1aac7ed8a630c4647645a2912f1f86215410ed0d10ea1073e10e8231039e303c99e41cf97da26444db8a0122e633a40e78deb12f533a618991fc97db47ec67481cf062e3f0c8708dbb1d122fb2674c313062a33a2118c21d0d7608c27cdcfc312ee25148c7835101962c627b1c0b1168d381670289ac981f27ac4f691b125b6303c56a84f1062a3f0c6f14deb9ba60c5c4a44ce9a3b61d0c42a885b0eda1b6c71291d112612fb64dc8b3b9f3625f210ec21d236e2cea51dc25305ee0be4879932490ef09f4037437b89461cac52183e7166e42742af85ff1fa5094e05b816b01d1087610e80b113d64b6c42a87cd267a26bc12991411f560b6e2788f6284a7094c33f8315181d094e2788c0e843b2cec9848b3b1f6a21dc809867509e208744c08991130e25fc7a3898b0b86094c5f6896684a715542ab82f7232649b4129421d967613c427e821d1b762fb46f5807712d225f44bd887f118223f410b9256843b087451d8b3b09e20e5c16d89e1227a33a449f42db90ee2cec278821d05ba0b6c45588ed125226944a483e705a643fc1bd821720ba1dcc3b6855f14d23c14134932aa0bb06bc1cb87890fd6218c6fd83bb0a6a151429b8a1b068e0d24146849114610dee33a837b13e50b6e43b8fb520262cec33a8397043a0d2c3a18855109e1f343ba871f04ca0ca409a82db0aae1434493844309d6464c55842db933e238448e82da84cb198452482f6843b2cec27888770cea18d44db8909119a26b44dc89b112720d2c3a1838716e20dec0d7885510b611e429b860d042e1dcc36d86f707721d4c15e826504393e7e1668f4e9f373d3c4a54bed97da26044c88935239a3c5e58b840e97db37ac5f68a0122e63e6a5f6c2cd239a21543e6871f1e9e22e449b88f517da252a75ad1cd10aa1d442518eb490ef02c459d867909e221dc607c98913d627b48d8894119d24b6a43bc67b167619e427884fd10ee26044c98991130e25fc49a8f471316170c60783131f863d3c4b34c0f9f6a253c18c8ac10aae17fc0f8865508c2474a43bcc0f062637ac43b8a739d46252c6e9897c90ef0e5c43b83971f8647341a58855109e216c3b0875115321dd436d84a90a6e1a8c19383291f5e4bc43068e071b6a29ca6f5c9b7137224e44b591cd003a38ca607cc0f1bd628ee50088af11e224b451d89e29bd737ac4f08963134a31844a44deb9bd647744ac4deb872e0d2c3a1885510b61dcc3b68c030db62c6c91592a3258a0b6a607c9b713720e0449c92fb15ea389259dca6d16620b4c59d89e31bb6269c5fbc3e721fd2cee59882d3072e37ac1e390c107ce43fc1a584a3111e243446882da966348fc4dc4a6d930614c44c94a3b9d46269c1a582da81d711a40754231816219ea075c4610cbd02c611880b101d6368c2888a2d8ce2484426640eb846203ac2cf8b3b01621ac42a48ef88dc3260c4d48dd3127503ae86580b104622cec63f86b10d560ab41bf85ff01d6169482e8fc31df20e947dc817f032e066c99f8517146a33f41a193590dc2279c4d789d9137e26747cf8dd907ce125c4a080bd17ae0c5c5fb87cf00821eb421446e1981e0d0c12c86e1062e28b44c389ad1ba624fa516ca3b1b7228b4251893a947726048b68939101623fe36d8e308dc30d0c33e84f702121b844cd89ad137a101424b8dd9017a2fdc0208b308dc30d0c12c821711fe28b4251888f121a23444cb83e717fa125c85985c703a646f46f887a90dc128b651d888f121a23444cb83e717fa125c25d85c7145a4cc43e984030ece3c5a51dd341110e23244828a3b1bb24cc40668a6d1cfe4a042bf48ff932a26a491d916d080a2cc44058041183e23fc9214c0f938626844d989dd07ce2cdc6078bd6a6b325cc4bb896b12e225b44b4935189464d029a2c96b12e225b47ac896881d703ac2d4533f8d6231fc34b85b10a11436e86d8aff95fe47b2536c1d317f229b46145281900614bc5528de8a26f) (ReplayFast.packedGroup 6 0x96405884fd163639e458a92a31cbe0f9c24b8a69080610a43218537043e2052692c9af127248ec30081af0a8a2c3e5878a1a90f3019c10e8d251a7e35042a48e25261213c416e898d136627744a289a107ce0e1c4f3892111ca228c8db8a3505a6417487f82590ee61db453491d110f13896033821d1a823fbc6928d3f0a924c2433a84f10aae05f44dc89fb13c6269c1f38497129606bc71286d30a0a141c41a80b924d938967f786931bd73e1c5844d419a4a087469f817d261215242788dbb1a8237ac7128981126a259c945897e9c6706bc06583e7161138966928067043a05f469f930909e235046f585491b7646dc91e8077146a085c12c90791f86180450d886310ca21a43b987cd18061d4463d86db16362c4c9518e5f263a38941f38a690abe06e42e38ba91ded38964b48e33126d35060be8d3f261213c4539c9b914e6264a69fcd3f217e3494033821d02fa34fc2a48e252176453c3008a1b10c6300c6058d409c4b42f485f8f81218137ae6f5898c9a7f05f410e8d250a92389210ec17d0162087469f8b471ec70c5c18a90d29a8f0e1c50d8d471be934fe0be91ac843b08748db817d1a4a3d8c88e898b1436218c3b68f9b1436218c69f89c09f3726a417689389ec727244c9894b1bb60b4c75482ec9933326434e816d06e9326622e85fa843b05f4058821d19320c545a391ac9933087464c8067146a34940be80b1235a262c4fa911d13de279450d88670dba218c601876d12863ad60d78545092e39e65898b1503ee0fec2718675009648ac0f482369c4b26e473c89fa9bd70e1c323421d9a4a05f40588deb21a60c5c5a389f5229e44747e18a1b043a218a6f5c17d1932019c3478a351a4a02c46f58eb503d6262c88b911d14364b2c4314c9980ce326403380b10a2e28d47128dcf15be09f475ac5790a961282712c17d016238945a68aa721a539e64f189c913da376c9a089a69c4b019c28a8d2502fa02c46f58bd100121a642e189b113b627bc4fa911d1c4a1a8c5fe91be9c4b218c430876d178a382e1f3922a9bd705f469290e11b7637ac961898b1a4a44740be90e1247a286c43188690e36300c36d90d9162a0fec93984ea9bd73f0c5368b31247a1b8425187bb0e5a21843e490e5097a252c065897c87eb1adc6e785e90d2e152c51a827d04f232ac1fa865e9a4b019c35b80b119ae1adc64c4cd78a2a145c51a8afb0d32303e13c847f8cbe11fc164417d80ce1ac463f86ab055a05f41d2819b267e44ac2dc91468dc31b844b64bfb9c622bd45d6417d80ce1ac477c80670d6231fc35582ad074a066c0be48818e4605020becfdb24963264286851507aa111a033c88102fa335c03342318e860074712406780ce27cc0be8231239247dc033c54900cd08c6033854913e602c40338231110205f42a48c3513160c4c18a8c0f1a4a232e4a58ea312ca4ce47054231910205f4465823117f6335e33a9308846326dc118897a97f72fec0be8067016219e4278854919ad2fee0be80671196152498a48cb9102019c2a488cb0cea1ad45fd48cb8162019c2a4817d0cf213c461a88cb19ae264491a89b699af335c4d84c358d4e1aac7ed927c9827304c3e54bfb97f626444db897b1402437c8b98dea97f722040be84e501de30d418b911717f63f3a61accd7130230d44b548cb919626e2692c04b1766458c57a91c0918f0b8c4a54881918e05f4058867f09e2220266bc8cb239a470c42d48cb92fa28044c98f9f1295231e66b817d016219fc27888c7132225ec9938948918f05f403380b119ae19fc2788fc30a92232c463897491973f0c1a588ca99af26dc4c0817d016219fc2788939192a475c3c34bb383da0c4c2a6823b046e0b0410a4b8f839a30a245fc3170d01065e1c081af01ea0bb43b8876d15f21e2408b904f077601044b182b1171d05f60be8ded00cd05f60338fbb00ce28ec5d98067117e335c18a854902fa065c98d910119b307b47bb4cd7976622fc03380b109ee2a8c2a4931a9767019c51d80670a9227044ba838117652fb62a489b097670b3466b91cc954f0c5c33d4a3b8a92262a171c2e30e85289e5ea854491ff437435748819476065e440850682fb022c8bb88290d5d02760be81970139232e344885510b61d8436d8faf16f2250a45fc6b50d56019c53186210c462d141d2882983361f46283850d08b6152c223437b95ea0bb61698bb2839f2d144e0410d8aba0bb2033c1cf00ce26444f589b713f20434118897b06260c544b1894907024ce4827423193220d149938949062e44e2086c06713c226dc0e7837b039e019c058867f136e27841188949021a06bc4fc91b7134a3ed424b83e72026151458487eb017a1dcc17e81cd14d10dee9a189ea846327ac2789342821b26444bd9327136d019e0e7823100ce0c4c18a87d1154e073c1188067062604344658315260e216c36d837b185e325449b437b869622fa086d1e3135d019e11881cf016219fc03389d913ba261c1bd84f1021a32da1bdd13d10b61b6c4c38c95127d019e058867f039e0dec27888ff00ce279c4df88291339019e99d84a300ce4d042e2907f12fd23fe058867f09e2073c4d789a919b2478a3e8c98922a20b8c4a0437b86f6073c3e888cb9f6647d2440c50d1f6a116c8098fed0a491f461bd81cf260e216c36d8c95128a30bc49b44b9992a)))) (q (q (ReplayFast.packedGroup 6 0x2cda66bccd71d8d47762518fd30a62101459b880910161ebc60f8d9f1bfa14bc8ee83f51682430a8eec92d11e222bc4fd89072489245e48b868ca31f241c32149178a92267a3cdc5311295161e6018b372382161c6018b3712d1161e332821b0d1a35b42c38c03166e26922c3d18f0d1a3d6c3e6834d09461f5c51b8bd70e3e300c3d5891723b21e6c2028d490b0d1e6e2ad8bf90f354766203857ea387251490b86b51fb6472473a45878fae128c29784df031e1f341a68ae3180628542c3518fa3b2199410d91d30cca086c34691c31eb6463c3e6871f18061f341a691dd1242257c6018e170eda08046fe85851ce2478e1c48e7ea3bb167c63686b50cf6152c2a68b371062054c5f9518f8cca086c3468f5b1ada463a8e1d1c323b3476434651db87ea42f28ecc54923af14c44fa51c39eb61a34332821b1ada470c8e9c977242e1ad47ed8d9923930e8c35551c39806463c81086b5216e15fa8c7c71b231e46f64a480cb25e5463e3e6840f0a92250a85cd2371eb93d6e5f6868c9adb1ac46e78d6d207d245e2e584951eb618fa346c68d222e1a3448b90b8a197241c515c6db0775245e8c790cb0d1a245c447890d11a226fc4e489c30c0246f424b8bfd0b8e172451591bf8fd6209432185370a6a4a5c4834a2b87ce28aa8dec997122f1a3448b853113d93f7e3b98a6898570e347dd4bbba52e28ba48bd18f237a1a3429884a3185622bc49689a7237e14bc29987a90f4e2bf45528a6b1fbe2eec48b8b36a38314c44d351bf880a31da8ded0cb0d1a42f28c7cb310d1b1a34332821b0d62217c96689db0d1a199410d86b110be4b34865918f138146c63e6871b0ec222228c7c9b113de463c4f2519b856a1902615c037006600d4615518fa6a2267a42fd2a10d2d1a36865866504361a344b9897112f625dc744897d12ea19342fe91651b311a36865868d10be430a346d0cb0cca086c34689f322fb17f43268f9d22cb0e8c86a468da196199410d868d13b645062fe8f6598b243548b4864d8c9a054c7b250d582a2482489f4c59874243a41d1801326a91a368658c590cca086c34685c521aa24aa89fc08922da4c0a86ad33b0fae1f343b984a31fa60d3451b91408d1b270c86a835b227e215434689ef0bfa45948be8ec9049e2c84326517d8112054493b9209003645b62219246a2cb0e841d18ec8a27f0d6c47287cd0ec22f5c89f84bc98b326b462c89b28c9b15543264c5998b226ba2fec0650882189c282850d1f6a17f48a8c3370b81451e1d092ea98b30d6c4d488cd1212222c50c8ccf10aa1dcc57581d30959217e62c90c1228e26fc42f89e6a28f14c46ea4c59937223c44968ddb13c627ec1ad85c50d1a21543b987cd18b24c5c575514186b6171466892bb10b61b6c69f513f92424b5c61444ad98061db41658dfd0ea212b42578e7f0d9215fc30186faa197199410d90cb048b1adc1228ec6a27315542ab8086a1bf1d846a250cba196437c88bc96d220b14c44be50dfa196430c86590df220a445c48688d11682215442787cd0eda2a64207912b85960e34868853706121a8c57680af1a59445e865853121bd44168658b30a1cb4b5c17350df9bb643465a092d110a9432e332821b21771ad4850cfdb214142be2989068a1431ad490b86ab168a43a41d19104a13b37544de4e059c0a26e26dbc76b061529260f6854d053b08ec11b829d042922160d782ed174a221210dc067043625e44da8db713fa2714251898f05a61e4c3318ab5183e4c2c1768961128e0c444f88a491fde0bdc34982f725de00226dbc067136a263c3a1885505a636da5bec689017a2df274ece9d12a922fe2d288bea1233f0c3a8507f96f224fa809c00f0026404a83cc54913c5419e6998950a063003c00980111061408618b8cd2a027004441d4d4598520ba40e98d449ffb0d141668b79112a24c2553c2790cb50fd62cf83f48cbb1adc2d28aa688c7195c231865c870b0e146fa4fed84d230a27efcd27043a28bc7e9c0cd097908762e481db0ac1086e03389c5136a128c4c7821b00ce27a44e289a3136a27f47e989f7043a4d442a489de9fa7019c8d7924b04393efe21e91649f771a7c8724159802a056200fc095003d3eb62aa913e9f570c448484f9f894a140272fc6351cbd3e6e18480f901ee428277bc5671fbd1be623c86f882d344040b445b78b6e01ba75ec0971d791df6166877c82b340c40ac484d8ace2132722c0231ded007e00f8e449f0f37448334f8180da4082743c2dd1d0d3b260098ec8900f1acc4034ce380da338a7bfc4cb23e53ad60088ffc9cf30b347bf4bb185962ec272fc57b24713896166917c9bd744ac3694cc78a22133221fc08d087d0f361e68cc680bb0a0402e421b859a086a6a0c26104d22e5c2a186449a7f025404b83bc9a4b15e456f854b0a9a145c9448832962b03346ec48798c0a08142c046fd8c062842218c6fd0a5e10c240ad19b136d087e15e83b8843b019c4f8417d936e3ba44b5406780ce087469f8d411fde152498484f10cea46dc349887902fa260449a897f102a261a0bec06702fa08746a085491a7e3fbc98491b7146a1a4c43c8e2509e248f469293090cea13c410f899d13b2250440ac3e7092e06bc6f5421f8162180450d886310ce1db460186dd043e3ad449f421f8c02286c4328c7b10c6300c3d5876d0ee6) (q (ReplayFast.packedGroup 6 0xd5c1ac8a431b12157a66bc6b719ad46c6464888712d2266c8d88f3e96772cec4be51bd927226dc4b5835b02152ece4d7894112e645044f543f5824e0cf42d282db00962ecc2a483f4a367138c27289270e250fd619e83f51e2d45061658f4ea20b4c4c4c650cd9582253a857c5490b512d1e18a8b46867b0cf403350a38b460c4c5244b61972625aa250c0fd0aaa00ea1fccd8b20c50cf609383f9067a2d8427884a11e2e3f062a69259024e43348db4f17936227cc4ba91531e2e250a5b0c33d07f22d842504e0d8a1a3f042834b3b85962cea5b0c12709c61394493850d02a64922250d34d13c90cf61fc812709422fc45b084f113ea447419e89b113b627bc4cf894312ba358c1f391b31b212bde94a84ea867b049c2788bf1236e145428b8a3515ee40fc07483fb06792bde88e89e50afe2bdc2d68d979ac6151219ec4f10096446c27581030112067419e922719c6212c14d82151c192d861fc812716c2365a7adc57f13c9365e2728d971d0a040c286850701163f025b0c3f916c227d488e8dcf93ca2b044ae4b6187f212840938ee516c20f4c2714b618ab2072c27184e5101e106407f8693011a0eac19c44a196c215342a583f91066291428a8517146a128481f8adf1b9e0d8c33882710af13c4e0f5857896c315342a583f9024e23cc0a98b609ddb152c2a68b0296c3138c2728b6109021432702cd911bab31ec3b74d9789c613941e887139d0a14321fcc3f90aae15242aa8e0487f3049c2a48713135e26cc6cf89b90c0237541fc9140901f138c49385048e27203c34185490aaa155c3898127236e3424583485f854208e2407c85f1b2e1a44407849f893e2c1a407c5570aaa234c3f18835101e428c5604dd589e230162aa8557160723cc07e84e490bf15240938c0507f227844bd89f91292032c0d78eed13490fe61fc8691a59a217a24fc693207e10ec58143f9824e15242ab855500960fe424f867511e6054c570806109c5127e2ab85551baa054c570849f160e1a4c81f869125393756479803d010a19c48314c0589e215542ab88f301fa054c2738ae108311a3660286a28b6f052c29241278cca086c0938f130b6e1a344e08dd50c9a3d6c2fe8eefa20a44fc8344dd5a42e1ad47ed91c920d116de78989c11e2627244df89a911a2243444781270cca086c2db89c70a9226f46ea85571dde25545068ac11d263d66305860d0f1f0e3429b8a11255a28bc42d81ad06be1e3a777c38d137e26f44d488d1121a223c10b92151eb21a1442a884f0a6e14d43b68a990d46183437d8eef0cc240bc7824eef8f9a1d4425d82d705aa3bba7acce890b9e174410f886310c21f3456a80630d12242c1a186ef156202f47ac84c10ea20f847594f598eda198425386c9040e3c1210fc38d0d462bb429b860d255a284403d885b145e1d6c36d81ad06be087a2dbc5570aaa16da789cf591e26199410d90af242e1ad47ed91b9a392440a7e2c6b517bd3d667ac8f1313613d66332821b024e3c4c34690af1f8a439c7ac89daa2fb291493d88329eb33d644cf515b85ae1b227e2c36b0d621a6434d8cc3146a3f1413a836323c142be8eb8f139e26155c5a281270cca086c6ec90aea2832b044a9511f835e252a857c555227220d40428083215d3c4e34686650436049c789864d0aaa3d6c8be91410bfa441489f800f1d92404c7a38830a20b193400890e921a93d6e3588fee9e271a34332821b024e15542ab8e058b6e1c4c6eccb0702a63c6421d850c9abb3bec0f8827d06c516de1b585b7256641540428d5c8b6f28d459185e50b6d367e70289ae9b2f47f45004d5d81060eaa346c6650436049c34685490a9a447c92c4b83862a3c6479082f703de037c037468d9b2e0dac6b685490d1a1a3c28a8517146a49fc8f08f2102a60d8c3398ae90486456c2bc468d964646e456f4127824e357434641278d1a049c2b646e58c9a019486a8f8e8b0f128c60441278cca086c34681270b0e17fc7ad8b830d3e37b437291d306b6367c297853314c624844728b149b3f0a3414c82970d5933562a488e0962b3c4c30846e59ac2180c30285ff06b63cfc3e6876d0fae2c5404c80950dca34fa58ac4a3146e37f4165835b1bb203140108b150d5e0dfc73882071bd217347f0801d142d2e0e7ad84a3170614c4868897c9707199410d868d024e37b42c3c3f51ada161c4fd85492239161e6b685491cbd103e7508254824f1a346b0866504361a345c1840f0b0e21544128f5b1b3e0b2c5a084051ada128c4b187dd040236444a4858513f2202c2cf8c6d242e1ad460f8fdb0cf60c1c7ce8121024e0dfc66a4d9f8cca086c3468b831ada161c42a8b411349352618c867a97074414346840f0b0e215441291c1170614c45104b83a3b6125c298864305762592510cb411401245e1ac8bd4881f161c41287eb0d1a199410d840f11fa230443f8969220a35b48e9897b092e18fc2a285330b9606b4297918e8f370e2415a83ba881f1a347ad858710aa2094332821b122e28843cd91e51ada10142518ae31fa62cdc4048af90f5e1e548de8d491b3e28dc207852f0a66463c8e1479b8f3647945c14a21880a199410d91dd1ada408435a91f314421f228f9c40509462b8c7e98b371012202c3d78795183e35246cf8a371bfa14bc8c78b4113f1463e24b918ea3bb47748f2c7c914d6) (ReplayFast.packedGroup 6 0x215442b90670eda31ec24b8e4f05da23ba94ec04b21454a5e4a289c3131a0dee1bd8c94a2ab4c648aa4f7d9282256c4df898906f63df28aac945131a441457a8c94971f4a5c3558b8f0aae19348e4915525020dfc35392c70bfe189c7ea8f8f001e39d4818801324c636644218bad0ede292c59b5297971e1aac3538629074a066c2dc850ca48f3f0c42a885b0ec21b6c9238faea52b3d7c7d74bfb932225244bd8bfb138d4a264c88949110a271a770cfc310aa216c3b086db1dc23eba8aacb8f252a155c326869123924a242aa854922aa1aa403286e50bfe3e740078e1f1d924d2400d51558d4e17fc3139154a15f42bc33c52958d562e3c2a49289171e16a433c86a71bd618a48ba83a51f7235cc0cd84c71f594a2e725856f0b814a265a28b8ea4e70b2c93f51b99c3e15247a9927d1ce93be64c1894f12fe49f449a46ed8f961bb25c7d1b901163f6c35586a71b460dfc53285ff0906415c282850d204e3be48a98333066e439c2fb92731faa2e3a940c4f31dc92e3e4f9897506b6285c42a885b0ec21b6c5c74fd586263f52939cda313ca439c4e09273172a27ba939c9a12692254277cd1b91fb63be2400c8011b2146e692291b924e549fe1848af520e949f679486610fb949ce92286ab24db0e940cd850d07aa38328f6d1ed1311491692286a6a4af0d6c7a0524786b60b9a922c2ad0d553ca6202820101ea3ca45d5523d8b3248f278fcf1f1169490e2218fb68c6300fc01e80850b26153c31851c18a1a14140b7932899c3019c8de91c1074633842a9921782a20e8c90b523d8c3640aa8fad1f512e148e620b85929dbf3b7c0d851c180ce3a0c03391bd246a00540a98a45001e14343158441086631fc8e0523587423fa2913c7ad2361342651a8d08a4430eac20752178112103a906cefb067d46c68d889b0a3fb1a1434485c521e1103e2078340a3f326f45d6893ea3ef27244be8bad129547d64d691c320fd315e0a98c571489341e0358d06a3833ed4292825502f60d8a8ded1c1216246f28f9c247067d46f6033854f23ba46f40a98c57a5fa315a8f2c7ab236327bc8d889daa3bb3a0c03351db8026004441851d38aa2154c41851c180ce47042a88553010e054c93b8a451d4228d28e1c2cb12e1470603391c124ee3a0a8e0c0670a9e46f428a8c571d0546f603391b7948a3a0a8d8cc77133d45b62a38066a2ab0e8c1d090e9002645a40078f8f1f3a387c00d85c526912e3e1da82b1171e0a0a8a9c50d02a642726e7cdcf129144e613a8362a23727ac500897b12c64d2c16582010d192d2e2ff8b4aa153152c2a68084a13b152c2a68086855f08f41574fcd937a266c4ec919d12b13f0613f81f484872914126824324f602127c9c9871312264c4c68e8913213e0e2d486789e2f42744df4b7985962de26e7c941128a3a2449f4d6d9532483261ac2cb1e8117f60e5815124ee482404141cb8112022c8b64127862e33ba033c1270396019c35a8c3480cf35b409381cb00ce373c78b85fd1eb3276c87389b113e63d1c4cf4f17824e072c0338dcf1cee46dc6b692630742193435790e70bfe0a9c4f28d6b0a4a116c88d83fb0afe300c41291889cef022c52383a321aa45da6e7c6b118fe1a4435591c91f422994241911a9adb15342a481270396019c6b691b71f6a373c12a92591f8234241b14dcf9ada0e84326927724b1335e4fd85c513c532e64b9897d12f63f344b84c97913e238448e8a309803225c46c8915146120c601f803b09d5206e41d87e310621fc440d8bff105d072e0e58066960f4b6c4f548cb9196264a32fc99123a2258a1fac5a505b50cf62ab8dd9007d0916854833e843f27ac4bd8f8312c5072e19e824518022c1c10f83f51f82049c5f88245236e46cc7da91390ab2071c0e58cb91fce19d433b846908c2195632f865505420b12600c127192e0fd2583c127043e0fd419e824509e20c5433f859f192e27cc4fa89b113ca276c4cf8f471d26174444f88e1123a3d646e743f5867a091410f83f512ca25f4500835b134e26e41658c01094335644f143f589420fd419e82451e2d128610f833d048a0fd409389f309e2138c1fd91532256213c4b9901912990fd610f833d0a920fd42508873160e222c48488cd135a24e44ca896b243639dc79f4b07824e15241fa8873236e34245834bff85962ffa583d1c319ae15545834cd7859645041ad8f93180224da439c9b7129248844bd89e112c6269433088728943155c09384f1094213921fac6b70d21087e093821f13ea325c19e85a519ae087c50089b9024e0b6c59d421f867a16941fa8127043e0c4c16d8c9717e232e40f1855922730f541e9911ba236143264bc5550aae376489c80850106498a10fc3f5067a169466b8127192e0b6c10f512b85960d6c5d9c38d15a6378a10fcbb313620cf410b8635024e135c4f9821f22aa218264bc5a519ae049c16d8bb30b4a335c09382db192e222c48488cd135a24e44ca89b712d60e348de8f3f15da1a8c73b87730c1a076c75f878e992f049c2d282db19ae085c31a812709ae46dc68491c1043e218456a855516822c1e2ab8b07105d087e8e18c9723623d1c74985d1228223f4460887f043d325e49988f511722d0464b912aa38724fc8a08970a38322ac4a4897b13c2269449480cb05960f9c0d7838d152a2c246dc87cf0922))) (q (q (ReplayFast.packedGroup 6 0xf60158547005600f40b8c61b14c500f6098804b02e200f401582570056154c37686b10ce20adc3589235032e0e8c352902b0aa2021a0cbd0e7032d1bb6015820fa46a2c448e486ab21d2315c83b403d805648d42ce867b0d621ad4831820f007a0ade00b81532606041452284c7017500f62a8803c82e300ac72e8f5102e2095e45b8e8282e3134405e8cc721ce16cc4f94131805613cc5028e5d1ea2331c873804d02e204c40cbc6af0bfe27cc8c4882315aa065a0b8c1711e6107ce1bb8e3904ae07ca0bace79142e261c74c894e80572e3c358802b02ea0adc32685570fa21b947ce42b7971e1ac44f98175805605d45338b8f0d621ad473b882909da46cc5028eab2492415c15b8875017a1bb2414c64d0aae1b946e846eda1ce16ca356c35b186916ce4ba83b186b6285c1658b18856f0f2c8ba417582ea15244f28b8f0d6a05d4356897505960adc7bd89ef076217342e589c1128616b407a927f0a5e14cc1c48c9717422c3467943b19382227c48e899f128603d416581af24fe0e2c1ad8a171186215405f876d0fae0ff407a852f142a30f215bcb8f0d6a05d4356897506b6013415b84f31382267c4ae840504022eac165880310161d7c60f86db05d20c2c2d980bd07611ab6015854d171e1ac4502854b260649640828b34832f285c4ba417580562e3c35a86b1032e13cc376864d0aae1f440b886ad062e3cc40ba86e5888214342aa929a8d5b2e3c358802b032e281435a86ed0aae28b41ad882909e6042435689d90dca256c2e2837f1db11ab6165835b0d621ad47c886ad0b8a23bc65089508d5b3d948cb895900ca08041bf86ac91df125c20285c50ee22e5445e88f914e120a65c784f30d6200ac2ab87d102e2193450286b513ce270c85b89dd12ee1dc44af83171e6205d4220850d02a6234a0bac00f002600e20b8c1b102e205d426747d1811644fa3b8c2cb1756076460d46ed940a25d4165835b21ce13cc37683170cfe484426880bd11851bb68738ca8832f00ac5c786b50d62012c0cb82170dda19342ab82150ee223bc414864d0fa224dc4cb8969035e03d4165927f06fe019486a90308fa3125c3e888f5117224cc49d893f080a17144108a718c06181461685c5092e069c0d686fb0dc6011421387a90f4e1eac57e8a23104a087475f8ef68fa3125c0d787d1137a25b42e28c2c8fa306bc07a8a710b8a3d944b891c30fa20192538c1af092e30b4516c5550c9a4c0c4178b2f1b3123be3268945138625dc0d780f5059649fc1bf806521aa21ee007801300351dc67ea8313204e28b483146ed8dda279239fc4970fd21512376cb8f0d621ad487386ed12ea27bc4cf8943138206bc1658b9501ea17fc791927e8ddb2e3c35a8197005627bc4cf86b10d6a439c4e08fd5204e2e542ff917d24ba1abc199904c832f00ac5c786b50d62065c376873f0ee220a64a089bf12e61b940d780f505961f461bf927e8ee32e3c35a86b1258e01b424e8771126225544ac8951129a06bc07a85c5059649fc5ca837f19bd1dc62ab864d0aaa4c0c20d8d0520d239d493e90308e7f0adc4f246ed809600ac5c786b10dda19342ab855526061dc439f8f8e8ee33764043473fa0d246e481846ed971e1ad40cb86b121ce0adc4a0895b137e26740d782bb008603d45de8a8d022d0ade4a189c1133e49f44ae419793ce25144e189a124fa257a015d2e5032e02c4279867f062e2e3c35a86b1140a3954856835b056e260c4c4898d12fe253c20282bb04021ab41bf86af0bfe00aa15bc197016213cc33f8317171e1ad43588a051caa42b425b810910f63f0c27e82b70a924c6215bc35b13ce0e044af910510d61dac3b682b70ebe1ddc3c482e70dda0ba20cbd2e5032d1bb61ad9075250a2ccc0d681eb83762a2a0cbc0b1171e1ad435881eb132227ac4fc8949138e0e040d782ed01ea2fec3b8876d032e2be43c489e1022e1cfc0208963196e38a2256c3811ff50aae86e806483d7012c0588b8f0d6a12b437688290d5e07ac2a4917683d72e3c058804b095a1bb441486af11de1ad42a4804b016225d41ad82ab011a120c2828fb7204e00545a081eb042a216c11a86db05622e7c4a142ab8162217c155862f0fa219d41509101046a49e42674829a1ba29c42a4882894e343741d28b0b18260a7c33a823503d64974813910e8ddb2e3c35a86ec91df2e3c35a804b21461bb62a49154895b2e3c35a9297009602c477c88ef095a1abc2ff8e290dda02248bb855522ea29c44c18989172a25fa538cfc306961f2c42a885b0ec21b6c7d788c314e202f40e684d10cea418c0e4829c8ddb2e3c35a804b1c521abc0588f750cea2a0435786ed0556012c7709247017a0734268823522ea0a840094e298d5e02c41898f75011245dc71490629eeb1abc058885f150301942418bf11f6d217e1fc82ab10bd12b677c929706fe32dc7e186ed10aa215c42d87610eda1b6c7d790d906b6342c1738a8123f234fc49d88b903a64b8c2564cb781620c4c60980890336418c92e92130429304e86e83a516163e6243dcfc3226e3d241a5838121b632dc69985c5143221ec45e90471826215405687730ea23dd41e2855ea0cf035c2684f7586963dd4461904710aa057c86f4a0589e60c545028f7da42219fa77cd2971f66171449f837b137923be94b8f7d196e171477c87cb0696) (ReplayFast.packedGroup 6 0x4b144f2835b20ea0b2c5c9910304120ba46858163034e02942368da48247084c2828507124e203c09181250a0a327c86e918a824b00ac09285f724d6048c26980bd02ea3c1a091c5050246392c2a6911082471414121850702a2496c522802b024a17dc935812309a602f42a68502824700ac09285f724d61414121850702a2496c0a58a45042608b440886af06fe459c2368433214a01bc12c83d90586078426984cd16de07240918234902318848b34125842614144938507101e090c282802b024a1afc4178811233244c41d24811905e04940158507026a49ac408482f824a00ac12185050a0e29140a8925b106600442418c888b1719ac4238af925d90cce335883d144639c44ba41258056090c2828125066620bc8c18c9f01162a1a199ce4b0b15049601582430a0e14141098a450296054492d8a5f165e0ccc34e856f15be49ac7978cc70b4e15645b7866703920494091884520c62a32597d25b067240fc219916694bf0cd452f869c901f469c4074243848614140468c9f011213d43118af187421aba15fc2bf041d090e04682130056090c35f932d0d4d090e0468505193e0224283821300563cbc66384f502d602dc1d082431e56039c2778125024642a41d08089011a169c333884514961abc42f8a8a905f49ac26984cd09f2035c2a5854d0fbe2bc44174b0b979e199a0bac98b12ea0b340ba4a8d94962a2a281c8390a0620ba545c9e51382267c8ce895c849b004412690e9067129c664089ea9023262c335883f0eee27cc4ba8381166516366618e668b1749ac4f8898b15e225d2281c2cb02e9084e2a785470b1a186c5e585030426163430d86af14e244b428790270bee00ac3e88f8716160b242c5829f0aa2474c32c8e0d016e09fc140887518424694408458b8a1e15442c58447200d29c62c682130c363f9435742138b1a140c30d86af06fe00ac2fb9235148e3e1c20a84eb09c603bc2778c911d0a4004081850724ba005428782130262166c4f8866b107a288c3298b9312f522de4f0897b1e02258a328c14f1c1916362c68511005619422c6c58d0a06141472584f51de6474a2c6c5030b1a22dc3158c5723a522de91a802b148e32248158511116d1636015858d0a2219468738b2f1911163628185050a0e392c5388a8b0b1a46ac3284a718a0e14140159235148a054492d883114e200443158c888a07153c2a3850295031aac30d86be8a0700ac54085110a0617fc30d89f10b13439c54645038b12140c5e582a98aa20aa2408c9f110222aea154c6af074a1f4415492389797022c4144b8f8d4e00ac35f4b3593ee277c3fc89fc950300ac28185051c9649ac59a8d730d5e17fc30d8a80971715442a98082966b1414725850718be4cbc64c808b00da154422345898a8e1622597c9f10bfe4a3a58cd22313f11626281802b0b1217dc586cad913e12a36333883f108a2b5463d868513f22efc4d245898056162428890fc951735cc3574a81a1ce4a3433389a313ee27f44c78979092e0d4466445898a0a392c2818d730b121aba477c4911aad20463af8ad5225e43d44f045f78d6637e22cac62d0423084435245038a9e00ac47785f70b2a166c0168c5f06fe46dc813850f04b215442a98a810a06111c408846d15160f644f84a8b81ba04c21ecc667107a288c41f8afd0ca622ac49488ed138e26944f0897b12c639c48b7856307b237f40fe83e514612a0628681531d0529c62a9858910221abc22e90a691df48d42fb861b0d5e0e8c815855111de22de52288b691df40ac81385530427021c0a9850d08f612042c982130586196414091388bef48d42fb85110a0e1414522815124b63a0245bc553214917de01585b3991218ac62b92350d7e47242a99076841f0b2432c417586b6294201ec381126900ae015803d14ce415c20a841302ea153c0cbd005088e38340358fb082eb00ac82b8413082a13b42a9817518ae23ca01ec02b0a9e00f20bac54f005500f60158547007a00ac2a89174807b00ac0b8820f007a00ac0cb8cc709a2439c05e85b3140a0c5c06b85530aa220e40ba882e8b67065c266850f09a2233c107802b0fa216cc83d8b6f002e38322d9c0dd0bed065e107803d09e619d46d190e7032e22dc353420f8056083c0d9c6b51fb6166430d91c90365083e0158553041e331c26890e7017a16cc50280d713e60ec42a8882e8b67083c26880bd198e439c01e802b11de0c4c83d927706fe16cc4e3894912f62eb45d292f2945b06b41db48ef86321bb606e8e82841f00ac01e8675041d06ce657902a826344a41b38271067d00f60158547007a392c7be84c50a0900f60158547007a00ac15b81310fa206cc2ce8f510cf61bb435890e7032e20a445bc5ff116e271c4d289911292125c1768dd50c7d22de897885710b631ec36d8bbf116d230e0d7893e916f24dc64a897e836700ac15b8131007a06cc66384cd119e1344873850f017a4a24897885b0db600ac0ba8faf116e17da414c6af0336154470645f78aa6154491741b3826200f40d984d3017a27044c58885128506ce01e802b056e1bb404481310a22131c0d9439ba506215a0d9cb8b036507ce31f8bd9073506ce2fb81b30aa607ca376c02b0fa213d4289850f0dd91f4631588fe8ddb2f2c3168fe90d4e0aa433886a58b26154420b42b78d6a350a0cbd29713f1)) (q (ReplayFast.packedGroup 6 0x1df663b89a28bef0a7c23145b1880e1b022cacabd1fe9163601589b08b1716742ca4503839a0a72157c2b1055d127691d89b289071a6c2c68696886f489c4224433846a07dc573424384861432200c9dd127e465c5cf432d80ba407a15fc08b08823eda121c48107a238320aac06b086e020c0aa4213874237fa0d5d2c10012407a0aeccbd0d39048e2a8810d8aa60212015c1230a9200ac0d58123021a492c4fe8615101e263c10980b113be0574045858b0866144c813850f12f2453467f82c910aa19643b082c3112a25820aec02b0356048c086924b13fa1854407898f042602c40ae8513204e143c67f82bf0882090c2e08979047a01941bf877c857f0afc938415d8246203c200410d82461524241817f005606ac4d189f7092e084c4f4880f131e249447488a713be0434813851104b227f42e2805f166a1a1441383e5109e216430186050eea1b745088749145e15141698e0706aa0574196410d842600ac0d589e913be120c04589a313ee125c407898f02461b4c282881122ea2714935840512f20b3424e85ff0b622e5459b85c5100620244fe875f0f5e3cbc34e8421017a0d0c086449d8a06141a241c80f090602342fb849c890700ac0d5848324e1203e0d5812300564b1c326882f095e0b068b29270841f25fc59b89828357048c109802b03561854116820f0866152416044338116162c28990270a1e33fc2ab82c90cb209e413b85551842020a160c20f035610cc09186150802144c8138cff101e090e2ab808d0882470404385c101ba30dc8c0420f835610cc109802b045a048c30a854905821abc6f582430832329410742438c2a28742208513204e401c67f847d0485083e09186150d5e084c107926285830b040d5843322bd203e0d58667107e2b542198213005608b4091924b0aae44cc0918615041e1aba200c6d322ea13d2107cdeb053e45d46b985130a1e33fc10742c1824606ac925821313d626944e384050cce211452582c1024606ac925821313d600ac1168583101e022c091924b042627ac30a84010402258a407c1ab02461854281c19b0d5d1006286925d08ae17841618658858300ac09181ab2496084c4f58667107a288c4228a4b0f5a20fc3af8433132208b4160854913c10b0692589a5080a23b449486350d3e2cdc2c181f7052e0b047ce846d0c222074299807a858326944768929115625ec5c381cd22de0b0411a8041176a10047fc4433842600ac11681230c2a4b1c417806d0bc20b2432c827904ee0b0c3578c1d1c3506ae091802b0a0606ac2ab84330cce211c36e8a71191217fc2a4880f13422e144cd480f8cce20fc56a884518f61d0c40745f78246084c2ab8433005617dc9314a718246084c2ab8433261213bc389c949134a319c4fc45f78d7e3e8a219c511266610ca0d5c5f70246140c1098483093a06ac389817f14e22a2c4d08b850a92266a545c5491515053e0a7850c9517199c42287ad0822292c41f8a8b1386228c4c690b70b0614bc8934a8b8cce211452587ad18f620fc56a8a8b1a7a2a5c24b8e5b151a26f42e2863f25c6180c37b4a8d9a7a101429786f70c0a08242c24a8b8cce21145258c7b107e2bf416e88c513063ecc4c384050a5e2ef497185610b061bec13087331fc529c60158213024617dc2818a7103c11c4e333883f15aa1a142a48ec8835700ac09185f70a06084c538849d090627ac7ce88ab125223b44d289c713f205fc24b84050cce211442387ad14961c4c36e91cf084e180c30283d70df61bdc93586e3204e15242a2825913c2124c5d586eb03560112538c5110a921b4c8ba926a905f155c37248118da6141c20c91aa901f263424b863f0a923eca144c497234638fc5738dad0afe0a2437584030ded1c4e5258811134912760918213143a11048e0850f0836127468245f78a0617dc091821300561afc3898627101e20bc3558a5f9bd620ce0ce8f26905f140c2fb8667107e2b5497485030cce20fc56a91cd0426140c2fb871303c2199c4228a4b0bfe204659b89c6901f120c28181230e26189c00785b91f6d1c4e2818b8f0bef048c28884330b17155c999450382464b1c25784830426162c28185ff0c4e45946e880131e4e40c4333884514962cdc834458b82464b1c25782130a06189c8b28f8e8a07048c9638b8f095f14442f3920a890700ac091864d0c52022464484338a224cbc199c6d30a9245d2121c5c104de196200ece53003a3f820f0ca71131105d620280f517320ff459b8661095e180c2c18a4107162852091c02b13e2048c121412587f6107c57b4123824a0784091850f1e321444813821300560ccc11681751eaa422c8d984c722520bdc0f4831e82eb4c142a681750a9620c21ecc57d08410cce01586bf191239dc3558fa114ca455c24184eb09de1c4a092c1250487048c2888ad883630b0c0f4823a824b048c28790270a2600ac09284c50996078478c8ce3026244a417b83a3213e07a40d8804d245107860918511219105d60a98c57261e143423d865904de09e41b141258056048c288850f204e084c092822d21923c643358845149627944e0899f080a2a2c65d81f70586461c0f482350622012a092c02b024614442878213096e1afc355837f07420e8c09290fb260244a405e80e30b150496199866b006a20fc41e88490ebe288c36d89f312ea) (ReplayFast.packedGroup 6 0x1abc353901308821414286868f22a10fb637786eb0d9210cc07b8e7a821b04344f8430395021aba086c30315b204344e0428789121962086c303021a16cc2c682870d3e19ac41f883d108e2a943ea86dd016627cc5eb8533255e279429784a316f602f4335883f154a2b8c42486db107a288c4228a4b1ed625d41f6838904123c74186830701ea03dc16a80cf0b0616c438243ed8ab6284437d86d10f32207c30891d917f23acc36480f7166e0c2c1f68201089225740f69128850f279427e866b107a1f5405989f30cd620fc5528ae310921b6c41e8a23108a292c2518a7717ae2dec48e89db1ed60a1c403cf1d0c590a1e335883f154a2f5c1f08ad51d76128c693891d16f620f42998a23108a292c42383891c3a325c37d87b501860a1a2d9c30315b2270401583030b66163430d86af06fe199c1e8883f107a21245528a230db62b8c48e89f321562f347b58f1d0c5a19362a389da8c5b2b5455284a31a4e3aec1f086cf0dde1c2c7598309148203dc06745b3860616ca2c5c1651f95115e138825486070c0c4f8443783da0c4417a4303807604344f79161100e49b4087410d821a2704297802b136219ac4228a4b13ca0c0c5fc91d9257e14cc41f891d11c2227c50880630d890c0e01589b1094619ac41e87d50a6620fc4f2891d11c217fc3028a110e0e115c357837f086e15f426f83030f75115e1658d36886f19bc41f8aa510921b6c78e84a3107a288c183830d05ae03d40678b7a816700dc01980b311a110ce37b86c101ee22821e8c0370066417c468410d8a8e0432154c3a321d221ea153c62b22050a7e1fd91b082d30f9c5ac410d80562e72020c5510aa6021a01dc02b0076019c2a7803b008200ac03380890c5a33847f485510d4e31fc531837f011a065c70684eb09ca04d488083fb0ce213c433a804b0a8e154c60988b510e6191c8978855109e216c3d587750db610dc5998fae808300ac01d80670a9e0234015803b00ce33842a881971c1a0224880808d0c5a151c35385530b160aa4026867302d222d490f403b808204344e2829f054e153c01586290d5e37ac0469309083213ec27580fd0aae00ea153c04113e10a7e5c780418cce0a9c02084330c9a04342ca829f107a288c31486af0a9e37ac1bf808d07a10a7e41f8ad50c521abc2a780b113222fac14f808d2242115c32c464d886618a40208c8888670a9c0208ad887a30b4c2194041811a0a9c59783d10c52193402086af1bd600ac2ab885f083213ac27180fd09f510ce18480ef1e4d01061538b2f07a20434015864d016215244d489c3130626f44df8667108a0e04169883d14460c1c56389550f5a3c0c14f8997092e31dc1f38429010215f402081cd0865217e044924301091936597854f07a110de4c0898718ee25fa1e8c2a70c9a10dc044808d13160b4c3338381107a288c18480ef09d6106400b83d0886f1934153808d005615440cb84eb07f6151c21b86668c9b04344e042a787422cd415383a10c9a1abc2ff927721521622153c2a7165e1934046866b108a292c5da8c5721520e8435785ff011a193462b9235011215fc1fd84eb09c6040c2d3811f0242302c42f895c976b043432689c0854f48d432689e4821b00ac26b82a7021a086c5c7c64d13e122ee6d38324821b22ec2a4810c904f15f4185410d821a209c56c48bb854e209c08682850d3e13f45c788bb0c6a07845da8a378cce20fc56a913d0cce20fc5528bd707c20fa41f38bcd094620f43ea8a370a6614bc57188470dba288c4228a4b15aa1d0c75d89011b521b4437d80c30f720a1e759828720f92ed649488ab11da26442978533162a29c25cfc81d0c2122ee413802b021a22ec62d8667107e135c5c28ecb131922ee26b8667117620f25c7c8270056043440a48278742209c59ac6230d5d2c36333883f154a2b8c78d86eb04d6099c5294827821a0e84832443197c60c0c2c142a7821a48d42a78b0c821b2cbc08642878a66128c26e80f70b0610c450a410d966a152401584d7021a0a9c10d8b350162199c41f883d0ebe288c4c58827039a0a1c0f69162904f209c69283d7121d2cd601584d7021a0a9c10d8667108e1b7495784fd050a00ac26b810d104e0a9c10d85870946199c41e87d5146e20fc5528ae31446211c299852f0da21bec3dc8af1151b14bc1c08ff900062a32578caa515c6128c26b89871a4e4c8403182d51d6639fc218c3e10861161e333883d144626241c082d3061203dc54642a78c9a27c457882a7104e199c41e83a11e5619342c38974965f188c52a482780562fb44134a718cde211441e8a4b144647647fc4827805626d40868827130214bc4848285119a14cc37d86e3135e222c4d68667108a20f43d68a2323a20bb47fc8045176a2652413c02b0c9a26c2086cfe9246a15444138c5f14e2151c1bf828509fa04340518a8d8a5e14cc251866b107e20f44248aa50eee288c3ea86db15c628dc78e92c50de2284437b872902822a341698d11064a0bb459786ea864b0d1c1da825b06492cbe378870b0cd620fc3af8aa500b22dec6f480cf03722e1a57bd2c5120e28bc1a383b4951b19ac42486db108a31ec41f8aa5131a261c6938a2f1a8217245294a8b868e28ba538c54f13e10f461e88fb6904f00ac2a789b0808f1b8c15d804690330d2c79248118a9e019a407c6c91031)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26044d98f5712a500ee015801900ce00ec353861b00ca17fc08641978b3a2f420aad14923c100ee0158065007617fc00c86b5021b338487390f91046462201dc0190076022c015882900cd00ee08680190056338401d83a4829f003c7068fb7001e0554223410d803200ac033803b054e1aba032c0190d621aac015806718fe18945888ce1007649b200cc10d029e078401d801903920194938819709d6067424f406580560194313844115c2287415f81491f6a14943258ff2832f086c0cb81e08437153c0f0414f8392078415581e103920064086803b24e2086c2759007033a110c0a786ae843715241fd854f13d2492c4fb802b136a277c10d85ff0afe20243d7877c8437153c3578deb083107260e4801900760b040f0c01913e1072600c803b086627c2090c8011815047e0a88e0c808317b432c4019821a006402081e0823b26cc5c289ac808304742a4811d008200648a9854d087a086a08ec019105e010400c811d0bfe18842c4411d821a0c9427184eb0032022c1818bf102060474090811f00821abc64486a706fe08b41b181c7039208dc17c865324990d8e0158087214a10f47df850d093616da192c3030056010400c846d0d3e0fec242848108fa1abc64485050a1a0dfc31a822d029614942348659056219ac422884913ca292c36d8c712546160c1dd92c5052e069c58a4303808200642a88553043700ec0158087148a3ed412a92551a120d8a020c019021a01040f0d00911fd01060868019008207842758547043603f484e429f933a36444ad41e18902454a020c0190076010457080650b1a3b02020c019021a022c01d804120122a1a020c041021a078410dc02b09f646ca0f0c019021a199c422883d0f5a288c0f0837f043613ac27180ef024204745c9897506d60bda10dc02b14ae0a7a0f0c019021a295c0208667108a292c2d3803b0d5e17fc24289e50b0213ac2718c0b03ee047c090906312b901060868019082a13ac077802b01161f4402081031d0a40043358a45108e28d428a8af902624862020c41509d603f402041978aaa106200cc1e1021a00ec1548019093e45946f581971065078600c803b021a0aa410d819714be006408686af0076086c15481e1200e110c0a7c5570b72053c41841e180c2065e2a78019821a00ec154802b003213ac93784e28033043401d82a9064a065c3578303003217fc1fd8c7103c10c0e086803b05520c940cb8302864b06740cd824309d5065e01d810d0d5e043c3178019064a065c2c784ea864b00ec357810f0aa218ba154c00f23b5086e94f824b06da0d8c2aa821b19ba20c200cc10d0076315c8ed8151242e0064706421b874643a40098830821b0434154802b064a153c10d43d1954a1d7c87284ba864b0c9408682a905550c96086854900560c94154803b09fa16c41e844098c0a4afa1e8c59507a207821f6c2d314150f4640a83d10cd620fc41e8849154a1ddc51187d50db62b8c059852f0a660b4c1c08cb3258a3c741848209040e284407b8725117637a21e8c8c5120226447fd89870cd605fc41f890f15aa0fa42978f6b07a20e2437b8b0d19a228da1e8c4a3110623144808991130e19ac41f883d10922dec5528a230db6201c5eb4325821a0aa41558324879325ac7188938864b04342a48325137a0434154803b20d200ac92589c30cce211441e8a230a9e26fc3d6898305a605fc4d4890d111e32cc4cb8c7707ce100c8178aa8864b04342a4810d24960f24312802b055210241e885ff09fa199c41f8aa515c60fb4169883d0faa14cc42486db14460e0465992c50b66161c101832487db199c41e8533144621145258847107e24044c4852f23b216041f68a1505ae31ca204c02b0cce211452586250bfe222c48488cd130226bc2bf840914e10f2635783c90552043401d83a51d823ee4333883f154a391c7d645b18a9e04321e4c10d0d5e00ec15483a51d821434215817f06fe00ac445890913020b4c2a789af0cde20fc41e8a2319660c24104820701ee39fc29784db149e0f242a485b08b67199c41e852f107e2a945718a23108e0fb4688820915190fb61c0838914221bec3da8af0864b2a94571891913120e044ec8aa51e3a1ddc2518d27218e0b4c18480f70d960fb43948141064916c64d683db13290aa6086803b055210cc160c837058110ce2c6927103960e8c2198a468553043401d82a90b623bbc22085570a1a054c2aa88428b63043441785b1055200ec08683a31f3a00ac8a3866b107e2a945eb837f10921b6c78e883d1446128c5bd800f0022004c3e2802f0f063dac31685491ec916c6154810d093f1abc50186aa8553043401d858d055241a41d1849e8b1b189c2c686a6893f01943579069039610ce0a89209010616ec59042a9821a0aa431385ff086600ec2a78667107e2114525849f074616cc7c7449f8076153c35585b1093e16ce8ec8aa515c6003c00980110a5e14cc3e2900f0b0116c67c7849f83960544904849e855304342a48a47021a10cc333883f154a212436d883d07a21abc353858d201a0dfc57184a324961a0c190803b18b20aa4874800f0026349c29785330f8a1cb478e82cb120e36641da8eb50f021a7412c8a348b1b1104282929f0d1e092c2e04433807600ac2198627228e404c0e5815124121a4424fc49f010510ce01d802b148e) (q (ReplayFast.packedGroup 6 0x23447fa898314060f9c42a884f070e0d2c33084a90f9a2a643ba8a1b06520c9c261815f0526346a50ecba7056e430c5078a1d0a62264c3a18ad50ed6297250ecba7056e430c5078a1c94bb0adc507853112960bb44c94a0f864a0adc670854f13ea231e29589ce9087153c897459585ee035474143259746012c2cc88c71f9206c472e84ed174e0adc68c90c309fa409c19289c91c0208c44218982864b14c44a583250b2923be5fa86888247154c5c58123010e40aa463c54704ad210e93d8a4510850c9619289d7241e134a36ac043035e1c6c3b687ab022e07e42138d4b1b0203c41e08d288327064c38f8547141e1b542cc8b47118e252c295893c918f07f41c1c867137107f647b838313ae235444989cb122226144ab899905a641741f387cd0eda1eac25d8d1103f23ccc6a58df103fa380a1c1c4a511ee14ac45788f1125a25944c989a703c2010c25d87cf0fa61b5c3d687210db6352c6f7838320de0694477471f8326231c527871f146124be4dc88550f9a078425d471f8b322d1c38f854f12851c7e2a3871f10cf14ac4d5471f871a06bc38f852b15da1a8c46a8893139624444ab88670a8a1fa43f98ad50db61a1475d83bb0b9e0a343c748679222224c46a81af1332010c1f3849110ce21643c68ebb255a0acc1dd486795f21ebc09284248e3f218c430886710d21f3456a86dd0db61c7c48586850a8a4abc1dd8451171a14ac29a85370dd623544978956949f38ec50048c78b32151c0c98b4719c2153c46388551cda44bc49488ab11da28044c8905d25d1231e4f9876d0f9a23dc52088c7225e261c4418993118a24044a7893503f206bc427885b15321b6c29b8aed1c920edc3e382b306be1e3c6f484a91a4d231e463876d09ae23dc1a5874304622dcc42782d31a9e22e447a8a990eea063c5768dbe948324e44dc8231130128de2a789f28327064c6708d189463153c4fa4a29811e26c2507c6b71d8e0dac34c8afb229205bc9064193832623dc48c85ed219e1b548a58231123248fc8a590cf1232198425184a9121a23447fa8b7110aa14d429b876d1a59064e2a38193062a2e9c507891f1401283e2988a03937a26a44cb8a0f1fe9064e27b81931406271c50ec93b139208c44c14a038a9e475a48fc1e113263ab458b87429233376c00c85ec91ff0cfc19c819b1ecd22ee1bf833911ed17b645d85ed135123de1c68ea291cf26941f389e0917717b466648b5811a0b12450cf8d023121ee2d28aa290e70b2c43d485d9d423e9c19d482f94ce03bc8e6885d10a902d627680b5099e134423280e787ee0f2c27140b589da415c53380b520f6039c1e590ea820725f448f8a00820313b4080882f020614642a885531eaa13448c98a66906b1e243b68d75202d040e417810305b613b45518eeb194e138c1e583f700d63dcc073482f8a8e0406276810315460b6c41a86b1105e21cc45083f114ce0404653883190624002080ce8501de1a4c2a6854911e6040445a8245244122d645a894b12fa264c0d78b8915ea2ec245ad11d16a6218c42ec76d10b9228608188351dd632fc3478f1290f70d144738b8890e7040c16d84ed154620ca42fc245075521767e19016906713b44194103906a20bc2d1859d02063eac35884ed10ba32fc7758ca714ce038406b80ef00de0fbc479855713ea217c88e876f1496415c1fd8f5a90bb13b442e84e290bf25d41c68b9290bb01b435884ed07f6399440a885d10be27d242ec55710b9217e88e8b5310c6300c7ad485d87a623ca081c8350ce613b40818eeb105232fc3499186820716742d18102906f1b342888cc0906b13b46bd867d2502168c2ce8313106720a4081ca6709da040c418c08b1652415a081d0010206133c00b851907ed20be2d286b71af520a62688f7120f5205627990668faf1f5c93a48078b8e2c023ebc1e11372278c3e687d7100e07644b285a5097626e46ed84a513ae12142788dc91295201e4f18fdf13711f5e0f089e313f61dcc4dc8a690ee6074c0ed855f0f9a24b447888af25a905d660187d70eda05d2400c4b709e63a9c5b247d187fe100c50947b5975a2e94892477d80ba414a329c59d0cf5192e42e8a1a8c5f1a64316c4690a3d044600c81108bdb129425189ba8b6f199c4fe45b39e2e27221c1c2b3070639222d8c0a902ce28a22cac37b1325163e7bd804d0267039418a84f3204a04ca2c6c20114b9162625289d68b0f1f3c55287ad0fd210a400fc01f0a89149607e906089370c5c7a84485887a3d44033443d890a0c4c18b843c890b0c4c18b89d7137212942198678887b46f4539443392fa0b2c4a589b911e222bc0d78f4f1d5e280455687d3154a1adc29687670db61fa44fd8db10f362e5c5134431932625f426b834507020b02203c2f71e42039413f806e86c7135c68c432593ae46f406e85530aa220d2181c20b0e7614bc03d42c1a3ee252c3b687891a150afe1ad82bb1eda0ed2155c35b071a2d0479f885b0ec21db436d82e71ec23c12153c019130908b63b68f3e8437263c73c8978830706140c141e193724d3c4f141c983b2276a01dc8f70075043649a8b7912cd00ee3358845149620fc56a8e5915aa242c25186ef1a6e3acc20384308057128c335883f15fa2a943af902d160a349c297853314610066015801900ce153c00c802b00ce151c01d4065936e) (ReplayFast.packedGroup 6 0x3cd467683c31d6511362579071003214a4489444b8642027c938866b10921b6c25790710032244c2528b7b017a112c226447388ea11e4638444d895e41c400c8913094a027c9388b7b02ce19ac41f883d14460de415480130022003c3e28783005e1134294820288970d0c154835704c636641dd842da21a06bc73a4203894a2a9425d8791085a112c2808f35014e063439387250d9228447598203060d11365bd81670cd620fc3e287831a761e021bcc4af20e2006448984a5013e49c40098011001e1f143c18667107e2a9456a8791011e12ec48587430d0a1a2413584530dd61c8c1bc840f9e6a0f0c23942a985520dfc25790710032004c008800f089a20e429c84ad1b32004c008800f081e2ba4458815702de2c8a29cc4af20e20b2c04f927100323534489444d895a0dfc1c4838b0899103e008800f1b32103c0ab806906d23392226c09f24e212bc8388667107e1e4456a8019122612ac0088013001e1f143c1802f0a721bdc318834306ba0d7c19d86eb026a140422686848c63027c56d9270895f14c4154c2a920d1097e1978cc504be08fa1fcc30b061a0b5c16a91e2864b48147c7414f8a2212bc82d409f829e41a43ed814f20d2006404f414f8022003c0099113064a13c431883f9029e151c2ce8f1f1035053e1fc8011001e004c0a7801b2062125c889883b00ce244c252892f0fc6168c3f883e716ee12ec2e486258b8e161a1fcc32509e239d481880110026003c0a7801b0c4a3e3c1fc857d1c3d0fe60088013001e18c40a7803907f118c61928011001e004c0a7801b2062125c2788e75222620ec33b8675035e1894033892f12261f8c5e885451b321fac3e68eae8c4b003c0088013029e00fc6c586310b261894928492f864a13c473a90310022004c007814f003615f47c743258026003c00888f2829f40c400780110026053c8899069064a1f6e2989070864b0064489800f0022004c0a791130a4e41a20a7c14f168a440a0a7c14f0b32019c489852b20e1053e0088013001e00fc6c5814f0d6e1ad47ce90710a561f6c03391bd0b260c943ef8d9b2569053e497814f17be36620a7c14f1226004c008800f0daa1fc441d83e7094a0b2c87f414f8022004c00c8067237a153c0a7492f8026004400786d50fe220ec70f892f0fb6006403391bd03261f7c6cc8fc3266d24be0098011001e1b543f88e1f10760f9c252892f0bfe12ec3e48a6b0a5641c491e8c0b1f1d248e25290d08f6b0b2c79447a39246440a38fc5e9178d1b562a49102856f1ed433e421f86260ada0c5c18b149e019c8de92691dfa062c52791bd24d2019c4a489b71402258c38f89f90d7629fc4d288e714ed062e861821f03161b542cc8e5d0f462ab426746d58af6258c26b894914020e3447688ab13f2413c3c489a5092e14d436a421f843e0c4c43d90ec843f37b410f8843862e3b943dacb390cfd087e05a90c2831727ac86184ed129228041c689630402062c4bd8319043e446c33f876f0b3e1b5c4d289e100860e520c5d0c31bda27ac27689f30316155c2aa87b51072037432fc4d108ca329a0c5c9630402197c3b790571496062a3dac4ed1e32155c42188388f47430c276867f0f461544268854722691e8e2cc8aad062625ec05e8547016a1e8c63690c28f47271c4a4867521861e8c3da4aad955a037418c4aad8aa2154c41c4aa391ce379c4ea4a8d9d6e0b4c4c8492f88c624bc8364a8ba112474a543c969126e2a1c00c86b1133226947578b1716812a1e4d384b7228646f429589988c5b330c3164a81819212f253ec4ed062a04cc0718ef094ef125c6a587b10f561b6c412904f0d423642454c38714fa14dc6d089070dee1bac1a385c911520ee2539c9ab14e30f9c02f89d494bf3c648948521067e09142da8cf894bb119417d91490996147a520c911003224b2170cad5154a12943448685097609ac0b384530d9e1c2c52080cf05c21eea520c0a90f75000e00180a71f3e11ce239842e943b329c26883f30a4515f615d8497008606bc2a287eb0fda1d043d58c7b17ce109c2be8e3e941f13cc0998a0521163cb4232852294073a4476e412382e2048a497c2c900da0b12091c123146124062a789ce9087005406e884309a2133c5588465117301a429141238b32151c15b83130d061a7c38f83250246153c46341238aa6048c4308ad50d120d0c74188439aba3082091c553071a154435185ff22ea048c06e8d5d24ca4a4a192c2b706261a0c34f871f062a23dc421884f10b2216c1928a990dba1b6c49a897f12022314441894f035e39243e385450a6a1a8c14684910f1d0c9634f88f710b62b5436d853105a60c9449d8e011bc50c9634f88f70d063fc42768de2856f151c2cc82b7174e0c9450788b91a32293c5a38a03125e14ac49e82e3130924be4eb8993094a24bc3a148b9856e153c4fa854f174e22e44f9491f86922a2a45cc547174e0c942cc8a0f123e153c897884f153221543e682b7168e280c45c893512fe261c0d78a95017a2d4c3508b5f0fed22e65d38a0f0b32151c15b83250a6a14dc48f8b47140613f43a183870696215442788590f9a2a643ba86dd255e0b8c45c893f126e0f9c25d84c31436198425483291b560c9a501ca41136d247e15b832516620adc5078ba72186151c19282dd143a042448f90c10a6e14d429883c7121a))) (q (q (ReplayFast.packedGroup 6 0x91e1698982846703bc6db41f988ca05ec29141c7806600d461e415589562b2201cc2dd068a0b9c01c8ffd2435037e5ad8956807341fc4d6402fa1ba1aaa00dc36b0072006c00a8017038e00bc06e82f7156219d403683f709a100be0e380df007205542bd80e900361ac4017836b048e094c1228d190756022c0309092838f03a40fc836b038e03a400d80150072152411980b9016e0bdc12ac67509c908ce1b5833f24a601a412a415581d200e435881550a8e09ea0aac155003603a400a80390d6200bc1b58233048e094c06c833f04aa494c2a7827b93da09d629589cc84ab01b413a851f1645091e074801b002a0dac558806d00d2147c0d5423380360dac61084ed02023bec19f80b909c907e601c81e78d6234620e3c01b00720dac06e8c2105ee07bc33a8cbf099d055601c86b11a3203a600d80390d6207e452240df803600541b58ae9016e338c558401b80721adc017836b00362c8c06f8155038e0bdc0748253198616d419f41c782aa037c00d8b2306d60c4c0e391e100d601a452f41c784fe071c0f8415582aa006c59185f50bc60dac06f802f04a61534929415580362c8c2b8840c81bf006c591803906d6037c56f85f301ca101c20686750aee135206fc0df00362c8c0aa81e700722c8c35b82330bf6119c2664233943e039426741e780721adc14d802f06d619d433882f5080e012c0e28efb0bca0954151823882ab00e406f801b16460dac795833f0336055417b84071cfa11742824155867e19d426684cf08ce148206fc01b164600e41b5806d00d209d42fa8407002619d47aa8cc6803700e4358802f06d607e45cd80df197e091c00d83d320ae346206fc155038a09c400d81e70a96037a0f3c01b01d2152c558403986d61a6c0f38039003207e628891bc83cf0dac34c869b08d2004400a80df19fa01bc74d80b71f01037e0348adc80730dac34c869b08d200445cd8275197e01bc0aa8179038a2ac2017c36b062a3ae417a82f719c2037c06a801304e201bc017869908d21a6a017c36b062a0bdc06a82f51d72338406f8013038a006c13886b1005e02242aa8254805f055c12283ab0675006e04380850106027a009c36b20863caa008c36b0d321a6c53c8adf0bea05bc8a481e724a5003e192809f24e200e470f801b20e219bc41e8a231532211452580110026003c3e28783005e08041c681f9061a3c1416b81290d46160c0c7860d14221b141ff9030840708047c441298c1611d42c2403f8cc2302c3508ac680370064489809f24e219b441f801b095641a42bd92628037027c9388a7b0026004400786d50fe2006c7ce87bb15fa1a7c01c8e1f0f0600bc36b8a4b007e158c575820118160b5c16a88990b0611dc1e0880f0c2100fe0098011001e027c36a87f10032244c00d8f9d0f760b2c6cc8afd0072387c7178ad5154a1f143c1802f039a074401f92ff107500fe047929909760f842ae85b10d15006e3af80130022003c36a87f1013e49c401c8e1f00363664165866d03b20b9c422883d0dae288c1008e71075a088200dc44b013e49c4337883d1446006c04f92710072387c0078013002247443ef836b081a307405e8b7b1075006e0098011001e1b5401c8e1f013e49c4337884518f6006477d81f100da0dc42228bc90036440c2e090310bfe364201cc00f007245a42a49258807300e47ce809f24e2199c41f8ad50d0a0aa404f927100723e7433384af20e2006448992a7001e00440098ee910921b6c41e8a23108a292c41f82170f8a1e0c01785cf0122171437786eb2206153c7c7803f05aa4bda01fc8170e6607746bf8a910f760b5c36083c10b0615fc10484790c2100e62ad8011095e41c400c8913085a0e9409482dd00721a747e0812b0a4e0044009800f040620ec04f803f1ba2362c8348b5d234904ae13d82c68073004c008800f02520b2c04f927105ba10b400d866710921b6c41e8a23107e1d7c2ad82a90072362c1a19023195a0ba41da83b705ce08d411980bd056a074c18e81a10026004400782cb013e080c41d82a9042e1f1401c802f1ba204ac2d384ef1ce2060c2bd830320d104a604f92710022003c009866710921b6c101883b007237446cc844d068612b473a831101c63b7c09444ad8552342a226cd99074a1a74225ceb522050e96008800f002612bc8388203107600644898cbf074a36640f4837105f6131c29388f320d10e960088013001e080c41d8cbf013e49c433388490db620fc3bb875f05520e94225868f089a3f643ef444d895e41c40098011001e0064101883b0a36055c65f877b2205112e1d280130022003c101883b0a3633f488143a5895e41c40098011001e080c41d8cbf0d260db41d286aa885b0044009800f040620ec2579071013e49c42ad82a90032244c01c8d8b0d6641245ba8d990686408c165842d197e146413c82350cd645744248a510db602f42938d0b20d221d473a442d895e41c435987a286f319ac5ed883e84070044009800f095e41c400c8913094a027c938866b107e080c69787de8407027c938866b10921b6c41e8a23107e1d7c25790710032244c2528b7b017a0044009800f06f220e4154832108960edc1da8163030e080c10c8c291b320dac2164203895e41c400c8913094a2a9425d87910552004c008800f0f8a1e0c017844d04061bac37787230dee) (ReplayFast.packedGroup 6 0x438a086c6b702d602cc34d8c9d0bde03ac076810d02d62bec35b80b30d3607f4825816d0a0e11342c440bb8176020a086c16b15f61adc059869b1d8e07f433c865d2096085c1a1815b0b8603ac25684f709ae3f0c331876723ea17c42bd88f71f861d4433187930e561de43b38c1f156a290c0868309060e0ca419380ad031206fc147820b0e6e1cec39287310e2a369c07d84fd07061354757825d03b917c647b8fc300ce198c3c987210ece307c55a870107060c240198e6312d2222449b44d58aca31046b744ad82d61adc059869b193a17bc07580ec83fb1adc32e80b320963b1c0b5869b193a0d0c2f785dd01d603b40fe44639306149c4c241fd8d3e2da448c80191f86198c3b3810d070207f2086c10d130107f67e186630f261e5460f89c10f06137418440b382d61adc05986490d4e05ac2f88a351a321adc33c84f103fa05ac2f88cbf146a118c22686b70cf213c40fe8d4888c71adc4be89b913ae252c2c484d4816705ac2f88cbf146a03ac35b81fd08c61974059844d12fa26e42c481e1095a12ea226c6b70a5611344d540b382d617742f88cbf08c602cc0fe86b71f86197434f8b6912321eec3b586ab06fe375a273c00f0c46298a231c6b711ae295c3fa81fd02d617c42ee805d15f6170c2318623001e2da40758cbf268a28d435b82cb11de23cc4d789ad09ce254a479c69f12321aac1d187bb21fe34e43b58e0a91df0dfc1c0898b02de0cea46bc16b03fa1adc33c85f1146a35242788d189163264c166897c8feb07f435b867b02d62bec0b783190cf219ec2a8855317e6020a0fec6b70cf205ac2f88cbf146a03ac2ee8afb0b86006c5ef8b4d03fa2da427b41fd832607f44589149039a1fd416989928feb26c46c38561184e1fd41f38a23245507f64d884a503fa24f22c4c589137122c647b8663183e0ffc295880f1399226618982f6907726fc29d89cc82d71adc34b869902f605ac607806e82d71adc0bd806d0a32118432a80b317be0dd2075c6b70b3e17a4075867b0d2e1a640bd827900de11942308cab04521952075c5e90b3e1adc34b80eb08fd004e1b5840d067e02dc0b580129073153c4ae46d98db2319a317c62f0d35206e4b68d230a6200644be480f947a255a3f8c935129e15f44bf47e3a3a227323efc5a317a11f6e34b8d5b0d310b1616286588f8b0dfc57740d981b2020a325c64b1b211e8e2ce82da8c3315cc26940d3822e046405280d28c2f185c30c800e88df180c237863e87bf1b141ef8a2e89cf0b2c60c8b4314790da61698ea91a210cf616982cb13220da44bd4255867a153c12a433d811a093c1228339055a3a143d182fb0aae0cf40f8827f0aaa13b40368d0f19c2111219ec08d0aae139c0f8827f0aaa0cf403684451a1d1e8e1228e8514ce094a12ac25505ea0bdc77d8339067e066c3d142558f8a3bec12882fb0aaa020c8c980b706760954007806119490956045825507551f1619c833f08ce066c742800f04ab09547d147a384a613b4801478389be149c46b472381c205ec26746d5a07e1adc28c8ec68c6313cc18a80e3025d18ae3f587e90f9a2b54477808e8bf70f9c25d87cd10aa0c4c2d8c68906862c722c2c9d1086729cc4e540b399c2147400d80b30d6210cc6c245398a5625f2219c53919c2147405986b10d6e006c2c285b113ae129421945b18a56274449e80cb0b6227342fd8a87152a151c4e545fb954a1fa42f1cc67133116c6065852b035e235448888930a6e14d4300838d059636e41ac83570b6212f43e98aa50db61fa43cd8a268b6340bc34645858a721484670851d01661ac435b8217062e13c46778f51010a16c42958893122223544e88999139a180424b83e717fa17242e391bf0b0e1dcc2c245b193ae27ec4d381e1094a28fc24b8c2716ee076c312458598062ea453481b9162515c64d08a3f13b914e6670851d01661ac41c1452199c214740f380b288cf0cfc19c819b0755104658886ab031f0e8c1d0800e8167338405989ab0a5626e435591471f4626c2059cce10a3a006c23386a70d5617fc156837f0746003c532846d0c56295c31385210bda348c0c780b3082224f4293893a882317b48108d3909760f9c4cc8527132d02ce3e487cf0fa629ac51187d5148631ec3d6876713de250c8108d39016610446d689e505962e4c10e8b1b081236c4786418f8212063a290cee7031e198425284eb1332274449e80ef18ce3cec184418fa1ae1f4c55287210db61fa428f89ef12863ea40d787010066063c1dd8d0b0a8a1e6c13189168a3f25dc4998c6712d1119e670851d0036346423389d712fa1294773894b09ab3abc256caa50fd21f4c3b389a7129612bc5bc8343095a1a62257cc6713f512b62e189a70bd22ddc4f1446799c2147400d852b089b34644b785370a6a0e34165844d13a2197449e8db906861a642ee89ce889b0e344cc88d51222224c24b844d062e24f406581af1b72319458483590fe60f8c865444d933219f466984f11b0e38cc49e40db81b6020a225c2cb181910b63698a4501050ffe4f6896523a2264a1e9c251067d0e6630683990d450eb68ea89fc874b0fdc504808284ff09fc0f840878a56269a042cd8713c5020e0418087010a003a192c4b71d5a1f3473943038c3e187400742e795aa284479b8a2e8553262417689408547274413dc5271385)) (q (ReplayFast.packedGroup 6 0x1db4183445d802e022c3284431942e0d6c61c41378d762f42074c0670b3a2f4410f80b900321aea05cc0b9146a20cc22e837101d207a486240e9805a03a44198019026e10c222ec13701d211740168019237a43844dc894b134e25f40f0917a88bb006407491bd131604dc00c80e9237a45c44a189b11ba625d209bc137017228d4074806708ba0dc42ca445d81d2019c00c91bd21a605763d191ac826f006407491bd1ec502e607480670a8e00b405c80e900ce1ffc3d18019237a23dc27889ef13ea262c4ed895d1362267c8ff864b07ce378c303860915fa1ddc3dd898b113e2474470802d13de129c254855f0ac6170c2e485c703a21a743648343026e2daa05cc0e900ce057422e8efd0626167405c8019237a1fd4419804b09ee141c27580b707f6164444c823906860ac447b802d1362479476b445d90660064074802d086327bc4fa899f1362276c4a1895d07ce29da05cc7f50172141a0aec505003203a48de87f5002e057422384810a0e02e427588f70dc242d4218415d88ba0572419c0e922d91fd607491dc8fb701ac66192c086eb0c4c50340e981d2144477587fe84fb05dc13e82f306e903a628880e91efe329c3ff40e98a2203a400c897513ea1fd427984cd0d9a02f407087db13b61ffc080895d03b20e341658ab71bc51ffe00c91ac8feb00644fa80e90fea13b485a47f58a224ae23edc3f315be41023dac3170ca51e561d1800e8beb40ec65f85f51da914860b5852120751dc64cf873b9b22257238cd0af13dd1b562cf8c6c8d6f0b2c15546639296288458b8b808cbb373c4a5462d9bde28e438c46299c62383c49844838c5a120a2f8c6791e8619f2273c9b312a624e42be899489b3189c314800e89ab491c897444d890618b43c140eb9282279c4d7873b133a03ac12ecb2b18cd05ae2d182db0a8e0e0c12e810100ce15240b543838b460b6c94e425d82022fb20b5c02d0b5a250c4e789751d5e2a943f48d9681d725045c0897281bf1ac420840b38e36045a016c16b0166169402680eb09ce00b412e86631ea6113401680b30b4a03ac02684e70cc63d4c2cc825d0be205ac1c186b70cba037c59b85ff18fe135429d84d881bf00b405985a501d6013427386631ea609741c188030ebe149c06f402d8be2139c01683830166169407586b7135a26544d589530a4e26a45b48c15137225ac2f790b88be300b40598599135e09744ce80eb09ce169402686631ea617c43b846638cc6139a2f8c0b30b320e0c41d44e78be202cc2cc86b709ce00b482489ae8be3139c35b904909ce006c016816b016616944ca89531272260491b82d31e520da44d48b690be1139e016816b016616642d284e70daa09744ca8953135e24e44b5921b246e010c1658a5a8dab00b41c180b30b3203ac36a899d135e20cc41d87718ee227b236acfc309ce00b40b580b30b4a1e544ca89531272486c91b86d48f2b02cc2cc80eb10663f0c0b585a50f2a25444aa8edb12611e56059859901d620cc7e1816b04021e544cb893701ea3aa418547958166166407588331f861e544998f2912d91e562738fc302d607643ca8d2b12691e5610086d58086296a273c02d016616642d280eb12e225644cd89d9135a24fc41987b5137907f65fb8968805b07f405986d5005a295c1d184e68f071a6465e87da8ee32da40b580b30b3216940758fc314c617fc39684ad0eba2b248f646d58daa07f45b4816b070602cc2cc80eb0d6e1a9c2ff8d3907ce12ec87f82470f92149c5358b3713991b5636a81fc8e6f0e041b446d596d2265c1c18527133107f61c181fd010e26620fec3830d6e1b5439b89d703fa305468b41fd8706006c05985990b4a12dc07586b703f91cde36a801b11ee1dc439b83e7016616642d286b70a5625944f68993245a252a3b8c6d507061adc60a8d188e6f0e0c07580848dab03ac05985a50b320e0c26c86d50e2b14ac4f646d581d602cc2d28599070613640428539016616941f380eb0daa14ac4b246d5859608042f78f050ffd13664e58957139a275c4b782cb04021dc20b5c383016616642d280eb0d6e198426c85ed16d2162436a87150e6e1cec100816b182a04343b8c5ef1e0905ae3b884a501660e0c26c85ed16d216642d280eb0d6e05ac00d81fc8ee30e0c26c85ed16d226ac29585888e77273425289ae8e6f266425289948e2b272c25289ac8dab255c25289528c9324e4252893c89b309741c180b30b4a01342cc80eb0d6e192427986630cba3d4c25589cb12ae25bc4e684d90ee1198e27980eb0d6e19f453384e30236133c26885191cc9192635b80b30b3203ac2d2825d0706192432e9049106519764de899712aa26fc4c191d10bde41244b646498cc212ac4cc8957127a3ca44e645f1a66a26e22f7c76f14961b5c3b58afd04022eac0ec8395083a158a06fc96f01be261226ac97d13c6264c6958964895b26f44c1896d1a562552226c99b12d225fc6958950870702cc2cc86b71bf2019a12ec6b70daa2dd20fec9d7139626644ab893d130a26ac63089cc82d7272c4cc895712de24f45ff89aa821b25bc252896a816712b435b86790cf604340b580b320963b1c2ee85c303fa0c64278891913ea3f0c07586b70d4e17fc30d872d0e561eec4c5875d14961dac1c091ed13823f349158b3d25f507f635b80b3209604340b585dd1d8e) (ReplayFast.packedGroup 6 0x1ad42d28d7b08c5083e059892f130e26344698935041e1ac44c88c4510b21b7426fcc6712fd083e059892f0032235c4c3820f020213b4450867d0626259a107c92f016625fc4698989003226144c191450956101426f87d914962f4c10740b3929e24bc46b89870fe200b435a8991016613cc5a784d512cd02ce4978019130a1fc4016899111ae25fc4a78935035e010c2938983168a299c89780ef016621523f8c92f0032261446b8989131a16a447986b113223d2408387f091e735ec479477d8b2a1df4761492f925e29b2417c4ed105d24be46b892f1312281c4a7820111ee289c2c183fb20ad289e4058c1f141335d41864a0789da00b44c88993105f21ec417492f932626244c691fb0c02264446b8989219a04048a748ef8a56264a46bc06711de235c4c948ef80ce26144c3897f11de26344978935130209761f384a504ba12ea497c8ef131a25fc4c0898713124d444c1898111de261c4bf83e711a616a45a3920112cd23be5a2898a91a7234c4c2892f11de1ac477388f2925f26444978855122d24be469898513221dcc3e6892f130e3ecc45089670abe25fc1eb8527147e260c8458980925f168c16d88f2922f44bc2a4930691e7149c4c148ef9326234c46bc52b1309234e18b801900ce13cc15b833389e602e42888333198d22ee50280669143156c4c88fb3131a286442a87730abe0f5c42c86dd12fe322c4c08991130a149c6338983126a1b8443a422783a6089c74642a78a6a14a4153899290ef11e414686f690970f9c2e482b9178a208c5de483b8b92075c6e04833817a02ea40ad2a524050b8655282e1011d089e3308226900315842af81d307bd162e15d8b9102ca162c37b880718a51ffe2a8855323251fd635886a88df3228425e462d892e27e2242cdb50df1105e064862c8327105c08841578032121206ec21f0325020e06e8082828f051c041414d829a020a06bc0d70105035606a808282a7054c04140b7816e020a051c0a30105005e00b81568e474d2c31886a28e334d2c2ff917e8d9b2754340c527138d19ce03589448c630e3450045fb857617e45de4579835e252229dc381028624c2273c9f9131a0b8c4a2449b89ce26ba119c9c7137e3a744c14195936e26040a189388293052404140fd89ae149c24d90bc80d703f403584f1046501ae03589fb0b2603f40338d5280d701ac2c986b11dca1c62035c59301fa019c4e8827b00d62d1c4bb82db05960652035c0fd00d608ce4e1859300ce149c4e8406b81fa26cc4d0859300ce27444fc84a500d6168c4ee8bf7059617ec4bb406b81fa26cc2c9806713a227e402685a9124625dc18a819505a626345c1806b1da6035493041958b26279c07e89b300ce27444fc895f124625dc18a8201009a12940ca8d31011d06562c980fd00ce27444d981091242228c05e82e1046604ba07ec19501fa274490884f30b26279c00a897701fa274400c901b0a7627e435d822d0d02080418b895e8a7713cc07e89d10d9a02e406b88d281fb27bc07e827a874b038428984ce832b13cc1d289f9198e27440ca867d0d6214ac4fd4195874a27e40ca801512ee13cc2c985790ed61d7c29d457992be279c10091051ce2406c35885f51f0514ee1d289f9002a25dc0ca895f059613cc46784d1017a0ba4175931f039a07644c689dd0bea2b7c3398578874b00544bb83a50032274435680bd10ea09ea1d2c19512be00544bb86b713f506562798ee509e6134405e83a513f2040466389c3032a274224dc01913a10e9600a849a832b1ac429d89fa802b13cc07184d1020e0054071831509e63de475c837503d2020c1f7872300dd00562798015002e205496e8f2d03da11941d2410781c60c540268133020e29f47a983f31d7221dc17c41078c620c542798c33032a205484581068dc302f435640fd81fa234a352c4f30cfd03f607e8a668ceb0b2c6bb439584020e52328c757051508b61168e708c3f0224233461d8b2a0db45198cbf0d2d165634d851b19f9164e2a789ee8b230d6c58f44d586b60b2c61d449b8d5a25da218c6b10cf108460808210882f04dc2d442c781c63b4a150c4ed07ea20a414dc4ed10f504de08180190172439c09b868510ae31ec4fa90e7223a4622108c6bb1af504de05c89f2820702e400c859d0206087c09b410381d20574081804b09da167405c801909aa154c24d867504220a6c108804b046a0b0c81385051c9638e214dc2291f8207d4036847e8423006486185530096439c14d8235039a212c811821108ce3f0c21889748423006404690c30aa222ec20b82111696164a14dc29b058e023415086a485370a6c00c8279117642d4108449b8b3a194c24d86ba89ab040c07481f709da006488b80b9003213543b6924e89ab0b2c61e8f051001126e11c82370aa60b0c0fa445d871a25f2108c97d14020d6c16041038b3a02e400c867902061aec30f861d08ba003a081c59d01d2126c081808d0421126e77e815d0169040e07480b91dfa057400c818b0aa211741d581031c962f041fb410389a202f45b7885d239a21543b090b502050576279849a81d30064033815d01d1117622e8e8281d300648de80e911ee02e426a82b124d244bc42d86db252913560258591003246f407480670b3a02e411a81cd09aa49a22c8c019237a03a447b8fc3017207dc934912f10aa)))) (q (q (ReplayFast.packedGroup 6 0x27042788201025e1f3c55287cd18f61fa442a8c531cb21a2413588a0847f257415d8b4106b6215c42d8c7b0db60ef40d681a7047d163e27983150b1e0b1a2aece5f13d9064e4f78193133e27cc29e89db139e250c617805f13620f5c29389c110ea422c05e86ad12e914f676689da8917155c216445d895e269a20ec2f903de2b9417b43f98aaa054a1b9c37305cf32fc1b882e686e70fe456f80e506e6134c2bb82fa87f3083c26983f32581068e0d182e7997e07bc17d820f8a9a083a0d1cb2315be17cc0728619225104a6173896f0a7204a44bd894d034625e469a8973126645e42ff8979129a295435787c512ed0b9e69a8973034625e44a6801908ba0804499866b108a20f45258a230b060c341fd80ef01ea13ac4b64129929a068c4bc8d3512e6080449988fd10fe2304335883f108a20f44248a4b1532288c36d83f912de00644be845d025222cc4ba92a70f8e0c3407982e708390fe641e8a2312f2080447e887f091625b407a84ab17c614f41fc448b908a292c41e8a23091603bc100858307f613aa245c201061a0dfc22e8cdf1815068e69a8969126625344b981a30916019c4b783190afa25dc2cf867b0d6a14e2245c1a300ce04344b7896b129a25cc100893312e225a41f3852b097615f44be87c90fa625dc85d8a230db600b47d78a8c8347253418c81a312e624cc4b4927d12da13b4414867f0cfa16a435a92111b09068e4b98201126623f443f88c112d2010c93e896d15a2299c2cf80ef12ee0aec5f3873d0dae288c80c878b061a0c2c0d1838905ae0b543e8441d8a9225c21fac9d10ce63abc4bb42df93620d6c4e78689109e1294604423f92ba0aec4cf8771177a180c30285cb0b9a325a111c6050df900a60148954839317143e5401d803a0da43dd87510e5a082410387870ef221543ae8b89064e285c1748163047e172c7ee41258c421e5435540ff81fe267a081c35f15b503fe09289f5020627c4333853701fe04944fa883d153222cc4228a4b05be20fc56a81c91216234a092c019139e040c4f8889f0cce3ba441f88470a4e25d456a86dd13821a24957835f024a250c17089b10367423489d908a824b040c4f88667108e1b7457c8845149603fc0e481af18ca122c296812511a606a62c182970afd040e46d8a271382040c4e781b3035225d41ad82cb044612944d884ed0be22ecc35a89f4844743444ba41a98206273c51389c111b606a427683f51f8a0a820d4c103139e289c4e080ff11b621ec4ae81a90cc2088c1af8bb313ea42ec05991d1070204e470c41a9836603fc4ae82011286236c2ae835f0352107485d89f5071a1fda111c1b3128625740218103139e236c33084b10966088c4fa90bb05c602ca111c0ff12ba08040e489db1e0a1dbc470891d0dae2234111455d81fe25741008103139e072446d89db0ba2107485d89f515821834305853f192d107605991e706d10fd60d9894312ba010c07f8103139e227c0e489b1094a105c1fa89da872b0e5487f43f58ba20f9c5fb88e1123a1bac1cac4bb05aa0b5c3e786c10f5a176a0d9c103139e289c4e088db09e206cc4ba8b4f0d6a0a8629589f4836703fc4ed8a27138213c446d81b307ae0f9c2ae89b11f0a0a84268876312ba02f436b8a6f083a0e520d9c35b13b6289c4e088db216607641fa895c820700644fa80ff036614d444f81c9071a040c351878911c2247430680910f1d06ce431810381d2019c51389c111b602d400c89f5071a300c3b680ff144e2704074806709da25741008bab15660c3205ac29b07ea02d207fc9e501d303a44fa88c711b603fc4f88599036603a44fa88f30a622704276867f0206048c18c48f381fe27c40d988db01d227d42cc815d0d4a0c5403b80b30a6214ac4e089cf0aa2415c2a98153048506ce07f89f111b603a44fa88f3118d03a646d80ff13e2166435a81b3016603a44ba8b4d05c6250a181c2bd077503fe0e4866b107a2a6451191c701fe0c0c4fa838d0a6214dc95386a315da27044698285052e003c186841518a10c0e00c89cf0606166e29389c086070064335883f15aa273c344835f238e236c07f830310921b6c42386dd0392170c294852d0d5e234c1bf8a35035e0eec2a282b10566122432c859b12b928d6335883f15aa1a2446d91c701fe0c0c1a18fff1f0e105430dca8b128503fe51389c1146a250c07f808b11b6186c4fa852b139e13ac209811e946b05fc33588490db620f454c81c911b632540d7898b0c3627d41c68535254e0eec351828d11a5186e30d8a46944f14c44fa8a078032328a0e4c5cf13b503a6074895d06a20b340e48c4e81d3236c1908a2713ea14c44e08a07139e20bc0744a278032273c1a882cd140e270400c89cf0d1221542558750940f236c2d28321140e250c6bc89b109da31b441789f4940f0fd446d492f8d6a01da37cc0cb0df123ce00c806701ba338407488d780ee02ca469c9db0ba2325a450c6030c6e2eec97040ab8156390a3f8c60b1edd11461f38a9116fe07640ed81d31b1a1b7c3758451098610a406580448fb3199c56b8cf688c70b2c1cf42df8c162a22132cafd15aa1eec57582df0d0d02ce059854f1315068e1c581a3077505ce2ab8082825f12f405e831521363b4c09781a102e603bc2a282651e7902ce51d80b2841f152c04140b3816624bc00c88d7041e) (q (ReplayFast.packedGroup 6 0x12dc05283ff16ca272482b82b71cca0c4c41443ff835e171412c80a5042e23c407a837b13263f544be8a17076230b4939885510ae031c247849507161dcc3b68c7b1ded0f0e00c83259462019a08ac019014a05bc01685a514020f0c4dc806701ba33840ab897d1326045427881e10649045600c897d005a280467088b11372252c065811483631694502804b03610f0e00c80a502de02d44e49027005a28041ff83170626252c4be837b01ea06bc939899306fe27d42ab855507850ffe00c80a5058600b450085a50d4a012c0d883ff047512862aa8082884b054c19f43c382a63a820b7c0191ab1026e25089ff013627ec5c28a0081371af44ff816f0942156c1e189b903c227d404d8fef13ad0f0e35e816f0efa27d20b7c6bd02de25f44ff88b1078626e44c9866b107e1d7c4fa854913c6165465e834505d202f442386dd15fa0f4c2128f2f08ba252c2778d18884b0f5c2628c110d2d0f4e26883d18aaa0fda1e1c993068a27fc335883f0ebe0ba406284a1132627fc335883f0ebe36d45c38afd13f624b445788f1043a074c45282cf954a4b545e2416f8d7a27d4348861d0b1226e44ff8d5913f6199c41f8aa5097a0b3c41e816f01521cb2167c61d1372056c0668cfd06d625f20b7c6910c3a16244f189b91552275c20e8321125a22bc4788669107e212457e8aa50f221b6c6938b7b017a0b3c1a186990c5e05bc1e983d1043a089c1e143d186860c84341892d115e25f43c0840d15d2098c13f837f0776443488f42cf8b1226e45bd80bd0cd220fc57e892d115e23c4167897d06d6103434c81cd1d2d0b3e5528afd043a0f4433082cf1d8a12ea20ed2c90d2d0f0e36786ef0e521b241e18f34808f011c377439581ae13420ffc1ff0c1a0e3c4024085810a354c2958a4f1d12273214ac94505da270a052c9f5134e259414a894b014a153c326429592ca0a54083897d072a00b450084d509410e5614a810712fa25942798394882f133c26680e1143e40f214ac9b9014a269c4e48295082727ec4fa854913c6078429389d719c202cc5eb87c90f9e288c3d68df309ba31da14ac0a5005a0a5406e8a0112fa3cfc4be89a70a8e1f5a14ac9c900ce344a0d2c0e30839029602680a5034a26e453e897d09e2259414a8a01005a0e564fd89f5057628c44f690790402076433a8ddc852b28c402680a5034a26e453e896513da080414a897c8237046c533429585962d0442a876d0c35069605284b7034a280414a839519c21624868897d182a37345a343ff92fa07342c84395834a0a5450080b30e8621543b6854707fd0a564b289e3096e069450089a7014a28c403389d70b123b4451f897d0f9a0c5442a85b0834b27d42a489f5096e07840d284bb102216220d2c02d13f602944d389e309e21f3c3d6811798ee0fec271411581660d447a040a5822a2594052802d1402252c4dc89a700862cec06e89ed00ce162420b8d591372269c49688af11e2278c0f083951e8d02964a581af1372269c021892d115e23c44fd89f5092e15244f181e11a961ea43d887ab15fa2a9439087450db6209441d8def022e04640d28be710e2413c6c880a5052a074423c8de8822f06bc08b41159ab2415c08a896513c6252c27689a700860fec2098eeb09a2146405e8a01084a27ec0d784d5023225f438e81230ea9109624b88411889104e1fd89a712960f5c2328425194e1ec405e87211649045682b8965129613b44d3804307f61bf44fd8497084e1e9c3d88a6b0e42238c20983f709a202f46ef81148dfb1bf439e47638cea200a39ec4ed1cca20a237ec02d1402048c4f688cb1e3209544fa4395872a173c5a8464d8c9a27b233dc0d7099d19364e4864d0cc23ca2326c7dd139109ce13985c08c3733c45334619862633ba2aec5fb1055064e0c989c1140e15722fdc6dd18cd08fe04182f6832708fc2a381928be721642c7c6dd05bf267c63389428327064c16f8ad10cf615743588f588abb163c4fa453d954a1f343f488550d0a1c4a20ac4ed194e44ec26842df847e27bc2c7819313ea0b7c18b831509e225744ba843113e610548f382be85bf163c4fa823f0bfe250c29e89750c3227cc3fa80df05be0dfc71880b28a7b250c4f7858f13ea08fc2ff831312ba0aec16f8e4906fe1fd42a389f30a7a267a16fc5f3128508fe4f7858f0aba17fc11f8c7f13e508fe4f289ef0b1e15740c9861b12ea17ec4a182df0d4a0c5c11f42df8b1e27bc2ae80190c360b7c4ba461b8b1e27bc2ae80190326186c4a18b47058d186e2c789ef0aba186c0d785ff0a8a18ec31b86850d5e216c1bf8a2a8c3727bc2c7855d003218143f48ad5139e1a142e685cb0c06242c2968c968c3317ec4a144158bf6186c2ff8a47082a48d400745fb92ea2d0442d86db0bfe06bc79190748b1f27bc34f81930be2163c2fd89b109e61aec33c45fb8be227cc88e899f185e19322c7c9430b1e25741c6904f0be71e3436e8d6318c9163e34f85f10d7627cc88e8193032e25d48a089b11af642d20c9c1930b1e17c605c88c68bb7330c317459f92ea0d148f7458f832617fc63f89f4858f166c4e741938326165c873859d13de27cc4ed899f12ba17ec6224133862a13cc09982c6832744744f989ef133e064c2d1855d0032279424b804d11c2227c48e895d139e15f44a1823f12ea163c4d884a50a4e) (ReplayFast.packedGroup 6 0x1bbe0278d888dd7013c84146d18062013c3c746cf8062013c48346cb809e00c496b46c9809e00c495d46c580622222360c0311c890706018804f03811a460278031255919d602780311751198e02780310f650cae027803106550e4e027803107251936027902e8c4b013c3c0461b806235fa2d8c0311d7916460188a8e8b13013c68e452f809e39fa262c04f1d1512be0188df0892b00c46c64485809e00c4242445d8062013c6e2443d809e00c46e344398062013c6f4441380622f521fec031009e34b2003c031000d0e9601886ca86ef00c436243258062013c6b3431780621b22187c0310d810bb6018804f14210b96018804f0df50b6602780310ded0b06018804f0da1097e018804f0de101ee018804f00f5092602786ce83f7013c379405b809e016a0e3c04f0ddd05860278a2e82af013c3754149809e28520a2c5310b6504b64b689550d6e271a04cc36b1d4a18ba04bc2d3131d00de06a92e7025900d602780310eee0b4c50d83971a9e3c241cf84791a5a01ec056874f04bd00ce193832f02c2369a018c03111ba153c4704031806205249514031a546071c46c88090f5e025c4688145013200c401b88c100660c4c4648acf1b7a2332019d2a3101622f40a28c1f0e8a00d4018803302ad071e4058c1f0e8a051404c8035006200cc0a488c10fbe22f40abc30b061a0b4c0598be7071a239485d88f08293202c60f81c6828b23a43338035006e2a4a04cc035006e2a4c70a8145013223c401a80370b06202c60f8f5c828b026401a8037118223842c188f1006a00cc4058c1f028a0c3c46241458af6155c2aa81450a5623520a2c0670916054c041850f0262409a04cccd511b200d401b86b10d6a23b44728c4d1889025e04b852711a9025e00c853111e102562a6854b0729024e16a915a80f3052405d407587460cec66e8555029901ce128824b029a051421c806e80e3274401689d280a7319c4cb40518aae035a027c04f121a01442988a4080a3013c293890c809f055c03c8925012a23e40278313062e23f447a80511252040403380931221014604a88f900f224940fd804f80f2249404a88f9012e01d4039807100a6013c028809915a204042d185a51252241460089210b8a1fec5de409982ae01e4492809511f224240338911120a026495789150fd61fa40b587cd15aa24a40478689168202f41a1889911f902661f3805100a6025404c8587147d07ee18988fd1eda07ea108c2e709a60fcc00482fa83c3051c0374095a55e07843f540938126025448484a50df107ee1ad8d3e83c31d04038807300a201d4027805302ae4aac44d415780ea01cc0388053009e01442a78c96829f029404d41159c2e07ec2c18477081503d6344868506be173c37940a5814a03d40a789f502ae04540ae859d1dfa41e433c82110ab61aec68c8cc71c9620da08ac9f520f207840ab80f50ab6092468c81152216331a124c1e11a32053c4fd8a010b8a27b40f089c902ae03d408a84cd07ae157c3fe87af18f2269a0f0c14f13f602940ab8211134e168c4f181011402171407a8c430fd2319c1604157829e27ec07a80a5042e26e40ab89d70492162409389e3134e078424b8a3f16ee212c31242498492252a0abc0670b3a055a124c24901ea029421e867e849309240a780a50b46269c3eb87eb08b909264dc814f01ea02944be8efd0c32019c0f0858909762a943f4845c829f03d4052802d0b4a053c4dc81570b120b64331887b12f9053e4fa80a5005a280431a8217115e23c40a789d705b2252c12481af12fa0d6c5a087f7109e216c1c482cb0db6313c1de8b97057a41e43ab81d31afe302216cc02d014a03d44214249814a0a6c68a414f814a03d408a84cf017a053c4c985050876110c124894b035e21cc4be80e500de0c4c0d84249805a28141d280d706ee33fc03782c304910b06421894a829f045424540f59462053c27982c101ea25f2160c14f09da34640a782c113ea1df433884f3009612dc5b2855713ea006c2a489e3022a264c052831312960a7444282ed039a02f43b584d315fa336a160c14f09e6252c25b8b65014a280429389d7022a27d41bd89931faa416a0a7c9b9014a053c4be82c106261fac3f487cd15aa0b6427b82e514021d0c4c98ce10c56275a172c0a502d607844dc8a310976019c2c4414f829e13c41728855144227244d389b9005a104a172c9a71ab21f5a0a7c9a7014a13dc0a787eb0fd21f5c56a816b14410b0616082d989e227241928d12858325f44d3894b00960b0403380dd08b90b06052897d062626e44eb8589095e00b42d280dd1492278c51f87cd163a215416c414f929626e416e8b3b140200b422e40f593da252c457892d096e13b45b289a701ea1f9c3c2875d0e2e0b040d78f85171228044c989f5029e3462160c94b05ba029410b88f1125a06bc8928b970a5e0b9416083bd07120e2c03d875b18ce0af207ac40501ea288c3ea8c3d17320ff42978cea87ff46d427543c591d2229c50943c3817a21ca1d8c74b05210d361e287ba82df199c41f8aa5069a2aa47e98ec4822b00640b789e3022a27ec1e18511140217141ff8a0509e625f424a87730abe0f5c26880bd0761125600c816f13c604544fd83c307fe28144be85111402171449543ff803204540b783c30a22409c28784fd1482278c4fd894b1402))) (q (q (ReplayFast.packedGroup 6 0x20c125824f10750e3e4e78b4500e10d8e99c8c94804f171415d802680e319941b1807113aa0e3c4b78d5f1396045c26a8956871f273c6af80a503fe26ac2aa8557010614c420a89ba86f7181c1764363822e0d8c05241ff822e029433281ff00e20d8e480886e83ff02944ea84b71abe272c08b895711261adc4b7836301ba273450681ff15823a4c30586d086c727546af89cb13a20816617899883833bac6538a67079e46520baceeb1062329a08bc11713560e3c940893d133205d42ce89cd06c627441028d5f18ce06bc3f5871b06f626ec29881c101490dee94084ed105220dc40a41c193a2319c3f986db0fd6300c59b81c10bfe064c4ea87f50b2a0dfc44e4175822e26ac1c7899906c62744940893d040a25bc4498d7b137614c463380a50fd61db40ba8bad139a0dfc76789ce86c7045c4d5838f250224f401685a513aa35ec4dd836306f621021c7c20512de045c4d5838f005a169435a89d5014a0d6c5a0885b0db63da48e2893c871f045c4d5838f13aa040435889bb0a6202921c7c26913a2357c4e585c5040a25bc08b89ab142e215442c8ad50ee6300c36e821d0abe0f5c4cc89d11abe272c4498c67071e273c49e8e010b0b155c219c55507290e3e39f8ebf166e069c0d68161044508ee2768eeb119e148a102c1171356357c4e5831313320814080829b15a227544e8823b18ce24f4099908b01c6489411784650a4605ec17e423b8b8a35a2102c205137608ec35a8362847726ec4e8823b04d324044e6423b822e26ac4cc8497040a0c4c6af89cb112614c405286b113aa17144108533044608ec33f8269127a04cc071822f1eed09a62e281af0db21cfc15c8afd15aa3afc668835f02c108ee6af89cb040a045c4d589990a62029435889d50b8a0c4c2798671127a012c0d786d90e7e0ac457e8f970475081608b89ab13320c4c567865317be26ec4e681c113aa1df44e741c19abe272c4e88531014a17145e98b94822f357c4e581c1127a09a44cc811712de065c5ef8c15139a08144e84117838224f41348999022e27546af89cb071e13c445f8870871f045c4ea835b071e02946af89cb04d226641f390950f9a21546688c4b108227421c7cd5f038224f41348999022e12dc2c288bf09e2345a134c26913a21ad42d2811713aa070449e8d5f1396224c4cc8f470ba2173c1c7896f168e34621c7c3e7168221543b987cd14d2074c33a42699332045c25b8d5f0865045e0e0893d0cca01c44cc82690d62029408b89cd0f46346208bcd5f1396125c44993510c0226ec5fe84f10b8e1bc43d5811684d3070449e89990cca01c46af89cb0f6a3b9c4e68205a6a226ea0e0c76712de07044ea801b016619940388d5f1396224c10281970d6202944cc821f835e0f9c24b8c6716121fa43f380c9178a2a642e3871c840b1d9c4b781c113aa006c059866500e227344cc8205014a18045878c66840b1d9c4cc81c113aa1994038821718fe17fc24b8d5f13960f9c4e68893035e319c5848bfd0fd603242e3877318062fe413441c193321d9c4b78d5f1396224c43989d11f8a087c05289cd1e8e174474983e70a6e14d40e084c30976030406484a702ae0c3c16c838f0c1a081453041c18f921f3454c88550d22070445648739abe272c3418a7090e330bc4e847678196357c4e5866513322a5455287e90ece275463380708fa7151464986a28ecf1f4c3b3835b16f121be4e686011582255a421c1ed0b460c4c2a3829c908342840594125824a1a9a41dcce7156114262848d18906320c4533483788ca399482b4815994e02f49588a66834b13cc18a81a4902317fc30087f5014909ce1398ff290173d2c358802d1f421a9a310c519197e1a4c60742c5811a1884162480980da22e2403c99b10de32346c848058622423a400c083099d1fee080831915a103f607e89c28fbf491400747dd8e8a0bb232ac0e319b111fe32a847f116a0b22270c4e101751f5e2a390a28c2733d430947d5834e1b3a2dcc96f1e562612263c19313e10d9e2a5854d01a9022e0a8808b07aa143208fcad5023d090e1219056828b2af4088411f93e6044607f868481eb27fc57389ec81170544283851124ba3a8400c80f50d72022c125861f04f201740ce850d0faa155c05d854f0b72131c088865709ca051404d40f582a2141c288925d00323a84045824b0c3e0d9c0ce80a50752155c05d80bd0a6203d2045c08b023d1f5604585490a96047a3e8c60523351f162ab8f19049610923d9c0970e591ec64e291af0a4e00644e947af835a069c440815685530aa44df47a9834e03ea3d3c35914591e565358c0a842b0854831426987ce29a42af82690df91e3e16c815681eb271c356896c81273f8c2b140318062024a027c04f01e90f1602783c48bab013c2ea416f8062013c0b742cf809e00c41674047809e011a228c031009e11423c0c04f0062228200ec04f0039088e018804f04451dc6027803110011dbe027803110ed162e02780310b151d56027803110290b8602782e08e8b013c48f473d809e201a1efc04f00620f7a390c031009e1f42309c04f0062184a38ec04f006222a238bc031009e3b120bac04f02e90a26027803105111bf6027906a8df700c457b402b8062013c015403b809e00c401d46f9809e3e6a37bc031009e463a379c0311a891bc60278031237d) (ReplayFast.packedGroup 6 0x50439282ec89ef218456a80dd087309ec02340dd896e1a240338ce123960374983427b8a5602920f3c6350326319c3f68c7b0e7504361c0804b028601c401681e7021a149c6e9854d02d6210c4b641e78702050c038802d05a612944d0827b02d62fdc4ee410d896e0e040a180711ba604340f38439133a065c35880868873221c0d7838105a6129469787930e6e1dac3c38ab50412081c18483b70a5a14a40788347069210e20f3c2d3094a319c36e8792839f006c27e84f704f6073c18981e70cf9073e0598381025a24ec4cb895518ce38f482740e98a9e03a2086c977126625a44b5825d12e1032e1908fc3019625a44b5810d17ee25c2065c3211f86032c0c5c937127224fc3248bf681970d141908fc3019626544d983810fdd032e25280cb1555041e2a7819280e328dc0e7810700ce01c42958a00820f161c2768107039e062a2ccc7631815041e08381cf1ed2169435d9280820f28dc083896313d608040e78a011bda27844bd8f5d0bde2692263c6651436153c2634587839e430a2aec4450b8108ee17680ef1742058201bc555006d073e0e78fa514c6073e00c86cd0032073c6f6858713f226944a4862d047607042ae863e838307048734587936e1c4c5958aa28477064c0e0c4ed038208ec232882909a213d62ab84a0847700647aa823a884b00641d0824f1ad6170422d8522839f27e44d28019008e22ac51b89eb039e26dc25284251bda27845518b770973212c55285c70fd21e02212c9a513f2006402381cf136e12943168ded134a278455188e716ee212c3e785c718f636442c341cf93e6073c2a483b9882a155402841cf80321a040234029839e152401442b18c6e1512014c0291a32095c013801d0d6a03f415d8d390b8a1a1442b885b18f61b6c5ec8c530bfe1abc1bf82618a860eea12bc02904ae34e42a481ce84af06c40588029008e007468c86b504ae0a8c40d85c514320d6c42a8857199e1dcc63d8aeb16361da40e9852d05ca186c96842578052011c29382dd0052011c294852d003a346435a89c30b8a06c4058855b0d0609dc42b8c7b0fa20b94399885b0db62154601876d0ee61fe410b82570bfe1abc1bf82b106ba0984322854307710ac64268fe3060d095e2c089031fc500a601481b18a9e073a014c01d0d06006435d82570b4a00a405980671ed206c440d8f6b0f0e04b425c41b184ae007434180190d7616940338f6900520c4c0d8804b204e428c0e785570da649748ba918d09e9095e01480b30032029400e86830d76009c03b812323be42fa014cce1039e4b1c2ab806d0aaa1f140a9881b1d422d041bf88550eda2e4c35680ef1065007600e81cf168a346401480b3084a3382014c1cf003a2d140528321005217fc6f091a8805300740e78b45014a0e1c1698029004e2f7c40d8f6b0a9e1dac3c38861217e353c65a839f15da082417286ad0e2204b464a8db2805300740e78b4506960294014854f217e21ac8e882b10ed6195c2e18fc6816304b44df4027825a255200ec1cf003a009c6478d18804f007409680fd04ae02cc0588019014a151c860838706964044013893b0f6a255200ec1cf025a1a0c00e85490b65007609689bf111e03f412b80b3069602c4014868300321aac023837f0466091c5e8881b210213fc00e425784ae006405290bd039e15248608e890a9e42fa12bc5e11a31073e09689c0816303f42e280b1025b14c429380a50032011a058c9c10a9226f2014c1cf014a14c42cc80fd005217144e08549218100a607e80a50a62346401480b3016216744aa899705764142014c0fd014a14c468c868319c204b44df85b30c0200a2096c59d04ae04b2014c0fd014a14c42d1899703e600a4415881b0bf6069449d4599839e02942988d190b3202c403384251381073e00c80470a4e073c2f080b30032011c29380fd132e125c5e986710b8a27042a48d388ce3402c3e545e18032011c29386ab0d4e0e8c7ca87de884b022c96385570c2e178412585550b8210947e88aa68ca7104468c42578b2e167467092110dda095c33b84d08b1b20fc41e8d7114461be2225c51b15f5056628c8cbf0a2240fc0ac91f2871f07ec3ad4277938e40d44de423983b22ae211bc23704ee08e2102c35d171a31720bcc0470cce274a08bc3811309011e4e7838f13a2045c4ab82bb00e208144ea86b11abe272c023877d0c3a16544b780b306863902023c38f13a2045c4ab82bb00e208144ea86b10b1a1a6c3178179008e25bc00d82f701660c541c0893d1c921e243b6854f0fc5011e10289d500e21ac42c6862f02b61a642e189ab071e274408b89570576357c4e5889303b2194c1ab86710ee61d043b08bb91b82112c0234671840a275403886b10b1a18bc6af89cb071e274408b895705761a642e181d90ca60d5c0ad88930f1220945c88bd918a6104c302854f1399194e7488789104a1b0a2c6c343071e274408b8957057608144ea854f139a16344b7801b10d602ca2c6cd5f139608144ea854f139a0d0c1c789d1022e255c0ec82bb0596163482c837f1021176e2ed8698840b0e3c4e88d5f1396194c10289aa8ca7045c4ab8d5f13960e3c4e88f4d12de041c08b89571abe272c1c789d11e9a25bc15d89cf0b8a24f43298bbd1331194e15d85c5104620b456a86db03921a1c72480b306860dfc2ab83390aaa)) (q (ReplayFast.packedGroup 6 0x19a44238af9108a292c63d84b7081a02f4071893d035e22448928113015e1c0c37682ed08de2732005c00b04d1016634e8343212d002e32489d5008e274c0f5898513ae224c4e7800b01322744334883f108a20f4424875f18f6288c36d87d100b20dfc1d083a30f4e244c23682cb17260c6c0bf82210a92272a110c7bb15fa157c1a6822082ff19a441e80af0e5901664eb89cf00b205fa110c56103a61dc4364800705da14cc37f417f82fe1aba0efc69d0672092c65f417f83d6261403a84d880b3275c02389d303d6261432489d5139e02644e8800b0cd2211463d87d1149620fc3af8afd11260d0c81f844900b217fc26c8bd9177e18fc320817f091e0ae436782ed0e621e6456282cb17f2077c6d8855f069a0faa02cc6af13ad002e32489990b86275402389d313ae224c3358845107a211c63d87ad14461b74005834306ae2f244e884970a8a0ebc1d98e3f0f0239c422983d88017011c4e9866b10921b6c42386dd108a1eb436b8c7b139e27544eb82cf05120164248845316ce31942148421034e101423a85410fc21f943e186e90582011400582b3076a088414c81d91aca174a167c04713a619ac42486db108e1b743d381ad06fe0b3c78889d0859f185443e4289808e274c4e789d503d626144eb889305120b3c4e880998c2a1acc04c86a8859f19ac41f875f059e3fb43754289808e274c335883f0ebe273c4ea81eb130a275c44989ab0c3a1acc4e88fed092e19ac42486db108e1b744228a4b18f607ec0b0881306ea176471682888c93011c77489d2859f0f9c3338081107e076c0e982ce87ff155c2aa85bf09020ffc19f448d8aae273a0acc51b02b1062624686030c7d00361c08345059620fc41e875f0eee288c6d88bb1196a0ba40068329018a06240a087bb0e4e129c18b460f8086034a20bc2c10c1d0abe20b80d683ef0b4c1a58cb51a1a0c9c0fb82ae887f353c79980f1029107861658f0880e7093c1258073001e10d421f81e08c6f173c0b042f385e6133a317c7f10ea914be07b852e8c570e2c17645f98d7e3b3a2c3cc2305aa0c1a105cc23041507ae1c0834502f2212436d83b7059a20fc3af82e902c60c6c5c38777064e07ac6fa418d868a0b343c487870ec21ddc17483271bea0a4c0c680a702be161a2f9c753057912fe6c785cf0be5044602389d30cd620fc56a8f37008e274c335883d144620fc56a835f04ce156c341889302ae12fc330849503720c1c782837f13ae127c08844bf808e274c449826706be071c335883d107e2a941ad8343039a17e425f91bb12dd17e61f080310e5917ce0238c3113a515f64e5801913c515c6288842c8a7b083c108402f805e202a26ec3db0abd112e2d28f6884e709cc43689f087ab2b2c98542738896137400c90dd13e2185413983d516d9137681b903281330e8c1d08a57001d0046825801900220dac5e4862f0d2a02648a483111df513063a6861a882308241c483068803212436d883d14460e2c0c183b686eb18e41118185876a06141de42f9907a2a641c68aed108a292c45982f9158e00fc17282d70e224be426e80fa85f308043348a25061909d61b382f8845b0694033827483ff02c44d7802113d61ac42b68ee709e216a421841fd93b200844d78e2125020c544ad84d512e507e6048821914a507ce052912b0051068600784e520023a1426784d103f20912097c38d045900de165838d1bc500862088021006e15244f74037804210444d0806b005207f406e8019008e12944ee857117ee2ddc1f387cd05a603fc6138855016607343448343218a0952010c02903fa07cc06e8019008e00841c18401092e00a406e8019008e07cc0fe802107060c4c09781ff09e212943158545034200dc826837506862df20ffc1ff0c56319c200c99b133a221c29e402180520374097841103fa07cc00c80470a9216a45a381ff035e0b8c059825506861a24010885b0db61002097c029082207f40f980dd0032011c2528193133e358c4f28c2f13b60e0c026895d040236442be882512861f34278812e80431a2425288550f9a008442d86db0a7a4682010c025004213022f7c7430165104601480dd217602cc35a81fd182a07cc20885e185c62502208c0dd03fa3f1435a8c15217602cc00c8047094a1ad4169853b0e5608045258c2506d107f62088d6103f916ce38785290a5a0bb407d8e7a83fb10440fe4125996204920fec1f301ba006402384a512e621fc4b8853d12ee42ec7e181fc8a7b129462285c50ff2215442b8fbd00be06f46018c7b25c60b5c1f0837708de13de29682ec8823037400c8923008d07fe49b8c2f127d07ce0f980dd0a9e151c07f8019008e1a0c0b8853d022217cc2b841f383fe07cc16d802883e7037420886b500d6153c0c98547022217e40f941ff81ba104435a806b0a9e07fa0f9c1f30b8a266c6c8895883ff16742cb8193022217e40ff441181ba1ed40b8806b17a6104448b885718f6323c0ff867909e200a20ffc59701fe07ca06ec4b701ba09ec8b681fe827f029c0af813e81bb029425b827b03fe338406e80b311ee216c56a85310db616cc27b89bd05a632546f2893e8b67338447b80b3132e0b4c64a8de5126d13de052827b03fe0374427877510aa1f3425b8ce111ee02cc27b83e70a6a2d4c29b84bb09861984254834b06520c9c0af82930b0f) (ReplayFast.packedGroup 6 0x7ae059898e83b302944ff41d78cd6008c31a81db03a6076441e872d10921b6c41f875f094a186c25884b30eae0e94385852b13260d1414582e9035e06b4068417986da092c0bc417f855e133a0bcc2c3050502be269821107e615dc96040a182c20282024c4530ddd011e05783fc806b40b40fc81db05a21a84548915906ed001e003838d000e00d44b78179107a2a6457688490db61e9c29b88470dba288c41f875f11260b2c0f0831b05b2055c023893d035e39444cc4047800e00d44b78179107a288c41f82cb17262a6429886a315da14dc0848d8307f900d602389d3150a001c54c838d000e14dc024893d006a1a8c57681d702fe27520ebc1af008e274c00388930cd62b6c5b1884710920d7436e86db07760a340dcc69116ce1a120bfc1af008e274c16e86830cd6211c4248af90dba1b6c1dd83b7051a1dbc13187530efe1ef41b2805702ce151431d891b0931012601a898505ba001c34f804713a604241c6804906d605fc00989570cde14dc17c8d19139a0616277852509c905fe02389d3000e26ac335883d10922a6451186db0a6e14c43518aed015a2dec08bc1170e0a02a40678167145902a60548764822f1c3416c8db3052e0c32056c661015904465bd8851015b12a41fe4049808e274c00382dd11262754088866b18622d8c25f883d254e01243448a9906ba02b2088c04713a6001c68b8109006a2614846908b08ca3c64009895702f214dc17c8268815b1a4447d85d4809327540248688806b011c4e98007070e19ac41f883d108e212429b8a9914461b7436d8a1b0a6200d40004099870e16c41d9872502c2096c7134035870e224c0d78dfb077615141a383490ede055c248899880032bb4169803500020ff2008c20f0ae6481a005d2e716b9001e6c78099000e26ac02389d3002224f433588490db6211c36e883f15aa2bf40d7800b12de275c44989d5121608145c286890d0a06e402d87c1084604445344099808e274c008893d0cd6212436d81af001625bc04c834306d6045c1db4099808e274c008893d0cd6211c36e89d70132170c5e485e313a1026600389ab008e274c008893d0cd6211c57c81af001625bc04c81cd05f602f408980ef16f638442f64099800e26ac02389d30cd620fc57e8dc11331004602389d3000e002c4b789d7013205fc3338c5d107e211442489d518f61b6c056898506d607ac1888957030a27443598010830b224c15d8bd918a635541de818505320dfc0d685b9082608f40eb826c83d7011c4e98c9b05e902b604c804713a605fc33388490db620f4511883f0eee2bf416983811be60edc1da8329064e161c0d680ad04b606020bfc9d7001625bc0bf81b98b8611242e785c713aa27440048bc882ff275c00389ab0132011c4e98667107e2b5442386dd10921b6c0bf81eb094e128c2548661107a288c084800b12de224c0dc83b70122069c6e181c6837320f45118109008e274c44984010702261411081c70e220c5c07d830b037202044cc41eb921606b44ea83b7077a15141bf863d021e27420bfc007008e274c4d5866710921b6c42386dd107e0264005896f13ae224c3dd82d300c60b544c281eb071208840bf81ad155215141f083770b2108862e185d10b9227544e8836b179107ae1db8091035a05fe38b8aa88133001c4d5804713a619ac41f8afd001601244ea834313ae05fc04c899916fe170c2e38bc913a105fe41f8aa51356059c6ca4099800e26ac02389d30cd620fc00581091126364c5528afd0976130c25480cf0e160924133826b0ac90126084804713a626ac449866b06ba0d7c41f8aa515aa1a142e781c70e12364c25d8af30985001e02389d30ab6002c4b78007091a0124334883f15fa0264071817f06860bec0e681f10ac620245d7417f808e274c0038adb13a9026602389d3000e275449e8adb000e275402389d30092255c00584b711260d7c33488490db606bc10288470dba2be45c292b70a8a071c02d84710e121f0430784988093001c4ea84b7008e274c005896f112624044e68179107e21144238ad514962be436e8b850d0a1a2475d85cf06860d7c0e3815700b61c2440b87c1002624f40d780d30a8a108c238841f035218442bf401381c64432003c04713a6275c005896f0cd2211c57c800705aa0b4c16b898500260dfc1808049081a338c0e68cbf0b5e294a024c0bd01c62f0c49e401392de0dac02389d30cd2212436d884715f220fc57e88930026294c2af81cd0432103460e80bd01c6085c49e81dd035e04643978735061e1b9c1ed804880270dac02389d3210e274433488490db621145258c7b1126170c2e489011646273c4e68cbf00ea102412582130026244c0f4846d0b16255a003c04713a6275c005896f210e2744334883d1446224c04c85c3139e155c003898512022c8c4e68cbf04964154009837f03d2203a003c669107e1eec42486db108e1b7441e8a230eee2bf41c08cb51be602bc0038563069a05fc62483ba82ff171c2e481ad0f5e1cf419781bf061d001e334883d144637cc05780ef196a0e0441f8777096e07340dc817f077e001a0bfc08305f6372c05d4099808e274c4eb800b12de421c4e88669107e1eec41e8a23108a31ec57e84b711263c54529855f039a0d3404c8985070237cc2c380af000f001c26d86fe8133011c4e9908713a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac50441b5805a09a206bc25500ba064c06f81b500e2006c04580d709da27944ae859912e90956034805d13b506d602e806901fe310c41181b481af017406f8069011609544d8802100e2006c18c8c750d62035a12ac05d04d201744d880df0116017400d8ce1000e12940c980d703fe25d4121c2cb180e257206fc0dd020201c4034805d01fe1a1442b8c7b00d2037408080df00ba01c40dac19301fe462206fc0df01ba0174276887b12e9037e06e810100e213b406f90bb03e5037e034805d03260374080807101fe095206ec0fb19c2001c02e8069094a0084038801b13b625d41658793156a28fc4cf4069836a037c034805d048600b485d807101ba26c2121cce1011601740c98243003603ac4f7817b12b9090e0388021093506d6034805d02d609a20bdd3470505037e2788eec80d3152c2a680df09da01745339193099e06d4034817b24a506d65339193059e01bc9338a67232606d427684d125ce15ac27687fb143906d606f805d0485037e2a691b514cd022e2a380df0116170c02e80ff00e202e434c8007029b1ac413d40df80ba022c2a380ff00e2170c0a6903f0a321a5c35880b58be20292045c547016a05c40a6805d01be001c0458553036a15440a98e0c836b02342a881532441037e05a817104f502d602e80b501be02e40da86b10ca50a9616586f2836b017406f80b9016a346206fc2af016b037c003801900ba02e40da8071032602d40a686bb23122b3c411831915aa47f403540df80ba064c13d80df00e209561cd8684836b053400d80710052151c3768414816b053405a801b06023bf205ac1b504aa0a940a6859d1af61aec2a380b4854b053412a81b500e2057402e81710a8e03fc34288590dba147c146c6e10829095615781b5829a040402e80b9058d053607d802100e2037c06bc0d7014903ee02e89b081b7398403840858a9e26ba02ec0fb068606d402e808500e2008406d814d217626cc2a489ad0ff2073417a90c5062a095207dc08500e2008402e80db0a9e15244d689af0d12215c63d90bb1366215460185c508de1dcc2af87f90812222c07d82d505ae0a341c582ff05ca160c1e08030851b1a2442d86db0fee08640d381ad03070f7c17640fb80ba3384003808500e2008434488590dba215c63d885518061db406d814d217626cc26b888b082215240c189ad0b8a1d4423784b109660b940a487110f42160c185840b18ce03ea0dac05d010a01c401080db029a135c670800712d60b2c5a0835b0d5a215442d876d18061b6c2a789af0822060c0cf837f0a521abc17285ff0ea22fe4260419f92d62d843d380a91a1603447fb80fa8307060c1c587f6829b021415741058aaa035206dc08500e2008402e8ce110ce0292042c66501b602140ec40db80ba035e670809f8a56001a042cc7f0d621aac31380d680bb155c2aa805d013e054c042814d09b2346202ec08500ba305a05bc5271379027e042805d0aae027c2aa8147182d027e2ab808500ba027c03782cf182e155405b409f8aae0174125809f020a329a04fc05d19f60db4125806d0aae0a94291408580ba155c2a782f90aaa0a34042833102ea106c267919301b615242668f5508be0acc2df824f036a121c0cf809e8663017417c82b3010a16fc27683010fea1422180c4ed055d0be602e82b306760214125817b197e01bc03882f9059e00a217cc08500ba092c65f82b30aaa05cc42e42b3810a155c2aa824b028e02dc03782cf056632fc15742b38aae155405b80850496051c03782cf066a16d434e82af805201c2042c05d0aae0214152c55502a60d02042c05d0aae0214082c555016e0d02042c105010a066e234845b0b81021602e81051ad60212082c4d30a924a2a042c05d00de152482a85230209017602e8337033615542ab8153016e051c2a482b3020a02141528a1f0a3242c42ae408580ba0cdc2ab8555016e15240cd82b3020a051c0a980850a4610d480e85c0820b4a2c269408580ba0cdc2aa855702a602dc0a3819b056604142a7854901ae0214052410599fe170408281a1888a0f3422d84d2820b298c858405d8aae155402e40d787460e8404f405d855e01741bf8549034216fc19f82f90602035c1d18b4502090c061a1854f005a1874152903f0d26029422c8fbb09a6218c05e91e90ec22f8217cc1a10b7e0cfc17c861d207e1a4c22c8eea85f313b40d085bf067e0abc02e8d071fd6138a0d0c549055e01741bf81a107460a9417c86b5020b01c408280bd23261ab4533881a820b01c405d80ef082a0a8c08284f3072a0f5c18042f983420be4353430180be2a744b842a58d6218720d0c2f92162035c3bd8cbf0342003c0ce8fad01b6287c88a83310b81068615282451466170206bd0b1055e017403880d7005213b41d481a081af035c14680bb1012067414b885e85f3153c1bf85ff0b760acc19f83a30c660d0c052802d169201c2167c4ed0cbd0abe2aa85570a9205cc05d819d055e0acc167824b06622ac2167c33f0b82407478c42b389b23d9a157c5bf067e3c6422d845909a50176045801907563d9c28385570ae201c481382450a9e0174687802909da48c214bc17b06f90a36279867a851325544cb8d9113850a0e6c8899e84db3c64203426980e200844d842638aaa16d40a3833e84430b3409d8751262108460d38391076d) (q (ReplayFast.packedGroup 6 0x540bd401d809a017c276801c80bf00b40388019000e005400d91cb0daa31b42d280db168a03fc34588550eda42442558e4e809b00b40388021002a006c059866512d6019c3a1800710aa1d8429581d9032a00b40388067004201342788d1e809b1ad401680710042006c05986d5117e42144d64015802a013402f826880cb064c03890e7004239844ca4015802a0134032801b0166022c189810d0266064c08d8139026e040403881c107361f2a09bc04d1362022c0268133023604dc0328313021a04e401080710d6231fc35585db22ee0ab45ee4139836a027a099c10d011601940168fc5053601c405280670042219a08dc08b00961f5a086c08b009a01940148071005a00bc08d40b58032001a045c05f00e20194045805f00e20084026801b0166064c4d880b5014a043409988f705a61a3441a8201192a24c2099c05f055d0436026806513c902d603280b501ba02c205ac05f00e20194010804d136204b4034405f809a019401780b5009b1524032804d00be019c00d80b3000e0b4c0c58133032a00b40e7801b01660e04252802d05a6043406e87510f121fac09c8ce912bd04e68278c6712a104ce02f804d00ca019c0ca802d003602cc16980070cca26bc4458939136626541c0886703b21ac43f78c670a920d0c1a383490fd61fb43f389ad0d321dcc3b68c7b0e5a170c6f98d11082212cc0c48c230abe03cc0c1409f80ce10e202fc05f0a92155c250841480bf017c3be86b1005a013404f811b803602cc052804b00ca428c47b8fbb10c62194434876d18f61b6c14a82a90c02006c059812d0a6a14dc860888f127636b40fe409f803602cc02f877d0d6202940168065078e009c07e81550161017e157805f009a0194567831301b6071202fc07100ca017c35d809f055e06d406d409f80ca0c4c045c0db0051017e0388065011600a2026c01b062a027c02f81330d4a13cc07181a51c421ac4026822f05fa43cc1e9405f8036027c00c805f0d6230542a485ed1a3e04b469c899707ce091c87f405f803602cc00c800700ca01c401089af111626541a5874310aa215c427877318f61dd429389a9168e13c408d85a50c3201ac24e89ad15d6333c73585c500be3afc2ff8603177a0f6c29686af05da1b3c1bf87490272381c19540b9835a1f5204fc0a500ca22ec04f406580ca00b42c981b100ca02e460a86b1014a153c2f840b98a9e02e44cf81e7128502e6032854f0172001c0a6819683fb06bc3cd87dd1bf5048e2a789c080cb01c4014822d0b3a01342cb812300e2008400d81fd026601ac4d685c500c907f6116859d03f908b60388021003602cc5a3822d06262b441718938845b2d1c0fec123038b01c400d80b309ce14ec40c8742832b01c4010801b01660e040ca4123824601c20dac10109da0ada0bdc01b11ad007601686b5003a01c20bac01b0f050556300864a81bb036c4f3895b003602cc332838101ba07642b685a913b205543c3878b15aa31ec0e4829f00e217fc63f41558576006c0598e0f1c9225cc5a3894081bb256c00d80b30702036c4f382bb01ba38dc7248973128208b42d48b4681bb006c05982d3106a019c04f40db809a006c059802d00e2008406e80db135e256c27686d5014a0b4c41a82ab192a25cc507894081b700b403880db0237008400d80b323be254a06ec02d00e2008400d80b301ba254c8ef89ae81bb00b4038804d003602cc06e8a0f0bc2036e26b806901b5037626b801b01ba25cc0348fce81bb006c05980dd125e2b3a06ec01b016600b40388e090ed6135c33283191c56076403486b503f9036e052801b01660b4c27683971bc62b540168071003617ba034c0dd168a03742a480dd0116270c4cb806912aa223c00d80b30032001c4de811b25021ac403882770b8a017c42b904701b60f9463d813b0272180c3678bbc8237270c00d80b30702265c49d802900e21ac42ca80fb86861fba045c4ed011603ec0ba8549082a132c27a882881f73dec1dc40dd80d2270406e899e81bf13b45678d7b1dce0c4c06f85a3106e20a206ec0dd0202257206fc4ed099e046c0ba40dd81ba01c40c9895d01be006c059838100e2439c1c189751b5e299a06fc01b01661f2c42b885b18f61b6c5df8c950ce503762768c6d0b4a2572017c01b0d6200ba034c217003602cc0348b450116270c699823306861ac42ca408b8a922d142d48ad10772105427a831880d301a4038802d13de00b410b8193003602cc8b18e05133d01a64e0806909da006c05991d106961dac6998c430ce61b5407f406980360d8c059405d838a115a00dc0df00ba01a44e080dd0ab6017407d813702aa006c0c9808b172a267a0aac0690545006e06e855b00ba439c00d8975059603ec09b80070326022c03489c102aa267a07dc05d0326022c06e855b00d203ec87380b90036001c4e089750956090a07dc05d032627bc045805d26922572045c08b00ba279206fc02d00e201a433280df03b21ad400e40dd8cca037c0ec80fb02f60374038417b80ba1ac42fa89da81f7199406f81d9003201a40458255036a03ec69c802100e201a400c805d05461ac40c9852102f601744ae41b580ba06d212ac56d13b1037e034805d21690376034802881af00c40e3406980ba022c4f280df00ba035c85d80a512ba0374034802d00e203fc100838d1886) (ReplayFast.packedGroup 6 0x5442a87cd0fee06bc4a38311134628fc4da8f7900423ae427782f280ef01dc04a854f00c1025600a854f00ca152430a848108fa16ac2e0865904de0b1203bc0150c2a1abc1bf854f249615242ab84eb01de15548c992e7232204a454e924c80cb153c03285c3249600640038077012a30c44c889c7013f12ac1f64095802a27f44e2809709563ef203bc01500ca33fc0ad85c32496152430a8019000e18d403b809513fa277c4c7868506962154427885b0ec21dd436d80970f660e042528069064e26d404dd08b047a4a2a04ac10902b600640038c31115626444f0809507da199c58584b7096612c441f83d705a61d7c845897b068a1bca04ac991136e022e25283ec80ef01942e1924b0a921854033c019000e3c8c033866b107e20f4423884915aa288c57c86db0d0a1c044c889e113d615e454681f9040e0b4c5c4807114a5019e00a89fd131e050c4a340658b860194618806680e31eec6b88a3d09660c3c77a406b8cd220fc57e8561107a288c16581d303b61eec6b884b30c360ddc0e392b70b65019e00a8067024a193c67f80650bbe170c92585490aae15542a785b504c6051c1a08f1902ee408c9a988b701764b9c8d2406780ca33fc2e1924b0032001c2ab85550a9e16d4131814706820dfc0c78c3108da19ac45589c713d60cf42c64065802a33fc2ef85c32496152431a89fd13be1a1442a885b0ec21b6c033815b0032001c035806480d3005425884b3094a1984453924100d101ae00a84b10966129433088a706863c64034c97909aa3e1437981d303b606bc30d865080cf005492589fd0b86177c67f8fbd059625e478c80658aae098a02fc0212119014e3a3830f1c0e1b1a026c0150bf100e630882c1103d00de00a85b6805f06742869073017500a625d84bd01921c5a013c01513e10086845846500263de47d58f1920290076500801d13f6252c0ec802113c6009c4be82cb005a20fc3af8029017a038411c82eb05d22bec4b281cd06861a7465f817913e900b633581d88053252c43a83cf1402252c6a888750a3200841fb402780424234845836b0026038c2888519197e146c52e8efb0262187c00b83f6804300841b581a280430764277897d059619ac41f875f004e02f471a8020804f13bc6a8887507e20564581402181c22b7c34e84cb0129007600a86350135006e1698eb0802b009c0148665005e0764096801b0212005403880211352057403489be803704b400e8029003602cc332802f03b20064151802d068a0e0449d8d0b0f1a1b740294015805224ec00a80290036006400380271f861ac4940902102ea265c4d489bd0b863a3a017c01b01660e04014801d005e218c2638fba805f00b400d80b3068a0e0401485310a5614d4017893b1a16042c045402f8052009c12b80710d3e346429b85350a5614c400d80b307021db401680151f860d143b082e90152353c084833307fa36cc4d48d470e1e36c4943402d802a00a440d402780be009c01481b0804f009c00e80150052006c0598019054625cc1c0895b1c1e15b457f402780520abc2bd801b0166006400e8029054600b4358802f0b2a0d0c6998026805b00dc0168038806f00dc038854700be006400e801500361ac40ba854f090500e601480b0805b006c02f80290d3e246400a857b00ca00b409684ac805b15240174029805a00e401485a302d60b6c0ca402d807200a4016857b00ce005400d801d016615240c9804d1366257c1fa87950f9101362bd859e807300b42bd801d002a00e403586b1009a31d42d4831909e210c2026c06b0072013400a801b016600a4016857b00ce001c00e80ca80d7006c059802909ae0054038802123961a241c0896b10aa216c356876d0db611540cf404d8d623b9a01cc029005a15ec04f402d8052007400a802d00ce03ac00381ff04f500b6014801d009a00e4278806b00be00b42cb843100c900b62a7802c80cb00dc038402d803200a400e8015003600b40324039802a0134094802900363f0c00e80b30702191c31487890ec2151c01c404d803602cc00a8029009a029447b807700e21e8c00e90e101b605ac6dd80c510fe25a410f8932818b006c05980151f8600a402680a511ee01dc03887a301b605ac6dd83450a560374431886110d21d843bb82270db60ba46d8831b1bea0c9c062818081bb006c059801d098d036e4b583c912720d14295810b0a6a022e0c68a1a80ef029400d80b311ee00a426b80151f8600848e5896b1c12495c3b58787073e067a026c0290a9e01343d18194809b0064014801d002a006c0b5802d8d621132014c4d7003a00b42bd80690052040435d80de8053006c059802d09ae15ec0348028805b006c059838109da013403b80dd024e00b203bc547009b005402689730a9e00544ba404d809a01dc41c80dc80ef04041468070809b007400d80b3042e03740268673082a06bc1e1404d803602cc1a28381003a383c3c48761112a041c4034037803602cc1c0801d002a00844d9896b057e254a016c01512e6006c05990d90f0e3824038810101b900a600a8076803b00740b8801b0166005403b80a5005a01c4010801b01660054014896b1c120e1c3c383c904ae13c401b4029814a006c0168071105e00a200ec01b005a01c400a804d003a0294045844b1f8600a4276883503e63eba045c01d00bf))) (q (q (ReplayFast.packedGroup 6 0x5ae01287168047008c37e413180da04c2039c25100e5057659380dc82b3141400341558a1a001a00ac01507a9053600a827281eb005407a4147802a1eca0a1c0152321025e00a8096827300547084137802a0f12099c0150e3104b600a821a8253005424f4127802a4c2a092c01524bd046e00a9240821b0054935410b802a43da083c0152231040600a8c1c81d7005418f40df802a258206ec015114d036e00a86bc81b3005418e40d7802a27da065c0150d71032600a89fc818b005435f40bb802a268a059c01509f102c600a89c4814f00544da40a1802a25e204dc015128d020e00a89e880f300542d34065802a277a017c0150b55008600a89fd003207642958007004217fc30b83ad0bfa05441bf850d0a0e2d2421d85bd1f6a3f9c9204021802a00644fe89b500ce076429580070a6e14d4453802110aa213c42d87cd0ec21db43ba86db005e263c1d683870696019404181350a1a141c03c843b1f6a06dc037815b01360bb41498097064d026e39284af0282029c25e4083802a263c04b832880f300540ec898f070e27f4570850d1586141c21d8fb500de036403c8fd7001e0e9c0fb4065802a27f44c7834b003207641c3852b090a25e2017c0650aae10b41fc802f1f6a0a5c19d402f885a0fe47da8297005d019624585571f6a0fe4286843b257a3c64017cae1048a2b0c017800e8043005400c81d90a56001c4fe88a70e861a240f5835d0916155c2a48fb513be3cdc34882850dca003c2fe8151039600ba00cc5492496008403280670d3e246400c80070c6a026c041868081370094445890f111d020e68f8d390a523c3c3338adb155220fc423835f06ba0fa417086dd01423192034c2e11575019e00a87b080cb155400a8021249615240328067259e006400386670d9a20fc56a8b411a41019e00a821700ca00640038549249618d403389fd00d2277a033c0650032001c92580210d023ba469040658032001c2a4924b0042019430a806700d6020c009834315b61a02041c019000e492c2a480210a9e013c31a806b05ba12dc04186cc812b10bc28040838a4e223c4de893b0cce06bc56d8845108e4adc296852906be0d745258af90dba071c0ab85450e120b6405080d300ef107c0d4406b802a149c4e24067802a1ec400c86cd002a006456d834300ce155c041919080cf038c7118efb0b82155c0d081f1086a2024665404f8a4e26fa024cc3f002500862a780652496185403b802100d6013c04a80490aaa05cc4a089eb0cd606bc56d884706861b748c282f705f615141148286809f1854033809b0aaa013a04dc18f0d5d013e00a8557009e11f427184eb25ce13ea027c0192496147403b806700d6485430a80650aae1524027806f01b23c6489482f7230a08a432c404f886a4424235404980ce01ac30a8557148e15242aa81730136012426983f71c964a2c22f824f001e013c357404980ce152430a80650aae01ac2aa81732496026c01080950cd220fc57e8b2d00ee4854523869f084a1abc007837f08da012422d84610336013e243833709c1012633488490db6211c36e883d14462114525883f15aa2bf405186351e3201bc89482f7230a056c0a381cd045202ec32c80ef09120c341038209014a158c02781f90092294a027c6890d0a0d742e7804f038e207418b861122b1029646185448137200489a84d080d7008403b821709ae153c92585490032001c31a806b15762b5404d8b4112e5026e56a86850d122b5457e8019000e1a7c1ad90f106be0d7443f85cf009e071c40e809b05aa00c437e86c712d1026e334883d1446211452587bb0822186c048c20717f232ec23b861080d722ac4f0897b059619a441f883d10922bf43af87bb1ae2288c36d902d096602441ac806b0dde4adc229856303a60ddc2d94091896612941658ac503a6186c3ab828b035a06bc37940678042153c92585490032001c0338fc322be22ac4c889e113d648cc4bd83450cd22b1441f883d03a61ddc3dd8a230c360c9c2088c5480cf026c2a4924b0a9e01dc01086350032001c335883f15fa2b545838b2d10921b6c41e8a23042e18544c8923305a60c1c3dd8411040e129430d89b70eae0254033857901220c0a04dc5492496008431a8019000e448c335883f15fa2b5459688470dba1a1434485d10b9e1d0c1af81610f7e026c4c084a51e1e0b840d7842281371524925854f004218d400c8007224619ac41f8afd15aa2c1c59686850b9e1a241af85d104921c2c0b087bf0e86211c36e8af9108a292c16e84b7012a24d40d780d3054e14b42118545083e06a417640958a9206ca010c01500ee085c92585490032001c31a89fd13be0084034d24115a61e1c00a92410d1221543b08979114e0b2c614875103a6076c034861b035a1942010c0150032492c4fe854913be18540038021131e1d0c1a58855109e216c3e687750db6268c51f89b5012e0e0464a83270136251a010c0151346005430a86af06fe0b7400c924b13fa15244ef88a700ee085c003802106be0d7405289b5094a3d1c2e78094814b005492589fd0032001c2a4807713be185403285570d5e0dfc010835d06be0d0c0c788a70aaa05cc00982fb07fe461417b8947039a08a42e08659066e122405d8c6501de1fac3b9876d1d7e1b1c06b830880430084344409597ee426416a86fc8043) (ReplayFast.packedGroup 6 0xd0c335884715f21c0442486db107a2a6441f877711ee026477f894a813314dc4c583b5076e06b404c406180c2133a049c381033d022610c814e80e308cc591406182b2068c266401780d601841738089197e146403880e70cde20f451180e3045a06042a7808d00c232fc0388e2304e2024c044806b05ce421c2f3851901ce19bc41e8a23108a31ec41f879101c608b408485570a36060403a9055042604c426c800f06fe04d400b85c108da028c21580fb0a4e14b41fe828881f71984280409380c232fc044877d05ce146428d818100d6036c03880e30126027c1e8908a813f14ac4e4809f1325024e82a824b0262187c8588017032a08e2038c06101260b9c0388cbe812713d4044c06105ce146404480e700c2166c0c0408d8a4e393a044c089210e086c035407185f60794038408980c20a840c040878cd6211c57c87010dba14ac2968529010e252c4f681af18ca044c08c80f1083e01f60a48cba80e30bec0f4814280db149c29589c880c3095407d869d210e0dcc05a806b00da024c846806107ae262c121807080c3423426986ed00f204ac025807d011a0224030900109d5024e34e856f021901b607d8373210e1f6c34e806d211a012c121856f00f2134c049807d025703ac08088df04fd01f603e82f103c60852049c0b5011a0224122824d002e156203ec12b00fa08d2036c69d0b860dcc035866f108a292c0f88013012601b40e68a531f9907c6337884715f220fc57e85c303e202f497a8be5021907c605984ce81f701ac1b9869b0d3a170c07d83d71c9607c4295815883e32c2c4f140fb89a60394117406b83e2009c3be823f01b603ec12b8519016a039c03542638a9e020a073d08b09de039a12bc0e31aa2094605881738a4e02d207dc1f1004e1df406d80fb197e1a4c34780b50136035c29380b104a207ac1c080bb18ce1fcc36d904f01be07a42aa817305f5094603a82130496136400783ff0b8103ee0f8802704a207ac1c0809b01ae02ec07d8255a22a1a74072856f09a509461b58b23222a179413680e501d644a40f1826283e3421c0ec81f1049e038c6a8806683e3421c09281d9004e177404d81f1049f14ac0c041f196464b0434e809703d60d0c6fd87870eee0ca42958135022a001a036c0e30126004c036855303e1090e2b786ed09a508fe17380271afa02be057836b04fa14f211ec52b129508e630b902884671a6c117cafb01b508b61b888048453180c54442258152034210fc3890c55086e4f7866f0b1e211a038c9db0cde20fc1c0884715f21c0442486db0dba20f451182d3152216b44cf8f11171201c44f342198a56060434f80db03ff1a5c34d828102b2064c52c932282f305e40ac41fd814e294c4d641f78aae155411f41538aaa155c0a941f3873a18341048a6083cf15540a9833e839f2fe42c0857f04121c820e5c60906f5071600c80268383052c0c941bd822a05620dbc1530325010e0218224836b0bdc17d81ed01d501062a680410a96054a020c5a1032605540c1817b0a96111c2b4806f08f60b0c02041b382a6001a0d8c3f3225215d40f7847e8357038c008887480bb0cfc122805c834f2c8c2a9818302f615440378153026203543ff8138826f0374176813702c2074c1a741a3993e47c40c941a197c202820cec3b702b706b40d3878e81270dac711407392ea153c0d181a112ea00644bb8d6112e2028433488490db6211463d883f154a2bf40ce868310fe024c0d58a530abe19141eb8489089e150c1dd83bd172e0dfc191834312ce189482a83390676056c0b3806f00e6287c428846b0a3225aa0d5c09312ea00644bb8d6112e20284334884518f625cc43f85c70b9206ac0d68161034e088c2a18642835725d400c89771ac225c42e485c70b860684050866910921b6c41f8aa5033a1a0c43f83bb077a0dfc191834312ce189482a81670d3a214465f896a812706844ba801912ee35844b880a10cd22114525883f15fa25cc43f80b505720ad40d5863915ce15fc0d882e50e660b5c0a483c1012506c629680b483570aec15a82b90142294c0de81dd0e5e14b416c40c38cd22114525807f15520f84296840b034a1e943ce80c305821cf497141a38a5202d20d0c975003225dc0508669108e1b7441e8a23108a1eb463d8973016a06840d181ab12d106960d2840a835721fc413801e834b1e7c3d2837710f20b020d1c975003225dc6b08971014219a442386dd108a292c3d68c7b12e621fc2bf81a90c0625a47888493034e06b436782d90e7a2ef20d0c0b51ac202844ba801912ee25c4334883f0f7612ac4b68973108a292c43f80ef09d60fec2c18305033f19a441f87bb096612946b888490db6211c36e883d14462bf41838207061e1e5c03885610ac6171c39e83eb035a3c42038c307040e0864038419d9ac202844b889750032066e4bb8b8512f5007e24b8d650c860ad400f84030a5a0b943718545017206bc70992de803f125c8d18d65084e1084709801e832f00644ba402b859600aa036c06d0355005e27e8016832b13f422240078a16001a0c9c507000d054e0a980068317143c00341898a26001a0c1c517000d052e0a5800682a3054400341818a22001a0bdc515000d05e6220800682ef110c00341158876001a002c005022905d62b3877081f303e429741718cd6029a057c2e7015d)) (q (ReplayFast.packedGroup 6 0x9c00585490072005c00e8073016a12dc016803d1316267c1a282cd14a219a441f877700361d7c54188470dba21143d68c7b13ca007c1118c6716d61c1c734403d803a00b4005803d00a227bc359871f18d63f6c65f851904f20b242a5865b0832188c0078ca5021d014600585e913dd00f600e80390cd620f4511802d016a002c4f7871f18d617a431085a1011900e60058549133e005c00e8073005a19ac4228c7b107a211c36e817314461eb405a89c113ca00e454b801f0bfe1abc16f837f09de377c5c94039a07227ba00ec00b003a14ac6ac401d8016356400b802d003a060400580890bd21a7401c819302b205b44938d9c807319ac41f877700a1007601e8039011218d4016868300da19ac422883d108e292c5118af900b222bc4d389ed003a06bc29482cb0822018403c838b01e62e4a03cc07b173e073a030c0bf01e2044a02cc52b007b00e400580890bd2060434e903f07e60b2c02c4039802e25f429580390016022400b85e9005a060434e834312fa259c1c38eff1266206c0c9815909de35448808199124e13a201cc0170a72005c01e8974805b151c005401b82760e12005c03900c2005c0168073001607ac1a280b5096e0e0403c80d7003602c4043876b0f0e37cc68580ef013613bc272408783d60e041a282cd0eee1eec27f81068037020c0f582cd00960e041a280dd09563d140a383690f76006c11087850eba081c40180f901ee1e9c174857f01a21c1c1114079802e1acc5ba814d197a2f1c64e80ec80c300e4029c54f004d00e60058017005a01cc05a80390cd220fc4c3921d059a1ddc3dd84ff1be9010e00f860500c100e600580171f8600e40168073016a12dc03c80190cd220fc422883d108e2bf43af87771496288c36e8b2d1e161eec25984b10086014c4c4841112fe018624b80610452027a03cc00b002e3f0c0168073141619ac41f875f15061d7c05a84b1096612dc42486db13160d145c382e903a60e943858b89035a02aa01cc54f0071014e1a28b8703a6186c3a584ff052100e600b800b005a276c03980b5096e19ac7e18a0b096212cc41f875f1506212436d898b23ce0d1401c4043907e1d7c54188490db62634051931f00731e9c68582a48017014c0438557007213bc021800b07962c0a005c3cf0015012e2048a4d0821010e2778584807300b481c80870a9e01e401c855701ae02ec00b80730096026c06c80430bf61ff2021c065010602642e18c670fd61d0405280df04020aec02140a5853a408c0fa823726a6077a04ccc190ac2140c06f4087804e00e601c802d207219a442386dd00a6276c05780988073021c00b8053005a40e403980b5007202bc052899e815f13bc2ab817f0a323d5421940a58cd220fc57e8b2d108e1b744228a4b0f5a31ec4f7821d00c2125c4f2801f0452181404fc15b0a8900e60169039002e19a441f8afd010e2cb402984d700e602d401c89a1133a01ae296852900d500e6334883f15fa2cb405a869f007219a441f8afd043a211c36e88451496027c114840900c2056c788409f8cd2211c36e8c67128100e6334884715f220f45118845149620fc3af8afd128a279c16584110a524adc816852d047600e204cc99b13ba125c05240878a9e00b481c8053030a086a03ec2cb00e501ae3358845149620fc1658d71141612cc0d2807c80a700b4029825080c3171c5db4053802e00b481c8669108e1b7442287ad18f620fc57e8849064201cc05a80fd0a4e14b4294888f132e26f410e8053137e007c11186050e920b9412082cb1ae21eec259861b0292074c37a4053816a149c09140519036453c0c98387220d00f60c0861d01b6177434e8007207d00b600b805100a601844be81d91162264c4f1814f005a20fc3af8b8703ae00f2029c051002e1a0c029806112fa01ac00e40398a5a13ac1fd857f035200e2035c9f503b2269c3358529107a288c41f875f029e18d44f188af05963c2c2a789ed08224adc335883f15fa042429682ed0f8605842eb80c709ba021a030c52b00a7014400b803d830200f40c9815909de2dbc4754051802e0224029805100c225f40ec88b11326278c3358345107e075c7c540618a560146028806113e901460c080530112005c2ee869d197a3d5426984cd02b202cc0bb805080c3009c029818100c202cc0448099002e060403084c901c22bec0c0881b229e0b3402c405380a60604127806a80a702248d685dd0d3a40fc003805300d7149c4e440538a56001e08a8153000d00f67268158802f005c0048519007a027c846836b00a605cc822405380d6005c1a1836b00121464057803d013e421c846866f10921b6c41e8a23107e1ddc57e80b508920ed41db80b9111e265c4de89c31306091c0d68d1119da0ae4194832702ae04f402940b982e6027e00b80090a3200f4035908d06d602e404f80e681730a8400b80090a3200f407180af0133134c7258158807b005c1b58099210e01ac1a1800901f602e4051803d0cde211c36e838109bd02e622481190cde211c57c870110921b6c4228a4b076a0edc0d780b9126e08a42a7894080a706fc02941199dfe251207dc01706d601ac1a191e716ad028e1c0898c8133005c1b588f7068601ac0518099002e0024073c5190379026600b836b11ee0d0c035809901473bfc11e409980d6005c1b580090892) (ReplayFast.packedGroup 6 0x240068019016a1294335883f108e2bf455286dd097a02f420681cd0a9e129453a801b1e1e15840278527138614a42e480c30f0231c200bc00b0012003400c89b30cce211c36e80b50a52212436d883d144621145258c7b107e2bf4445836b00ea136416e86af06fe153c4d7840903f2162c29682d90e5e005c2e3873d013e18f40b2401783fa161c0ee4015930e022c4d6400d93b6002405a8667107e01442528d2f001202d4333883f154a014453a801b094a1e444c5807f06d602f45548529081a0f8402e81350a0210bc3db80310f75002600b85490012002c006852b1372278c2528f0f134d003629581d88013005c2a4800d006a0284165812500ca002c05381d901ba005c00486350a6a14dc044803f0106008c0f58015068a00ac3bc878910c60c9c1da8a1b0526096c3b785f28047054c81f84b5004500d600681d90012005c02081eb00ca00fc041809705ba049400580a701ba177429a853701124b040c1806f04b200ac3bc87890fd6218c031839905b20bb438287250e92055c1f490ff095219340a08f89065e1dac7038afd154a159421e8f3916cd00ae3b687510c9a32d2011c0890326060c037400d802e002431a800b0d0600d445789b913c619ac41f883d10922a9451186db007e27b401588f7132607e465a91d1040e018c00680591a4e008a031c1ad06920eda011c0230dde294a02cc4950d8220345298a9107d2175a015c66b107e22bc31a8683008225f41658227141600ac2578473043d00ae165866b107a288c1838207147a0c24208802b107e2bf43af902d154a023442386dd15f221143d6806314161b2425784510dde2d9c38786c50f5100d60048635001601c401f807911ee00d47e1866b107a288c54c883f00c214dc57680590f7619341834079802e15542ab81b7030605ec037903f0496079a036c5350a6e01b2038c66b107e20f454c800b001218d401f8017008200d447b805900e22d4c2ee82d301124b040c1806f04b201e2002c00503a2020203cc5370a6a22cc16c87530a6219ac563883d10920af451186db077606bc0004071930e220c335883f107a07cc5528a230a6a14dc17280311416193478240318cc207540184059931219ac169883d0a6e2a645118058806b26bc0b8838d107e20f44248a9914461b6c4c0929123a214c41cc853708f2000416c8034808317740a9836b16460cfc0c1817b255100fe2a78017804e0a844fa80090c6a0e34335883f107a212454c8a230db614c400b898b16a62bb429b82d319ea000416c8417158e00d60d787530079005e00489f5071a005c2a389e5006a25d41658041158e257201ac009002e17a41b58b230082060c0bd806f03de103417a836701d5005e01389f50a56276c0058017007e26c433588490db620f454c8845149620fc038889f12ea00d44f240718cd6212436d883f113e25d404389e4807f005c00589b10d06002431a803f18d101b603d815b0eb600f201fc2dd13b61a8429b85350a622794335860d107e20f44248aa514461b6c01f8109008b045c088403f8cd6212436d81f90a6a14dc16087c100f6204c3ad88470dba211452589430b5a4adc01e84230bae00fc5bb401798d215ec85a85370a6a14c400486350d42005c335883d1532288c20b81e112e9005e004800b002e262c335883f107a2a645118d4f000203bc0848138802f154c0d3836b15f6052c74d4009802e1524038807900ca020c022800b014e035c00b80db029e14ac29a85370012028403681eb0112028c0c181c0814740fc00b80db19f902260bd81bc80db0e1c50d82cd068a218c43088650ea21dcc3b08c030eee31ec25384a9043a2c4c1938dad051e04da022c0170a9201e4032800b014e005c06d814f00da028406b86090c0e037429585370d4202240e582d903d61b7c1a28dd31d0e063402283b50f4e1bec31d863907d202ec5e28acc813328fc05d4079802e152403c408da5a63f4a03cc14f00f231a201acc710ebe2a9457e82270d4622cc2c484af006a3f4c69384c480f3002c0a7807100da19a441f8afd165a20f454c87591bee0234300807913b10236036814f00e237dc00587590cd220fc57e8b2d10921b6c4ee808713cd022620e818302f640fc67e40878c1a182c29b86a1044e1e9c0fc845c80db005c06d806d029d01c62a7801680db14ac004406182ba21fa00ecae3111d0026761818302f6002467e4017804e199c0a780171ada20f200bc5471536005c4f7801d1576053c29a853711f60bb43a480db0ebe1ddc8b8898b00c214ac4ba86990d2e05ec004401d9536002c00b89ef029e26c406d866710921b6c41f85350a6e23ec1768cc30b86227c4ed9171131600740ff8469178a01bc1f482590e8a067200bc54701b6053c005801700e226c44ba89db0cd620f454c883f13de227c03c40178016170c661808706d601b4234806f065a154c00b855101a9021e4d8866b13b6053c4ba883d153220fc57e89ef0ace01e657e821d154a23ec29b8535044e0bb422e84af1fa501c61b5869880db0dac0384061859a0d147378b8680b33c243314051801626c201ec3bb16aa0eda01cc2ed05b2058439e83e90abd00b608a846a803f2bf455287bb045629a200ec4a50cd2212436d883f154a006c3a286fb076e058c5bd401b894a349a00bc20d04a63a6a005c00b0a92)))) (q (q (ReplayFast.packedGroup 6 0x1b2004c0091f2500860048020815f0024340404d80120132055c00904ed02a6004865c814f002409940a5801218b2051c0090af1027e0048630813300244734095801204a2049c009163102360048d9e8117002408540898012439a043c00922e5021600488aa81030024065407f8012032203ec009018901e6004894880eb00244db4073801227e2038c00913d501ae0048a0080c700244d240578012271a02ac00913c1013e0048962807300244c840318012028406480dd03d60b347048351100621843f88bef0a6e0b9403d82ed0e121d3c01880390d0e04b45018855109e381c3a887751c4a057c5f4403986a20b342e8803719ee213c7a08c4f0eea057c63140318012032405081eb06a2037401880370d0e04b45018855017e076c3b98174806f174431b403186a20b340638f40801b002401c8009006e00c400689eb170a279c025c01902890036004803100e602d40278669107e21144238afd18f61eb452586dd165a00344fc821d00862692006c04f0cd220fc57e8b2d006201cc05a8669107e2b5467b8afd0096382441e8a23108a292c02e81c703f61d3c00686610c36074c1038bf9060e070c14c8240809f002401880190cd2047c41f4031801200dc018804f13d62e144f3404f801200dc0188669107e2bf4596883d153221145258cb9029e1fc429b872315aa0d8467b8754806300dc0188973157600247b589ea8063002400f8669107e2bf456a8b2d00620dbc5004031801219a441e8a99108a292c41f8ad515fa00c44bd804b008f14dc02740318c6a00c402a804700b10156334883d153221145258bef0fe214dc16c875305da1f0c42486db107e2bf402a805706b206b414585d71831011e334883d153221145258bef0fe214dc176870710921b6c41f875f15fa12dc02381db205a0bbc68182d11c862e32023c669107a2a644228a4b17de1fc429b82ed02c24adc26b8669107a2a644228a4b0fe2288c41f8d3b0cc20e3435180471725018667a820901e901762e78c30800f062c00340318cd22114525883d153220fc57e8ad50096288c3ec803080b30024861400d801a171413240518cd220f454c884514962fbc41f92a515fa2b5402588490db6013c0c38391254e0e3c01e404f820618ba025c5d10d0e099c2b040418b9630c201bc037007e03a4877403f801228da01bc00912f6008e0748c30803f002401180650192007c06b80a7185e02ea01ac1db1d21008e0048023136e26b400f8b851365008e0118971001200d2011c037003e008c01f40378012007c01b883f13f222ac01f804b016a0102025c22715fa129403f8aa902de1b2c64240418012007c01f8037107e089c41e8a9913f222ac0a78535059614dc47d82ed095e1eea01fc0090335007e004801f0042009a00fc00902fa002400f80399906278200fc0390046002433588450f5a20fc3af8aa515fa22ac4d288e7011a114400f40238cd620fc57e8b1b004500e6004819712f621fc4be89690cd630c41f38f0f107e20f429b85d10b9e2b6c3308aa51532288c261853502ce058478482ec806b3ba44f040318fe2118c3aa40238cda20fc1138667107e2b541b08afd0fb24a640ab849514160b440b581911521006e00484d50191005e00489f2802b0f8c261400f82f2064c0a8800e801b34ec4bb400b894a3402004c0090a920052004c0270012003405a837900162fb400a400d801a01f40044015802e00240e2801700ca008c00480b50016003403980d70106029c25280dd0596012c01a852d0a520b6400a815700722abc00d4015843a2a8400a40238012005c005800d00e6008c00480170389008e05380230ed6208c05a80a7094a0b2c0188035819a0d64555403181ae02d4294852d059615ec03280dd0d3e184c6d686f70175008e05a8065154a026200bc00d0012002c011801900e602d4030854f002e19ac42386dd108a292c3d68c7b107e1d7c57e89ad135e26cc165801500861eec255806a8047002405a8051001a01cc00bc2cb06f100560ed8357185100360118009016a002c00680a700ca129400a809717ee02ea00ac0310012005400c800d01ae019404180b50016029c06e801701be02ec2528a3f16ee12e409040178012005400c800d01ae019405a800b014e005c04d825d017500c62a78014805714a427b40238a92005200bc31106d6443417a81e302090056013800d801a15243338017002a002405a8051107e20f451184a5154a12f425d8a751316479c4f2852d0a5232d416980a9069a052200bc01500a2003400480b506d631ac03f866b017a211420686d7039a07b44f289ef1dc6257200ac547001b002405a800b002e005400b8009001a002c0118009016a19ac41f852d0a52129455284bb07c212f453a801b0f221eec16980310e4e1edc09f80948047006416e80b5111626cc4c082d30126021200bc009001a006416e80b500160dac03a84d9002e225c4ee89ad0cd6129441f8845107a211c424807f154a292c51186dd0db612ec2968529016e135c2a786af13b20dfc0548023078206946338117039d008e0548c710b06045c0a481af15020f7436783ba802f005c004800d016a1294787836b00ea1364011854f1ffe1abc007837f0cce2aa441f8845107a00941f08aa51496288c25e852d08da02a44ce81490b06321c1864023802e) (q (ReplayFast.packedGroup 6 0x1b6c4228a4b00aa01cc04485c70b9200441bf809f009a01c40538c0a8023000c00a80730576021400083211aaa0594052400b80060044057800a8027153c03840118006002c01f8075094a0264554400b800602d402c80030cd220f405a88490db6015401f8044801327744f385d10ea9000e004854700050026334883f15aa1a1400a80030a9e0222001c01502120044009802d001600bc3358c31107e211c5528ad50f22007436e80090d12172c2e68033007204245bd816700b6071c3dc87090006018a01cc9af0f0245e2019c95312b600ec4aa402f805e00ca016c011002a02d40a7866b107a2a64615401380220054009866b107a00b429380150cd620fc56a86850d1209ac42386dd108a31ec4e1888f137e0a24020878080670054008866b107a00b441f8ad5002a00ca016ca99016a30ac0a7401380d2004400a80010186004c05980b900c2170c04480910072017408a818b005a0fbc0d94011802a01f408480010022015c023814f00da012a02bc015016a053c023c01109ae19a441f883d10922a9454c8a230db6015c29b804680af00544d98c6f135d00be61f80c4802300bc0008069002221d2017c01500fa0004017805700da051202bc0150a56053a017c02f002a135c05a814f011a199c29b883f107a21245528a9914461b6c023c53502120e3435180b1022100be00a807d000201a401f8d5110ea30c42328089012202b40368efb029e14ac2ab81e6802b005400c8017005e151c01780150032011c02b919e801b07dc00640c7836a0032058c0b1022d0046008800c818b10dc00640c38caa003205fc20f001902ee05880d281733de400640b7a42a0032059d10d001902b6894800c8157040400640a581621892048cf1900190206072800c80d3038c00640638162033a030c1e30019015e0068015016a000401781ab00320424025c061136100be00a8019002e012c00a4013801a3a540094015805e006c00a8d59005d0056295802f0a8e00bc02380150a92467a00ac0b1005e011c33488490db620f45118a99107e2b5455284d70ab618d4084808100ae0e3457686a30a9226c44ae889f133e242c61885370f8e175408b801480af0034000804701c6422c84681b1031217aa023c00d0622011a022c0b100ea018c5118a9900d6042429b809f0a622bb43518117015a05a2017c0b1005e015c03a866910921b6c41e8a23153220fc552806b021214dc04f804480af00bc035853100ae13bc6028016809314ac0354043935e14fc048402f8212021c0178c3100c203fc03489b8805f199c41f8ad500860034024802f0102000456d83431c463bec19c846711fe42c42fb409186be18ba024c04900d614ac0484049801a0244188810900922b6c03083431d7226e2024c091009204240a2806100d3153c034404980920032030c4a500c1024604380b100d60424333883f107a21245528a9914461b6c29b809f0a621a8c5768059022e00fc0888074808b14c43518aed0089021e0a2807b8002054c61f833f0b7e0552034c667107e2bf4596883d153221145258ad5135a26bc75d8f3717de1a42030caa9004a01a201cc0390ccd017e0068c5d167e294a02ec00d08c2117c086403f80be0032000c05d007e000202ec0010a8e008c000404381d21a1200ecaa500120b844d9400180ba006c02e8071003a01cc0428001016a0154334883f108a211c57e8c7b0f5a292c36e8063014a311c021405da2d600749868668808f07b413a4039907e2b54019c527015500760008019002e000400c91c68003007400d8000803b45ac0004009803a222a000c00100120162000c4d700020026004803300c223ba019c669107e2bf4596883d144621145258ad5006600e44f6857d12ca238c169805d1cae38bc6058a3d02c211dc1c940398cd220fc57e8b2d107a288c54c803913b2080c4ac403995aa31f402e8e570a6e0b4c78485350f1d00ce334883f15fa2cb441e8a99108a292c4c48993129e261c717804680030214038803900d6015404382d303e619a441f883d0eee2a64511852b0d462bb429b8f891a9e01ec12f8001087e1d3c394834d0066381c5484009842e3204004406180c214ac4f140618cd220fc57e8b2d107a288c4228a4b15b60d4c1aa852b13da053c169863500ba01843dd81c703f6186c40e8090801300244c488831326261c31a805081630b7400640a180fa01b204acabf039100d60108026803f14c402b400d801a007c2a4802680630624037401f801a35840068ee90037152400b400d801a019400d807f003e035c62288550b8a028401a811b1d22074c013807d01ae098c05a807f188a213c3ba885718f6215460185c501ba333c237803103d601b67d1818f012900c61668fbd0c360c941d8401f801a071400dc00d00ca006c03f811b0142035c03f81d90b8a286442a884f153223ec42d86db0422215c63d87731e9a3a2405d8bbf0c0e0b9439c820b025d006e0068053001a0764032801f096e020c018802700fe046c05080dd096e006c431886110d21d843b68ad50db60d8479b8cf704921c2c09281a11a16089200dc63503b201fc29a853700363a7c50b8a0310aa216c0ed8c030db62fbc16c8753057a04947af401b8c6a076403f80dd0ba2173c295800702a6064c0c48b4100de215442d8ea118061b6c1bf8bef0036) (ReplayFast.packedGroup 4 0x8c00440018002002c0034009828a007400680ff0012000c4ed80eb00bd00360068669107e211441e8afd14962a64596808718622b6c13580251372010c4d64007800e054c0488011067d0036004800301d62b6c1a1800c80233bec055400f800e054c0488245067e003c12580308013051400480b50022009625280010642199c56d8aa9107e0d7c1ae8025154a2b543c8808f0d0a114c02d82490f721ca420740118022002400c811c801305140148669107e2bf459688470dba20f454c884514962b543428ad5000602a466b838d121614dc29a86a3035e0ac400440298022085c31a807b0cd620fc57e8aa515aa2cb401584a50d121a1413582e1011e379c48580c108a6175401482d50f7500ae4dc89ad00a226ba008cc31002217144ec863501fe00746378cd6802303fc008801d8002005600c80a0802319a441f8afd165a004438a8669108e1b7457c8845149612dc001852b13c6252c2e885cf15b60d7c01b81c70e121efc0d780bb0846151403b802a802303fc10b800b13ce277466b88a300a1002e0008003016e001c0a9809100de0cec04081890139000e001801b0006005433488490db6002c027801100e6211463d8c53012617fc001801500e60aec00e804900fa1a9a00ec0b5013e0982008c0030016013c00a86691092))) (q (q (ReplayFast.packedGroup 3 0x2a9451440098006000405f8c3f018d001e003801b0001001e0008547000a27d44f280030cd2211c57c870110921b6c36e883d153220fc56a8943116606bc10281b8800b1524000c007002e00740038017000e01ac001866b107a2a64000807310921b6c42386dd0146027c3e940018c6a001c009800700d6000403a800300f219ac41e8a99014614d429b88490db62114525883f154a2bf402a808517de007c16c82c105da135c3a987a50012013c00284af1502349c0ab8b8d10a5002610b809f0079000600380170a9e001c0008009003a001c00b400980e201cc035809f153d00060038017000e00640248000800f) (ReplayFast.packedGroup 2 0x35a004c00100a600040e2800103b214ac0008009006a00040078026801300040038021001200040f580010006037c8f58126801300040ec80090002000c04d823103d50026000803f00cd001e0008026800b000406e400380fe00060028017000e02d40048005000619ac41f8ad50d120d0c00080c7017a)) (q (ReplayFast.packedGroup 1 0x4001800b000a022c05a80650b8a020c0f5809703920d2c1c09047012a215442b884f199e1dcc6018c7b0eea1584237832703760c92005c0090002) (ReplayFast.packedGroup 0 0x1c2a78001004e152400080270002002404580150012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  intro h27 h28 h32 h44 h46 h47 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h112 h113 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u111 := (R u47 Z2382 47)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z907 27),Z4167,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1751,Z2811⟩,⟨⟨(R u71 Z303 71),Z3908,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1103 70),(R u71 Z1997 71),(R Z3104 u122 122)⟩,⟨⟨Z513,Z3987,Z513,Z513⟩,(R u27 Z1334 27),(R (R Z2301 u46 46) u61 61),Z3390⟩,⟨⟨(R u7 Z688 7),Z4079,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u27 Z1535 27) 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3826,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z973 u28 28) u52 52),(R (R Z1820 u44 44) u52 52),Z2840⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3930 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),(R (R Z2063 u100 100) u112 112),(R u47 Z3231 47)⟩,⟨⟨Z563,Z4007,Z563,Z563⟩,Z1428,(R Z2378 u112 112),Z3439⟩,⟨⟨Z739,(R Z4109 u100 100),Z739,Z739⟩,Z1575,Z2686,Z3645⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R (R Z1028 u5 5) u53 53),Z1892,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z425,Z3947,Z425,Z425⟩,Z1196,(R (R Z2142 u46 46) u58 58),Z3317⟩,⟨⟨(R Z602 u5 5),Z4026,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1480 u89 89) u125 125),(R u47 Z2408 47),Z3510⟩,⟨⟨(R u1 Z806 1),(R Z4127 u53 53),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1644 1),(R Z2750 u125 125),Z3696⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3882,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),(R u70 Z1946 70),(R u57 Z2928 57)⟩,⟨⟨Z460,(R Z3969 u53 53),Z460,Z460⟩,Z1275,Z2205,Z3352⟩,⟨⟨(R u6 Z641 6),Z4045,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1499,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3566⟩,⟨⟨Z872,Z4151,Z872,Z872⟩,Z1701,Z2783,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z916 27),Z1763,Z2815⟩,⟨⟨(R u71 Z311 71),(R Z3916 u100 100),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),Z2011,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z527,Z3993,Z527,Z527⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2326 u111 111) u125 125),Z3415⟩,⟨⟨(R u7 Z697 7),Z4084,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 (R u27 Z1539 27) 32),(R u113 Z2621 113),Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z988,(R (R Z1825 u44 44) u52 52),Z2847⟩,⟨⟨(R u1 Z376 1),Z3934,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R u57 Z2074 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z574,Z4011,Z574,Z574⟩,(R Z1451 u61 61),(R u48 (R u47 Z2384 47) 48),Z3446⟩,⟨⟨(R u32 Z751 32),Z4113,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1583 u91 91) u96 96),(R Z2696 u100 100),Z3653⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,Z1037,Z1905,Z2889⟩,⟨⟨Z434,(R Z3955 u100 100),Z434,Z434⟩,(R Z1214 u96 96),Z2158,Z3321⟩,⟨⟨Z613,Z4030,Z613,Z613⟩,(R u32 Z1484 32),(R u121 (R u113 Z2519 113) 121),Z3519⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4131,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1661 u49 49),Z2766,Z3707⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3886,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),(R u70 Z1951 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z469,Z3973,Z469,Z469⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2221 u111 111) u123 123),Z3359⟩,⟨⟨(R u70 Z661 70),(R Z4051 u100 100),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,(R u113 Z2568 113),Z3572⟩,⟨⟨Z882,Z4155,Z882,Z882⟩,Z1710,Z2790,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,Z931,Z1783,(R Z2830 u53 53)⟩,⟨⟨Z315,Z3920,Z315,Z315⟩,(R u7 Z1124 7),(R u48 Z2022 48),Z3199⟩,⟨⟨Z538,Z3997,Z538,Z538⟩,Z1415,Z2361,Z3425⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z4088,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,(R u32 Z1544 32),(R u113 Z2636 113),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,(R (R Z1876 u5 5) u53 53),Z2856⟩,⟨⟨(R u1 Z386 1),Z3938,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,(R u57 Z2081 57),Z3291⟩,⟨⟨Z578,Z4015,Z578,Z578⟩,Z1456,(R u48 (R u47 Z2388 47) 48),Z3489⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4118 u53 53),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1595 32),Z2729,Z3660⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3874,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,(R u6 Z1921 6),Z2902⟩,⟨⟨Z443,Z3959,Z443,Z443⟩,(R u57 Z1226 57),(R (R Z2167 u105 105) u122 122),Z3328⟩,⟨⟨Z622,(R Z4036 u100 100),Z622,Z622⟩,Z1488,(R u121 (R u113 Z2528 113) 121),Z3528⟩,⟨⟨Z849,Z4136,Z849,Z849⟩,(R u65 Z1679 65),Z2771,Z3713⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3900,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),(R u47 (R u7 Z1967 7) 47),Z3095⟩,⟨⟨(R u27 Z477 27),Z3977,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1309,Z2259,Z3376⟩,⟨⟨(R u70 Z670 70),Z4056,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,(R u113 Z2574 113),Z3578⟩,⟨⟨Z894,(R Z4159 u53 53),Z894,Z894⟩,Z1727,Z2794,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R Z1795 u100 100),Z2836⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3926,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1130 7),Z2034,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4003,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1422 u91 91) u96 96),Z2372,Z3433⟩,⟨⟨(R u71 Z723 71),(R Z4104 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1549,Z2678,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,Z1884,Z2863⟩,⟨⟨(R u65 Z405 65),Z3943,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1178 32),Z2126,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z590,Z4021,Z590,Z590⟩,(R (R Z1476 u89 89) u125 125),(R u47 Z2393 47),Z3501⟩,⟨⟨(R u1 Z795 1),Z4122,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1611 32) u64 64),(R u113 Z2738 113),Z3670⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3878,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,(R u70 Z1938 70),Z2908⟩,⟨⟨Z453,Z3965,Z453,Z453⟩,(R u57 Z1234 57),(R u47 Z2181 47),Z3337⟩,⟨⟨(R Z631 u69 69),Z4041,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1493 32),(R u113 Z2537 113),Z3548⟩,⟨⟨Z860,Z4147,Z860,Z860⟩,Z1695,(R Z2778 u53 53),Z3721⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3904,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),(R u47 (R u7 Z1978 7) 47),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u27 Z493 27),Z3981,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2274 u100 100) u112 112),Z3384⟩,⟨⟨(R u70 Z677 70),Z4060,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1530 u96 96),(R Z2593 u122 122),Z3593⟩,⟨⟨(R u27 Z900 27),Z4163,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1743 u100 100),Z2801,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z909 27),Z1752,Z2812⟩,⟨⟨(R u71 Z308 71),Z3911,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1105,(R u71 Z2000 71),Z3158⟩,⟨⟨(R Z521 u91 91),Z3988,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u27 Z1336 27),Z2311,Z3410⟩,⟨⟨(R u7 Z691 7),Z4080,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1536 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3827,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z975 u28 28) u52 52),(R Z1821 u44 44),Z2841⟩,⟨⟨Z368,Z3931,Z368,Z368⟩,(R u71 Z1148 71),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z568,Z4008,Z568,Z568⟩,Z1429,(R Z2379 u112 112),Z3441⟩,⟨⟨(R u32 Z745 32),(R Z4110 u100 100),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1576,Z2688,Z3647⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,Z1032,Z1895,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z428,Z3948,Z428,Z428⟩,Z1202,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3318⟩,⟨⟨(R Z604 u5 5),(R Z4027 u53 53),(R Z604 u5 5),(R Z604 u5 5)⟩,Z1481,(R u48 (R u47 Z2444 47) 48),Z3512⟩,⟨⟨(R Z814 u49 49),Z4128,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u1 Z1647 1),Z2753,Z3699⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3883,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1071 6),(R u70 Z1947 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z463,(R Z3970 u53 53),Z463,Z463⟩,Z1277,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3353⟩,⟨⟨(R u6 Z644 6),Z4046,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1500,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3568⟩,⟨⟨Z873,Z4152,Z873,Z873⟩,Z1704,Z2784,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,Z1768,Z2823⟩,⟨⟨(R u71 Z312 71),Z3917,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R u48 Z2016 48),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z528,Z3994,Z528,Z528⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨⟨(R u7 Z700 7),(R Z4085 u53 53),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 (R u27 Z1540 27) 32),(R u113 Z2623 113),Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3831,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z990,Z1852,Z2849⟩,⟨⟨(R u1 Z377 1),Z3935,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R u57 Z2076 57),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z575,Z4012,Z575,Z575⟩,(R Z1452 u61 61),(R u48 (R u47 Z2385 47) 48),Z3479⟩,⟨⟨(R u48 Z752 48),Z4114,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1585 u91 91) u96 96),(R Z2697 u100 100),Z3654⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3866,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1039,(R u6 Z1912 6),Z2890⟩,⟨⟨Z437,(R Z3956 u100 100),Z437,Z437⟩,(R u57 (R u27 Z1220 27) 57),Z2161,Z3323⟩,⟨⟨Z616,Z4031,Z616,Z616⟩,(R u32 Z1485 32),(R u121 (R u113 Z2522 113) 121),Z3521⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4133,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u65 Z1670 65),Z2767,Z3708⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3896,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1952,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z472,Z3974,Z472,Z472⟩,(R (R Z1293 u28 28) u58 58),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3372⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,(R u113 Z2570 113),Z3574⟩,⟨⟨Z884,Z4156,Z884,Z884⟩,Z1715,Z2791,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z945 u91 91),Z1786,(R Z2832 u53 53)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3921,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1126 7),Z2023,Z3200⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3998,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1416,Z2362,Z3427⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u27 Z1545 27),(R Z2645 u123 123),Z3623⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z998,Z1880,Z2857⟩,⟨⟨Z391,Z3940,Z391,Z391⟩,(R u32 Z1168 32),(R u57 Z2083 57),Z3292⟩,⟨⟨Z579,Z4016,Z579,Z579⟩,Z1457,(R u48 (R u47 Z2389 47) 48),Z3491⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4119,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1601 32),(R u113 Z2732 113),Z3661⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3875,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),(R u6 Z1924 6),Z2903⟩,⟨⟨Z446,Z3960,Z446,Z446⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z2168 u105 105) u122 122),Z3331⟩,⟨⟨Z625,Z4037,Z625,Z625⟩,Z1490,(R u121 (R u113 Z2529 113) 121),Z3545⟩,⟨⟨Z854,Z4137,Z854,Z854⟩,(R u113 (R u65 Z1682 65) 113),(R Z2775 u53 53),Z3715⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3901,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),(R u47 (R u7 Z1973 7) 47),Z3096⟩,⟨⟨(R u27 Z480 27),Z3978,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1312,Z2265,Z3378⟩,⟨⟨(R u70 Z673 70),Z4057,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,(R u113 Z2577 113),Z3579⟩,⟨⟨Z895,(R Z4160 u53 53),Z895,Z895⟩,Z1736,Z2796,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R Z1796 u100 100),Z2837⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3927,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),Z2040,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z556,Z4004,Z556,Z556⟩,(R (R Z1423 u91 91) u96 96),Z2374,Z3434⟩,⟨⟨(R u71 Z726 71),(R Z4106 u100 100),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1550,Z2680,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1003,Z1886,Z2869⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3944,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u32 Z1181 32),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z596,Z4022,Z596,Z596⟩,(R (R Z1477 u89 89) u125 125),(R u47 Z2394 47),Z3505⟩,⟨⟨(R u1 Z798 1),Z4123,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u113 Z2739 113),Z3672⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3879,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1060 6),(R u70 Z1940 70),Z2909⟩,⟨⟨Z454,Z3966,Z454,Z454⟩,(R u57 Z1235 57),(R u47 Z2183 47),Z3339⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,(R u32 Z1494 32),Z2541,Z3550⟩,⟨⟨Z863,(R Z4148 u53 53),Z863,Z863⟩,Z1696,Z2780,Z3722⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3905,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1099 70),(R u71 Z1988 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z496,Z3982,Z496,Z496⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2275 u100 100) u112 112),Z3385⟩,⟨⟨(R u70 Z679 70),Z4061,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1531 u96 96),Z2594,Z3595⟩,⟨⟨Z902,Z4164,Z902,Z902⟩,Z1746,Z2802,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R u1 Z17 1),(R u1 Z17 1)⟩,Z911,Z1754,Z2813⟩,⟨⟨(R u71 Z309 71),Z3912,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1110,(R u71 Z2003 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z525 u91 91),(R Z3991 u100 100),(R Z525 u91 91),(R Z525 u91 91)⟩,(R u27 Z1339 27),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3412⟩,⟨⟨(R u7 Z694 7),Z4081,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1537 32),(R (R Z2619 u52 52) u59 59),Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3828,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z976 u28 28) u52 52),(R (R Z1823 u44 44) u52 52),Z2843⟩,⟨⟨(R u1 Z370 1),Z3932,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u57 Z2070 57),Z3246⟩,⟨⟨Z569,Z4009,Z569,Z569⟩,Z1449,(R Z2381 u112 112),Z3443⟩,⟨⟨(R u48 Z746 48),(R Z4111 u100 100),(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1581 u91 91) u96 96),Z2691,Z3651⟩⟩,⟨⟨⟨Z162,Z3862,Z162,Z162⟩,Z1034,(R Z1900 u69 69),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z431,Z3951,Z431,Z431⟩,(R Z1210 u96 96),Z2154,Z3319⟩,⟨⟨Z609,Z4028,Z609,Z609⟩,(R u32 Z1482 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3515⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),Z2764,Z3703⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3884,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1073 6),(R u70 Z1949 70),Z3052⟩,⟨⟨Z466,Z3971,Z466,Z466⟩,Z1286,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3355⟩,⟨⟨(R u6 Z647 6),Z4047,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1506,(R (R Z2566 u49 49) u58 58),Z3569⟩,⟨⟨Z876,(R Z4153 u53 53),Z876,Z876⟩,Z1705,Z2787,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,Z1769,Z2824⟩,⟨⟨(R u71 Z313 71),Z3918,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),Z2017,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z529,Z3995,Z529,Z529⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3422⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z4086,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R u32 (R u27 Z1541 27) 32),Z2626,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3832,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z992,Z1853,Z2850⟩,⟨⟨(R u1 Z379 1),Z3936,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u57 Z2078 57),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z576,Z4013,Z576,Z576⟩,(R Z1453 u61 61),(R u48 (R u47 Z2386 47) 48),Z3486⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4116,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1589 32),(R Z2698 u100 100),Z3656⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3868,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1041,(R u6 Z1915 6),Z2896⟩,⟨⟨Z440,Z3957,Z440,Z440⟩,(R u57 Z1223 57),(R (R Z2164 u105 105) u122 122),Z3324⟩,⟨⟨Z618,Z4032,Z618,Z618⟩,Z1486,(R u121 (R u113 Z2523 113) 121),Z3522⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,(R u65 Z1673 65),Z2768,Z3710⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3897,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1079,Z1958,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z473,Z3975,Z473,Z473⟩,(R Z1294 u58 58),Z2252,Z3373⟩,⟨⟨(R u70 Z667 70),Z4053,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,(R u113 Z2571 113),Z3575⟩,⟨⟨Z886,Z4157,Z886,Z886⟩,Z1716,Z2792,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z950 u91 91),Z1789,Z2834⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3922,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1127 7),(R u48 Z2025 48),Z3204⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4001,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1417,Z2363,Z3428⟩,⟨⟨(R u71 Z717 71),(R Z4102 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u27 Z1546 27),Z2674,Z3629⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1000,Z1881,Z2859⟩,⟨⟨(R u65 Z396 65),Z3941,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1172 32),Z2086,Z3295⟩,⟨⟨Z580,Z4018,Z580,Z580⟩,Z1462,(R u48 (R u47 Z2390 47) 48),Z3495⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4120,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u113 Z2733 113),Z3663⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3876,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),(R Z1926 u46 46),Z2906⟩,⟨⟨Z450,Z3961,Z450,Z450⟩,(R u57 (R u27 Z1231 27) 57),(R Z2169 u122 122),Z3333⟩,⟨⟨(R Z627 u69 69),Z4038,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1491,(R u121 (R u113 Z2531 113) 121),Z3546⟩,⟨⟨Z856,Z4138,Z856,Z856⟩,(R u113 (R u65 Z1685 65) 113),(R Z2776 u53 53),Z3716⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3902,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),(R u47 (R u7 Z1976 7) 47),Z3097⟩,⟨⟨(R u27 Z484 27),Z3979,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2270 u100 100) u112 112),Z3380⟩,⟨⟨(R u70 Z674 70),(R Z4058 u53 53),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1528 u96 96),Z2583,Z3589⟩,⟨⟨Z896,(R Z4161 u53 53),Z896,Z896⟩,(R Z1741 u100 100),Z2797,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z957,Z1803,Z2838⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3928,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),(R (R Z2059 u100 100) u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z557,(R Z4005 u53 53),Z557,Z557⟩,(R (R Z1424 u91 91) u96 96),(R Z2376 u112 112),Z3436⟩,⟨⟨(R u71 Z729 71),(R Z4107 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1552 27),Z2682,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1004,Z1889,Z2875⟩,⟨⟨Z421,Z3945,Z421,Z421⟩,Z1186,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z599,Z4023,Z599,Z599⟩,(R Z1478 u125 125),(R u47 Z2395 47),Z3508⟩,⟨⟨(R u1 Z800 1),Z4125,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2742,Z3689⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3880,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1063 6),(R u70 Z1941 70),Z2910⟩,⟨⟨Z457,Z3967,Z457,Z457⟩,Z1269,(R u47 Z2188 47),Z3341⟩,⟨⟨(R u6 Z635 6),(R Z4043 u53 53),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1496 32),Z2560,Z3563⟩,⟨⟨Z866,Z4149,Z866,Z866⟩,Z1698,Z2781,Z3724⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3906,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1100 70),(R u71 Z1991 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z504,Z3983,Z504,Z504⟩,(R Z1321 u122 122),Z2276,Z3386⟩,⟨⟨Z682,Z4062,Z682,Z682⟩,(R Z1533 u96 96),Z2613,Z3596⟩,⟨⟨(R u27 Z903 27),Z4165,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1748,Z2805,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z913 27),Z1760,Z2814⟩,⟨⟨(R u71 Z310 71),(R Z3915 u100 100),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1113 7),(R Z2005 u111 111),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z526 u91 91),(R Z3992 u100 100),(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3413⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4083,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R u32 Z1538 32),(R (R Z2620 u49 49) u59 59),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z977 u28 28) u52 52),(R (R Z1824 u44 44) u52 52),Z2846⟩,⟨⟨(R u1 Z373 1),Z3933,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R u57 Z2072 57),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z572,Z4010,Z572,Z572⟩,(R Z1450 u61 61),(R u48 (R u47 Z2383 47) 48),Z3445⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4112 u100 100),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1582 u91 91) u96 96),(R Z2694 u100 100),Z3652⟩⟩,⟨⟨⟨Z163,Z3863,Z163,Z163⟩,Z1035,(R Z1901 u69 69),Z2886⟩,⟨⟨Z433,Z3952,Z433,Z433⟩,(R Z1213 u96 96),Z2156,Z3320⟩,⟨⟨Z612,Z4029,Z612,Z612⟩,(R u32 Z1483 32),(R u121 (R u113 Z2516 113) 121),Z3517⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4130,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u1 Z1655 1),Z2765,Z3706⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3885,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),(R u70 Z1950 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z468,Z3972,Z468,Z468⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2220 u105 105) u123 123),Z3357⟩,⟨⟨(R u6 Z650 6),Z4049,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1512,(R (R Z2567 u52 52) u58 58),Z3570⟩,⟨⟨Z880,Z4154,Z880,Z880⟩,Z1707,Z2788,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,Z928,Z1772,(R Z2829 u53 53)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3919,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1122 7),(R u48 Z2019 48),Z3198⟩,⟨⟨Z532,Z3996,Z532,Z532⟩,(R (R u27 Z1348 27) u59 59),Z2360,Z3424⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z4087,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R u32 Z1543 32),(R u113 Z2632 113),Z3619⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,Z993,(R (R Z1875 u5 5) u53 53),Z2855⟩,⟨⟨(R u1 Z383 1),Z3937,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R u57 Z2080 57),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z577,Z4014,Z577,Z577⟩,(R Z1454 u61 61),(R u48 (R u47 Z2387 47) 48),Z3488⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4117,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1590 32),(R u113 Z2727 113),Z3658⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3873,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,(R u6 Z1918 6),Z2900⟩,⟨⟨Z442,Z3958,Z442,Z442⟩,(R u57 Z1225 57),(R (R Z2166 u105 105) u122 122),Z3327⟩,⟨⟨Z619,Z4034,Z619,Z619⟩,Z1487,(R u121 (R u113 Z2525 113) 121),Z3524⟩,⟨⟨Z847,(R Z4135 u53 53),Z847,Z847⟩,(R u113 (R u65 Z1676 65) 113),Z2770,Z3712⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3898,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),(R u7 Z1965 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z474,Z3976,Z474,Z474⟩,(R (R Z1295 u28 28) u58 58),Z2253,Z3375⟩,⟨⟨(R u70 Z668 70),Z4054,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1517,(R u113 Z2573 113),Z3577⟩,⟨⟨Z889,(R Z4158 u53 53),Z889,Z889⟩,Z1724,Z2793,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3818,(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,(R Z1794 u100 100),Z2835⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3925,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1129 7),(R u48 Z2028 48),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4002,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1421,Z2365,Z3432⟩,⟨⟨(R u71 Z720 71),(R Z4103 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1547 27),Z2675,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1001,Z1883,Z2862⟩,⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1174 32),Z2117,Z3301⟩,⟨⟨Z583,(R Z4020 u100 100),Z583,Z583⟩,Z1468,(R u48 (R u47 Z2392 47) 48),Z3500⟩,⟨⟨Z792,Z4121,Z792,Z792⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2736,Z3665⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3877,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1056 u69 69),(R u70 Z1935 70),Z2907⟩,⟨⟨Z451,Z3962,Z451,Z451⟩,(R u57 (R u27 Z1232 27) 57),Z2170,Z3335⟩,⟨⟨(R Z628 u69 69),Z4039,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1492 32),(R u121 (R u113 Z2532 113) 121),Z3547⟩,⟨⟨Z858,Z4139,Z858,Z858⟩,Z1693,(R Z2777 u53 53),Z3719⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3903,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R u7 Z1977 7),Z3098⟩,⟨⟨(R u27 Z490 27),Z3980,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2271 u100 100) u112 112),Z3382⟩,⟨⟨(R u70 Z676 70),Z4059,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1529 u96 96),Z2586,Z3591⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,(R Z1742 u100 100),Z2800,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3825,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z963,Z1806,Z2839⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3929 u53 53),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),(R (R Z2062 u100 100) u112 112),Z3211⟩,⟨⟨Z562,(R Z4006 u53 53),Z562,Z562⟩,(R (R Z1426 u91 91) u96 96),(R Z2377 u112 112),Z3437⟩,⟨⟨(R Z735 u111 111),(R (R Z4108 u53 53) u100 100),(R Z735 u111 111),(R Z735 u111 111)⟩,(R u27 Z1553 27),Z2684,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1027 u5 5) u53 53),Z1890,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z424,Z3946,Z424,Z424⟩,Z1193,(R (R Z2141 u44 44) u58 58),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z601 u5 5),Z4025,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1479 u89 89) u125 125),(R u47 Z2398 47),Z3509⟩,⟨⟨(R u1 Z804 1),Z4126,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,(R u113 Z2745 113),Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3881,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1065 6),(R u70 Z1944 70),Z2911⟩,⟨⟨Z459,Z3968,Z459,Z459⟩,Z1274,(R (R Z2194 u44 44) u59 59),Z3351⟩,⟨⟨(R u6 Z638 6),Z4044,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1497 32),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3564⟩,⟨⟨Z868,Z4150,Z868,Z868⟩,Z1699,Z2782,Z3735⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3907,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1102 70),(R u71 Z1994 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z507,Z3984,Z507,Z507⟩,(R u27 Z1333 27),(R u47 Z2289 47),Z3388⟩,⟨⟨Z686,(R Z4078 u100 100),Z686,Z686⟩,Z1534,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3598⟩,⟨⟨Z905,Z4166,Z905,Z905⟩,Z1749,Z2806,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
