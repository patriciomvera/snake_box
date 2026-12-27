import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114718443) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 3424627) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 122609976533143)) (node (node (lf 253959) (lf 210015244501054) (lf 253959) (lf 253959)) (node (lf 101716705222793) (lf 16912449541) (lf 101716705222793) (lf 101716705222793)) (lf 111063963566275) (lf 53332555767837)) (node (node (lf 1677910035) (lf 3227925) (lf 1677910035) (lf 1677910035)) (node (lf 16040452267) (lf 15704662122) (lf 16040452267) (lf 16040452267)) (lf 114912455614601) (lf 12986944728738600517664)) (node (node (lf 981886983952629915) (lf 3227975) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 1786048) (lf 8120639513) (lf 8120639513)) (lf 16040714443) (lf 6913040457))) (node (node (node (lf 1597603) (lf 17248936145) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405471) (lf 66526963769429)) (node (node (lf 1187857) (lf 17249067201) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 1572999) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 123709890928845)) (node (node (lf 1253401) (lf 3391779) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 125354526933016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410282221763) (lf 123709622460577)) (node (node (lf 14832345243) (lf 3375445) (lf 14832345243) (lf 14832345243)) (node (lf 864792845361676440) (lf 138551887888456) (lf 864792845361676440) (lf 864792845361676440)) (lf 15101206733) (lf 61030076801067))) (node (node (node (lf 1122439) (lf 203416228479026) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 139269) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197744825) (lf 136903762043081)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 15704580202) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 53332690001951)) (node (node (lf 119307817394327) (lf 3359023) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782356) (lf 128654135607336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241787981) (lf 106993846205060452603936802)) (node (node (lf 4228112407) (lf 3375457) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844155546) (lf 136353804124246) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972254741) (lf 68726792478821))) (node (node (node (lf 237573) (lf 208915598770268) (lf 237573) (lf 237573)) (node (lf 1035920284480454790) (lf 14227767301) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9445602264933595480224) (lf 9150562459341049888920)) (node (node (lf 86321931657363) (lf 3178765) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 1573009) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3359035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825524759) (lf 139650057355316) (lf 3825524759) (lf 3825524759)) (lf 1695823) (lf 129757741613220)) (node (node (lf 53328528777241) (lf 3228009) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187765) (lf 126459138850916) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740) (lf 15906676941)))) (node (node (node (node (lf 286739) (lf 16040911055) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 1777753)) (node (node (lf 647215) (lf 17249067199) (lf 647215) (lf 647215)) (node (lf 828755251310133384) (lf 1187847) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042021443) (lf 68725718556701)) (node (node (lf 5838675991) (lf 3277079) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 16912621692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013001) (lf 123710025212113)) (node (node (lf 1946378261) (lf 3424585) (lf 1946378261) (lf 1946378261)) (node (lf 66524279021593) (lf 15705047146) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 6912811049))) (node (node (node (lf 172037) (lf 17248919729) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3539325) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866543) (lf 66526426865689)) (node (node (lf 663569) (lf 141304224751809) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 14228185172) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 139103322218653)) (node (node (lf 31338296188951) (lf 3195173) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 138548666662936) (lf 3557187603) (lf 3557187603)) (lf 129206509461699) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 3539285) (lf 12684861589) (lf 12684861589)) (node (lf 1116998273120665752) (lf 123159530176596) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5704933443) (lf 13355929156955920744490))) (node (node (node (lf 1122313) (lf 2089191) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 10200743941) (lf 3154452519) (lf 3154452519)) (lf 106115557171377) (lf 136904298930389)) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 16912539772) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 69825364418591)) (node (node (lf 119307817394325) (lf 3391797) (lf 119307817394325) (lf 119307817394325)) (node (lf 103916265447573) (lf 102266661453876) (lf 103916265447573) (lf 103916265447573)) (lf 7315628109) (lf 59930162520133)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (node (lf 103366643761306) (lf 15302606948) (lf 103366643761306) (lf 103366643761306)) (lf 12544182333624451366932) (lf 68726792429613))) (node (node (node (lf 9887797121271134814212) (lf 141304224653533) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 1785861) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 122610379350171)) (node (node (lf 117108525670547) (lf 3293453) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 14228267092) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 9371954918371161194702)) (node (node (lf 87421711769747) (lf 3178813) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228177943) (lf 117660227125306) (lf 4228177943) (lf 4228177943)) (lf 5302214727) (lf 6913024039)) (node (node (lf 106113677910169) (lf 3457387) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (lf 52232641470487) (lf 139104127590605)))) (node (node (node (node (lf 1204357) (lf 131407411994831) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 48934106603545)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 10201653272) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 123709890977997)) (node (node (lf 87421443301523) (lf 3490073) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 98966247473176) (lf 11879702701) (lf 11879702701)) (lf 972888033719779464) (lf 123710025179297)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (node (lf 136902151184565) (lf 116561655005256) (lf 136902151184565) (lf 136902151184565)) (lf 12396576851988690042896) (lf 8120770601))) (node (node (node (lf 1220741) (lf 140753462198448) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3441023) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287689374) (lf 66526426767385)) (node (node (lf 1712273) (lf 17249018081) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 1785991) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 8265136760400524181660)) (node (node (lf 84628054144109948558278664) (lf 3227943) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1482805) (lf 12886278184) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 1302559) (lf 3473751) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 136353669906516) (lf 34638576115755) (lf 34638576115755)) (lf 12470386349580669698066) (lf 130307900137643))) (node (node (node (lf 79791760605864921497911300) (lf 2039929) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912532515) (lf 12080021509) (lf 6912532515) (lf 6912532515)) (lf 141300197728433) (lf 136903762026649)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 10201735192) (lf 11879686309) (lf 11879686309)) (lf 127008023060679) (lf 140202833862875)) (node (node (lf 101715631349897) (lf 3522869) (lf 101715631349897) (lf 101715631349897)) (node (lf 103366442524820) (lf 117659824472116) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 7315693605)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504349) (lf 16913219708) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781) (lf 15906726093))) (node (node (node (lf 1417349) (lf 140754468831420) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 15301640197) (lf 97318121824421) (lf 97318121824421)) (lf 5033746499) (lf 999920078253801626)) (node (node (lf 117110136316053) (lf 3244303) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 1786001) (lf 7449600047) (lf 7449600047)) (lf 5436416069) (lf 9371954918370892693662)) (node (node (lf 120407060603027) (lf 3350935) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103722518) (lf 126456320278586) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 7449731143) (lf 61029808365607)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (node (lf 139100906021021) (lf 139653412798566) (lf 139100906021021) (lf 139100906021021)) (lf 12617996333166656897046) (lf 69826438324327)))) (node (node (node (node (lf 1335431) (lf 9372022478413690945710) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 66526426882121)) (node (node (lf 1433759) (lf 141304359002337) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 12080701492) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713432342723) (lf 139103053766869)) (node (node (lf 711652314142883974) (lf 3277083) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751766697) (lf 116558433779736) (lf 106114751766697) (lf 106114751766697)) (lf 1486230763086635074) (lf 123709890961617)) (node (node (lf 6241624093) (lf 3162451) (lf 6241624093) (lf 6241624093)) (node (lf 106115288604825) (lf 125357748158536) (lf 106115288604825) (lf 106115288604825)) (lf 14027448521) (lf 61030211084387))) (node (node (node (lf 73735) (lf 140753327751344) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 57349) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421857) (lf 119311441764505)) (node (node (lf 3422724115) (lf 9482770506747171569856) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 15301927012) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 9298167940976408625308)) (node (node (lf 84628054252200188107194376) (lf 3195179) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 33538930286613) (lf 14631108648) (lf 33538930286613) (lf 33538930286613)) (lf 5167996997) (lf 6913024067)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 11584834533905444192282) (lf 123159664394326) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 48933972369429) (lf 1071986469458493610))) (node (node (node (lf 7379454313395251101828) (lf 16711884985) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 1572869) (lf 127004935774371) (lf 127004935774371)) (lf 141300197630113) (lf 136903761928345)) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 12080783412) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3473719) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228325427) (lf 126455917625396) (lf 4228325427) (lf 4228325427)) (lf 14832738501) (lf 130307497435301)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (node (lf 68723570810925) (lf 128657893703776) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740) (lf 130307900350637))) (node (node (node (lf 918828892453732484) (lf 2089087) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 15704342533) (lf 101716168335497) (lf 101716168335497)) (lf 97322144410151951708749891) (lf 122060489179290)) (node (node (lf 7822230218758660702340) (lf 3358995) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819243183) (lf 15302008932) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 53332690051153)) (node (node (lf 120409073901723) (lf 3227973) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 139650460008506) (lf 3825639449) (lf 3825639449)) (lf 14966989007) (lf 131407143297191)) (node (node (lf 8264866511433774596240) (lf 3342703) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472877) (lf 138555109113976) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991) (lf 69826438291535))))) (node (node (node (node (node (lf 286725) (lf 16040943823) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 3473779) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 14967038103)) (node (node (lf 385031) (lf 1720444884026638398) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 16912523388) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 68725987057741)) (node (node (lf 47830433718291) (lf 3277077) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 16643981329) (lf 12819226791) (lf 12819226791)) (lf 119310502125705) (lf 12986944728738332016672)) (node (node (lf 981886983818403986) (lf 3342663) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638497305) (lf 15033958496) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 6913040425))) (node (node (node (lf 873787397950718084) (lf 17248936113) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3441021) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117051) (lf 53332287332377)) (node (node (lf 139273) (lf 141304358772929) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 13422362631) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 139103322218709)) (node (node (lf 18143619768341) (lf 3424547) (lf 18143619768341) (lf 18143619768341)) (node (lf 434227) (lf 126454038577176) (lf 434227) (lf 434227)) (lf 129206375243971) (lf 9445746397716005191888)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (node (lf 1116998273120764072) (lf 139651399532616) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 15101206729) (lf 13355938164705535475786))) (node (node (node (lf 1237127) (lf 2089209) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 1187845) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 119311441666201)) (node (node (lf 82814444134824463330082835) (lf 3227907) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 16643981319) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 69825498701903)) (node (node (lf 101715094462601) (lf 3178801) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363446580124630417428) (lf 136350717116456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315529805) (lf 1876069)) (node (node (lf 6375596055) (lf 3408225) (lf 6375596055) (lf 6375596055)) (node (lf 104466222637226) (lf 138552827412566) (lf 104466222637226) (lf 104466222637226)) (lf 51132995510293) (lf 68726792478797))) (node (node (node (lf 368645) (lf 208915598770236) (lf 368645) (lf 368645)) (node (lf 1035923583082487942) (lf 14228168788) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933327044768) (lf 9150593986187843141784)) (node (node (lf 99516071190675) (lf 3195149) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 13422362641) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 122610245099679)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 4228276263) (lf 12886425658) (lf 4228276263) (lf 4228276263)) (lf 5436465223) (lf 129757741613220)) (node (node (lf 10625473221738958618640) (lf 3359083) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115557187757) (lf 128658162139236) (lf 106115557187757) (lf 106115557187757)) (lf 1761367) (lf 15906676909)))) (node (node (node (node (lf 548883) (lf 16040911023) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 53332287348821)) (node (node (lf 9961593105864873607174) (lf 17114718431) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099802173576) (lf 1105937) (lf 828759099802173576) (lf 828759099802173576)) (lf 46734412161093) (lf 12839366271999003951132)) (node (node (lf 5838659603) (lf 3375385) (lf 5838659603) (lf 5838659603)) (node (lf 1450033) (lf 17046683665) (lf 1450033) (lf 1450033)) (lf 972891882211819716) (lf 141302345490653)) (node (node (lf 4093878299) (lf 3457353) (lf 4093878299) (lf 4093878299)) (node (lf 11511308765289616048152) (lf 16644571256) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1712209) (lf 8121000009))) (node (node (node (lf 303109) (lf 15906513073) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 3359103) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866527) (lf 66526963769417)) (node (node (lf 1187977) (lf 17249050849) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 14362001415) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 48930482233367) (lf 3227941) (lf 48930482233367) (lf 48930482233367)) (node (lf 483379) (lf 139648178307096) (lf 483379) (lf 483379)) (lf 129207314800843) (lf 9445746397715736690848)) (node (node (lf 14832345237) (lf 3359063) (lf 14832345237) (lf 14832345237)) (node (lf 1531963) (lf 125358553464916) (lf 1531963) (lf 1531963)) (lf 5704933395) (lf 13355938164155175485482))) (node (node (node (lf 40134926082057) (lf 2089175) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 10201636888) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171361) (lf 123709622493337)) (node (node (lf 84672462880915) (lf 3326211) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 17046683655) (lf 11611234469) (lf 11611234469)) (lf 127007083520195) (lf 12913153249393488019486)) (node (node (lf 101715094446217) (lf 3424565) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973625493) (lf 12886376500) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 59930162520101)) (node (node (lf 12819112095) (lf 3260771) (lf 12819112095) (lf 12819112095)) (node (lf 104466155389082) (lf 15436824678) (lf 104466155389082) (lf 104466155389082)) (lf 12544200348022960848916) (lf 13429720636300764741676))) (node (node (node (lf 1286289) (lf 141304224653501) (lf 1286289) (lf 1286289)) (node (lf 2751782949) (lf 1785989) (lf 2751782949) (lf 2751782949)) (lf 5033730115) (lf 121510733373595)) (node (node (lf 117110136283283) (lf 3326221) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468971) (lf 14362001425) (lf 7449468971) (lf 7449468971)) (lf 48933703852103) (lf 8265145767599913156766)) (node (node (lf 102815008792731) (lf 3195197) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103820838) (lf 14631256122) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6375989323) (lf 7449927751)) (node (node (lf 123705863954585) (lf 3539307) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399665309) (lf 128658296356966) (lf 103916399665309) (lf 103916399665309)) (lf 47834326425623) (lf 139104127590573)))) (node (node (node (node (lf 1335429) (lf 131407411994799) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 8523341883) (lf 53332287348809)) (node (node (lf 1302663) (lf 1153061708313116862) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 11274616839) (lf 58827026554915) (lf 58827026554915)) (lf 97926090784102505085681668) (lf 139103322218715)) (node (node (lf 118207768879251) (lf 3162395) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783081) (lf 102264782405656) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819656) (lf 141302345490641)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (node (lf 101716973658265) (lf 117661166649416) (lf 101716973658265) (lf 101716973658265)) (lf 114912858317001) (lf 1621351947657871400))) (node (node (node (lf 1351813) (lf 130857723101360) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3473791) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287591070) (lf 123709622509781)) (node (node (lf 1204243) (lf 17249018049) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 15033171975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 9298167940976811344028)) (node (node (lf 84628054252200188107210772) (lf 3424553) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33538661834789) (lf 109962437656616) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 6778806339)) (node (node (lf 2214846491) (lf 3490135) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051498) (lf 138552693194836) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1744981) (lf 131407411765419))) (node (node (node (lf 110512261243017) (lf 206716306915384) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912598055) (lf 12080685108) (lf 6912598055) (lf 6912598055)) (lf 141300197728417) (lf 136904298930377)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 11274616849) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 119307817394313) (lf 3359031) (lf 119307817394313) (lf 119307817394313)) (node (lf 101167217803412) (lf 14631206964) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 6778560549)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860085) (lf 17047437438) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701) (lf 15906726061))) (node (node (node (lf 1417373) (lf 140754468700348) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 15301910628) (lf 101716168335525) (lf 101716168335525)) (lf 5570617411) (lf 122060556427418)) (node (node (lf 117110136348821) (lf 3260687) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957943850287122169894) (lf 15033171985) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 44535120437257) (lf 9371950412022486253726)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149972701069334) (lf 128655343566906) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449862223) (lf 13208364209366475784230)) (node (node (lf 123708011454621) (lf 3211631) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 136355146301546) (lf 106115557138605) (lf 106115557138605)) (lf 12617969311018801217558) (lf 61030076833839)))) (node (node (node (node (lf 1597575) (lf 17248936173) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (lf 8523341855) (lf 48934106505241)) (node (node (lf 1695903) (lf 141304359002305) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 12482723847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 963853893275631750) (lf 3178785) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11879686313) (lf 117657945423896) (lf 11879686313) (lf 11879686313)) (lf 113813212455107) (lf 123709890961569)) (node (node (lf 10805813403) (lf 3227987) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184553) (lf 126457259802696) (lf 136902151184553) (lf 136902151184553)) (lf 15101206735) (lf 61030211084331))) (node (node (node (lf 188423) (lf 811091) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 1105925) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197744829) (lf 123709622509769)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 15435874311) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 1826911)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 123156577386536) (lf 31339638464533) (lf 31339638464533)) (lf 6241755211) (lf 6913024035)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559979) (lf 125358687682646) (lf 105016045559979) (lf 105016045559979)) (lf 51132995625029) (lf 129758144315562))) (node (node (node (lf 237585) (lf 140754200232120) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 1572997) (lf 127005338443943) (lf 127005338443943)) (lf 7121298999747529801888) (lf 9150593986187843240136)) (node (node (lf 46732801187861) (lf 3178761) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 12482723857) (lf 15906349229) (lf 15906349229)) (lf 8486466154191170060422) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3506487) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825623063) (lf 128654940913716) (lf 3825623063) (lf 3825623063)) (lf 15906480325) (lf 15839568068)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570810909) (lf 136354475212896) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315028) (lf 139104127639757))) (node (node (node (lf 253969) (lf 69826438225983) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 15704563818) (lf 101716705222821) (lf 101716705222821)) (lf 13356277955) (lf 1810525)) (node (node (lf 7822230220957683957892) (lf 3522835) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040468655) (lf 15435874321) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 53332690051105)) (node (node (lf 120409073868947) (lf 3342661) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 13423345736) (lf 8120639541) (lf 8120639541)) (lf 16040730831) (lf 15503777959)) (node (node (lf 8265006124671624773776) (lf 3482023) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472861) (lf 139654620758136) (lf 139101174472861) (lf 139101174472861)) (lf 14967054551) (lf 69826438291503))))) (node (node (node (node (node (lf 155655) (lf 16040943791) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 3506547) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697948) (lf 14430036119)) (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 828759099802173604) (lf 17046683653) (lf 828759099802173604) (lf 828759099802173604)) (lf 55530236715075) (lf 68725987057693)) (node (node (lf 2080579607) (lf 3211543) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 16644186232) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 12986944727638820388896)) (node (node (lf 1286173) (lf 3375433) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 15302393956) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 8121016393))) (node (node (node (lf 1089541) (lf 16040730801) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3473789) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 66526426865737)) (node (node (lf 270353) (lf 17249050873) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 13422878792) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 123709890928797)) (node (node (lf 31337759301653) (lf 3522851) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959857203) (lf 128653061865496) (lf 3959857203) (lf 3959857203)) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (node (lf 1116998273120764056) (lf 117661971955796) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 8265082710607389065360) (lf 13355938164705535475754))) (node (node (node (lf 1368199) (lf 2040039) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 1089553) (lf 2751782947) (lf 2751782947)) (lf 141300197744817) (lf 136903762043033)) (node (node (lf 10134659219) (lf 3260675) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 16644104312) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 69825498701855)) (node (node (lf 119307280507017) (lf 3309873) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464594523139899412) (lf 138549740404776) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755205) (lf 7315693667)) (node (node (lf 6375858207) (lf 3440993) (lf 6375858207) (lf 6375858207)) (node (lf 104466222637210) (lf 139652339056726) (lf 104466222637210) (lf 104466222637210)) (lf 12544200349672429731908) (lf 68726792478765))) (node (node (node (lf 368669) (lf 208915598639164) (lf 368669) (lf 368669)) (node (lf 1035923583015338118) (lf 14362001413) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602263833815416992) (lf 9150593986187708924056)) (node (node (lf 117108257235091) (lf 3244301) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 13422960712) (lf 7449485359) (lf 7449485359)) (lf 48933166964805) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 3440955) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228276247) (lf 109963645616186) (lf 4228276247) (lf 4228276247)) (lf 6376005711) (lf 1892455)) (node (node (lf 10625756950164884652048) (lf 3391851) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557187741) (lf 136354743648356) (lf 106115557187741) (lf 106115557187741)) (lf 52232775720983) (lf 16980484301)))) (node (node (node (node (lf 548899) (lf 17114718415) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3408249) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 48934106603593)) (node (node (lf 1302673) (lf 17114718399) (lf 1302673) (lf 1302673)) (node (lf 828759099802157192) (lf 1187975) (lf 828759099802157192) (lf 828759099802157192)) (lf 55530505183301) (lf 12839492374438441746460)) (node (node (lf 5838725143) (lf 3408153) (lf 5838725143) (lf 5838725143)) (node (lf 1369121227842879504) (lf 17046839422) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 7969930299079227113608) (lf 123710025179345)) (node (node (lf 6241361947) (lf 3162443) (lf 6241361947) (lf 6241361947)) (node (lf 106115288703145) (lf 16913006716) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412361) (lf 8120999977))) (node (node (node (lf 565253) (lf 17248690353) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 864796144299262110) (lf 53332287234073)) (node (node (lf 1319057) (lf 17249050817) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 14362402902) (lf 129205167055019) (lf 129205167055019)) (lf 7822338331541218279556) (lf 139103053717661)) (node (node (lf 48932092846103) (lf 3309861) (lf 48932092846103) (lf 48932092846103)) (node (lf 417827) (lf 98967321215016) (lf 417827) (lf 417827)) (lf 129207314768067) (lf 9445746396616225063072)) (node (node (lf 14832607389) (lf 3408215) (lf 14832607389) (lf 14832607389)) (node (lf 34638710399019) (lf 126458065109076) (lf 34638710399019) (lf 34638710399019)) (lf 5839151171) (lf 131407546245323))) (node (node (node (lf 79790579942186610048679940) (lf 1892567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 11274616837) (lf 6912548903) (lf 6912548903)) (lf 141300197728441) (lf 136903762026697)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 17046757502) (lf 12684992683) (lf 12684992683)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 119307280490633) (lf 3473717) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996881045) (lf 109963242962996) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 55531981545509)) (node (node (lf 14966595743) (lf 3309923) (lf 14966595743) (lf 14966595743)) (node (lf 1548349) (lf 15705260138) (lf 1548349) (lf 1548349)) (lf 12544200349672429617172) (lf 15906726117))) (node (node (node (lf 1417361) (lf 141304224522429) (lf 1417361) (lf 1417361)) (node (lf 3825541157) (lf 15033171973) (lf 3825541157) (lf 3825541157)) (lf 5570601027) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 3162383) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 14362484822) (lf 4228243495) (lf 4228243495)) (lf 5436416071) (lf 9371954918371161194654)) (node (node (lf 120407194837147) (lf 3277117) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973103820822) (lf 123157785346106) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7449731147) (lf 7449927719)) (node (node (lf 123708011454623) (lf 3178861) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021045) (lf 136354877866086) (lf 139100906021045) (lf 139100906021045)) (lf 52232641372183) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597573) (lf 140203773485263) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 3506553) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 66526963769431)) (node (node (lf 1433735) (lf 141304359002361) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 11275395112) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 123709890977949)) (node (node (lf 118208171548823) (lf 3195163) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702697) (lf 12886147096) (lf 11879702697) (lf 11879702697)) (lf 972891882211803272) (lf 123710025113761)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280873) (lf 14631370824) (lf 136901614280873) (lf 136901614280873)) (lf 14027448525) (lf 1621361843262521384))) (node (node (node (lf 1613957) (lf 1153052362329948336) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 3506559) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196232862) (lf 119311441764553)) (node (node (lf 1543675923) (lf 141303956119745) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064430763) (lf 15033491552) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 9298167940976811278492)) (node (node (lf 84628054252196339615170568) (lf 3457321) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538661834773) (lf 116559507521576) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 6778806307)) (node (node (lf 2214846487) (lf 3539287) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051482) (lf 139652204838996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 51133264076883) (lf 130857723322570))) (node (node (node (lf 6198790635083801870468) (lf 17249018073) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 12482723845) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115288670369) (lf 123709622395033)) (node (node (lf 29139004497941) (lf 3514795) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 11275477032) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 119309428072601) (lf 3408183) (lf 119309428072601) (lf 119309428072601)) (node (lf 103366241058964) (lf 123157382692916) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 59930162274341)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860077) (lf 125359358771296) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253) (lf 139104127639781))) (node (node (node (lf 1679517) (lf 139104060407996) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 15435874309) (lf 92919941079177) (lf 92919941079177)) (lf 6644359235) (lf 999920078253801626)) (node (node (lf 6641530511650192507012) (lf 3293455) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 15033573472) (lf 11879702699) (lf 11879702699)) (lf 5973286981) (lf 1843297)) (node (node (lf 102815008776339) (lf 3490115) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 14027448523) (lf 16040911047)) (node (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138589) (lf 138554169589866) (lf 106115557138589) (lf 106115557138589)) (lf 12617996333166656798742) (lf 69826438324303)))) (node (node (node (node (lf 1335443) (lf 16040960209) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (lf 11732696719070832476190) (lf 66526426882073)) (node (node (lf 1695919) (lf 141304358969537) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 12483354682) (lf 96218878664867) (lf 96218878664867)) (lf 125907571876035) (lf 139103053766861)) (node (node (lf 963857191877664902) (lf 3211553) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953460909) (lf 14630977560) (lf 12953460909) (lf 12953460909)) (lf 120410416455883) (lf 141302345474257)) (node (node (lf 10537361557) (lf 3277139) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184537) (lf 128656283091016) (lf 136902151184537) (lf 136902151184537)) (lf 123709085556937) (lf 59930565173291))) (node (node (node (lf 319495) (lf 811059) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 1089543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 136904298930391)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 53332690001999)) (node (node (lf 119307280507029) (lf 3260715) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661720085) (lf 125355600674856) (lf 33538661720085) (lf 33538661720085)) (lf 7315497035) (lf 7181459523)) (node (node (lf 4228112411) (lf 3277151) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 126458199326806) (lf 103916399583387) (lf 103916399583387)) (lf 51132995624981) (lf 130857655943338))) (node (node (node (lf 368657) (lf 2072701) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 13422362629) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545776) (lf 8265118743802991411352)) (node (node (lf 83417800140907063963435012) (lf 3211529) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 12483436602) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489772093574) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3522871) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228325415) (lf 136351522422836) (lf 4228325415) (lf 4228325415)) (lf 15906611405) (lf 15839568036)) (node (node (lf 1318945) (lf 3539303) (lf 1318945) (lf 1318945)) (node (lf 11658617006051033448476) (lf 138553498501216) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 118761551593620) (lf 139104127639725))) (node (node (node (lf 385041) (lf 210015244632158) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 16643981317) (lf 97318121808009) (lf 97318121808009)) (lf 13624713411) (lf 53332555767885)) (node (node (lf 7822230220957885309060) (lf 3178773) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11745452199) (lf 15436226662) (lf 11745452199) (lf 11745452199)) (lf 110514274869385) (lf 12986944728738600517712)) (node (node (lf 837756402579759250) (lf 3162439) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 14228652116) (lf 3825541145) (lf 3825541145)) (lf 13893198023) (lf 130857387475110)) (node (node (lf 8265006124671624741008) (lf 3359091) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905971885) (lf 139654889193596) (lf 139100905971885) (lf 139100905971885)) (lf 14564384919) (lf 13503516619794991923246))))) (node (node (node (node (node (lf 548871) (lf 17114718439) (lf 548871) (lf 548871)) (node (lf 6644080675) (lf 3539315) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401632412) (lf 999917878962077846)) (node (node (lf 647199) (lf 17249067231) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 17046741118) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734412128323) (lf 68725718556749)) (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 16912449553) (lf 16040583343) (lf 16040583343)) (lf 114912455598217) (lf 123710025212121)) (node (node (lf 2214830107) (lf 3408201) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119897) (lf 15436611686) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 8121016361))) (node (node (node (lf 73733) (lf 17248919761) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3506557) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 48933972287513)) (node (node (lf 401425) (lf 141304224751841) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 139103322218701)) (node (node (lf 48929945346069) (lf 3178789) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557187619) (lf 136349643374616) (lf 3557187619) (lf 3557187619)) (lf 120410416439491) (lf 9445746397716005191840)) (node (node (lf 14832378013) (lf 3490133) (lf 14832378013) (lf 14832378013)) (node (lf 1116994424494424216) (lf 14631469140) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 5839167571) (lf 13355938164705535279146))) (node (node (node (lf 1630343) (lf 2040023) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 1187973) (lf 56627600613411) (lf 56627600613411)) (lf 141300197744801) (lf 123709622493385)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 16912449543) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 69825364418639)) (node (node (lf 101715631349909) (lf 3375413) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608667668) (lf 139649252048936) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497029) (lf 6778806309)) (node (node (lf 10805829787) (lf 3490145) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844155546) (lf 15034171488) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200349672429731860) (lf 68726792429645))) (node (node (node (lf 630813) (lf 1711436585126035516) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 122610379350219)) (node (node (lf 99516339626131) (lf 3260685) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 14227767313) (lf 3154468903) (lf 3154468903)) (lf 4899528773) (lf 140202699612319)) (node (node (lf 1270031589472165906) (lf 3522875) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 3422871575) (lf 116560715481146) (lf 3422871575) (lf 3422871575)) (lf 7449747535) (lf 6913024071)) (node (node (lf 106113677910173) (lf 3441003) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472891) (lf 138553766936676) (lf 139101174472891) (lf 139101174472891)) (lf 52232641470535) (lf 16980484269)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3424633) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 66526426882133)) (node (node (lf 1433745) (lf 17114587327) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 10200743943) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 123709890978005)) (node (node (lf 84023517438318590189256710) (lf 3424537) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 92369177608216) (lf 106114751783085) (lf 106114751783085)) (lf 936859236700815496) (lf 141302345490649)) (node (node (lf 2214830101) (lf 3195211) (lf 2214830101) (lf 2214830101)) (node (lf 106115288703129) (lf 17047224446) (lf 106115288703129) (lf 106115288703129)) (lf 53331750395977) (lf 6778593321))) (node (node (node (lf 1122437) (lf 140753462198480) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3408255) (lf 125905692565667) (lf 125905692565667)) (lf 1144019871287689390) (lf 66526963769369)) (node (node (lf 1450129) (lf 141304224555201) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 1785863) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 9298167940976811344076)) (node (node (lf 31338296188949) (lf 3211559) (lf 31338296188949) (lf 31338296188949)) (node (lf 417811) (lf 102265856147496) (lf 417811) (lf 417811)) (lf 981897982156300482) (lf 6913040483)) (node (node (lf 8117414157133615939732) (lf 3424599) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064487979) (lf 128657088397396) (lf 33539064487979) (lf 33539064487979)) (lf 5839151123) (lf 131407546245291))) (node (node (node (lf 79791760533807327459983364) (lf 139654621610198) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 11275378728) (lf 3154436131) (lf 3154436131)) (lf 106115557105825) (lf 119311307448473)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 10200743953) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 119309428007061) (lf 3506485) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366442524836) (lf 116560312827956) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 7315693637)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504365) (lf 16644784248) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 16980484331))) (node (node (node (lf 1679505) (lf 140754468831452) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 15033475168) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644342851) (lf 122060556427466)) (node (node (lf 117108525703317) (lf 3211535) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 1785873) (lf 7449468967) (lf 7449468967)) (lf 5973286983) (lf 9371954918371161129118)) (node (node (lf 102814874558611) (lf 3162431) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396146674166186006) (lf 125356808634426) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 6375989319) (lf 61029808365639)) (node (node (lf 106113677893785) (lf 3309933) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021037) (lf 138553901154406) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656897094) (lf 1957999)))) (node (node (node (node (lf 1204359) (lf 140203773485231) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 53332287348761)) (node (node (lf 1695879) (lf 17249067261) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 12080021511) (lf 58827831861283) (lf 58827831861283)) (lf 97926681115943859833552900) (lf 121510733455565)) (node (node (lf 118208171532435) (lf 3244315) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953460911) (lf 109961363914776) (lf 12953460911) (lf 12953460911)) (lf 1663051) (lf 141302345490593)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 123709085573321) (lf 1925227))) (node (node (node (lf 1105927) (lf 140753461969072) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 3539327) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421881) (lf 136903762043093)) (node (node (lf 1812111379) (lf 17248821441) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 15301640199) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47833655337027) (lf 9298154428528259072156)) (node (node (lf 84628054252200188107210760) (lf 3162411) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538930286629) (lf 117659019165736) (lf 33538930286629) (lf 33538930286629)) (lf 1679437) (lf 7181492323)) (node (node (lf 4228128799) (lf 3178845) (lf 4228128799) (lf 4228128799)) (node (lf 11584825526706189451290) (lf 14631485526) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 48933972369477) (lf 130857723322538))) (node (node (node (lf 7379382255801213173892) (lf 17249018041) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 12483338298) (lf 96218610196643) (lf 96218610196643)) (lf 141300197695665) (lf 136904298930329)) (node (node (lf 46731190542357) (lf 3547567) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 12080021521) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3424567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 125356405981236) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 13134568224772871192612)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860061) (lf 126458870415456) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315076) (lf 130307900350669))) (node (node (node (lf 1679533) (lf 1153060608667254972) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 15436128358) (lf 101716705222823) (lf 101716705222823)) (lf 5570650179) (lf 120960977551514)) (node (node (lf 7822122132367603810436) (lf 3326223) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702695) (lf 15301640209) (lf 11879702695) (lf 11879702695)) (lf 99135164195684672269221896) (lf 53332690051161)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825639465) (lf 138550948364346) (lf 3825639465) (lf 3825639465)) (lf 14027448519) (lf 16040911015)) (node (node (lf 7084274890716363292816) (lf 3309935) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472885) (lf 139653681234026) (lf 139101174472885) (lf 139101174472885)) (lf 12617996332616565440534) (lf 69826438324271)))) (node (node (node (node (lf 1597587) (lf 16040960177) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3391869) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405487) (lf 53332287332425)) (node (node (lf 927837191354318982) (lf 17249067233) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 1572871) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 139103053766813)) (node (node (lf 963857191810515078) (lf 3277089) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953460905) (lf 123155503644696) (lf 12953460905) (lf 12953460905)) (lf 129206509478091) (lf 123709890896033)) (node (node (lf 12684861595) (lf 3342675) (lf 12684861595) (lf 12684861595)) (node (lf 136901614182553) (lf 136352864600136) (lf 136901614182553) (lf 136901614182553)) (lf 14027432137) (lf 59930564976683))) (node (node (node (lf 581639) (lf 679987) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 1106053) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691389089) (lf 123709622509721)) (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 15704342535) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 69825498701911)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782372) (lf 126455112319016) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448837) (lf 7181459491)) (node (node (lf 6375596059) (lf 3318163) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 128657222615126) (lf 105015911211163) (lf 105015911211163)) (lf 51133264076821) (lf 1941613))) (node (node (node (lf 630801) (lf 68726792364093) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 13422862408) (lf 783718705347707014) (lf 783718705347707014)) (lf 9445602264933595545760) (lf 9150593986187843240088)) (node (node (lf 83418980732527781374738436) (lf 3227913) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 1572881) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3309881) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228325399) (lf 138550545711156) (lf 4228325399) (lf 4228325399)) (lf 8707854109071898132676) (lf 15369535652)) (node (node (lf 53328528793625) (lf 3178857) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658900734477227884572) (lf 139653010145376) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 120960574849172) (lf 16980484325))) (node (node (node (lf 647185) (lf 210015244632126) (lf 647185) (lf 647185)) (node (lf 101716168319113) (lf 16644087928) (lf 101716168319113) (lf 101716168319113)) (lf 13624729795) (lf 68725987057749)) (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 15704342545) (lf 12819226795) (lf 12819226795)) (lf 119311039013063) (lf 106389051217826615441096736)) (node (node (lf 981871590655615122) (lf 3211591) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 14362869846) (lf 8120639529) (lf 8120639529)) (lf 14966972619) (lf 8121016421)) (node (node (lf 8265006124671490523280) (lf 3391859) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971869) (lf 14967038151) (lf 16040943847))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3418f845a918f022c46688f68d9723cc46389bd0d95350e08481649a830f4c1da4d3f934628844e149d5948600b40158029004a173433d867f150221cc43783cd07ee0fec1fc87bf14a201e41a387e90b922534538883b11a627543ab4d3d907e172269dc3230685330e0848cc29a730fb443a4d1782f60f2a661ca6502ca29f4314862f0c6229845368a5d14b2345c4268a750b46290c01287870efe2934538831f0952330c3af883903e608d469bc7e100f134d646c8a2b1a6721f43f788369a630fdc4394d2f8f9a20ca696c7f910f924ce50889329a573064432412b821204aa694c7df1a4f12a43ad4d258fca20e2691c7e1107134863f28d1e983330644a54d1d9832269268cccf914c1344e35f8880999b1dfc6664c478606027a607c8d1138904b66238a2a825729940958029004e2964096835f108e29f46078d1c9a0f244446a8a1510a5328e36187030acf159c43e4c0f881a058c52180250c1218a43178631109629845368a5d150a104c52a83c507ca0f8c689436794422522096c12b0052009c68c812d06c20d9c6838cdd0486211c53e862f0c6229b452e884d14ea09345268ca319a2303a651c7ef0b460c7c41b4c0f928e0c7c015802906861dfc5288cb514e104b6095812d1945274651089d0825b346407f812d108e29f4314862f0c6229845368a5d19ba18246074d1f8fce01e2607c84714fa290c51d8025109a29d4607888110fe1aec3f787f10c0e29e426684c90b461c8c39586a10d4a1a3c0f6852f00f2027c15087bc981f28c4468895706d60c8c6078a509a3304ac68c8ca29a3b214c09c8d1b942a342e4e489109947342c1c08ca29a33211c53e8d178c5e22dc5364c8f991e21fa607c77f0f0e29c46078a4c9a2b1fc43b94d1380f234463508d0f894a175a686c8d1141d244e50c89129a031aec6804d0b8052009c683cd07027134260ec84328ae722042b9887e9a0f244446a8a1510a6328a48aca1b122904ae084812a9a0b1afc682451b8a361202682c853195e2202681c5ef0ae221f2680c8d91456220267fc31f08c533f61378a4c99f70fb41e24cf9805a00a46784cf7901a166c41a4cf5846e1d72679c4ab00f133c62d385c899df234c49a4ced9082251c51689fc99d71b7c295867899d3127c2eb4ce78fd601e2095ca65108e04aa672c67f0b9933366558a7082cb211c532412b82ca2994094812b14fa29642068163005600a41b2884b150a104c52a8c251999338e355886e99c3283466fca21143d33764258a8499b732b44a3416594ca05946514ccf985e251a650c423184905965328ca1025604a40dd8164994f168c395416580c20004426884b14ea2a14653832b02ca245446088ef1473290451c885314162364515888110fe15cc6674ca786d6329c4a94cd9863e1192650c1091941335e3478672999f1fec04548d791ae2542650ca65194204ac0948367199e328a66ac39b19a70c7c1454ccf949a21346678a7499a32364515887e999f090c01580290efe29c452c831f196a33365288ccb868633264a488cf198f28344294cc587f201e2661ca431476009431d85a3116e20dc395872d10721b5436c87e10fc6027c03c8307035a1182660c8d5134d32fe1a18cbd934e32ee4e4894e997328844d14cb798aa253265ac38d196708dc1424cb190fe32be5058cad945a28aa655c237069d32860848ca0995328ac653c8d9194b282c4294931941224c2650ca651942328e4238a7c99431e1c4268a74993f0ecc64ec8d912c1326e1928c99805600a41a14c9789521452649c08b192623ba64ac7d510e1324e460891502cd32464d78c8f942228c24c0ca09130131a66348948991b0fdc232493d93ea24f2645c32507a60cfa644c55900f1321e1f9807898df153c6374c8588d614e428c84951907263450c897699031d7c3ae855b0fc601e263fc75f0eba156c2564c7d855e1ef263dc809013d31e63ff87bc98eb213463a847f0afa135c04f85310b3e0be42a8883298ef1cc43e087a293c7287451689e298eb1604183809e98e705cc0bd817918e6008c15182a900f2147404f4c7382e605e4290852700f20a7c04f4c718cde31be2a8886e98db0a7c1e34c6b8b8a12d4241848098d328845064c67821a042c63249db93f6276a632c25104a6307e60f800e98c70efc33c4c61819a171a62fc16b07893176241875a98b70f1462cc1d90ce5315e0bd867298ab234c4ea4c5382120db2628c24d06d5313e2f885c7189b311c4d54c4b8aba1ed2624c8cf12920d02623c8d9134130ce00782211865311634e8078988710a41e54c4187e21f7261fc7b70f7a0b6c2a88078987b23bc61dc0691182238a61cc8bb001d30de29687ba986b003c619c069117628644704c31941630be5168952985730ac4764c2d859e0f0a615ca1913251f763ee87db00f130a62958c278dca19ba612c3e10789308e209887e9843149c2404c1f811622fc50d88ee983b23bc0454c1b90c230664688a22982f11f43da4c1589522e5a609c0f10bb930466008852981f12a4606c2370ebd301e6028c0706fe08dc5984c0b8c1230042eb84a9181330245dc862b1725302630a8619172d301e1ba834f180b0dec5a54c03977618545ea4c019802300c5d286151751300e310860f177130065d88bc10c162f6a5ffc031018e06740be808d00f1) (ReplayFast.packedGroup 6 0xe745704ccb999637d2627cc4f15b2169c30880d91bea2684706c8d91356381a627c39115c123564218b048bef03fc5748aed0b4e1aec33d80ad0156384456c85f7160a183c2f88e0d1356033406c88d915a2282c6eb81608bef2ba433d86bb1c222b6407f8aed0b4e17dc568861101b2313a2fbcad901fe2ba457685a7016202b4055808d151a047c19180c502c20dd41cf8ad51c2a256c46a89b30be217dc30684b51c0938561b7824d1bc5384605680ab011a2a347088e15160a04741cb81609c2b03fc57685a7016202b4055808d151a183c2f889ab11b226842e28483023a05841c98e149c2f1e4456a4e1595aa1e44709c51515c938460468a8d1c1f031408f4e0d8b4e313a705ccc31415382606680d906a22b62703c1090be138162898ae49bfb37f41a04e038fde20ca700c6d10e5137fe2d385c4999f333c1b64dfd9986251a6fdc7ef10f937e61a38df7879a21d26fac5a70b8d37ce0ef87029be31dfc57e4def8d2621ca6f6c5310cf137ae44b88709bd3225c4374de799920d1a6f2c0af01561e341468ad49bc7211457e4de18d7e21f2320c64115c1377e195826b06d519063208b051bbe0e6c1c88ad5043e2b626efc641160a085c6ec8ad5043e2b6409588b31bbb02bc056808f011a118c42184349bb302bc055828c8c83182432088cf141a37626edc40d082611841f38adc9bb3085c05780ab0f1a2b541468dd786ea214a6dac5ad187119066da8ad50c821e345824dd5915621da6e9c5a90b5630d2320cdb515aa087c56c8a1f13fe268c10b87530c81374609b8dc992a628b448546418f1e2b94326864115d22bb42d38b010e6218242e480cd06aa0f346e48add07da2c246e7c7c110c537365448a430142034406b8c349b9702c405788a51071372619588409b6b085c05780ab1b6a2c141468dc787362b826e2c36b191e255a6dacdb515fa085c05780ab050e090c14683750c12214c50588d912a636cc570839915a2370e084884d15d936ce1ba836f064636ca274c5f309d204d245fca1b117d30f661e808a9b8304241b74dbf86460db26dac9a31b6936f63d587a50a7a14626ddc395051936e634c8af09b6f03541a04db5842e182405780ab0efe1e043a9828d160a2b941ca864d0c82196456c8ae915da2b44678c0d919e136ce56c838d15c136c63498af09b5f1b8457848e191c201a26d6c6bb0e5136ae3c58ae49b53364c4324c1b9836283a6d3c5a71b4b03642e34da3870e214a6d0c4b50906143a61cc8bd1871367e20683cd08c136763668af09b3712f42f74d9986ea0f342328ae09b2b365450a4d97944e365666085c69b27288c6c8c8d11b1f283c4294d8d81b20d026c5c08b0ffa23d44df89f6931b28644c6440588fa15342584403880a01cc2014ce3915a362466287e519c5362643988710d5a34826c3c72f0e622fb43ff8bf29b0b219450e88d91456308a691c5a11a4533161fd8cc49b07155c2a9875a9afb35f46c0c6a70fd221ba6becce71af935fe0f986a90e4d35f643788710d5233126bdc55d00f21aa43f64d798ab212b26bbcbd50c7a2eea6bacd75172e18f45c94d758c82194c5dc4d738ab212c26b8c80b106d35a64038afc9acb35943f487eb1ad135be019803514be1e3c6b6c75f14e535ae6b287e70fca35a662280791acf0fec4394d6590de21c41fc8c449ac72f1431b8bb49ac3357c5cd878f167d357e3c08783166535760e481d508c1311634f8c449ab716042ba88369ab320342cc88369aaf0e640fa815e9aab19543954c7b901631ea68fc1a70aba347a6a9c31f08b935463078cf89a9f0c141454d4d86260a2a6a5c8391a930bec4174d4784ae0a224c5c9fb131535163df875a9a87104c6894cdd99722832520c2d700f1059653e816514820dd40308a49108e2114421885b14ca29d454286090ca2196432b8cdd14c2297453689a10b4e12f435f8d1991b226ac2f74d078cfe220467ec86119cb32b450e416594fa29040b28a5100c229240158029108e299467283230686253c46a89a719ba216a672c39d14b1337630486511a3129065208a7c99b323645158d12999b1afc6898a39992217ba4eaca11135d05960b2806114920e5c52c8a411472216c42288430ca2196432b8a75150a298452e8a6d097a169c4ea86bf199731342f74cc3945a26aa520c8b314b128e630489bd872e216a030c10900c125ae50d896a80c301846a18a7d070e330c49ac02b0052234e1918cca8acf08dc185c7cd0eb9018e2b2856680c3330c6a18a7d14a2018c52c838114ca290c0148027004a21344258a75150a1e1c6838a4d02720e340ee806115020fdc438887308ca0d442ae8319035601e2030c1dd1986350c53e83810f0e293452c810500c229044298a0b141a284c46c88cf11a628ac50f89350616220451c88ed117a23dc48d83cd03ca1bec4324961871a33fa47bc38d19b10c2e0158027081a0da42098a5507c2118422f830b071a33f2031ca6514b2018c4568a8080c7018c66e48c1805a00a4672412b87c20d3a031c0270052350c53e83811986214c50a88d5122204e452c810514a204ac4268a7500c6104c3c38a55149a0f841c68ccc80c7214c50688cf143e282c46c8a2b12c229640318061000621fc4408a390ff61fc447688ef117a230445b8969127229b414d86fb10ca0f7419583b8919b)) (q (ReplayFast.packedGroup 6 0x2e4a741c78117213a06397873117d539fe0cf86769cfb28644764e7b88fa14c2710cbcf0c9a2e5270ec03103523482709c8411c3a17ba6d0c031006a177a627c8491619269657e89af161218045828af91c662bc433d8c4f15ea1a3c57485a70c1e1e2c5728e5110c2288c50889a5141e171442984830702384c32a8ad0989f26bc3008b0515fa2be471985e300d601bc33d86f50c2a1ae45848b05015a02ac0468a8d0f162b94728886114462844507885306ea0e04568864f111d26be3008b0515f238cc2f18af1016202ac33d86930d322bd46008ae90b4e313c57e878b15ca21247108b0d0fde1afc43e8a31142226944d78da09c1f12d47074c4f8c02313c5824e75864a0cfa707c0ff0be5223e0af8e0f02c118064218601114a2114447460195e239d43478af51c6619ec5848843161a18044598ae09cf31f044304e7790862c3273ac845031e02c4056806b00de1ae4458872b0ca62b9457e878115f202c4057808f012220e441b87cd108620624d5ca2d135617ca697c0b1015e1ffc6974e738c9a325a738cd1d0b89398e50889a493a728444e946018d7e1802719caed1c663672487ca11121d262650889889c672bb47318e329cdf2bd43478ae89ccf1e2c57c4e3390962c34584818f016202b4035806f0cf6399c719884d15fa375c4298e5d0c121cac35c4dd7816202bc0568a0d141e28845088a1f1462218443287bf079a20d43f7887f081a375a719ce67031e02c4056806b00de38cc1c086b915a218fc3954e6d816202bc735c7bf1071399e426806b00de399c35c8e69916e2b82733ce5d15f9399645e836c9cc72bb4425884d15c222b4447495d92e62572730ce3d15c9397e00f80c91bd939763bf878515f22b9431a8e4a9cb703642e64e598732116a726ca211c99395e05880ab151a024428985150936137a72accaf10f9223e05880af011e0244710888f107138363f78e0c9bb702bc0568dda9ca705645684e51816202bc3df87c110661ffc5804e4b8f0a392a727c7ef10fd393650f88609c97325c5724e49846e2b6264bc0b10156325a723c16115a1391666e85c49b9714bc3dd4cbb8fbe372a4d3c9a719760d02721ce1f06d9323605780ad07223232720cc2f1341319e1b68c6706d523c6478808a9ad320dc3c28d689c7f13b437e4e3d8f0a2bf24e3c9c9138d38ee00f817b1bd9278e4f187a49c73128c3ad4e2d8f7e20ca46cc7bf0eb9235656880f1071e0582448c3d310c9063e46c8887031d17de3c28ae4831f19ec2fb8aed11b2063c4488ae0919f330c4e04891816202bc4678891106d233e58480af015a118c23083cd10ca233c46a4e25849a0dba467c375143e233c5068af110a61b4430a8af4831f17dc0c78091011a1a6435186ea9b5f1a3c57848d98bee063c048808d0de21a3c37945f78bee36bc7128b09161a1aec33d8601816202bc71645f79b3a36bc048808d0e161bbc3348af51c4a2c340c786bb10a222e47198601088211342fb88530c1218bc3158ad115ca0e6471b8ad48bef282c46c8a2b1102104c2fb4e37816202ac3c6851509522be2300c18f1c6636bc7128b09161a1aec33d8e3710a618bc3158ad10c022b9271bc0af015a282c50688d9119e28ac50f888110ca103471ac3cd08b538ce05680ab06ea0dec1c08ad915a218e4718c0f102c138be67288649c5b20e441b87bf0fde2184715cce510f9384e05880ab0f16384a714c70110ca389e66f89c29c4b063c048808d0d321a8c3774601831e18d405880ad0156057c0b086010baa14326ebc46115c12766191833e8e0f03ac1aa46d7874603c41d4418f80de01ac0c787070dae1b8435847078e0e063c57486bb13b22bd46eb87cf016202bc41c88ad15c1388e11b828c9baf2c045868dd710fa1fbc710c0b1015e20dc43488329c1b02c405788a5106d375e3cb8a2b11b2282c6ce86211c1a2be43c5877f15ca2bf42688dd69c1b02c40578091011e1f7c419884d1031375e05880ab10a60e04289864315a136764238b0498d703641a149d99b3a063a4d1c36b11a328c445eca1112ad22ee50889d8911f1f3c40c4707831e01bc03586b90d9a1ada0c7c091011a063c38386f08bef0f1456e418f95d22bb42d386bb0cf602440468a8d148e1c1c57a86eb0bee182c33386691086221c4478b050cb6197c70688bb1416283463588d9119e26ac4d185f11bea03fc066818f0196080401148bb815e02b46eb846315c1063e19881210c16169c5448a431416283450788d9119e23444d589a3138a17c42f785c51bea02d4234800f117622f447e80dd031e1c02706ce0d160931ae2d38a0b141a236446789ab134631ac2f74e0d95b20dec30586bb0cf638344294e1f936627244ad4e1d935a28844ff4e1b8b4e12f424785ef189a1712706c60b0b4e02c40558a0b141a236446789ab134636862f78da10b891c1e38385f69c13381c5684e058702214a627c77f15f117de5748aed189e2c1430785f70b4e1aec33d8ae11c0a2b441c088531c1a282a702c60f0b4e02c405680ab02be05641cc80cd15aa37d44d088d9135617bc25a87911c09303e6078a0e989f2ba405585f7015a313c0af8ad115da18442d386bb0cf6024404688430de21bcc703869313562c2446c89a1143a37d47048e19879a219270ac3e10869313e5768ae90d7619ec6278ad11c23) (ReplayFast.packedGroup 6 0x2ec42268b910f161e145d58bad114222dc5da8ba90c563c6c471c37506f63c12226c8b317622ba453188e307ca113422983e31d6201e44ef88ec98e728444a549df976222dc2cf8ec11066288c2ad8a11141e214c3048f31180123b65748a63175a1dfc2cf8bab1a6e20ca471c8a1176a22cc5d888e3116e2ea44bc8aa915d2298c4768399071a2c645a7862f18e6368a476c3c3078a116c4ef88ed0336096c12c88331e563c8a78dc85318e7283c5088a3110fa1afc4268ba491df08d43ae48e391422ed44598bb112f22aa45738a61154e2ba453188ad116e2ecc5d48f3b06ea0e641c68b19169e18bc1918853141a283c5108a11143e25245188f1d10fe21f478b84190d86022c5d388ef1436238c78d8f1f0f7e21941ec80690f862ebc1e187b518e60f1279dcbad0efe2eac75c8b4f06f6116c5d4897915522ba45318f45175e1cdc7a388330b3e3cea7a3cae914c61efc69b81ef03362c641e3862f051e214c3d28a0d13cb28844f24f3b88b620cc7a382351e7601e27a3c28d0a0e1d8a7a2c7cd07861ed441982ad054e15d42cf809f03ce01e24bcc31f12f13d0e0cd845e9e831afc780497992f21fbc5748a631e820f941f1855700f13d064bc87ef15d2298c22e846107362ec47a08b910f162eac2ab8831106e34dc0f981a7033616942ba8677174d3d063f789791e7f11741cc8ae91d8a317a79ec2431de93b663f78bad0fe21dfc4188baf0f9a2eaa4bcc7ef15d2298c18f88a1116622dc5da8bb1175225e41e683e107ca113422983e3169e3ac403c83231e7a2e443c5862b1756214c69b8a0d106628842a989491db13cf65d887ef15d2298c760859f144620cc5088f2b0ab6283c5d788530fe218246008bad1e631344285497991422ed44568bb311662ec445b8ba9063e1fbc5738a61154e2ba44bc84e10f1618ac5d58f3106ea0e344298b4f141a283c5058323144228445168a1f1462254c78b8f191db63cf45d74edb9e3a1fd404588ef1436238c76d8f1a9e7b1f343da88330aea152c2d24f3191662ec44bc878b175622dc5d4862b0f0a22845da88ad17660c7c5738a61154e116c75c81dd169e0c8c1bd8853141a283c5058a21142228b450f89c51462254c78e8f1719463c6404588ef11ea286c4df88e313ee3c6c3fe8edb8f8a1f0c0344979972222dc5d488ad176622cc5d888a1176a0c7c3f78aa915d225e45d787f10fee1fd45d6879311da20cc4ef8eef04b63c8c1e149df8516014c76d48ed863e1664798479384ce2b9c5308aa706ea0e641c68b19169e18bc4298a0d141e28845088a1f14623c5c04588ef11da286c50c88e313be3c6c3e087929e63116c798825b0efa14041454979863e1fbc5548ae914c625e47958ba702e60f1279dc1ef1db53ce625387629e6f1f5c3da8f358a9a1d6a772cee514193cce0d083c49e63027c0e383c49e5f074c1e24f2d8b421ca268fc8711a3e21ca795c7d10fa601e2794c7dd10e13c9e15383c29e4b065c4324e7d9cfa022a791c2cf05653b8e1918aa915d2298c22e8463079a07d419f8b1900ae085c0848ee305053c860ee87049e3f1a0c42f8069058a0cfa78ec68507b6219278dc86310c20f6c1ec868300d13c6617882ef06d53c5e20d8f158d8a220206ac0d507b60d0276cced90ec53c4e0cb83409e2320fc1b746cb8d96022a787c66f174d3c3610883c29e1721345d648e980d226fc4744f098cde154441c4f078e4220e22abc8310aae20da782ceb9169d3c0e0e684629e030c8c084837906de387c2fa4eff81fe0dba77ec68310c13b8635f86c7011623cc47689f51432247c46d8051026a04dc06a81e49cd72ba45318e6a9d9f07cc23048bf917e003a62fcee108c125e63db82a710660ab42cf859900f2317c04f42e3941225e2170c2e305c20daa764c0531d923b3a77dc3e710e13be632c885a9d9319540fa81611d92117a77ac7ef10f63bd277bc0c7033a03ea77ac5f5096a1df2779c211047d3bc602981569ddf084c1e14eed80a619640af4eeb82122c62774c24305093b9e6488e069dcb288450f88629d9303147644ee384860dba22cc64300a605740af80cd08b20d0c10b828c9cd70f341f383e507c62ecc03c859f1cd6218a770ced307893b7e3f8887c985730ac0454edd855e0f0a76dc3c51da6116a76cc217067d3b5e24e875a9dab168c0f98ebc9da7071c0cd81f89da307b40bc81da9d9f014c0fa865502bd3b365d88ba50c12300430e8b1900a6355a765c3cd10c53b261f083e501f53b1e3c28b909d8b22dc761c5a3106d3b065748a6308c6116c45683cd07ca0f8c5d9886300f21efc2cf88329d7f1f443da4ebd9a6e20e275dca3110f93ae61f08caa9d6f05bc1e24eb5894e1d6a759c3cb0786067c61f4eb186ea0dec5a783e108b534de3f18d3692fb28644be4eaf8656104c1da4ead8d3221cc218c6730cde0b6c0cf8c6f00f110be2188099085d3aae51189c50d0a21940c887009d53106c36488809d4f042430d85f29d4b135c2bb858510653a8e18082b29d431ab435580789d3f1a9c35480789d3b182c6ff4c7f98fe3a6e01a875e9d33155c2d249ff93fe2102272c4e509c61bf274bc22b0eb93a566b08be11d272e643c48b3c988f01146234e91862a203c41b4e8f806200d42ee4e8d9562027a745c2d308013a2631b85da9d0f2b1404f4e858f02))) (q (q (ReplayFast.packedGroup 6 0x136202cc04100b1169605885a481eb00c407a40f9806203e207bc03101ed03ee01880fa864302bc19041f7815a07da0fec0ad03f90156020805483ff02b40ff40578082015a0fcc0ad03f104660218118823b010c08e411b8086046a131c04504c5097e022825e823f010c08f44ad806a12b207ec03101f90906019824083f702b40fd4261808a0982132c04504c912c601a84b0895f00d425744b3806a12ca11fc033047d08f6019823c847700cc11d4953815a3b4a476c0311ded238e2a68e7a880b00d4202488f845208cc15947938c3a381a28dc1ad0d72111e03b840a84ff09fc5748a63088e110428d8ec11765146e223827f08820c7c2118bb515522ba420f8421013e10343c9884d18f6146c5d2479384fe108c5da8ee51762111c1c68b4f06460e6458c843f08820dd45548ae9083e108404f840d175a1e4c5d4859b1db2323c770479392a618bc6544447863e2ba45318447176611664568d1e888f0c7c13f8423176a2aa4574841f0842027c2068459175a213463d8ba5088e146e41888371ab627ec3df859b143e2ea2223c459175a21345d2827f08462ed47728bb115522ba420f8421013e1034531843b088e22dc4478ba91a2628c45088a0f10a60dec1c088e3169e2c645d5812b06a2038c4768229046603b40118b9100f2132c24c851a88b309fc2118bb51dca2ec418f8aa915d2107c210809f081a11647648ba912a628c45088957141e1e4c5d58eb911c62d3c42983230c1218ac3178ecd06da2e4458c80ff03de28ae029815e88b309fc2118bb51dca2ec45548ae9083e108404f840d116e2ea44a98a311422283c3c98bab1d72238c5a7885308b228aa4a9c40d10fe1fbc3f88953175d223e5d28aa90c12186430e8b911632014c4474f058a5619ba772c27f08462ed45548ae9083e108404f840d14c60e6c4228847174a0c7c4598d5b13d2216c3df89fb1a3e2ecc50f8ba90cae194c02b828b051a083c1324a1f9a2628bc5108a1f10c219ec7874ee38e521c8c0fa86609dc3255c507836d10a604243048ba50daa1caa76cc31f1db13b265548ae904fe107c210809f063e3b24766cae914c61dfc4f48d3717553b261f281f308c93b066b58ba69cd71f3c4384d1f87ce347c2324d5d8a561ed262fc1ef08c928ae3158b9092a710346898953174927ee2c38579106d27a6418857b1071252e3c58b909223381c58c4459916e2ea41918bb10b3224445188a111296255c507836d10a603fc600862f08b22c624bcc77f1759254e5d3852b19d60efc3de494980a6144a488c87f1a2622043f787f1174a1aec5d784cd174e14ac2c447938efe2ec2226c37918a509fe18f827f17221e4c5d6844d12f22aa45748849108a21343bb8bb517622e943c58619175620243ff8c7b11c632d45a78853141a283c5058a21142228b44a48a3112a621f435d86bf17522e9c45b8d2303da3b8c0bc8e3b0732046c0ed48ed8f1622cc5d8479395d2298c3c2878117622eac18f839b116611741f283e300f234dc6c1883884ff0c7c13f444b93f627a213fcd5d07c22d3c1f38bb307c62ba453183e500f2317c476876509c211344bc884517620dec7608bb504fe2eac3ff8e6b0b3e2ebc5118a25143a20e450889fb145a156c2ae8a0f13d228ac488885318ee21fc43e844b0c1215ac20c86bb0e4e1e4c5d4427f91da35741f18ae914c60f9403c844d094e24443ba875f1b0609fc287491198be23b44228ec1176a35741f08b4f17620dec4bc84631e3635747608bb507c22d3c5d8837b07c62ba453183e500f2317c47689791d9207b42ce891109a218ec2854ec1909223b2758cee510a5357618f88ed18be2114758838d169e0e6458c8375089a25e45548ae9100e31ec5da8d5d1d993ac66a98c5f9d8225e4476845118be2ec42298eb11dc1363e50886091b1d3b8645088b71e362ed2760c8ed0eca1384226897918be2ec445088ad116e1ffc5da8bb317522ebc760837507322c643178853141e2844518887f10fa106436187929d832ec45748aa911da113463d831f12f2116c0f48b19109a0e04760491196322aa408e89109d9b2134488cbb109c2099c5738a61154e2e94766810910a6283c50a8e55142227243648a3112223b8476ac41910fd3af60b9867298bf2114476495180a60582476c44d12f22ba45318bad11da25441e683e707ca0f8c5d9807918be2ec43bf831f0b3e3af45d54c5f95522ba41cd831f0b3e118c41c87e10aa215743e88bab175e373c50e8a2d14562e9c33786bb0b0e073443e809f101e2ed24a8c8ed175a2ba4531895117621dfc18f8bab08c23b5422e839918bd25461cd8d5291db2eb4226897915d2298c4598bb10efe228445688b710362eac5da8bb31752238c47683cd07c20f941f18b4f00f20c8c2538763042e0cfc4a889731452285c51b886510a61bdc43e48ed975a22cc5d8877f1756113440d8aa915d2298c47649df846a0a32476c75b0eba23b4253823500f111364bc8ae914c611344ef8b911e0a2eb44248bb5108a2ec43c58bab063e20c44718d3707ca11840f98f1b909a3b02782cae914c61e143c08bb117560c7c418839b1a6e0f9422e49df863e277c1f18ae914c60f9403c844d0aad3b065d48bb1174a300475bcca91bc1277e18f8f3f089b0c7c22648ed8eb61d7424e822b1d6e008a226c9791166) (ReplayFast.packedGroup 6 0x21145e54f9188260db2710cb391c42093468a4e2195e2214425a84bd172a38847c84f938e6e1fc44b98a2f10f93e46254885b0a220e7402a4d299eae2f445a98d2917a53e3e2548ba29f171f7c3ae4d299e9a3e2c5e08b37070a2b345188d0d10a634a46044f8b9e9a3e2a7c6c61510a53e2e59c8bc7179e18547c4c3851f0f214c7c2ca0b1f0732b45664f7d8aee16927abcbc907563df47ab4f818f1a2cda7bfc417082a30f279fc3851e7d336666c8a0a9efb3d345db85b317a629a45578a6b16722bc45a98bd1043e0c945c08f75179a1cc45668a3118e622f44ba85ad0b5e104c1bb836b06da39d41a1824502120f4406f88c512053dee1958f669ef324044724f77815202943814f759ede1ab43558f738fba33144384f718f1a2f3a746caf11d193db64e385ef08ea1bf2007c495001e25ea23ac4750ac6171c2e280d309c614fc7b64f5f864a25ca7abcf5710862dac5a98f5f174d3dbe437887307f61f727afcf5f17913db624a897712fa30e439d84c49ed7241c4784f69959a3d9e4b98a2e9ecb31bc240855b0ab221ba7b1c1e31196247a7b0c03f0ad2131400789829ebf3d345e98bc716722edc1bb85a7043e182c5778aaf14d23d7c5178acc9ebf0c9465c836712e60d0c73a87330e6a036c06983cf187223847aec67d1eb712442e24f598f1a2ce27abcbcf16723d563c68bc89ea71c04651867d18793d46598838516953d3e1bf837b16593d365e98bc70d7e2eda7a5c32b06d53d2615087b89e8f15e42c185129e8b0abc7594f3f90a6300c79dc78d1676185459b4f318a0a20ca78fc0f307ea0d4278dc1090be93c3e1c0837f161d3bee2ea847d0ced3bde59d862b16653bce5f48eed8f1a2d1a772c1cd03f13b8669b807909561d8276ccf2b0f693b4e04e857f0f7a28fc1584ecd8b0615fc2404ec983ae0472760cacd16253ae62c184de9d372b345b14e1f97ee1f045f44e1b83a605f26bec091011a1bc26b9c0331d352b3620988809593026437846ed806600c41a946e98dda026c3744aad9c3e0dba316c62d155a18ac3188b1e955b2e5c3178b168c5b2f6c593862d173d1436252850c954b2ab45524ac583ae047a02cc0ab00b12b065ea862f16412af60848b1c955b2ab45dc861d163d2ad655a8b6a957317740d585d6952b063c34b8a94956b218c1e98b5295630b243db4aad8c2a18bc58d4aa9940e18540114a91803a2a42552cbdb1782185c5934aa196aa2d4430a8b5c953b17ac1b74a3b842228ea54cc21f19152a56333869b147e01e2548c0eb151b0d4c1a882d704792a2e29685250cce12bc2eb4a838a5a120251fc7b5059e1ef251dc2cb047528b64578d7c9443183470d402394ce008a50cca631431284652d8a1094132a0c5044a0794de281a502ca7f1409280e5438a02940329ec50049ff94be27fa4feca5313f927d652589f493c329dc4f049cd94e627324e5ca4f1395272652b89c8937f29ac4df409f948e027a4d9ca471365267e522899e808300bc0204037947a00da4b8c02512e1286e0198d7280b300bc02c4055805e015202bc02f00ad013e051804e809b028c026405181460142027c039009d013601c804c80a300e4028409f947e027a00dc01b013d006600c809e802f005c04f4023955a008a50ccaa900452846550802294132b240114a07956a008a502cac50045280e566802294032b0401149ff954a008a4feca99004527d6548802293c32af401149cd9572008a4e5ca950045272654e8022937f2ac401149b3951a008a4cfca8b0045025604a80228127024c0114047808e008a022c045004501060208022806f00dc01149719476008a04bc0970045010e021802280d325c4034400f92e2003a045c9bf011523264df88c88e8327d43a048e793ea239a465c9f5119523164fa88c491f3282447c48c39412230a4ceca0913c124ae504892a920f282448349019412240246fca0911bd263e50d898e9273286c49c4929943624a247fca1b11fd248650c892092df28644b74937943224da4baca1112e923d650888f492e728844ff420d944208324b1ca2112c52506516894085e728b417948eb945a23aa479c97311e5030e4b980c292cf25cc4b34479939211e24cdc9c9136521065038840933328144204975940221024a0c9fd1081249650188408e83272c3a04923939a1d022d8c99d0b6124864cc85b091f7267c2d848f9933616c223cc97508f10bce4a082f2841b248410648f592460832479c9250419030e47d80c291d723e4061408b91ea022a473c8f3011501a6475806891cb239403448cb91ce01a2007c8cb001d2326464800e918b231400748c39186003a63ac04718e9319601e8c64982330445ed4ea5808e3a926b5c8ad1ad5302e4288c0a9d33193472b4d158e6e345273dc39f1df135fe1cf8eec9af322bc6bf493586f624d2087c03b021d0c36053830c83c702940f141e5814a079206fc02901bd088e0158222844b00ac1124255807a0952261c03f0985131601f84c4892b00b424a4c85805a3212249c02d0925125e0168496809f009c027404d804e01322c8c0a90b210146013805081bb00a406e4d7385963bca68fc8a91df5323e1c8812a991b0e3475c4c7b9152323250fc0b11d31283e01a8d7892af00d46b944df808e137a26bc04709ad136e02384da89bb011c26e44d9808e)) (q (ReplayFast.packedGroup 6 0x2a246b28ab6867b18844298a0b195a220436186c510fe28341b38f7312c632e410c802b064a23144b18cb9043a086410f802b064a19f47de8dd311d230744b987f70ff60bac491846f07660cf42e45013948a02846b28af6918b402c46285a90b8a403e2378972918b2314461891911e2059c807501194fe2c146b28be4a01f0bac1dc500d9cfa30744708fbd09221732804c62110a628341b38f73141632b465c887d10fe1b1436184151fbf39f44788c1d11c23ef4243900b118538366ed8b311c1a3f7c35d86c50d862e2c5708adf153e1884611887b0f1a40244298a0d06ce3dcc4b1832510e221bc1e6867b076a0ecc7e4900b8b56034c6ca44878b52121c2e24f6b86da3c647b5810e9fe7120c3b04fdf9c1a0c944408417082a2e2c5708adf153e29643108853141a28541b389c71ee63e247a98fff03c603647ef8ff30681400e1e688729fff246c48e8e7d1f7a3fae03186fc9fbf296454f8adf01b20d0c10c90029c1b28c46868b8b1bbf18844294ddb9fd60ddc7f58ddf1fbe3ffc6ed86bf1c1a3e0e4238aec9c1b40046b54ddb9f06383480586011bb621cc44083cd146231cc73a500b9fea3faa7c1c871079a39d47c189469fff3fac6ef8fdf064a0eac806900f0d7621ec805901112ca3ffc43983cd076a058c3394fff9ffe4022807c3ab201a3fac7ef900f202228c4802501198e639d47f9c3cd1fe621ca807c3ab10e20f3473a89471ff332b474d4fdf842e087c7ef8e0d1ff13f7e7ef821f0756401435d900d2012402a806c06b00da18042008872a0134024218869f1a41402e1d5887110de1a7c200887105a61fbc418500587563a6a801c87110de0f3433d862301b20d044a78cc1138e36942e687010dfa3ec40f0853f11c13f7e10f802b064a3f7c70690050d7e400a706d0091c1a35aa804c7df14e5400e51889d510de401433d860b0b4e17bc01f8f6c9fbf087c5c287df043e3e945c24ddf9fd6377c35f8fdf2006308a803c731177d400e5188c731cea0f3443988710c023fcc8018a3118e639d41e6887110e618047ffcff51fe53f7e6118feb043e377c35f86c30d8a1aec1928a2f12c63f7c8008fff0c0221cc1e6867302c6376c1da4fff9aca3ffa802c87110de0fe4300900118893f7e5188c731ee628bc4b1821d043200ac1929005082a296c5708adf153e23c460e84311fe621c41e6834101a63f7c7f888c2a00b401452d8ae11fe610c2802ca3118e63dcc5178963117a0c9443883cd06820ed406980d902ce245c483810f06d9400e7ff8d652003211c5334fff908e2eea7fcc86f0c023fe27fec1bb06d9377e2098dde9ff321c443783f9188a00d43b18a729bbf3fac43e8a3118e63fe41e68ddf1ce93fee4238b7e9ff33fac43988710c021a7c7f98ff51a423fde01980351ad93be61ce8ef89feb1e0c6b58a77908a29da6efca31117a377a7f9c69f14b634827f8c5a90e7a25d27f7c847166d3fb615287b69fd72cc47f4ca4f15aa35aa7f3c5a70be13e162d389749ee70c941e880db06813ab66948ead1ee63e145fe4fe5839a11827f1c01b002e01127c2cbf9168a3e1435f8fd79fae2f0a7f0c34103120ed229ec7a50a7a1eaa7c2cb4517f20e147c28fd89fbf245449c829b076e3f7605b81669fb71f643b04fd990a61e1c30a8bef109a2f0a7ebc7871fa721345f74f739fa63dca7eacf0b17493f4e7e9869910de0eac7ea8fd70f1a1f7c34c8da115f235aa7ebc6991b422c146b54fd58d3221cc43782db1b422b842008431033e06a433b85df0afe1f3c4714fd38d32368456a8d6b16613f3e6398d0d0682214c06686090bb53ab66948ead17fa3f3c35f8fd1908e2f0a7e7cf9d16893f364228bee9f3b21147ce8bee9f9719447cc4ead87563ab45868e7f17693ab67568f729f930bac6494fc58d7e211c5d2443190e610c44374f97816e3e5a7b9ca6315d235ac5be4f6f9ede1a7434f8f729d5b0c941d58e7f108e3f1273fc69910e621bc16d8da11d5a39fc3ea87e900f2067c0d486770bbe3f1e2bf88e29f8b1a64439886f05b60f341d5806b15da35f420086731bb6058c7dfcd131f7e0ed273fc69910e621bc16d8da11d5a39fc0d4807918de19dc0638e1a9cff0b6c34c8da10bb6177c326855b095e01e423e8e7e9b2b36544294fc38e721cec60f4fc18f0e21345eb4fbf92ce28da7dec6810cfa30ea7ddc3851f130c947c44fb9909a2f2a785c7871e15374e10c821d1ba53ede65e85cc9f6b0e0c65fc0d9197e36927d9c4830ebd3ec62d485ab187136963118da49f5f2bec55d8c3c9eaf1e445cc4d299eae34a459c8bcf109a3eb63c38bca84971e445ca42478496091c60f4fab8f0e2f5a7d4c58f0df93e9e0ee84609f4b085c3ae4fa3870a214a7d0c75f0eb60b6411d4f959b0616927c4c3cf043a0cfa7abc8471a533d5c6948f8917a13db630585a7146228d473189d51eda25d27c4cbd316a63d347ca8c0116723e245e74d199a32282a7cacbd3176e2d4c7d08f4d064a2e9c5e685a71f263e527d0c7d510de21c43ad8559035a1ac2710ce21175218345cb4e218c16184c5c84d299eae34a47108bd09f3b2b342098377049a3e727cfc8bd1e9538867108bd29f3b23447a54f9b882631427ccc39d10b538867a68bb71c422e027cbc16701be240448b4e2195e229ac7ba8bcd159a28c445d8e211f2b) (ReplayFast.packedGroup 6 0xed41d98d1310fe220410c80b705d61b140b389171232240449e80df05361e844ba88f9000e417458190618c5e368a822c32507a6224433d8683208a41844408a31145e31cc45e896319320ed47fecffd2071418644890610dee24d453e50638e0604dc0258590a0c3224437b905913de214c5614fc5a0b60ddc19283d31f8a3f8678e8a23143a31cc64e8fe09f8b2b9c530832507a63f144408a31145e31cc45e8cdf12c60db444883b503761a0c81c505f9e3a306406a505d8d861b1419283d313de288c50e8c73193a32b41a083b5076621fc0678fc893df1b0c362832507a622444318683193e30ec4748c1d13de417443f8a31145e31cc4b190390769417619283d30fee0bac1d987cb12ca31cc54c4c9f864a327a7bccf7901bd416e5738a6117620e1482c88531e173c2c6005059864a0f4c5068a0b19be0d9c4b18cad11223c741da88810d061b1481c5057944e271c3804fa98d063ea282ac0b50b5e17c2826cc3b209a3072829c31d107141463f88beca09f1634381504d8d863fac03186831ec61c0a825c79d05350186014802700c204d2824c4a90ec5411e2ed8bb0a08b0c941e98b0315ce1e3457b90450c1218ac8208ae2a08b214c5068367068203342ef84a920871e4457150418952175a81fce751f1240f610c8c34a077128c2eb5039864a3e241a088cb016e40de48c8166a067002400685b0a04f33247dd4fef918a3fbc5ef8b4706ee409a818c1b70e01409e33f8891144634346398e6307a6377c73a8a9917f6085c5f48847178a3ecc74e4fef864a23141e984131fde29b45799019204e02144238bb90b4e1b248198880a04f2cec818837715e629b419283d3206a409c43f5035864a0f4c17583b312ca259c6398a291cea2a64431821711b22f52818d031167540ce5188a2f12ea337c4b1889110c60ecc34386890f3a082c16088e9127e0a6a818cab314da2bcc1bb903080cb0c945118a1d18e625d464e83b50766082c3d0829b00ca08740b380d3068940c619283d3205e15cc813ca31145e31cc66f89631ee63e2444883b50d0e409c48988e0a05f0c941e988e71cfa2464817889110c61a1c34488e1193f3e241608c9f128d40be1928a23143a31cc64e90270769406659d832507a62f6c1c28c11141a282c66f8963195a218c1d9887f0f7e1e6c14787ef0f6e2f62608cbdb167616cc7e08c109fdf0c941e9867f1122287464e8cad076a0ecc43f88811a260bac3628d2920323fbc51183d306ee0bac63983251cea3e241a09027043216e448c8975127a1e8414d50198cfe224450e8cad11021b0c362887f07a60c9464e83b305d60ed451389c7144631cc73188c1204240645698a9311ce307448c816701b60d142e38205201140661bb9018a05b036c1a2502b908e2aaa80cce6320422204362887f05d6344c6398e751ee63e2410c90189a531b0c362867f1122288c6868d29168640a67a78dde9a5319fc4488a2318e60f4c694862115862c0c60e891506ee409e1928f730682408e06981669a5319fc4488a2318e6398c19283d3118234a41c28ac31606307448a902102ce036c1a285c704324022810c5ab01a6171a694c67f1122288c73188c1144e271c50e8cad1a1a31cc19283d31bbe39d47b98f8906822b0c581821901a634a2681c6c71a0528e63638a391a5940664238aab15d634a2809c385064a0f4c5068a0b19be0d9c4b1889110c63eec73a8f730682152410c80d30b7a238447288c31282244c49b873d02ce0a6c1db4d299a523fae3618fea9a5339f48098c1c918b34a44628b5f165a40645ae902120462d5a812c73116b5408e3c1884516b1400e33d9002a043294c56c8d651695407e43988710fd6311280ec6bf2037211c5a85019965a2d7c56c8a53169635943c68b5681a3188473e8c1d1f7a03448048d9481a3035c068901391c2121c45f4fff8e6a1ccc45f4ead8d7e3f9a462cd29118a2f747568b829ea71fc45ec4ead95ea29bc6b548c59d5a23145a28bfd1ea63ffc59450098b5216ac45f4fff9ffe2fe43118413108e2f0c35f85a71dce344a7ffc0d90706188c5838ac7064a368c50683670686104c19e4fd184260ac27a9cb4506ee3d4a7cecd131fa13d4e5a28f5317f2211c5e186bf1f393d4e5408b07158e04847a989438c42214c50683671f123dcc50a89c7141632b410c833d2012105c20a887b1285231675688c51a51376e3ea875c918b23146ed4ff5908a2fc27f4c5a7178938364238bc49bb72d1c6ed8bfb1c1a2e3a7efc9a71be938365a38b0d150e35947fa8be89bb72c34543878d17d235945c749238f222e8a462cddb118a248c56a8a4f168635ac7a8492386ee23166ed8e0d1fd2248c80a878d202623147a9c41305c9250e3108fff03c63d4a172c3250c42214c5068367068603640698f891ee6326450a89c7141632b45098cef12c621fc44086c50d860b947ef8e7d183a236c48d894311c224547de81e302ce1c141dc858f0412013c186826e85cb0b9417582ef04de0ee40b38791122e237c02750178f062fb280acb0514fe35aa808c2eb1879248e192802b043e086410e90110c42214c5068a0b142a32e41b38cad138e3dcc80988c520120cf443d8417082a3d4c7ff81e301b23f7c0318d2d0fea1bf433e8dd311d225cc2e4846f12453f7e3108853141a32e47ef48c5947a)))) (q (q (q (ReplayFast.packedGroup 6 0x5c00d801913f93e265968c1516ba40745aa4e259c4a182c80d4e258cfe21941eb83d510c2104c56b8a51108e2d4435f85a71a2628c451a8e6313aa271c706ce9d0be21c042a388cb1927247c0da81e2982b2d5433f8ad7152e29446ef8621141a282c50a8cb919be32b44e3886510c23fac1e683d507ae2d2c60a8d1310fe22045a886c519261fec64fc84d16b1324e60e808b187627dc3e187870ff930563df86210cfe2b5c54b8a510756103420b8415183a30ec3e185430a8e2d6c38285c503ba40242308201063a0c5c15887b70ffe09ae3c38b58800f001c1358bd2931718545e2426b800e2ce41bb826a8f3f211c7a646f98cfe2e9a135c0071672001c5e38007118a104c5348aef20b21be45e7826b0f3e28746568d13108e2eda3cfc5b300091be642986150f0e3ee45db4479834e0582135c32507a6104c5348aaf15de2e9c33f8891143a327465683b310fe22042b982eb0d8a40ba003c007168e0ddc7f78007168e2c2c5428bdf064a23141e984791fc209ac4a388d7185e327451483b50766224443182c10d06232c48c836d0b1f06ec05e816684d72ed42c78bfb1fc22c2c542832507a639d41a08a9917d21be45118a1d144e22f464e89c7076a1e7c1358ffc8f3f02dc06f88fd12260db40dd81668df30f4c1928341019a3f845858acb150a2244431867b0d063a242ed85df178a1824328864d09062cac5d180cf009640fc2d684b70df23e24474893f1cea086419283b5076640e404281bf2096384a2c7cbb50f1a2fa42c788d71452285c44888530cf630522c7cbb507a61e345f48325068203342c788911446343464988528b1f0f4c1928341019a3e245da878d17d23f845858a850cf61a0c7e785db0bbe23944b28609095224041da8853174640e405b8a15037606cc06f8d0b009604da23ccfef000e2ed45a38bdf064a23141e989ef17f611e45118a1d144e31cc45e8c9d138e39d41a08a99019a2fa44c58b2b04d6417c2c7426b8d0609aa2c7c32518e60d0459580cf168e39d410c8f8916162b2c542879f11d240fc1db893f05d20a6c39e89750b5a3832135c0cd176a327c304864d1746163c382812304d60dba64fc5dd09523f124c5cb470ca217742548059171e0e74422815d17e203fc7124479976a2d1c4f78bfb07a6224478e88630d061efc23c894d128e253c4c58cc31a16327c3e287c917ee2fa43ae875b147612a43db8ba30ffe1e245f84c9f976a2c2c5658a85187623941718f8f1656327c3048d630c9a2e8c0259035081e3fd460e84bb202217bc3a7846d092d40d60e081b7026d40462c684bb09ed3fd60e286bd1839327e33d8c9f1f8b2e8c3c48ff49f1f19447cc8b8e993f41044228be90f062fc223cc67b16162b2c54283251cea3e241a0821911d2033449f8e890bb6177c5e286090ca219342418b2b1746033c025903f0b5a12dc23c879f076e1be64b2898913aa13dc37c85ee8f3f06f481c447985d20a6c825879f08f226624f7cbb5064a0f4c3c68be913de288c6398d0d0682214c0668c938c1218ac7c785dc93df1e345f48bb5112219ec4f788d7142e214c60ac6090c5641045d149ef87a62ed43c68be9064a0d0406685df0952248a003cfef118a001c59d841306ee06265798a6d15660c941e989ef144628746398c9d195a0d041da887f110215cc0c480b7206a06fc64949ef864a0f4c44888630a92327c4dd818d032e0ed41a08c7312c926ee34588cb13711d065d4832507a61e345ea8741144631cc686834110a603343048791182a17723a0cba907a61e345ea8af314da0c9444888630cf63f3c4b28741032e0d0446b8a1710a618243c89041172d1d062a4832507a61a2c4db89bb1372244c0348f8905821f144a383b702ce002400580c10f0e1d044a040079fde0c9446283d30826001c59a8ad3149a40447e28881146228bc6398cdf12c6224478e8863076a0ecc33d868302c60a3c16088e5120224ac8318b4313de3bee1bc8b0e93df19442ed85d7108a211c77d80cd01ca19cc33b89cb13de0d12831c38720c5419600c89caa0c70b0483280df068a08148315065801202dc1a290638ea208927e2c6bf166e3d3c7e25011949a2b4c19283d31fc240444408a31145e31cc66f89631cea0d0444883b507660af410280b70d06239447488cb125624fc48c822502ce373c042829aa0233f845498ad3064a0f4c36286c32022288c50e8c73193a32b41a083b5076621fc05b8fc8a0231afc59b86c30d8a3f845498a4d15a60f4c44888630d061bdc66788531f8b211c5a14ccf864a2834505836712c632b473a83b310fe0b14808400786ee001a4f7c57f042e1bc410a809904c523e600c8a04800f3f1419283d31fc241140028a23143a31cc64e8cad193239d47c48341076a0ecc689887f1102086405b82eb0d8a059c48b8919120224f406f829b0f4225d447c800720ca4172002cfe1064a0f4c44888630cf61a0c64f8005110228c45178a35121e31cc4b189c719320d041da80cd016e176c3048f771876239481c89951202021c0dd81b320c6037a002c851064a1afc4f79065000927be0b28ccf1931001636283d310c6327c44886831fc20c944f788cb000a00ec48c836d02ce25544b183b4a0cb211c5754fe1864a0f4c7f05045864a0f4c8228a23143a31cc6868c9d195a326473a8f890682) (ReplayFast.packedGroup 6 0xc941c1905f07a6288c6398f9b15be2a7c82e4fbd8b66104c4408a2f19be0ddc0024f9f895217727cec5ad0bdd3e6e014802b06893cfe4488e270df93c4e066867b0bb534a604188b3000d1d063a0800701062d144548b30999f169c2f74c11a01225ca462c72f12e91d06041832508261d047ce8a31117a0ddc1b5824d1f991d0604188a5000d06262be853081a3419c3374083810606245a1837701a11bde3e6875a81a32f6c1e9832501a2104c5d8867f1122287464e8cad076a0ecc43f88c5110103465ed80d11685062604186f7156629b45798b3b070a06245d48c112032105c20a9012831316cc1c28189082e1d02462c2eb1a511bde1bd808307a63c2c37b8a31145e31cc6868cdf1916214c43182170ea21efc4628b351dee412459e46f7810623145498a4d15a6104c689887f110215cc59b86c5199e214c37b884d11222cfc511876d1f3d333e7f083d3141a337c44888630d06333a462c0831e162314209905a9e1719fc6ef8ce11121231604180d188263f842d984132089020e0038fbd0106001c06888c5204d36de51d87ba981706d41b648c5946234344629029166923167d186211e15034606888c5179d2ffe5f9873117c923160418a311a1a2ffc4628b4497ff034459c8083146234340038fa30c2a1e1c82c884d115a2e1a068c083146234340688b4517f223161c28fd881a3020c0038db71e2628c468690610d32368419283851f463f3c304862b079a176c7ea8875118a03bc71b8d208107020c0688bdd16762f6c566906b17fe3f047a64bff963e2cec5ee8c0b0c722ffa605cbdd16763f4c34c83850c12302c7cd8f3e9fa71aec5ee8b1f070a0c941d58fa3141a0d9c7e9864f20d141ae35d8bc702422f6c34c8673202a177c3c68bd5095241a63c88b96a0cf074c33b40d181a22b32831c1e311ce247a80ac19d018e03d27c4cf8910a5034600380d1204d3f5e0ce85de81a31afc7eb800701a23c4e4568b3081a33c4c041862f070e214c5068367000e03441c386bb064a0eac7e986bf202a41664568b7ea02b18d43c88fd5915a2dea789c6bf01063c4c7ea8fd79fae2d127fac78717dd3f5630486bf0d760c941d58bff16723d3c59b8fd3109a251c59f8c2f0826308c3b6836a97ff1aec1c2878708262ffc7dc8f4c97ff0c941d586991fa63684339866f0bae176c4a381630a9a067464e83b517fe0f340368d2110e93e6e35d8325075628345058367185e3f4c7a6884d1f362f2a7e9c6991b42175c2ed86730cde03340ce80c702fa11f42a68341013602341e685310fba21d2789cf130105243e192890e9e27001c78986bf1faa2d145e183851f46282c61784131e9609347e94fd58d761a64339866f02c6368435f8fd515aa3d3c59b8b0f10a618e450685db0bae258c75780ef0a9a0f3403c87e710e93f567d18a0d12c60c9420983b5079a21d445687df0f1a2e12041c00701063ef67de8bdc9f930c941a083b50766034c0df8fc89f7b22b45c14083800e020c7894f89942a271c7bb4f1397a203464568b808107001c06880831599346e3ea8874921f0f4478940838cf60c9435d808316862cd433981631526293456986f70d861b14209887f05ca259468686fb9e9e214a172c3b9076a0afc1758fbd1839020e172890f07061bdc37d80d90106028c58181391a363e8a172c90f05ca2c1c4568ade85cb409c37b832505c903460038acd064a1b1436186bf01a22b4c5268a9316862cd43108f4f10a6104c611900b141a282c65c8367185e3dac7a58f1901b2369460e834304064022068cf8901a2243e7fa8bb281a30e0c31180d9121e020e81386c30d8a034420a80829f131afc7c48fd517613e2680a80a9014a2c0c3108f88a02b41645fc901517154166192862105cb3e8c5058c2f08260b9481cc03b007a0dca172c3850c423e8c506836719360b92813cbf91b6f22b45c54c1584320d0a19ec32507a236da041c0d90c460e0c36186c5064a368c0688a0d01060d9c19e8342921f02a405280a30e0a04e448789c481a303643118383064a368c60a8a0d142a32e41b38d0b19360d0c10c80d1007600e409a4ff5915a2df27f7c28f0f6d3e263828c0f1f45250e3c88aa285cb0e144a182e4982b0e1481348c5965222b458a4007800e23145b08c15169e2cb47c48fef146222f47fa502f87aa218c16083b2a03b105c20a8c1c9feb3fd44238b5108260cac1be8c529feb2d2c7e58b109fdf001c5b08f8916aa40745664f9186563e427c4c007118a2d8460a8b4f16aa2cb45ae8fef146228bc6868cdf1f1219ec7fa8b11071218bc4294ff596ba2cb43c687911fe93e267c48b5c9fdf001c7f78b60a03703a40d74ffd9102105420b886510c21bf47f583d50a8630f27f7cb5d16aa3fbc5664ff596ae2d3432790409fdf2cb435f8b511f8b1e1c64f4f89965a21843df878d0f222d5c706cd27169930565968c1506fa3f145ae8b550cfe2b5c5288f89146228bc51a8e6313aa337c4e3886510c20f541eb884716a21afc30585a71c193e265aa8fc508263e245ae4fc59e9e3052712c54b0b4930565aa8b2d182a2d742098e25143a32b47c4cd13203538965aa8b2d182a2d74209867f15ae2a5c528886510c20f541eb8e250c463e244408a31146a398c45e89c70e021bf42a188e106560db47a58123048a3ec42e34f8f95b2)) (q (ReplayFast.packedGroup 6 0x454c1a98355140a0dd41c783cd13ea18bc4298a0d1416337c4b18cad185e2194822902f07663c5c2b9836b0d0623841738e7ca2cb0dec785516188d6146204fc2ad013d443e30b910e9ae7004c0088015108635cc502515b8c1640026c7c6f5002a004c008915b22c228645118d8f1d1d40c63609030a2c704342f8516194de005400980111e16224450c867b1b41457e465896d07b935ce00a8013002221246b9515d806200bc1ce8156a2a700c40199152a2b700c401986ed1bbe3c2c5068a5319be38641aa51599282282a8abc62913e94556018803307ee0d52376c37506f61bb4529515387220d4a8a8c3e107853c5620b8f14a29f0e1c634514d806200bc0fa865502b1452e3078df48a8314fc2a08dfea29306640ca8df4a28f096c1898308a28b0f4c7585143987630748a0c4191e3221fa89fc2ad0f6d44f600a8013002219ec33f8da1143144ee0088013002a26fa89cc5730d951d2666f874910c1170e2e183428e9332e44b987490b8944de1a187550b9944d62c881e10e0944ce3c58a5ea26300bc0199128a25f29bc896c5a30a2944ae0ec81d3078d447688e85dea2530c7c1464d7393c235cc3bf8a72a24f1ccc39a8c38a24b026c26c51239332266c7534dfd8b4e184406c8dfd1c0d44860b0815d039207ea88fc7cf0f69447634c89bea23712442448c34a233250450e51178c16169c7038c4d1b4944560ee8700a22715fc33b51119ade272a887ca47002a004c008810906da256c4cd8fe7143239fc4df510d82ae442e0e681faa2130e2442951078c66176a882c7d90fae01e2881c24d0e720dbc08588c2a2030e5c87fc0f106a143f603a80730fd943ee1e68354a1f312fc2608c1ea1ef0ff41ff8078991321c443783fd07fe3222520c87110de1d740d68a40a1e32574420504b8b4e184482550d582e619da720ce4117462e3c4228bf107361e245a34e41a1e22fa486a8483064621145f88847178a0dd42548bb50b4e2e3c1ce839b16562d1c084861101b209341b78e410b9143d63e6882ea1e7169c30880d9134e1722878c84521ba4392877c5a30a2543b623d84dea1d7168c39650e9a0f62f4a873c6170d7a3c6a872cbf121c71e0c5a350d5a1aa0e745c750e183420f2286fc6111b4d43661b68c499892255286ac859165643544238bc502120c8c4228bf106ea43644a38c2f06de09345a390dd87362e3a86dc3c507960b3420550d986460dd41a182170ebe2e3c5f4839b043e2d1a86bc3c5059a0f2a86ac0cd01b217745da50d385ce082414c50d1878a0f2417f8f22a19f20f419f4a8ba0f61a3c80a8673151619da866c1cd03ed432e29c8492a19308dc3ec87d7069e0d4c0d48078a18f2bd400c8017140d30ce10d8c32a18b0f643e48862a1871cd41938972a17300fc61d90b8a18330bc4a0836d06d61ce4080810518c942fe1a08cbd0b8d42f61c7812aa177073c08c50b98ade071460e50b786da0bb41b744b78b5a12dc2f950b5819e0ca41a04cf38bb617740d68cf2990f3c7c64350b380a61442858c4a51f7942be00c801b008542b60fa8160a1571efc41750a9806200d42f050a78c62214a852c6310c362f02851c78717354286255875a94d71a4c5788a6b1d3d427e2d0872ca13b22ac437509b8fbe21c284cc31d08c1425e230871f1071425618e883498d318a406c8da318d20d02849c60f1fcd424610282bd0535423e26285f2a0470d1481183b6a11b081c112508b8c1e169c2f88e0b10a5422610b88d8a10f036409a508392ca28c484150858dea26ea841c3b30f3621fa514c967145142066608998a0ff07d4393507d8b4e2cd283cd079183941ee34785daa0f33ffc4a0507790e61a4c53550759ece21fa839c47f0afa135a838c6a910e541be39f88c2a0b322d482c87d50c0221ba836c483019a1722673c7e919cd29ee82c8bcd14f6359282cd0590faa417601980350ec1063e0c7905ca0d700c401a8a630d4617820c7c0ad0162063c39650698d46176a82ec0ad01621caa6bccd79002229ac349905d0ce607b40be5067807e00ec2f9505f8e6e25ca82ec6930d9a1c9a82dc069132d416664a83fb1459415e0f68460a09703642e449ef8c8e1a3c82046fb800e27bc37d88b3169541163428fc587ae219224bc49705c6239237dc9ef16c22d5437d86bf16a22d747e28b2c8df7104c4408a311a1a2cb45ae878716b2213455086fa9bef0b1443142e58cf637da05ec62106560db47b585ab016a02f41728d94a07309347a5502d8bae40a623e90278a9a12ba7e9d0150bbd27be003808313de3f4a80cc22f0eb927be5a389ef171d404e82b889093df27bc4598bfa93df2f7c1c28f0b13dd3fce46f88e49fc317347ecc2171fe53f5639e88c29fa7020c5fe80071f9f22b45c74fcd896e3e727e0c4a91f7b18d42eb4f9b816a043a3a0c6390bb5082e34c85da8107001c041800511662e0a032c20b209500160028083000e22cc59840058e820f4c0418325000e001420988b316fa19fc4488a23143a22f464e8cad076a22042b9887f037e40e456f8325143a32741d982eb076a288c6398f9b0116239c60e893f123201942d5900902ce08648164f97983222426c6c3831b1934a660c8340800b1d041e98083064a16cc6948fbd0d8a104c7e083771fc200145118a1d18e632741a08f9707693f062d98383000a) (ReplayFast.packedGroup 6 0x13cc170867b1b4235cc543812705c20014376896d14e60dec3048853141630bc50689e506ce0bcc33d8267064621445228015002600940088a630d0e1a244df802f13ea19840828c6901b21b341e683d910be0d0c337867311c2239428b8179125608941018207040a0dac4a087a9081a02f450083c30ac2027a017c00500e200d4018802f00260044019839903ea18fc0ab811f158a075404c8179079619d415987b10ec125b617991328ddb0bcc52f80150026004437689f50c620c7c4b6878b14e525b61bd8853141630bc1918071005e004c019905d0f9a0a1c3df82431d620dac1e6840d07860bf41594105883604141b646ed873242b22f2c8531c1617ca279d13d14dd0f7e79e836e85e719ec1bd8323006a00c4017801500260044019831f22620a1c1cc824313ea0bcc5058c2f06de042401183df14de19fc50c86350bb10f7e01a802f0b4618ec28a42e1824e35cc5438035005e0054009801100660c7c1ef8a6f05c227fc2d182871d8a143c182877904c90f7e1ef862f0dda292a1efc37b0646291451e802510a628345058a1519be32b461789c710ca218478e8f171fd60f643df905d14e61f1c8a142f3806a00bc42990610c1244ba170c03500661e2c6b6412786f60c8c00283ab1ae62a1c00a8013002228241f386ed13ea22b40938a630c52036489d88730cf61a4c537906118d236545068a0b142a32e41b38cad1a16271c2e683431e2e3fac16180bd12d2264c1ef806703221c1409c84f30b2106ee4cc88411982235c2e48753068502f66178a45147a00947d88e7d0406081420c82e11e320bca05ac3df119625b2003c8ad1aa500166b98a57016a001c0dd8a4b150e00540098011140a28248aa89fd06f6001405e8a6f03ea00c401785e512ba285c52380230c7e05841cc89cb006a00bc8968d6e948f183c42946ed873244c22f2c1f50026004400a915513fa0dec209832b006200bc1b680ff02ae45341cc9110817b104c5228a3d004a18844298a0d1416258c6568c2f1a263c5443f8573017900160098011002a45544fe837b150e104c1958031005e28642f28a6f000a0e64376836d01fe0574304863910a6336453346ed92ba285c42986091d1d1796008801500262864325906a837700540098011141206ec0938a188377004400980151412455400a8013002228144fe8a87006a00cc6b680d90c520e04209832b148a28f40128da3141a282c1b38cad185e0d0c566887f0ae60db41b5820303863c640808c1d1ffe3042093c0350062005400980112239001e6b98a870022004c00a80b51412049c537915513fa22a452b832b148e26fc73f8a6322b6001c1bc83771496400452786bf0b4e39ec2f240078022004c00a80b5141222a46b98a87024e29bc52389bf1cfe298c8ad915513fa295c19581bb000e036452590010cb21afc2d385e594be00d400a8013002200cc422875f13c229cc25e85bf8e5e384a0ddc0130022005405a8a09115235cc543812714de16fc4fa81bb14ae104c19586bf221d16fe018802f00220e74423816102ba07a408f4007915229bc8ad8013002200548aa89fd06562a1c2df8a4b200219642d38a5f000e255465c83670b8e400c1a04007950e29bc1ce88a922aa104c195802f00660db41b580ff048645742f2844f0506001a2f2c5a70d7e22a48ad88730cf637d44d08cc31b3629da2dfc8a90026004400a915513fa104c19585e506820f34439867b0dda36942df89a08ddb005400980110b4e06ea2f2c01300220054209832b128e16fe617836d021206ee4238022824f004c008801522aa27f44548a5708260cac8b38127037616fc31e865714ce27d44df810901b237bc1b683cd189116fe0098011002a45544fe812722ce22a42df89f501b217944a0894706820f3483b45e58026004400a85e514024164539872f14ed179639b8a768b7f0e7485641bb824e22a400a80130022169c01189bf0c7a1b346bc4127802a004c0088a190c9241aa05aca571ae6363c05a8a53024e454c53f41279ae602d45298a870dda104c1958a45147a049c4298a0d1416343466f8963195a30bc43f8acd0ae60db41b58f190386022c49f832b082640bc018801500260044019835306aa0e341e689cb10c60ecc12290830535049e3048031002a004c008803306a63a3c1c7915714c502d637a8a8708260cac5228a3d002a004c012801107a6459c8b48a051f9202d41a0894718e632b46178c9d144621fc566857306da3c641da902f1122218c0e18e7d0a92063447040b587a6104c1958a45147a16fc4488d851446287445e8cad193a0db45668573076a02d409381bb0bca3daa2dfc609002a004c008867b0b7e42a450c4fc987a6104c1958a45147a00947588853141a282c66f836712c632b4448902f10fe2b342b9890f0a923f244dd5169a2ce0f4c543841306560054009801122d218f4324865714ce298c4fa810901b243628b4c8b5150e104c42d8015002600441cd839d13ea005400980111396459c198832b006a211c53381091f420db4539895506ce2a62856c031005e42b28b3c031005e0dd41bc837b149629fc32b90ac9b1f35cc5438a5708260054009801114de459c4fe913d112228746568d130046363c4238a7e9b1f1bb46c751679ae62a1c52b84130656291451e8031002a004c01280110066))) (q (q (ReplayFast.packedGroup 6 0x45e63bf8b049cdf05ec1e44af195e238cc30a860f1cdd45d60a780fc9e4b0d9c66f83db1e4a0d1a8b8c6cd1d19416e82d8590a2df26542c8516b8d7645aa8b6c78115f93bbe0bd86769c0318047004e5392e625546294e4788c6108c2044e35935a381a70bceef04bd37e605680ab011a45ca4d2c0ad22da37e430786150c322ba457a8ae5192e26948578ae0982b0c9c60a4df99c8e2b947338e4715ca45b457e8e3501fe45bc4298a0b195a330c5068cdf151202840478a431bf22c2470b9179110221f420681c10fde0bc472987bf1d6221841e6819922e22ba42d3868705e617bc60e84b518761df41ec83d515b22b745708eef191a097a8b8d03b22f2178c04884d70efa176c0848acd15a22b740728eef1365394e05880af1065385e6fc8b091c6a03fc8b78853141632b45068cdf016202bc33d88610f7e385c701887c9c2f37e45848e3501fe45bc4298a0b141a337c33d88610f7e2bc466186bf0bda2bd43478ae918ba45c26fcc7df1c8e38d407f916f10a628341b38cb9011e0234048875b0eba120c10b8e171f1e394c5749175019a17546fc4e53815a02ac2d385c9019a03647294e1795ca33d470b517584162bc28b7c0ad015645ba71ace3515d245b42f180ad015602348be9175148d45f62d3808f011a02445068a0b1972337c66185f11d5a45e47468af50cf6269434985c5161245de2418d4510c138d605880af1c6a19ec578868f0d322bd458486bf22fa283472a8cdf0fde38b44304e35a2da2bf48bc8e350be217d441f84b522fa282c72a8c2f0fde178c3be824322ee0dba8bec5e322ee214a71ace4715ca02c405780ad135a27544cd8cdf146228543c58af910fa22043f7840d10661efc3ef8b0910a6218c57083751c69391e8b68e47134a45e457c85e3016202ac03785130a2a12d423d84b122ee214c5068a0b06ce330c2f785f5107e03fc8be8f1b15a145fe3c68ad4a2fb02b4055808f011a02440ac815f019a03c47c78343043e2b548bdc39915c145e605880ad0d761afc3928af4a2ef02b4055808d22eb0dd41c08ad122e7057c0b080c5023d391e05880ad0156325c289851515d212d424185a722e226b44cd8cb9142a172442980cd06ea0e0472351718b4e02c405680ab0bde17cc35d86bf01fe2bd4392867b0b8a32e4506885322df0dd40af838115a145b62f18765016202ac048878522ce2b928b5c66f1d1945a607885daa2cf144c8768514a2bb0c7c4184a9d907e2a72813cc17204d456e0d58a0f22af007c07b5155855e1eea89ec353069e06a489e5153869e45361f483eb00f1450e1a9834f0eba1d7c0d4855b227b0b6c03c506b95fa41ac3ae44c58d7e21f42f78571098944ee1e283cb035a0b3403c5139872a0e5c02a51338cba015428751318aba06b403c512fa23a1aa474f8d21225b0fbc438511d90e621bc1f88d20a227177c3ac8354a223168c3238722a21f22cc887845f03ce01e2887c8b3063a1172882c8ad21ef0c7c41c49eb92ce27aa864c68f220d42be2d188b70e5942b603489f10f9542a6889867293eb2b4400c801b002e27d22dfc3230b7d40e67ce836b06da09340848b229f3b2ef481c8b68991311a47ce4005800a3222643c005190d427600290f6a10700148574ce7800a339a83bc00522093ca60028f289eeb00147ba506b800a4322520c005148133ce0028cf288630014218501f800a407a7b7c0051edd3f8e0028fe29dc300147704f45800a3d1204ac00501293b660028ed8952b001454a4093800a024a021c0050085025e0028096808b00140224047800a011a22cc00508b13a860028ea09a6f001469b4e9f800a3a7a759c0051d653cae0028f2a9b1300146c44d7b800a35ea690c0051a41338e0028ce29acb00146b24a2d800a28b2662c005198935ae0028d6a988b00146224c81800a320203cc00500f130fe0028c3e8fbb00143ee4c41800a3102700ce8d016202b4700505d8ab612ba82cc64f01e940f63278158a00715342975001833e05f27fbc6a321393f2616582b09f2f068c2304f3d834e07e2790c1a102fd3a3e00289b31ad626fa73fc35106aa0e5411e4dad83560d426d0c6bf0df930ce2488489186535e60028045008e1dfc6bc4d8f83ee1ca26bcc9e11ae71ffc3be4d6f8b46143a6b6c5f30ade17c251ec5f1147a04ca6a9c21b064e0d0a66cc1090265310e329801098233e5c6454a87902644fa53fc81d0e5129de2c58f2094e71b1c6964a6f83da118a533c7f110fd298e2cd882e94bf1fbc3db4a5b8ca6216a52bc67f1bfd294e2d385f2949f19bc2c387b4837306dc0dc888094970cbc2d589728acb1c142b28590948b1efc7584a3d83ba36b24dcc3ed06a9269e33d872292db18447034005800a296a061c0d30185253e33f88908ddb18e42ee468d8ae63daa33ac92b044913ce183843289d30ab4621421d843a40f2179c6c7097617ba170c8cb13721a32093c1c9023d01c689c88808067169c30880d921e60d044a3894f1986342c274403181b218444d38da6804b04d46e4836e802b12f47804005800a3fda008c8b310b500160028a7f002229da009cd2910c500463c18a4f073644c2002c005006200cc0088a5307c20d52008c015002600440128070817b19ec432409f8fea39f2038c9cb0f1a3fda01ac8ad10e100be20d836d03862202012c12705c2) (ReplayFast.packedGroup 6 0x63c57a86bf1f0545fe46a8af90f0e1e245828e7315c945e654e8e06a2db22cc7cc4ead8c8a047a74cc2110479394632785da9c8f0abc3db4af1831e2bd4304862115e245a45744de5815e02b4036806b1c8e11926ebc01d01f5370e1c9864f01e225424d7c4c121cd23564d78afd11aa45e2698c89b1a6136ce191836e91ab235473b4c4f928e30bc7a549af989e23563a180af0156023c04680911d322c1446a8f8f1bae28345058367185e1e343bf89af15aa2bf45688381064636cc19f83cd1b860db41b7840d0826090c56e828714360f0a6d9c9af15a23a64582877f15fa1e3456a8dd7141630bc05780ab042e379414382431b8636ca6ebc091011e023446a8f8f1d322c140c78af520c22b444d7c8d51d322c14570874300da1e3456a83991d5a379246ace99160a2b8405680ab1bae2ba446a89af141a45c44298ae506ea0e0456880f10c9e05824d7cdd715d226bc5848cdf1d322c1457080b1015e02ac3c6877f0f162b5457e8ae5071a0a2c7288863109a0f345768351134a1dec2e9850e91ab063c57a80ad0156182431788d49baf26bc5848e99160a063c57a867f1bae28bc66f877f10c2394457e4dd79d322c1457080ad22da0f846eb88cd22fd375e74c8b05031e2bd42068d131bad45b60c78af51d322c1456e8d431bad26be5708743135e460270ac0af015a023c04684631c2a119274cc8451d3245b4572444d864611328c6c01f01e93a668c68ae9108a211c74c518d9bc62b848c68b09115202bc05691931bbb11941f38ddca31b4634570818f15ea19fc459919123270e6c3c18ad4a32302bc056846308ca10341e6918f9c5e21fa8c6cae1016202bc3f788b3106d462633f88609c4f389c4304e4d8d7e169c33f8e4d0bdd413e2a485430e093b2e361904e9d5b380411f4e698c163ab2716ca3113aa3f9a700c0af01560a34107828a9be30a34145820f047d375e576884d1be136c623f84d89b5f1f3c4374cbb86460d02300c0b1015e38b20c7ce69031d064e00e817c831f32ec3008ae903262c2405880af015a063c39486090c92191c35d8b0515ca46243688b0d15c245c45068a0b19be32b443e88810fde103441a84611a671efc7654cbb8c0236bc57446019976180405880ad011e023404885a71c0132ee65d86011b62195c32a8b0515ca45c45068cb91bae19ec699518b910239b60e085f09a67064c5848ae1197618046d88657160a19545728d33161a45c45058cad0c7e16cc05880af015a22dc77186bb1102103423084631cda46161e683751d6145c605780ab011e023404888530f161e441ba8af915aa3b9e14682371ccf0dec7c74dd79a662c343008db10cae2c1432a8ae50c7e2bb465d8ae103262c2405880af015a02ac047808d012201bc6fa85c5019a123c57c8e671d1a22dc6eb8ee710a5375e05880af015a28345058cdf195a218443287bf079a20d46eb84609dcf0dd441c846302ae1f3421a8e3b023d399e3008db10caa2b9431f8aed1976064c58480b1015e1aec38784e7107217bc3df8e4d9c9a26b26d8cae11a662c34047808d0122063c45a8db1160932ee5708d33161a023c04680910c12063c45a8b0515e232ea700caed1c6618fc8b84df98d1221926e6c687091617126d8c9a51c6632ea6ccc8471bf135a605680ab00d605840af80c501f534ce44f8601031e195c582865515ca329605880af1ad118065688ca50c2218046998e05160934ce6998b0d1cd2023c04680911c01180673480b1015a366435d87290c02064c5848e69141a337c6cc86bb016202b4394867b194a169c65c8ad10c2217145058cc3021217cc23485c701ae063c2f185b30142290c33084e110ca21842a382c700d237344bd832d0e9212526ccca0b198632942d3896d15a134ce73480b1015e02b46cc87290d7634cc65280b1015a39a46cc87290d76169c56886111dcd36660c98b09194a39a45688611015e02b433d8601160a36c45188a2f1a1a337c4298d9910c936c6734860103262c246d885b31cd2063c65285e30cc22c145688611015e02b44298ae106ea118c7628dd7881a393a6d8c67b1bad041e08386c90be1340e6618cad1a0536ae11883549b4f1fec43f4ca5816202b4047808d01222bb47198ca5160a18f48b84d3d946228bc7318cdf22ee171269ac4831a8932ee8c28e8c994b38cc57680b1015a023c04680911d1a1b34392863b15ca213471e48dd81ee0d52320cad106ea0e1c1c48ad919562b520c9c8ab03250d1e296866e8327063c8c58641160a064c1c08ad10caa2b943ef8e66832702c40568db10e52023c0468091068e064c69e43478fbe462a0c9cdb110e6064c56c83f715c1064e3208b0515f2063c1a3819315d2191c6d543478c1232920c9c641160a063c30488530c822c142d380b1015a36c439486bb031e182466185f110e60f343c58a151a1628341b38cb90b4e182454480a114862b9432a8ad1020603646d385c9068e354c2448c33043e22fc0c988dd00a204e2320c843031e1924574865315ca462c05880ad1b621ca435d8cbb0f9e2be42478b0d0f7e02c40578b010c821cc43ab8d35139d462e6d8886ea313023c04680911d19461e28b866ea30b02c405687250d9a26945765171a2e21c9269ed17115d931a61c38c6901b234f28c1c1df0e0146064568d30a2fb02c405584a90a1d)) (q (ReplayFast.packedGroup 6 0x32e40508b0101b22bb456886430a2618140ac4a898122023c046806f1f463e3a521c60115ca23546938af8913b227457049b38e7a40fa44ec0b1015e227470a49a58952177a050c36719720244047808d00de3e3c0c78af51512028452185c90b9a20fc33e86811ba60d0a037c9a5160a01bc6dd806f06ea235457c80af0156388a4d2c18f15ea211c5768ae118f62c2458089a11986269446a8af90c022b947398ae9108e2bb42d38af1016202ac2f784b515f901be037884511aa2be43008ae500de2b844238aed18f62c2458089a1198639cc5748af1136617dc3df875b0b4e02c4055809121da2bf628986591c1126ce037884715da063c57a89a58d7e39da037cb0515c22bc43008ae511aa2be40c78afd15da01bc58689a51c1e12a424e8ae91c02197c2d389b3071e214c1188cdd194901be58288d515f2379457e8aed15c22bc446a8af90c022b942548ae900de34c45848b0119ba35a2037c8d515f2180457284a90906063c035806f1b721ae2700cb0515d22bb45708af1031e2bd405680ab134a214c32f8a0b071e038c6618e0102ad2bf646a8af9109a2bf444e8cf50f0e2b52730c32b20bd39762098f4a9c9703341a84e3d8cfe3a72719c8d515f2180457284a91bc92c062fb87bf0c022b9446a8af90eb62c042548ae895e3180457288d515f2063c57a8af1160a39cc574860b1f052bc60c78af50c5e2bc45684ca591aa2be43af906d06a52c0646a8af9031e2bd42fb867f0f7e317474e4ad9819a1732300cae1113a180405880af116620e2300cb05194a22745808ad90c0234be1fb80348c032c34582818f15ea18ac707808f011a02445849171141632b469788e31c6618048b5887c8c0317dc3f786009c67063c035806f1c661ae42e789a49a5f2c1446a8af91a5e38f2580cb011c93227458480b1015e385645688389b73063c57a867b1c6636e44298ae9141a32e474e4b01960a2c04652c8a119492c060c78af5160a2c343159171141a337c78e8a0b195a17dc3df818f15ea235457c8a89016202bc0508a430f0a20cc57e87ef1a5e21fc43e8b0108321b0c36287c50f8630f2708ca3b0785383e46a8af91bcb22743ad4dc78bea32446894d9d803a03d244ec8d515f21efc3ef85f71611191600f817c8c83190c28a45f78c822bb43228b05031e2bd42fb8ae90c16169c33f80b1015a02ac4308a231cc627546868e9d0b8e35a48b88483019a0dd41c08ae51b8e2b42322cae10c8a0e4445988431c2919066ce86450bee2ba40c78af50cfe235457c80b10156188444e8a231cc634346b48de5019a1734241917115ca14543af8643069a19026f2c37511aa2be41a982371b770dfc56a4d69831e377c57a489d831e2bd42fb918915d119166dd8ae10bee2ba40c78af50cfe218451389c71446398c6f283750122023c0468f8f0bee2ba40c78af50cfe21741bc837715a22b546b486590c8a22743048ae515da2c3474e86bf09ca3932700c0ff1cd13796048808f011a3e3c1bd8b049b8f055c707850e9b7736ec58285f715d2063c57a8de50c12188c6e38ad09bcb17dc574818f15ea19fc6f28a2310c137966dd8b050122023c0468f8f0bee2ba40c78af50cfe23545448a431bca2bb42d3884510862bf458683230d7e39344ba8f6d0ede37826f2cdbb1b39371e7088d689b7717dc574818f15ea306e310867f1836214a6bec3d300252b7606c83790681234e03580fb015a02ac04688d2913b2b7444e839b1bc9234e6b48ead02ad17de2fb8b051afa023c46980af0156371c64bc28b1c02099256ec8d515f202bc0558dba8bef063c57a808f011a01ac0488e4b1f1e17dc568862f1b46325c5068a0b19be32b47468e4901ea40544318ee7079a2b745708c57078a1aec206842311022c32724c8d315fa063c2fb88d515f20244047808d1c963e3c5688c970bbe12a442885db1cba198a6ecc6c31a5917de6be917b11aa2be47248d7d1bb208ac4d988d301ca2bf405680ab0bee05826eccd7d22f637646be4e4b9afa235457c82371c96395e078839306a5392e46a8af911a62bf4725818f15ea2b4431788d515f235f411b8e570ba60d4c8c283549caf235457c8c0d1af939264698afd1cba235457c84a31afa303446a8af9094639242ef85d7003e234c57e806b01ea17de32785f69c93235457c84a311a635f4730875f1cae193c5688e49192f063c57a917d192e288a8bec67b10c1398673088d39092234a64bcd0d20c1234e5868d7d11aa2be405780ab11a62b7464b8b0523022b345178cdf1dce2b646ddc2371b753b9e1e98862992f325c5728d7d11aa2be40c78af5015e02ac047808d012218ac8be83751dcd45f66be88d515f23ac48a283cd15b22b8411b8e37871a0d3a469c18f15ea2c3464b8ae51afa235457c80af015a02ac047808d012238dc4268aed0c26211458289a50cc6047c8bd828d02ae085c11b80cd1f1e0dec4694e37909a063c047808d01221bc474688d515f202440378d2f1c75325e6be88d515f2063c57a808f011a02447398c97095245f42688b050c12193c60684b515da2b447c790611416330c4248b0d1bc71afc78d4d7d91aa2be40c7808f011a02440378ad522fe2bf46f18b050f222b9471b917d09a234bc304864f09962b442989109141a337c430867b1d1a19bc4248d7c9bc72b548bf8de2a303) (ReplayFast.packedGroup 6 0x3c9a8f0c3811629433639690cd0e45477e438886f0d5642728eec2cd0569476e115875ea3b31a9479551d784520d3a8eac87310de474e3f2909c85570aac00c51d187ca0f8c03c51cf90ea47361f891cb87de01e28e4c87310de0fc467351c7912e447236bc34f0dae0d52897c8ab225d278e3988dcf0f82278a8e2c4bd1c25470e43f85731b1547060bf807903a20fbc15183c2a37f200c4028016a37b46ec59e878717c146ee3bf878d167d443e5f3878d168901ae035910ea26301ac898513980d644e289dc06b227544f6035913ca2a701ac8a9513380d644ca897c06b225d4476035911ca28701ac8a1400580d6001284ec06b2139339e0358ce694f701ac53d507780d641da794c06b1e513dd60358f74948301ac5204cf380d633ca218c06b0861407e035901e9edf01ac7b74ee180d63b827a2c06b1e893b660358ed8803301ac00c401780d6005a00dc06b0035116603584589d4301ac7504d3780d634da759c06b1d653cae0358f2a9c3b01ac70e4d8980d636226bdc06b1af534860358d2099c701ac6714d6580d63592516c06b145933160358cc49ad701ac6b54c4580d6311263ac06b18e932060358c8080ab01ac02a405780d6015a03cc06b00f130fe0358c3e8fbb01ac3ee4c4180d631028dcc2c722bd3c861e483c303a23c828acc5a722b2291a8dbc5a90b5631928dac809099e1df28d9c06b011a005c00d8019008e1df28d8c7cf0f7146be035869b0d2e01e28d6c1a521fd321e0788c86a3570b5c11f51a980d6427443891a785b20d5247cc06b003623e2743c06b0dca1b9c74351a580d608dc67a875f0ab644f28d1c24d17ad4536035914c990f01ac87f8353190e0b5c0d68406a34303b41c78350a33f19fc73c519d80d61f743db4a7f903629fa832c06b003641928cdc1a11b31466606281189e5f07647975197803e00742588077047d46562ed85df0c8e12ba8c9c06b0d421a9403c51918c26366a8c2c6970ced46063dd87b506020ac28bfc787165d45f60358019002e006c4e4517b85fe0ac28b8c06b11523dba8b5ca31138a1afc6f0867f1e2e29cc3fd86fd1d5621944308c1d0a820b1c61d510980d612a4820875b0ebe2ae42ae82d900f143e61cd80108a53008429482b2a19701ac29280790d2a05b4339411781fe045c5a88e691922308a6ccc1cf1b3142ee39388270e49420e0ec81d10ce541b60b983c8a0c71dfc5ac505b8fe22d6a808c8b722b93f8e0fa872a9fc3109c2128f8e9fa30c742324e9f80d620c4417831d0b423a7c66288769f93045c0494fb783aa032a7d7c67f0d7e288430585a7146228bc51a8e6313aa337c4e38dff1bea17bc43088651b4212440ca84c10f92416a713c8371062162c3df8e270df93e0e8b3806b050201527b0c39f12a13bfe2ba8e249da728bc6114e4388260cac7214ead88260cac1b94e778222024a739c2c90641399e035871503e63cac41a4e4984b20a22720c9731c6728bc4424e2b9c5639e270ac60b1c99383e2c1808e9c130b5c1e14e0180d6168c32980110e460e741cd80550a2a144c23d89569bfb0cac5a44de58a9e14c26eec5a71ba744644304dbb96de087c5974db98cf219bc0d0817c9b6301cc35c4d99819205f26b4c06b002e420a698c6f9178d337620286790cde0684652c5590d71325e2d3860b1c26210426084bf12ba319a63dc6530a1528f619185a702120364308837918a625544ad8cb91a16266c2e3867b147931266248c5298d301ac00c801b002e2822623c4df18671444289855309612c363c18b369613014c1464b0580a60a2a580c305011b01ac0464475907611d2041c33101052bb61918aec8d6701ac0ce80788d5f1abc03a86b295fb18a46344af9805630ca57ac03f21f12bc60158dd2810721e40414247807a091a576c3791bf92ba6052906295cb29d47d74ae18fc2428256ac61d22112b463099010951311c47b04a438b0e3b4a46ac63320d1234e23590ca913b210c720406585820192302c2fd1fa118062be8db08bef08447e4418f819242ea058c5110aee1452057c06b0032005c00d89e0815b01ac00c801700362842048c0e50195023e0358c46811b00647f1406f97662ff47348bc280db008411d406b8122023c046806f1f1e01b4035837915a101ae03683750c022b940358b050cb23662036c091011e02340378f8f11aa2be43008ae500d62c147398ae915c2063c57a806d073a2b44191862301b2227458485f70cfe1efc3ae875b042e120c7db8c6a81570f9c439406d815601ac5828ae1015e02b40368b0911523772036c091011e02340378f8f0646235457c860115ca211c5768e7315d201b42fb8b010f7e26a43ae88d7042e08ec635801d11a62b42055c06b160a2b841cd8845148501ae0358e3315d101ae570806b15aa39240c78af50c4218045728091011e02340378f8f015e02b405585f70cfe1efc0588a0d141632e41b38c2f0c0a0c8c5448ad107320a34145821704860d0c0668eff1de12a26048808f011a01bc7c788d515f203647f08c6a948702bc055808f192d1816048808f011a01bc73340b1831e2bd43108091011e02340378f8f01430dec429406b913a2c240c78af50bee1efc5218ae90c420244047808d00de3e3c1c282670c022b9446a8af9016202b4055806d00d61d743ad823b0906007407d8a89141a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c7681e815d073207ea98dc81705421eda98cc17701254c5e5f393158efe2fba989c233069d4c467738b54a61f1604471530d859a0d52985c1ed215d4c261e983b6a60f0aac3db5305845a4982981c2a50f754bf60b6817725fa01e2980cb8f16fe37845c152ff8cde4bdc33b52fd9fda024a97dd26706a94be65e18bef1b362e826fec3231bf94bde0e99266a5eb2c6c30c8b16a5e72f6c593862317614bc65b2862b16d92a462098b76824f0584548812702b94bbe81484af0ab219ba976c69912ad4bae18b8834a5d3005c0be52e78d1e255a972cb851cf22e22971c39106a14b163678588877f11f43dd926f182e0efc33c81d925894b861bd8b56a5bf0a9c3dd52db88664aee0ec92baa00f401c5dd5125a5b6449421952dd831e181a96dc43303aa076430352d997862d7c2268b28a5af07546b440158df62db45978b7916922d945b88b691626093435f861300294b565ba889116b935964548d64a5a71a5403c52d19766169c5e152cfa0b6308a966c1ab035a0d5295fc09b257d4b2e5b48109162510fe21f84410e554b26314860f16354b1e44d8d64a58b161c00d52c387a62d2a960d1e506a1482e183920aa57f027421a52bd97ba18545e152bb813607444718678a4ff0c7493f52b98656456295bc1a103a205f295ad14d06a94ace7828016a5630e0459052af98ae4a4c33752ad802e15fc77752ab97461e145f852a9a3ca1c1a90bc325242d4a9e30c860f172129265248bb4a54b153423e84ac9f3b3e7459b52a3a3ca0d52950cb7516ba0c941da4a49974618345e2406180c2292294fcb6516e24a763c48b2e9ecf1cdc7b38a66a5371bec5bc4c9b9936295294ccb8914ce2e1a94bc09d08594a563f88884a527238c23e80969b7736ec5a4505ba0b62d62948cbf516be2f0c5f78b290fe21134947c8d111094a361bd8b609a830c9464e8d40a51711ec26b528997ea1fc45f7528787260d42942c61f17714a0e6028b8aa50312f48f6527f915a20d2933c0c724cd49f603a8077080d43968728be88bf317e426b527b97421e145f75279860649de1548214a4eb10a42158018a4e72eac5d692718f062cd2937c30705fe1eda936c8b7106941c68388bb4a4d707640e88670a4d32cbc3c68b6ea4cf06740be526598122e7c5e0861317b5498e1928d40a4c3098c10a525f8b4e2ee45e0916516a149765d7873717593fd65fc8ff51689468e8d18b3aa4b7331443a525996d2169c5b35241a4822eaa92bc38f21fd41468288bf2a4ab2f8c3f88be0a4a7227c3915251872a475a927c395069d49365f38bef0f062d12925cbfd17861afc5ee5243a4862eea924cbd70d7e2ef2740ce8117c61cdc5f05247978a2f7c71e8bb4a48b2f0435f8bda9807300c5f2498b97be262c5fd52438d7e2f52920c67f17a948fe91f92411632185c5d452418c16184458f523f97722e943118b1aa47b0c8c1b5523b90c248e65be867f170548de28290c18aa612b27e1c17303520f224fed0c1128210647e1448780e6069c0d59237035a19ec00b801b090e48e44e48853065628345058cdf185e224450889fd06a20e3c1c689f5139648ec20992091092212c05780231b8309346e0523b802e006c3c38c53247548de00d8017008235a4304815913ea18a43178a192326281a243c01b002e06ac0d6923910a6068403a913b090e482421180ac890f01cc0d681a107920acc03a913b081a282c6568a0d19be19ec00b801b10c221fc44087bf0fde1aec3da852f090e1a54503448780e6061403a801b002e00dc4cf8971075605cc339867b188a1a6c89d81ab035a31a450c840d0c4248dc36186c52472377c5058a151a1a32b4617887f1982306c5118865058e121c35f923b93c225ae42691fe890f1fec60e896b18760f742438323204231941b5523986ea0dec1a889fca46f22045188a2f146a343466f89c70cfe18846ef918910ca1bf41bd85432371341e1638c3c99d70a9c91b807902e633ac15682af0f6a19e433b87bf0d761b343718c45152a44ec904801b002e31a42068a191a0e281a91bc2a700ea48d603c85251db148ce3db87d11e5641b68a6906ca4630c0c21941cf839e032408f522f80ea01dc2044fe3916e3f8a838c6210c1e2f7c3668bc4881f103c2088c1c945b22bc8388a2ca4130064904509f916e427a916c5530ab21cb2915c3fd0fce21c28bcc9ad12aa45e2914d0a911c619da664c5df0bae03343048cc90681489e854867711c6177a813ced91e56409a912cdff176d488e24c850f0a961202910c07923ca47aa724c2291c9135562d18d54a43f191c884521d845631fa90dc63922d1486611983568ddb03c4376521787a63b9c90aca290769484e2ee8ab901e91c2e387870b0bad48461898282a41f036400944d589aa011a906c6290c4a2c5a905c2f91069482600b801b1405481e41b882f05aa0c82902c92b11c9480e40388a1112548062969180a3ff006c00b80190045236e46d8050a3fb015428951fb80f212ac2eb51f98aee135a8fbc64b2326176a8fac4cd0c0d432e36990caa3e720148f8c315106547be1cc81f502b502d688b8c6b15da19fc340867d044202d28f6c5a71c25027e3fb809ea3d703b41a851e987da34e41a880ed1a41479e3148da2a3cb0fd41f98078a3c719cc33781730a4a01e2633c8bd12ea1ce46334f2787de) (ReplayFast.packedGroup 6 0x51dc1e254c585fe0f12a61c325128153061668c3ea97f0c5c4028e66a97b25741b854bb853e0f0a913c6991b1236bc4378d211c3a067c91354b98fce0fe443b50c78036431a7a4cf2b100a3d22a5bd1d1083e1182a5ac01d01ed52ce1c68233050552c65cd8edf173952be5b6832516a952b65c986bf172d52ae05480a50e0952a68e8945ca8cb526ca3254a38636528aa53c40d294b0c7c1c688b723ca1172a51c38d07e622dc22e54a18d061f1c430547f8fa651faa4fc3e9262552765ad83d316e5526e3e483d510c5526686288e0a92f4fd4a4b8018a40300849005497900a4c1aa4ac8b711ed524e5b6889116a9524611382a505b9523e1cc81f508c952362968a3ea91722dc0f688f6a9134b4c8f151558a4a4552a43ca190cfe281a7dbd4011f6e005aa42c52d27ea4fec9f154839b5a01e2a40c1730cf141b68368078a8ff0fa418d82a728fb08cc16e547b91f205e486b9418a8f3455476e852523a137ce0348c3b132e30742c88df2a8ef107c21088f8a8eb46bc8f15473a80e01e2a38d14d28b951be3e885250b3e129434b855ea0cb005c832546d8b3e157aa35d09d10e951a63b785eea8cf34b47bf8880a8cb41147bf54638e0651864c98590a8bf4cf4573862115e551761e283c302e6516a89ac9932269516e1538078a8b331148f14df987b637e2a2bc2cb1d3125fe344914910c914f629e8471098614644c7897e8bcf15bc2f384730985515645b945383ea3552a28c3e710ed513e0e3944d833607daa25c5a30c761c8aa24c32312e5511e86987aaa88b1a3c888518793ca337c73c918718ed510e2648046a41b483458c8631172151062d08078a87f2d943128b66a87b2dc43f88b72a87703ac2ef5439a87208e46228d1aa8730b5c3ea8231213a14948c054378da619caa1ac44b146550ce366863b0c0d50c63278c12a85f18246008c13154950b60768356a2ff45fc5b8542b834219e2a14d419235e3f4aa13c37b169950961bd8b4ea80f03cca03496592ca28c41d9887f14bf0a3c52f542387a60c941d951038e76440aa10c6c91109507e347937aa83b0dfc597541b8f620f22616c3e3185950668d78672a82f504c5d05415849a0dc2a09cb910cfe2e5a9f6d3ed184d50464068834a81f0fbc622540d9a7208e4622540ba29a0f12a04ccfd10fd501e8d785dea80b461c3d154038ce619bc0b9852100f1461e33d9186a80305ec62b90d7078a19e48d792d3035a153c35c50598bbe41642eb53ff871e488247cc01711f14ff600c801b002e47fc30c89fea7f7201489f52d38d224b4a9fcc63f1fc54fde704823aa7eb14ac40187b4a78b107c9e253f38bae177c0788662a7e3435c8d753ef85ae46ba9f6c527012d4efe293801a9b6301dc6d853b9a77e18849dc53eb878a0f2417f82b2a7d3340c57253e785ae102a4f0c9e1140a1e1c4e553e587222a329f1c01b02f219e29f0c80f11254f7e2098b8ea68301649a05099a13201e29eed14d27054f6e38f8460a7b3093459a52c58b364b129ddd2b505964eea60bc801182d4f5e02380430c0d4f5618e91d105b94f4e8e883c698db0fbc63653d1973618945d653cf82b20ea29e6ce2116ee2e845f78bc317ba2ecc25e86bf065647b29e5c65122d14e2e9c58bd8a7930f841c893c787860bd422e53c5862e11829e1c60d0c222c5a940cb9917562eec9408be0a5f7400497d53c19762169c5e053bf972218ac5d45379a6f221f28e5c875093e472a9dec1091b654eee8a683c2a77318945cb53b78b4e366a9dac37f16614ece0688a4f265a006a9d8c313274d4ebe5df8aed16494eb60f990aea75706a406553a98cee0ef43dd53a784ae0c229d2cb3f0fe22d02975c80f11424baa9d1c66f0ce615349d0c17300f14e7e93b825d00314e761518214a7372fc49cccb470f122e8a9cbc8b71dc54e5615783caa7270f8492b5391970a4e3e3e08b88a71b0d540a7834ea71719fc5d75277a4ee006246ec3e1217a2372929c6d124a52b2604e8ac89347104c4d18c22a7134bfc91488e3250b026c9334e219c422e4c9428ba4a70f4cbc5d65385a6762f0a997d32f17dd4e0e1aa834f072e03da9c0c86526ff4b0c5b1537d82123e4297ad2f5214a18745c9537b8c9645a252bcbf5177e2f6452b8baea6f32e249bbc7f1170d4dd67738b58a6e70d4c22483549c6f479471b4e558d7639529b8c0c900854dbe5bb8b6d0cfe2d9a922d24517f53fa67f48bb4a6db01e49b5c0ef23ed293e2958a4ea6d32db435f8b68a6cf0b4c2045365921e26ea9b1d1f707514d8629586cf0cdd4d7e5be8b8d1706295c5bf535d8ce619dc37288e2a6b706f40b35359977a381c5915357977e381c592535597522ee45aa8cf1163d4d4e9648bc11762184459352c9a5922e9430e8b18a6a30edc1da82e905354d3e0b68078a69b2da499d8890a697005c0b89349a63601e29a3c6d1113e4cdc9a2c801112540de4659036a68732645284f43833e3d0a9a0c3a302ad4cfe5d68ba5175246445c84f9783523e5a99ecf7715e54cee5dc867f17494ce622e84610732254a99bc8e3261e1b944495335a40a088a999c10b15e903160628042a6630ea4546532f8cfe2f5a996c7b506021eea995cc2316dd4ca65668b70a64f3b9c5ae532586f60d02991c017015e00643bf89cca6432f0c5d98b5f19e22ca298fc2270429)) (q (ReplayFast.packedGroup 6 0x485443255db86a2052493381d108bd337666e88b3170e2e0c42395daabef1e045d04c61907e31841a855f58f022dea741ce831755576e66e88b32bb557c65a583252be22e32accd599169957ce3c08b16abe34e0451195dd92ea169c5bf4cdd99ba5772af7d5b716dd57b63c18b2eabbb211caee55eb97d23fa4af4cba30e5e579e24795c2abcb57845c355e38e5e4f32af0cb7b2bbf1e045c255dd970e2e0caedcb6316fa2e34aeb8b8eabb30cac88c55d788262dfc6898b8514b22b7c7d7559dab3a2dba66ec67b19ba0dd41c8839b073a5714adf88472ba5337666e831f27cb3a4caeb86b89d2715747494cdd908e216c3048cdd1d0219ec9f28dfd2ba235845f4924325014f9666e8dad0d7215742a785550cf220bc41c82fb1032026c933817d003a4f9266eccdd063e0e6caea95d7835a069c23255d59e561ae4749c555107133764238cdd1bfa19ec74995d106ea0e74ae98bdd17522db45aa8bb9163e0f4c01855d39bfa480437d9259169236ec65f8b12a4432ff49108bc2aba337f442d86592ba22f745d48b6d16aa2cec5dc8b1f07a60ddc01855d19bfa480437d9259165e2d246dd8fb5162548865488dfd15022b1c5838be7168a492c5af872f06ee325a900c6fb16cd3a4e66e80591d260e7400a4e939b62216c32e8e930d7254dc91a854f100a19e48cd954711da055a749c1ef035a06ac22f846502ae4afc18b92d699bb36c41c8884710b63374749865900aa36b479586b92a6e48042cf8e9989be143a6d6c3f51b593a4e42383911b6219ec32e922100ea1f442a78c4b23021eec3f7801d1d324e0c1e68e9316e22fbc6c28bf09d273584749559bab362e5aae7d24b25f157363c08b4cab97007caba8678ab93067c33955c7a03e539484e4c719bde1a4c6388cc4ab8b1bec5b855c3a1021712ae0cbaf177e39a45ec55bf97aa56f63c18b3aab7722949158c4523a9474e8e98872ab73103422655b78f022d92adac30304c95546aa88b28ab672ed45e2803116554cae9958be8ab631a3c32485d6ab5f12f42d394bd849a52f2ad6d1e52b57534c22f55a9823a032aad3c2d105a60d52ad2c5250d2219baa93c0172a4d049e07883970ca2049aa5ecea702120df4a5e89b4ab471e3c59b51238656448aad0c99b1331567e1078044999b12f4666559d96d22d9c5b28b6d26de56626f1c4bd1bc5566e3c48b3aa0fb41f459b530197121fc498055998d7e2882acbd271175556562098b66ab270cac5b75591978a1fc45df558fa0b62d82ac6cb9d0fe22e8aac5d25517d156265d787f11769561e5c887891669561616882d708c1560e9699548ab031a6421854e58fd2539267bd54f29fa33daab1d56311253b8e2d086911dc555fe2d091e4aafb0ddc5ae519b8cde466c33c557b82120df41b754f781b653da86cc10b01a64362abcc425084e23e26eec67f1bb93e167c28bc0aaef08e43b055758b0214c2ab9d15916fd4a5e04d9296aae3026c00f852702fa19e2ab7cd1b0ce655b616b956b833e01e27b7c89b1edd55a65ab872f16b135066a08a1caacf2dc4ab2c78516c9558e347953caac34b4c3394d5d902a357272fd2d3219619ba064c0c91cbe19e42a78672a6974c1c9a58094aabf14ac51f5405a80a2182aaed17d015e006c00c91ff002e28644e6832b0b4e1cbc4a04407987e0b34203555b839607540af5559821a36fa960c38d2581312e2928c4aaaaf10942138c68aaab0c6422d555396ee2ecc5e185a706562502aa8cbb31786437c5af554f901e1094449554d88565004049554b8fc634dc0b99418aa9319cc3949547838e066c9745515847246bc9f94cf799ee3b8c33785a10b36545267bd2d30d2a1a443f1831d19ee37b2aa2c51d00f1550e2a78678aa832d9c9ec8f4aaa7f3e3c1e9917caa7b19cc2ef81d124cd54ee93787b70bee1d82896cc450fce44b2a15c52b2a6e50ac61454dd8a5653728cec7cf233954e62d786c118c954de79593f4aa6b0744a8055338cf619daa98c32b12e554be1c28a98aa5b2ecc3078bc2aa572e945dc919f178554a6196832f021a2bd2a93c01900362732a92d1c7188a1f9c1f78deaaa3b54745cc53f18cd24fc2a91d38b17e954862d78c64aa3f39e45c2551d97c22eac9db8bbaaa372e445c98b4d0b4e530aa8ccb7116d22d9492c8d9aaa2f026c04e880d085a224a6f6d2e9003637b2a8ad3bf0a61544e972924127162df48cf8b82aa231b4434a950f83e61ca2a86c39908c5121e00c8486aa1710a47a28094aa13283466f950796c654169618862aa0319cc93385dea33b4674a8053b38a5a4ecaa81c6fd292554066228de8a33b01cc400919d059a37aaa03c073280d53fe0769286a9fb109c3738892a9f7044c0214e5181de3942a7cc2a729d630dc50154f781a62be2a7ad2ff0bbd31063ee869f188221caa79d015245153c63178629175153be33e85cca9db2d543178b10a9d70a9c73754e985fa084c13254e78c9e175aa72c69d10dd538e28e852109bd538632a839301da07c44a854df846601e2a6eca3f28e9536e5eb8615177953665ee862f1651484612b9210a9af286c1414dbf86f636faa6ac2af0429534e0d181a506a15346348859d0e45533e70e886ea99b02ec06f54cb915a21dc23281ef1a4153263279168a2ab1f448aa54c7a92e482450182ad1cdd3f960ec8fe4a8ef) (ReplayFast.packedGroup 6 0x2c44209905f0c2204244aa89ad06da17cc1ba84bd10b6194c5a6503987a6169c67888b508263124592873720be21044aa896724c6058c81c95898ca6567281cc85b21f20dd481c8b0e989303641bc8c48934f37f45d68a6115ce2a9c5a79595175e562458c83d3089a0de44aa88bd06ce258c82f8a31216a322ca1185ad110a081414a86c70d92307a48ecdfd16f22ed45b0891d16560f4c32985a306f2269c0184f618cb23d82af5d5eb1769575e6fe8ff902061d0c4218cbf2bae2dc453a8abb175a4e1c5eb8bbd16b22fc435f8f6d1a8532fe6fe87cd0eb61d7410b93012bce57bc37d8b1316ce2db49b7925916920de465f55ef916643e418f8505107157ae5d48b4f2b2a2c646a188d10899579e32c916cabaf37f442195d716da2da492c8b7916e61afc7c955d782063fe442188b32bae0e748b686592bc60c7c37d55e3a7ca19bc33992a51ab61d6c7ca8d37106e3d0c1838818abaf1becae8c8b3063e0e6c9f2866f0ce6356c4a988e308ca1d6c0cf8d369ff33fe45c65301a60236da94fc6572ba53fe60818ff92ba2210c458956d137a52f494f95afa97a4e6c2098b8716fa2dfc58a8b7b2b5e2cc248ecbf117ee1cdc48e49bd8cae26f2a26c729289a19c2ae8cff92ba2040a6dbc7cd0eb61d749528db6aba3210cab695d116fd574e1cf885aaba337f4ace88ed039e57445b18b7d162a2dec5a592c302120de401955d19162195c42d839f00b205640f881eb1a6e05f43ad801f254a283c337559d8ce619e496992a52b331f8c3ad556d9162194c2d1885b0e561c8c0fb81f125a6546e6408d3705a220e27fccff9171952f61ca91a4a95f1f343ad875d254a08e41189180a6031f343ad875d254a08d41159180a5cf4a943ad527d846231fa891d2a521e74cb42fb87ba9ff3040c4218b7d1ff22db49b78b7920272da435f860b24b234f474d4ff98206210c5be8b8316fe3e66305867f16fe2e3c2d38d3d1a853e0e5b6936f16d22de49c086bf1ff22872742ca23143a32b49808fe917ee1cdc4ba4e71a47e2df45c1867f1d0a57c43e6883b0eb6120c7384e858cfe57c439b8b889ce339c49c04107835e072c0fe4103908e041c5f38bef02063a14afb8e01916a3802742c1070206210c5f38bef2bee3556458865310b635540fb4cf1916a195c7cc463d86560f4c1bc90f2820f040c458863d06ea404c0838e0107220e6c1ce88471bfa35845b78bbb16ae2c845cc810907a600ca083c847020618f4809810716de49646788657073e3554597878f16c933c65b48b71162633c45b28653224533c6308848f097a1e247538b2f135a0e5465c8cf11691041e5c38b85020618f40838f831d0a0e7c6aa95a317253a167429123908607da7c1d0131f0657d46aac8b10b46355439181510a2a144c23d92e69f071cbc1ba884303ee448caf941f79162168c3958723034e4b4c0fb809b01323e0c910c839106e1f4c40c4107820618f480986f5020e194c32b95f30e5e0dd44219123923a104c8918dfd072a357a891c5a70e5e394a809c8b1175a2eac5be8e010736357a31ec1031162216c329863d1aef57bc5b8463d9aee18f2783c31f05160a3410791ab047e119416c8f069aef040c458885b0cae194c02b8d751aee2cfc5f0878f173535de08188b110b6195c32980571aea210c37a9013175635dc5908b9917d22cf42d38413097a52f2809c1031162216c32b865300ae357c6bac31f05160a341078265060a0c0c41b872108c524767f48ba3178a2cac25e91228c7b2e1408188b110b6194c6ba8b871162216c32b863d0ca618243979013123a19cc33d832b16fe2dec2d395e6a02722c442d86570c7a194c6fe8b4b202648061bc8b14a0274b0c39795f301b20d044a387812a3535d67418bac8207210c0814d418f062cc2083c7811ae9040e0838103170533763c08b96820f040c5c38847020d313eafb8be6923b03dc1a8835324fa55b2098c2d700f1041e0818b8d02062df45c795d716c5040e66e95f902060dd41cd839d2b8a041c5ee8bd516da2f7c5aa8b3b23462a642098c4e820f211c90092210cfe574a081ccdd2bf222cc42d8609108e35045ee8a6d15662bcc5ea8ba916da2f5c5ef8b55177252bc1e9872f0b4e3d7c4ba8941121a26b451189a1128e524c34486870f02505c32c8b1f26aa03640838d8d068a2cec10b822115f20c7c1468c3b0206012448e81e50261350666e88471166216c30495f91a822dc45f78bad17e22f849c38b592b8a2ef492483250b4e0c7c3a48e27145e3efe3f78de09a8322cc42d8cdd2bf219cc3378dfd02c635049c290130cb2254c7df8a81158e2c1c5d98be717fa492c5af8b2915221cbc64bc379192d3efe33f8fbf169d404eafe90129a83058c459885b0c123504ae88659063e254c6ad846508c6067c0e88409011e0b5c1424d419a82404e5f395e317f935066fe90132bd65664ace84131a822242acccb512b322d5a809cb67176a2e945a795fb0d7e07748094fbfa6de0c9433f83d3176a480418f8463081a3efaafed4170f024902afdcbb316ce2ed45d2920107a61afc18f88651c4e118c50e87ef081a3342afcc8b30722211c42d86730cde57ecaed91e50a4a15442a595f8abf7197407b835123ca14942a8859f2bf31474417883905f6206207bc0c7033a03da90ac16307220cac20995db079a))) (q (q (ReplayFast.packedGroup 6 0x31c63978be50e6e2fcca9d8bfb0f9a22dc5ba8a7b17f20f4c1928bc117620cc46388fd9164e514c9804c719342398c64e8a2319ed02f6b0e91bf020631c45f28a2d020602f45fc5023863208d458440bd82062ec45ba83251782169c42089671282251c50e897518e22f948df8bed017a1f34a9d8cf717f53f6606c904b1fb20d1267bca3116ea0f4c1928ac3160629f4198886325aa37e453989650d0e3dfc80e8417058a0b0448a9022817b040c5d88b75064a2f042d389751462250450e8bed15862c0c53e8bf3017a2fec1e988631bf2299c53987c50f863dfa05ed1bf2c3a040c5d88b75064a2f042d38941128e28741e98c7117ca2fb456e8b27017a07d445b925b0e522e7c67b857b104a55e4231878907322d0a638d61d237e040c5ba9605115e31c2b0ac44b124958161928bed17f20f4c5d88bc10b4e25044a389a1116e1e045cf9453164e036482587530689252632a85a3129154ee3e6889f1002224c41787b52a76168c952525b8b46195492951bf82062ec45ba8bed17820cc460096270e5e1cdc5f28bf3237e163442e92c70faa376cb0f86fb0eb6129c11a8c4524b516365ed8ac3160629f45fc867f07a61cec39c872f0b4e21945118a1d144e398c4ea8c9d138e38f4b1290211872230c45f891b12ee245cb0a853f08ea12542f9858d0b1e103c93151bf82062fb4b13873717e61cbc5ba8331237e587c42e9604ac4f040c5d88b752c425872692c59f1a49589606d86810b8d588e0f48462ac432f6c5e085a7223235ac5fc561f97f256cc5f2561d82062e2a8b5c60b22d53b6e3fb8edaa63b014c98e4183803a060a624c3231891576e37a8082a3430fd48d040c38652030a6c0c8ab245629ac8ea4a2d915e28b46c08cc49ffb3ddc7fe4df39eee37ca05ac379016945ae460916a898b1854262532380364c8a783c8b71e0d3ede0bd8fb6a63b193c98e4475807e11d29e3c38f2bb533363098ccca6ab01cca4451c1a47e4d520c1d1c1030541ae11b906a9473130451c4e67883e4f1a675c84b19d51c5e38b8e66a35301dc8d454bf8e2e52fab0dc6e528554f2620f93c8a7ab01dc9ea53bb80ee4eea9c4c5d527114876010921c9d3f22dc74f4d7d864a35f2061c5ab0185544645195109ca31a6c7284f4980e63d229dbc60d276d542e40b950aa9670c64a59527f8fce49fa984c32526114ab69568c5698f7168c63d4c15870a305253dc8af14f552e645694b8aa9f2284aa756198d32175ab0bc33125054bd642892f48bf3160c2fc4529813a14a28b0c53922c1456e2ea915aa00711f4801513185b644c288cc3250cfe44644484b0987322c22b0ac5a71b4a1bf438286c103c558360d98166a37f46fc5b1560790fa1dbc8ac51bf8206581cb06919d0f9e2e2c37d8b87237e584e3bf8b84ac232fc43bf8be8ac1b58345b1560f8d7e3b7ab06cb7d02062e1c5a5832517162e2439b8c052ae5582e44b877f2be62eeab04c8972be5581e5b1960582062df45c18b8b171a2d2c6028f0aac071f349fa55fb816e4d42ae4d119270155ceab98b8aab671f54891c75b22461d72ab7c7d528721d728dfc75b0eba129c11a8c452add399674089728a13469459a427996aa2c440848e68828708e43ae41178afa144a081c84302062294ae495f301fb1f3c45288711b5e31141668c370d26581442382d313d2137c418880505ae4bb407e8e7b0cb2098c42d85110286052c3dd82150cd6032c02040fd914a36bc3e78871188a0b3461b92ed2b7637f43499605108e0b4c4f484df05ae0f3434f867b1ad603f45b193df0f7619ac37d88310fde20e461b850906ea21642888279042a01048df80cb01fe2df47328b55022e2d82732d5b31cca2592284c85b0a120a32ae4c103114a57ec6f7c6931bde21bcae48d20abfb2294af955fb820635acadd88a5108657ecafe96052c062d8ab02c69d0d3e3114690887105a657fab01ce7b0df55806adf8bd6abf7211cafd55ff907227a42d255fb820656ec6fe88431ad622945b193df2be656ec45295fd0df635acafd8b7cabfb229421855fb9d0235ac33d869f188a348418d8871106227a41e682d70fde2064182828506ea2d2cad9887f146231cc4ba83410b4e036458d55f98682530c4a355f3a9ca1f7c5204eeb9dd62e92081c84702054a764688f909ff357c411b828d05120c4c1324dad96e252f494e491d852e36f2081c1031ff224741c88dad116a33c442d86532be64794348866f254a15443ad55f3869e0d4411c80f72ac1561eac38bac92232e9491f89109b6b16bc6da55f18462450a6d6c1031ff224741c888432bf236b469b86b92baf15643ad5589a70e2c8c4488d1d21bd24767fc81031bfa575c37a8cf1123a2ddc5408b0717662f0c5af8b290c220de4084884317fa2a447c88c4912aa0f3c1e88cb921be4c842a282e0a3fb0e6c52d49a7934e2ed248eccf11bfa210c81c891d174a2da45a88bc51636104c1e980d906f20d044a38c2f193a3e7493190f902c6562281cccf10f9a4c049fa875b0ca6168c87695ef23f924764218cf1116a37f448e903915b62dc45b38a9b24b22d245b98b1320be184406c8379021224344aa89ad026a041485b8db30be635b473e824d097a236a81cc8b519e2210c48e8dfd134e40e45ac8b2307a6104c624503999e2210c45a891d134e169c6fe903916b6) (ReplayFast.packedGroup 6 0x17ae74288432b76040c35d85eb16d249645b68b7726de2de46af8d9796ce182c459839110b634f4b078de111022dcc3f7840d0f9a52bc76085050eb5357e5b78d7f2bd917ae08188431b2e1bc42c385790bd622ccadd86bb1abe2f145dc8bc3159a28bc4178cdf0f7e46226afd5bb0206210c2f586bb0b4e357c8e24ec191660e4441787e12b5a34da6afcd970206210c56484350de2161c2bc85830bd622cc1c886bb1abe35fc42d89fb105e0c743f093ff1d81357e2f58d970206210c56484350de215fc2c385790b0622cc1c886bb1afe216c4fd882f063a3b04af393ff2b36157433f86771abe48545f44ec18c1244cc760855b079a56ac03c4d978bd622cc42195bb0722040c35d81d903ae073422f8463079a365c5e28bc3270a44644324d9782061aec2d38d97238b2f745fe93cd0c161634775d5e71651365e18f81030d7622cc42d86090b4e3b04af3959b00b219fc0ab8865019a365a760c5a71222163458f49118b4e19fc4328a23143a289c73189d5195a271c6fa8fe71fb21c040918ec08bd7210c0818bb51dd61bc45da81030d7656544408a3113aa17ac99f95e7122117ae08186bb176a56544408a31117622f41958ba5238a2eacb018d7f175e4f6468a85eb06e547166bf92709dd722cc1c886bb03b207342319595063e22041958b3527b228c445e83731dd6404eaf3878917213e6619591c49d0b040c5a488431d0929ee5c380bd202629ec05e8843169656ec5be8b7f0e5e2e145c18f991719319e6338a3094f72e1c05e8a7b20272d245b48b6716da2b6c52a81030d7656ec5bb936f10862de474d8faf20262dba53dca7b16f940164d68e199972337c4b98e1918c129ee08188430d762dfc4d3c5a7171e3dec802458d8656568470340bd817a03f45d88bed16ea163436986cf11f2269c53d872f0e6e2f945f98f5f916e0c5c3e68805106129ee5e08bed0da22fec36986cf11f21aec2d38f5f135a4edc5cf8a2f062e3b143f784131109163607e8b7517da2f045d88c0114f6269c6b5858ca3db205c45083170f9a20c253dc0fd16ea2ec4b1089a7971603f605e833101fa1b4c3678a7b134e2dc48be872f0e6e2dbc5b9903916de2dcc1988e71ab1257aa4d3c6d10d9e1aecaee8c97134e2fbc1e98bbd175a1aec8f649a7992e20f4198872f0e6e269c9a6833119e2587c9808e70ac3f015c1988be717762e6459083d3276e26b41b38d8d1e0e2cf2b0ec39b10b558165768b2aabbb2e1c198872f0e6e5774af5cb8526022e22aeec6cf0da61cdc19895a32b8a1f345c455c58ca622c442d85a3197e20e43ae801905a209ec11d55a38e5e2e12ac4c7cd197d29ee05e80fd0d7629ec5c395891ad62fbaac4cbad177a2dc41e991ed99e22bb45914a7b817a03f436786bb14f62d8c5b38b6906624d345b284bd0c1a37f48f655879462519e1918974a1d71e045b74a7b817a03f435d8a7b1ad643aa9e1c3a110b543ae453869310e60cc443782db0802069419295fd16fa352c87593af97261e045dd50eb8b4e26644cd93b716f5352e32990ea94f70c9405e80fd0da21b3c36986bb0662352c4d38a7b1786169c4cc899b276e2e849a6ccf122e1496e2d393c31332384c4cd84bd1fce042458b4a7b8da61b3c36886bb07a60cc46a589a7064a33c453d934d22e2496a9a6c325178a2c6c5668cdb15b9496e2d393c3133225cc709899b145e12f4a8e8ba3207252c28b8c6530b4643e47c1c05522cd29ee3a1833114f63e0c5c980571e0e568a7c1c65321f22c3253dc3250b4e1e044a08973143a28bc4488df91dce431433d86870f7e29ec5d18ae314ba2a8ca334a7b916a194c2d190af14f600424d3cbb3174a3e0c5d5903919e2269a7c1c7431f0633c43a180572b0e3c1e1cd8f0721f13e0e32990f92b2d352e5be8d4b16fd3c0e44e885a9a97169c1928331171a26644a0899b143a4edca8280ad0f7e2dec65fc8b10b46352a4b2c315106103f605e896501fa32fc64b8b86997f03f45de8bad17ae182c5b8883b0d760cc49978bef10865714ac48f3f112233dc5118b9b1cc6275471e84e30bdd03f6198872f0e6e210c07e8c971e062dbc65f8b729e07210c07e83311d0b35fc37d4e7197ea0f4c9d74d7f91660e6c18f89fb0de2076478140fd90861cbc19880fd16de57f47c18b7681fb210c39b872f107a35fcafe80fd1d0135fe1988b7d0df635fc67b95e126023a145fa894f17b135fe1988b851ce22e3264bcd6522e23a0250fc837143e20c24b2c0bd0d76259455d8bd7175a29d45de8b710c16169c1928b8710862fc47af89751332270c5178a23198258946b5932f1ffa2fba4b2c0bd12ca35ac35d8c9716d249645b38b6d26de182c88b8b132bce5464a2489ac992f0cc464b839d1166210c37d831f13f61bc40ec9622992f0cc46b586bb1086325c6bf51bfa1be2caa64bcc97178a2f0c9a6911999ca2b3264bcc97163e2f741e98aec992f0c9488c8a81160e2b1c5fe8b291522325a88cc5a722313f667038b2a9aff57ac5d24c71802e006c6384cf78cb2014c7a386f103ae07346bf49ff802e006c00c89fe98e3006450c496596c602f45be86bb10860c945c78e9b2bba28c225fc5ad097e384a05ec10317da46fcb0e8965017929ee22a883892cb1cbc5f2873717e654ec5fd87cd16ea29ec5fc83d3064a31c4639841312c9)) (q (ReplayFast.packedGroup 6 0x49ca546ccf710a201ac28d925b2b761dbc508852d242a034404d867b1b624f8c11e83210d763cbc966914d0ab22a0c25a95d510ae2a3406692731996182cb004ccb8b4e332a67bc85100d6146c92d95bb072a51fc67b817b255a026c93883bb247e3edc9279153019a0f343e88525275219ec5be922b9bea398c511922aa55b05ec2198017255a0f1489893f4877705ec04d92711f6e0d347378f2f07753ede0bd80cb1d923eda938c0e30222032a67bc85100d6146c92d8a1119ee169c5be525b900a0ab49194cf78a5a146cadd885100d6485404d80d127c619ec35d8f2f079a45342ac8a83096a137467b923f0bde26b466f922b90ca2e3290ac01b086654dc03a9470a3a705ec8a683490a4a032c7648678a38b515c11e82d71cdd45de6258078877705ec8f194010cf20eec29294828edf210c3b751338fc23ad244ac23129a91dbe428806b0a361dbc8968895004208c46408075259a0fac0b9906d078a0aa4219809b0a6249aa44ad12d112a407a896c0730472320280fd14d00f205cc9f548958fc22252741ce19145d22563ad854d112931663f08f388edf2144035851b0ede580c37b87cd27f61d74118823918b251c48a68079077e10cc797809301ce3eda62cc525112b12842ac8eef142121a68a6915306a208e407680788edf571c1f688950e221dbc434869f188a50349c1817b1cde33ec14f92db0ec51dbe1f68d3919ce1fa43f5817320da33ec86882a918b210ca388c7d5281a1d7228dcb7f170e3a0c428806b203e57f43b7912d0fde1fc45ec87cd2c061d749fd87b50f6e431c16581790e2248d428d8f2f03ae4eaa3b7c85100d63a0c80f95fd16fa2e345a5884315be296430587ef0b4e2e3c35f87fb0fe22e243e696030dee4fec3da87b71bd202b424189ad03621c4471e85ef016626843b78af5064e250280fd01f14622e0c6f09038a25b210c5ef5119a1ae0aca80fcb7d0b4e3a0c7318b4b1706182cafe935f09061bdc80f8b88a073210c5c7501f8e6e519a7f3c8270eb5225644a901f29ca47327ccc68103c21c027bdc86f281e21c2760c42b1ef513a6760817b09d13dee0bc939501321b9c784954c9ed310a421580ac9e1314b49f14ec1902e0ab4a85852d0f793a0e428806b1d062294896911c9d072d2c5c68b7f16fa210c5c78b85170e3a0c5c14e85910221f420687ef1e893a0e52c8adf0b7f3ebc6f086bf0b4e182c3b585be9ce353dc19f4dad8a565204a9b4d5f976a2f7c7f48bfd1c3e19fc1918dd28a3702640bc86730cf2153c28d8db10d720f240d58fb70e2214c401082b28e2314b415780928207040c36986cf072222d43688d4510b652bc388870d1abe0c5c2318307106d357e40c84351d8134d608693329493040c36986cf0da20e4445a86bb14922eb45de80af17e2169c69a8e811abd292608186cf1b5a040c3678d4514924eba69ac317100a52fc232855723c9292608186cf1a8a1b4435d85a7149234d43978b99276e32445664a4997d229245d1872f1f3136b66a28e82934f269c37f8b4f16a22d6408186cf0d7633c49a690391bfa2d6c39b925a934f040c37f86cf16ae2d649a695cc8dff1bfc5a48103134e1b3c6a28dad16c9269e08186cf16e22dbc6a295b68dff1bfc4d381030da21b3c45889bd2b5e351645886530b46216c89c9166934f2e1c5bf95a316fa040c36886bb134d1bfe08186cf0da62d647c786ff0e5e1cdcab48e7116b51bfe08186d116c22d4435d8d35169d01ae05e806b17622f045f68b5d17b630042d386ff17f649146a2872f0e6e2f945f9956f17f219fc6f48d3d135a51a443e4d4580d61bfc5fd8bc116ea49145d88d358b4e325e1958f688dff325c0358c01017a2d745e08b750dfe2fb469a87371a8a2fca6f4c67f1972337c8bb8e3c9b2f0e348d24d4591422004b0194fd23da23e269acbb117b62dd437f92c717f219fc2d3832b199b570c2418d451bb91bfe5f68d6b06562f943978bb10b4e2f6c5fc867f2b86123c5cf88a10dfe1e0c5a146ff97622f6c5fc867f0b4e0cac4a089a10b8e03341c6831f25821bfc9f2859f0d763c2237fc5a7065625044d085c7019a570c2418973138626b4709858d1fce12d459380ff00a63bc428781dd0b161bfa64bc06b171529ee11b95f10bd70a3414482f704c9059644b922b188a474c6f4406b817a040c35d8a7b0bd620ec41e8c9700d62f5c5d68bbd265e2fbc305884317e2059465c8cdf0e9238f48c48d3517c10596517932880d729ec05e8e850bd6325c081872f0e6e210c0b28be717ea0e440354c678f6e2ab62fb875c82cb02f453d85eb1d0a210c3978c971076040c35d816516d22db49b78b791b2e2dba0b2c0bd14f617ac7428f7b1166210c39b872f0722325c41e883b02061aec88c8d7f10b618240b28bc5270a34f4566416582061aec0b24911968e2cac7ec824d06fa0424556416591660e4442d860902ca579ca578b9d17ee2f642098ccc82cb05945598a6d15e62f7c58f8b3b1472104c566837d18cd059633f89111a7a0f341eb8351019a171c4d08cb91cc6330c4e18a2320ce3f647f381651ff944665dd8be917aa104c3058d13199a28c45cc89d52bce381c5904f7b90861cbc1c8810324ba2eac035c7cd2c061d6c37894af094e07648f2806a8bd7040c35d85eb175a2ef42d3884317e2357e5b88f7b2651) (ReplayFast.packedGroup 6 0x2f1428d8d6b17864e145de83bb17761cbc5d28aab15d629942f38bbf2b221f048cf8e2b0f02288c5128a1d0d8a1b0c5c98e6318e6112c65695e70f4a21fc58d82e901b20de46d28c1d1aa640222f3c2790a362ef41dd8bbb10a201ac6bf8b0c877709e428d885100d635942f38c8f07c20e44118823911664f241dd93eb203e05ec3f08023077f12843ad43bb847208c4b0186f70f9a47fc1df83bb0125179e13c8bc50a3635945e18ba5270a2ef4428806b16a20c8c2f395911f6a2cdc1bb824d0f122e4caf38b1b01b224441e68dc5081a0f0c1e28a3b02e63202488cd2910c9220e8408da48bcf580c37b87cd1c9a4fec3ae8db723fe28ec899842102f24f4a29cc5e71a2909e642182790a360e44428806b07c20d440668d6b116614e45d68bd717e22fbc9c392490c1637d40968cb9081a270c88a845e8a7309e428d839110a201ac1f08351191e370429c827f166a515c1e4901301ed14e613c851b0722214403583e106a222cc9e48c8f1b82220c5ea8539111e0f2407b87811dd514e66e08bd510a201ac28d8279140e14e46b0488384f2146c1c8885100d60f841a880cd11664f246478dc11ad6182c441888f07920f0c07b840d2bce313c33f8df5134232b44888781025a2e8a488d58b1bc22fa2447c88f28ad220e305839107c20d440668c8f1ad633dc29c8c4f0cfe220c6fa9457047a26841e187d329f232b42dfc40d1a2514e61c883e106a2323caf380f7079235fca2b42799086370428d8d6b12223a0413c8bad17ae2d645f08beb17de1f041918ddc84f3244428d8d6b1b82214403583ab22a63a042d3827916aa29b45798bd517be2f645ee96010fe243e419187810c12417c492884112822e5c4aa89ad0896235c4d095e718ee470458f853906f204247038add18a6035485b85f307b242e213cc5a71d023a0c33f8d8b04f22d84191878112822e8c4d095e7237d09e633f85a70d7e28842df95e704f2440c3f88a8c9b17389c5ab4cdd99ba2f52488cdc10a3635ac3cb89111b1535fe6b588b3063e0e6c6bf93e51b5a478c339807700e61f4c1f1817927f620e4232808d0b4a2c140fc4e278cfe182c4598a71156e2fa483783230d7e0c7c7b68fbf1c4d362e55d8afb175a2f5c5ac8be117e22fbc9c385a70c160c8c3a48955135a270c5178e691fd6378478b8d1306be3c646c549119b82146c428806b1222454e13f95969223370428d885100d624445ea95bd140f35ac459831f073635fc9f28c57068e281c8f182af044e1f4c9ea49119b82146c6b5885100d60eac741888320de244435f90e2922319fc510872f1106182c2d385bf2bce09e44888323222e25044ba8acf151e268450e916a84f32b5c54b8b6104f226b44ea8cb919be45aa488c3231221440eac38de08b7f2d345d18ae314ba16fa837c67f0c16169c5388ab715ee2d5c5f48b3d06461afc1bb8a391eda445c6f08ea916421fec47895e72a3a4a044da895d2205220e6b588b3063e0e6c6bf93e518ae0d1c6d691e30ce601dc3e983e302f25174a4b883127f6531ca93840d133e25c43f786bf1f5e220a741cb5f17ce2a049258e832bce57da741cb07165202d619185a712da26b41b380b49b83146c428806b1aca370464783e1072208c411c88b310864f2474193eb203e05ec3f08d830eb620bc250809710313a0e42d82390462580c37b87cd09060efc91b882f0fde3a0c83791531bc228c47318e3d14320eec6385153940e0eec863506f94060eeca634e8394120eec634412d8cfe1afc440812d1be93706421851b1aca21440358e831f6a37045d68ba9169e2ebc59a8bb527b20c8cb0783770d7e28c47c988bd11762a7468a4dc18b4e37045eb8b5517b22cec8d1832320be0ddc4aa8db302121e2458f8eebabce2e5a6e0c5a70e86182c775867f1b8229d455d8afb16b22fc45f5924906463db46f08ea90fea1fdc76d88f11446398c4ba8ff1204241ba6e0c60b1dd6182c8a995e71b822d845ad8b110d7e04243b74dc1864619fc30585a71bd234f44aa89ad22aa1afc5a38b2b06ee37028aad3572c1e3f628a9c67f0c16169c6f48d3d135a454c35f9398a2a74644a588ba29f6b146c4598d65063e0e6c6bf95d12bce578a775c5a717de2d7c9258bf506461cdc4cc899b2b9e25b47754e839aca580c37b87cd09064fec3ae8e4d1b6e28ecaf39133093a4744737915322aa3ed46388e83143145568638e83140d3ed62d387cd0eba28ec3db87ef042e19fc71e89a1195a37845b08b4716560c8c7da515398d22824741c42128f13936459831f2bde3e5441c4e2d8fde4572546d11716491dbe7168ede8ed719e40b986b88a37146c5bf43bf89420efca38451b8ede1dac93988430ed61dbc28d95bb151a2e1c92695bf170a19fc9c78861143a32b4871960f17111dae421876b16f9386646987568ed72e1c28d95bb151a0e543b78b830b4e3a043058e4d171a19fc70c8a2f0ed62e3a726c60b1d064e3c5c6476b9c9a1dac6f04e838b4e3a045ea8be917ce562c33f8e831bc13ede19788c2951b2144035851b19ee210c5464cf7855e496c9198803003205e41e4915522992a3628d95bb0ede2144035925b19ee2a340bd92ad238a026c9388fb701ce454c42b91d329d60f1419095d52105454e92d92ad013605ec9388fb7019a48fc8a9834f0a4a0f34777867b2456)))) (q (q (q (ReplayFast.packedGroup 6 0x1eaa8ccc099223138be717887c896715642595171a8ae0f2288cd1190795420642280fca0df2d5c5dd844d164141b65e28b61089a2caa809cbb5237e2f127c1c2a70fa61eda71dc17b1c76315a783c7791065111e03a84469abf2d845fb8be90e62357a768c2a3079138eeaa18e3a9c031e8ca1a887e9aef046c0ff81da9843134c6104d6586462d5a6aacbab17762fa49218cce81fb210c07e4b0d9aca2c8a081c1032951269eac68b9a91db22c494f46ff8afa142a081c0770d22478a07ec84701f3008c42880f9020603f437f89a703ef22d44764103804603e432981030022579c2d1839122e21b3c700843f03ed23b61c88a5a850322d4329961d19e23e0a0fbc653116a5874a6891d112ca0f0c0b98a3b00f230b43ae4103804603e432988b10b46216c14081031a8a26f436781f685032c3436981cb0e55040e081802301f2194c458885b225e168c6bb8d550d9e1b4c8b38ed1050202b441b8839060243f44764d77916255b436786d32b8a1f8c69b92d302e6352c6bac1a50789040e01180f91162168c0818d751aaa1b4c586c4f3161a10ca6bad56d0da635d2081c02301f2194c458885b225e168c0818d751aaa1b3c8b38d771da34f0c0a88d4b0d2219a489d4d77850202b440288369aeb580c3e695c49a931d743ad82310472129c80f4c8f8e6e1e92524c5210abd1c665bf8b1509b7169c4b641038da63c2207cc02310a203e407e86ff134e040c5248d7681f3008c38c80f9191e0f841c8835109b633c402b80f7079235d4a2b44db87c2323c6788231047203dc96993eb0cee4a9437b40f98e32008c07c8421083e3b4401188b119e2015c6ba84db0d9e36dc2c08d4913d21f8c69b92d303e629fa26dc4db18e136de2cd86cf106e0c7422192d30e51136e4fa91ff13fe02bc7c790650212184406c837900960c8c126802481f3008c38c84db1da20c5c01188b101f2348c18091d10785136e01184db0e3236dc768ce111d2936de01188b119e2015c6ba8db710321b3c2c08d491a4627a48e88e839d9e34da6a4c31d25a619ba26dc719004603e4708912f116233c474194011a92046c768906f0b3620dc417831d25a61fb4a01851d09b535267418f0920de166c6a4882e9d071b3c369906e9c2322c4783929f00ad03e601188b119e2015c6ba80f90b4247447418e110eb93a0e2d091d10fc634dc41592d303e605cc7cb81ae81f320dc417831d0fc234dc96991d103e605cc0d787290e5a117ca1b80f923321b3c8094d7591620e6c6ba90f899cb220467288629b1f0ab475944db89b64b126a4d3551e55313e6278bee95db420419047198e3257924b2d13b0ce523b62f383c2913b22745b04719804622c438c86cf0da623b457691d312ca352427982f905fe348c41887e320d935266c7817301ee34dc9dd80790b4235246914d8f878a0f2c8a682f51a45259636988b127861c344b284f3161b0be441b4aed91da008c38c86d30d9e22c44de8db723a6259427982f9106e348c41887091a6e05cc33b92a50a6200847d04965a25e25940b98c8127ce38424b2d0db07961a541548677254a3e82476c0230e321b4c36788b1253e015c05683151a4648dc0b991c5004644bc38c86d30d9e22c494f8057161a02b447683150d763a0c6c784f32462259414587bf15d9363e011912f0e321aec458929f00ae2c3436986cf015a23b474183151a4648dc0b98d8f0f7e0f2c17e828b15db0dd45768b7d06462c445ac8b5116b60424308876e9d072ed45e2960516c12bb65c68b7d15da2d449078b1a95db2c545768b4a9b1f22c44b28301079523b63e693fa8e33008c45892150e3202742cd84331d0623b46c7869525a634dc4f4908185920b4c1e14e838b3622c494f8d8f0d2a4b4c69b831b13d1363e394944f0ce51c6601192152456493c476871923a6363c348869525a638ec8404d8f9162315c6c78e83046208e492d527198ae0aa414f925ba80602526c7d14d07d616846c7471991da44bc45880ad278656740b98d3719021d6c9f38a3b254a0f0c3378719241523b602c912f1162195c4de959d02e6073c4768d37190205643ad93e714764a941e1866f09e610cc17c871f106d493e01188b1253e015c05683151a4648dc34a8ebca46f0c5469b807912ca08d45808286a45722c437b87cd254a521450784ad0b421c8c32b944ca42b008c0bc959ca3a727fc057878920c90c3e18794b6a38b0f3472651c1854e41dc3dd517580ae0a328aad2a522a756643ad91158aa201e256ec32315b9440e010927ca10308e49ee4f099e1205e4a00939501253c2604c809b1e1141be4ff90650f1e549a809c17b002e032c72681a922e930f653c8abf15fe30f27dfca71156e2bdc61e4fb58b0a20ba7bdc37918d53bae132828a9d074e0c0b98e4c9cd3238c3b14e4da98a0f22713c839105e0bec1904de58f022fa26e0c69f1a4136b63e08b5a9b4b219443195230f8249026c5c315051535fe11f85ea9acb2c5c6b0c781164134a669b875a98833e445b14b0d872a29ea546c6791bca19ca011c8470045281e16b82408bcf0b6c205451b8ab612ca1ddc783139909e66208f7a8047210c13c8bbd0a36214403583bb177622cc2f38b51191e0f841c893c906a2008c44783c90f0203dcaf38b928047323c67b8d7f238a008ca2b823d0fa630da2f3c2791772) (ReplayFast.packedGroup 6 0x16842cd88e3280e558c03c87ef225a503c50689e5211253dc63b93c917d54f1e93d8357140e1a3c3378cd7113e38dc2cd88e32ac6203caa387270c963f4a93dc357140e335c0bc868f0cde227c71b85a10b3614c49df925388524f8271bc89f19ae1a3c92987290c96513a503c84b140d284611c87e30ec5281e4218a0710922fb45cf835724f62284a3d8a11278e46bc34b831d2bfe0b6471b940ca78f19bc33993f3271215342ed93c70cc528465038843109249ec4508b9f17da2d74508869b235e1a5c18e94032bfd28464218a0706ae284493d947b16ea2284aa78bf90cde19cca688163266e4c3c471840d0aea42ac90b547b90862284aa7842311262034a3d540d8f122d0a9e7c079255334dc41982d1190149ee5038c8790862e2a508c357112e5602503c84b140d277e18c89de940f4f3c5038697190e479434c8a1110920d5c4219265235e1a6c33d954f11420c74aff87bf1a6e0b64954927b101a37b4213845d06ea214c5068cdf10c2422293dc8a1106e287ca7e85751b71321e9e78a111086499450386990d2e49eca068a231a1a321aa8ac31b04660a32643c85306ea321ca07540da35e19ec89692e4a4f72124503869924f5380e2c58e02a79f281c34c88491086499434b91af0d3619ec9dd88a1063a49ecaff87bf1a6e503443053bb970e39be3c28b7a94230d5c50391af0d2e284421188a1063a224c40685a5185a20e2508ca070d2e46bc34d88432a2a173c2ea8a11229a4eec9a692b506a210ac0e7823303f601649e74a11940e545442192650d321a5c8d7867b06ae2124a83954b09464064508817b1c76572c33c857510660b241698e6eaa2b210c9328a070d321a5c8d7867b06ae2124a8f914d2a9a552ca8a8762aa9b4994aa68853281e0dd487f554d941a337c98b94792a69550e02b8286aa6b2fac73c8be0aa3f2124a8f5507980a541c429551f980a214cacc9507941a337c8448b872a3e4f265ce878117c54226a3c8bee940f212c42193c906ae19cc3378a07211222840e794d12712238c99b8d5b0bb610f418f84430cc653ae02c8156a9a30d5c339884327e6531ea9a92af91424f643398893101a551ca8085df0bae05b480a814f26cd4226503884327920d5c339866f255e4e24814930f11c6153404d85750bb6198c844912d290a01e4190817110661d6497d50899086281c95783570cde40a49ec9265109230144298a0d171a2e1c84494c58f0a2d32844cc0506ce337cab295052112322a957c84327b24fcc503954324ca177c0668b8d180a37f44298a0d19be0d9c972950710be531a503c84906ae19cc337817302f24abc50388a108464fb6449915327d94abe81492af274634dc80c4a0786ae19bc339817322a6210c9f983570cde4f24339817902e621249f68a07015a14742ba80791d2a0c6c4448836a8f31dfca7553ed901a5312503c3570cde19cc0bc817318ae21242ef85d7202a053c0a694790a3a15d49f68079054649d41e18a0724c15206673807910ea0b5c3ae53c986ae553c425884327b20d5c337809d11c6026433993f32a02203c04e842902e649c41e185e70816111c91bc31127910d5e36886e5246e1a5c2d291af0d36210c42486e706ae23e45cf8bed101e0c4441994039a6e53421abc8490da21b9437395091092210c36886e5246e1a5c2d291af0d3619ec9ec86e124ca52044078311106644c469b82d927ce214c1ba9403281e03c41ab52378da21b9c3728843246e23e4a6e8b8aa46f212436886e70dca48dca84d4dd28f148de4248843246e4f6437086d124ca5474aa193892452128c25586e70dca51e436886e50b4a55343df8d370eb205c404a9509033e0d52a84d27b2a12214c1ba8f5104ae0c54142554d901e221c41755438bbe175c97f866301de454aa8ec84929c9542e3bf9526a9f31dfc5f154e5a9ca53de5f094eb8f0a2e62a72c77f0f162e6aa63cc05170a0d046d652379092210ca63923729ab53545cf54dd901e228418b8a1ea9ab2fb4a68c78117c9531ea6392379116221c36886e51f2a20bc3f08d3702e652c491b54c78dca1b4442488871116287c3738e95062a51e2a62c80f264552c63728173035219dc72693330a6149d618d828d05b220ca154c019055249d41e154af8efe2f9a9e3d1e5278d52161c991a4a9072d641e98beea6cf117c9b38462a9031b9c3729479815e1e144ff5469859220caa33c177151951367738b56a81f4784429540d94463434a01c853284e1e2c97053f58632116c13982dc91332264ac053e7941a4f9666f92e517194f8ea829268a7bb1e3459753d9912e489a988d31116d93086610801aa79b10a49f8538fa71e23e272cc1e91cb14f262d28832a7572fcc5f287c117f14ea63c68b30a7331e2c3c68b32a71f1e2ca93535f8f1a2cea9aec4cb0a15466e8cd8531151a01d46cc535584b61df29a6d2b507d20b2c1e4533f803e05ecaa6811d18ae17440654d77885605e46bb5281a50245ca999c6e50dce006a980c10921ce31946d952c58dca2054a6e52ad802e006c020528183f6068c0d385daa4fb03942ee5273a5fe176a8bcca2319be27548bc8f1aa4b740a43de524f872a527a91bd35d0bbd03d67cb80f492db2da45b3925912da2c4a38cc71916f948ae40987bca42b19e433781a12ae1483e40391b2a3a7534c0fd51bfa86a)) (q (ReplayFast.packedGroup 6 0x55da1d7c8430dc20d5c07a81472ada2a9437286e7002e203c35d93d9075e19ec34d91af279a34dc1888763106620c411a858b088e22845088f5110a528465068a1519be271c9c0927a875f0d5c407801f003a0a742ef80e925fe34dc298876300ee167c8f8823a828f03d43708357028e50ec07594310cd253420a3c6e50dce03d400b880f06ae051c34d91af06220ebc4508425106244c4230956d1dc9111e5ed8b5d16ea3cfc5fc43af81ea051c33d86e127b20d5c421956d27c9051e37286e701ea005c407801f053a051c45083170aae14c4a7a41478dca03d43738017053a210c370835701ea305c55293d9028e177a14ec01f27b20d5c0bd8eef08520f14298859f0aa24bac22340f58dce1b941ab8843053a12a424d80f51d0e023400c9527008e1dfc1d780ae81eb0d5c14e84a5093612a407a86e70dca1b849ec8843101e02549f19389142219ec34d91af062208b48d392a31066442c5628507207a4f92508c6e50dce0d5c252849b012a4f8c9c48fc709524f6442192292992386c800927325f643f41a8850504524bac1d4429d81ea1b9c3728357280e0a74999808d0032011c95683af0a1e167c03c8a110dca1b9c05788432a163a1a1d7c8070ef90a7607a940706ae0a741d1cd371a4d0a7607a94070dce0d5ca1881f90dc2210ca1793d9053a19ec8d7831120b2228421283f308c10a7607a94070dce0d5ca1881f90bbe56844508317084a118c1a48460828f4bfc28b8b851716503c8f08a0d1416337c4f28c2f17122e345b187c10e62373c3d48b7f162a0ebca0640f58dce1b941ab884301ea12a40a38e872a4e1dfc90780ae828f0d5c07a849b0952210c9ec86e1101e02541d1867b0d3646bc2ea829d028e212421293b1296346f480bcbe5202e2d0a0a3d10b028e4f965529059a7ca28347ebd40f17150e8e40780f51f8e0d5c25284a927b20e8c4508317084a20dc41885050fda30b493943a381ea0d5c25495a0828f193c562815b207a014c1d140f58dce1b9437086bb06ae210c07a8e872666431c00c8f8f1552011c95685110a1e193c2c5859f13ea14c46d18a15138e1bf433d86771fae416207ac6e506ae051c8848d270ebe44ccacc86090c9e1efc69b91af0bbe405433b8531004208ec18a94b11142109407a54b1a35e177c42193d929622e2c5c68c0526fe3ac20a3c80f2b121a6c8d783112b4222842128831226211742308ee502aa051c2ee55a1908656765c588492b01566e98e83a302b556363bf8beb17de1f04ac655978efe2e1aac6cbef29b63ac2ac4c357108641642ef88492b0e228418b84251f2d561e5c59581ac262e1aab8c2db05b21c1aab7c28705120c641d2534fa69e50628d3d131234d4b169628ec1002d55b6327927ca77b2f0c5948b5f070e4ef2ab4c09b0a5636e2ab1c3a5050955365f78b59228a2dc2a8fc37b07022c420efc5d70bbe193c06689f50f263c6c66c85af08e62a7426081df18c915f62be847f15195476a73835694570e64515550980ea1484049817ca9cf539c9e354f784621d82a5dc42929754cfe1ab86350c9e007499f54dd885605e486b54d19d92032aa41c64f2211507e3c39064a81b0eb462953eda9062dc286dc3c50352436a641c8d3190645829f1d14d055114fe2a2853f0df94d2e5bb94c316bd4c6e5fa873117cd49ee37e8bdca46f132c240521599be4f8a66bc0550a1d305e07285d98c9e17621abd21506ae20049f68c1724f6210c3478cd72b4a227c61483472946558c47c92ef0f9a4d2a90ac35710024fb490a87cd2c063e543db875d10660bd42fb52159086305c1ab927b1002485404d94a30d361a5c79585a5105e22845c552159086305c1ab8801242a1a6c8d786971e56586c91b88f8a42b0d5c93d93ed28193cde21288171125319e76088f8982f49ec1ab8c170d1e335c61483470cde149440094a3279250343e6934b18cd305e93d835710024fb4a0f931b242a1f34b0186f7225a3cdc3ae87b7182e50649a585f6a637026ca51869b235e1a5c7958fed0b4a20cc16482d305a230dc3838092a42b507c9f68357100249eca06869b235e3cac98d8fed013a14ac90a80970f7203ac986c5f726194c6e1ab927b27da503434d8f2b235e212498d9322a9470d1c33786730a4a05b479592fca83f0d5c40093ed2a3a1f34b018f950eba1edc41985f7062a28ea98dd31b06ad50361a392ef2a01500e3c58be0a7db0d5c93d93e190024f267c194749fb708e47ed53c79fa619ca93dd27b0da21b9442193c729ba3a1a25fc739097d4f1e93d86d110921b9c37295089eeb226c7ba535ba6b60eda93dc84306ae1b943688801109249ec74393c717d9281e81484af0f72154c50353c7973e1e243c08b4317ca0c543e68f9510654d1ea3c87850f0e1f3467a8b32a55f221c41b527b90924eea844d4690f7138dea3c8b86940f0bd441948998f0a02ba1abc84b06ae281c347866f19ae21244218899114638dc5cf8bed2a9e51ec844880d261e22343c495490bbe4abc5a185a129461aca71bca071132228c1ab868f0cde335c424954f1c6e4224406930f2a8e5524a8085a1104a05b4213807908c20fcc957508991461a3c3379563112636dc471507f8c9641fa71bc8a3084605e40b9934727d922664218b8b06ae281c347866f0a2e2264424927b278e507c97a889f1c6e) (ReplayFast.packedGroup 6 0x324370884306ae51bc40093d929922a94443817701e6501c2ed8505105e3a443df83a910920d447fa83cd17163c3c75840c9802603d40648147a35e199c7a440f586ae051c24d84a910861b9c37280131d0e005c00c8d792a4d03261ab801328de200444381771ca2004c400835728de210c443817727b203242018147093612a437386e1154a07f41d280f510920254a4b87bf053a3a4418a82570a0e0a2a14ec3af202d05de7958079062220c20aac82905ea1eda0a3c8430026212437b9586827f3cac9a440f582e2406a064c6e70dca004c27480ac80274f641ab80f500260324aa788a1027e12a424d84a502aa4794215866f0cf21a6c8d7831d1ab20aa4aa392b708c104fe07a80c91142553c009884306ae4f64a03943110962a9409f867b235e1a5c18e83f31ab205dc0a38ded0fde201c213846108ba07740e3838d2b3219e402a857d0a1e162c8de8bf317b62f945fc8705230e270a0bbc3f30846537479e8460827f03d406488a106ae004ca18884b280e553c337867312a604fc0a3953d100e05dc8f2909882ef167c2a894e31072143c18f8054827f0d5ca1888a12a9e108c1f08179119a480c4498461277e015440688251d3103260648357027e210c9ec84a90cf6284407a801301921a6c8d7869706ae04fc24d85d50a06210c2548177100e4c3c407880d0cf2551c6e1829c82ef004c06491af06ae04fc2ea81770b32469cad3883282ef03d400980c90d3646bc34b8357027e126c2ea8503151a179c04c884902ee071c0498dc3045a4c148ee83548bcf126c8cd85d50d2e46bc34d81fb1bda40f48d383110a0e20ca281c3571086453495a934d29ba0d44119822d02f607ec1d48041008640f209fc0c9235e1a6c009813f1a6e55da09fc84327b20d5c0099431019219ec50840c990860d5c0648013280e03d433791532b41004e07a884306ae4f6400984a90936129409f954f11420554215866f0cf219ec34d91af063a3564974954705524aeca7e809308c6480c23087ef06ea212c8ee82d724c208541cc8243154a140c5f98b5d17ca2fe45e08b27230e04244aa8db28857228498788e30b323564417831d0fd90556450954f06ae129425491d128f6108c9018893266e20343378679235e05e418e9527267246ea09fc84306ae004c064c4a92b39004e07a884306ae4f640648155027e22840a387ef100e2034215867b0d3646bc34b831d1bda109c4259599036237f47408013154a140c53e8b0317e62f6c5ae8b7517ca2fe45e093ab164e2fb48c383d31ba604241bc8955135a278c2d685af216e4c0414b8af48a074c5c281850d90a64b841bd90628a07283450a8cdf138e218443294930f7e0f3441c8a7708c1004e6fe864f03d217742318461019a0dd41cc83cd237a2d745fc93ab002510aea638672828f22841ab94fd2a021a6c8d78697063a35646f6413f827e46bcacc81468553519c6f64147828e04fc33d93d9108628420a3c13f235e56641ab864f027e1a5c34d8155019203d4421814701362124a58844700a604fc8d7884327b219ec0aa94b1063637f4064884b09be00842ee8265019a0a2c1438b8b06ea085c5c692e5144631cc68683431542214a0a3c3570c9e37b40a3956d1b7105f63bf8da31641055606480f506ae10ac0be88a108461434449880d29ce1a6c8d7831d07c6537423082a908ba006c95681f9008e0554288442b86ae552c693417d819203d40be813f0d36212c286842b101a35dc056442b90860d5c07a813f0a1a05f434b80c927b210ac281450da7b20d5c99f86fe8a070e948d7869b015a166428685032425143602a850f099e52c2281c599063649d441985030bce0b3c2c4866b079105f606480f506ae193c0be86970856143237fce3b02f6051c33c450d86ae210c064850c885705e4215913a8a1b193c05685990a2a142c02984cf053905f6337867318ae05e49df8147003214c402392ad0b3e14320a3c5990dfd032642193d901ea0d5c04e80992a9e04fc33d869b235e051c0be801f01922a349338ee510962a94acc90589dcb07ec327959a82fb051c09f869b013203d46dc915310860d5c09f809901ea051c6dc869b02fa15f4424867b2a9e4f64a5884471423212c9f244478c9e42ca0a3c13f235e03d4aa7884327b22124425959929760f340a3429da37a2e2a0a3cb8b180a56345c2413faa3a03d61ab86e50dce03d400b880f028e3f1c09f80eb088e46bc14e8311234e2284418429d90860d5c07a86e50dce005c0a3880f1f8e04fc223867b09521b849ec829d27c9111e25292291dde49cc0b88079062255c4798429d81ea04fc07583570dca1b9c00b880f299246bc18891a7110e20c209fc1470dca1b9c07a8017101e0a7434d91af0cd21754188844711421094418913108c21174065813f1dc9111e4218357028e0a7433d84a90dc24f649f2829d0d36442c9ec80f50dca1b9c00b93cd235e0c440a385cf0cf60d5c254880f0dc21aec4218447110e20dc2c5850722e60dd45c58a111c37300c3bf94da9423284442944479c362e2c7a884471e76300a70dc31104b6305c3be82d909f220ca60bc25b158b014c1434447a7ce214a14ec6e50dce03d400b8357028e1294914817100f20c4414e8fc7101e49cc28292ae875f503c88792151419051e07a8147075e50ec07591af234e))) (q (q (ReplayFast.packedGroup 6 0x271c71e8df50dfa162c2be8cc31912415450093b7028d15f640090f48857214c3c3837b20ca32347c741478c16169c5068a151972417c4e38e3d065a14fc00740c981221b943738849015e3a1c37286e7015a4b1ca8540919086024427486e10026212403580c9028e2ef48f68406828f10ac04884e90dc2004c424806b01923dbc2128c01102e0b7c35d85a70dfe228418b91ed0aae20c441b8a110b160dd40a38a0b142a330c4e38ccf2126419c37e867f0af9158e33f85a7141a282c50a8d0d1972330c4e38eab1bea333c84990670dfa1c042b185e68dff024427486e10026212403580c917ae1dfc8f68bd48a07169c5068a0b12e6330c39d8ccf1a6a424a215c013012213a40648849175a1b8403591ed0dfd032600986e11802212406486bb012213a40358b7d16fe169c5c18b63171a2e1c19591651696140c506842b0ece25ca281c77f10a61e1c9a3837513c503268ce8091802604fc04884250dca1b840098849019201ac40788a1062e155c41891d1185a4e84a3b40c980261b846008091084a1aec2818bb91ad6203c45083171786155c41888370f7e28442c583750192214a281c6e11092004c6008091084a0b7c35d8d6b101e228418b8557106220dc3df858b0a0628441ba8853142a253c4e38bd92a461bf2508c45d08c647448f282db034a10224a7c5a7141a282c50a8cb91986271c67c909320ce333ca2f857d01922f5ca94905e8afb169c5f78bdd09821bf43818e07021a1a04574450397522eb45d980c910a61dfc1ba837f284a14245d540c9941a285466f89c710c61c0c1e68fa68123210c3708b7f10921b8400980c900d6024460086bb0a0615f45be894f148e0dd45c3877f0f0e278e5c28b31062a08dc1468053281d253e5068a0b142a34342158cc3138e2e1c8498b89098232e401f82df0e6e2e0caa9867f0e023aac6fa85e7836a048c574457d8026140c42486e1019201ac5be85a70bce28345058cdf170e15f45ec8b7316b6253c5fa457d8e6e4d2c2be89e18cfe4e02281c8490dc2004c064806b1802059460288531712004c42480c9112e05945be85a71416140c39b8b6329862d2a2becb5529862db2281ca0d16b22dc419295f31cc903265c586e101922dfa203c77f1775032600980c908520244370884918021b9c28184070afa1c1c4f08a4706ea46f418a940f023e014c5829515051a0bf412b901f078601d41a6910c93c31c1c5068cdf262e584c443d32f2a691c1e5d686ff8efe2eaa2bec6e70dca44cc89693e3203d140e0098b7d0bce004c35d86e118022df42d3809109c20b7c5068a0b142a32e466189c7199e424c833945f1706140c33f8e3d0dfa1c0429f85630b2206d4615450381922e32048c0130dc22124048870682ef2f5c3c28b9681232e2c42486e10dfe140c2be84290756004c0b283310dc2212460086e70dca1aeca728091148e0dd4af881771a2e0f0c1e58095229a19a47ca87e1094229220bbc42918020bf417a940f196605da048c5a7141a282c50a8d0d1972337c66189c719f2024497c945f0cfe38f4755886510c214fc8dc450380262124281457d8dc22124009857d0e0f4eec035457d97161b8442486ff00262124281857d0bcf3014523457d8afa004c06486bb0dc221242818c01141a282c66185e701211bfe5de87851725179e37086bb0b4e37a497c457d9092535400980c910921aec37085031802541c6029417270a4cbc0a38e0b276d032621480c9238d140e5d88ec7175910ae5058cc3199e2dfa203c80f085205ec68b83c505ea45342cf88332262154477743af9eae2cf21abcce12a550aa69348b74853b2dbc3c58b6483fb2eac0efc78d166905de02c865b22e607ec0cd8d74827f212407e40f5896a4d52064cc450cd231b2048cbd717522e5c9db8bb880270d5c00986d1113e5112009c013100204fc34d91af1e5602444508176812304fc8d7801310021a6c7958fed291a03d49ec80910192077c04984070f6e17dc38340c981220d5c0098801027e46bc34d8f2b03fa3fb4a4680f528de4f6476092c50a064ab402385d50ba21442048c13f235e004c400869b1e563fb4a46867b01ea0324421835728de4f649f081df01264bf44248b8b1096349c3db8265180a17dc1648147141a337c04883a5050a4e047fa4091822202420efc01301ea077a0fec5990a5642220efd61b015904fe07a80c910860d5c009946f100230a433994a3236623e405781df2992254c09f88a123ca23dca0f41df802630a442180f501922004a5193d918d20064339816323664acc1a38f8f027e2284449840d084627848be915d0f7e485a09fc013185203d40648801294602b207ac357002651bc07a869b027d051e70d885281eb03d4064954f190d03d61ab80f501922124aa784a92b0103d600984e901325404064c8430026200435d86e10dca1b9c06488a1028e3a1c9998017218e00648ff8971133e2aa407a869b235e3cac0bbc31d106103d61ab8147100246cc057946f01ea3e3ca6489f50702214c5058c2f19861e4c78d883f0b5a16bc2608a9d18a63194206841128e245f207ac357236602bc1bd8853141628546178cc31a1603d41bd91b3015e077c1ab414791420d5ca378801062e10940bb88370d363e5c2ef85050bb5032637386e5019202b207ac4a92a15032600981470026) (ReplayFast.packedGroup 6 0x20dc41782d5111b4b4c3378c6d0ce51d9e03586d102f25374ab0442980d61b44425842900d61b443b3954f17111d9e009806b0da2205444688490ece2374aa7880f11260be441b85a3112e18943078b92912f2dfc546889728f12a362d38a0d20be0cacab248ddaa9e2e1a446c81500d61b44929488980d61b446f74815913e01aa3b5c1e92a1901ae421806a8bcf090c1b94591a59a4e0a286c017151a36e400b95090a610d5e4cd85f280d7212c035427982f22a320b2c7e310650246a788b190c422c7a035c01304f2024403540c999720d9c73885c4812309e40b280c901220d5c40a852b2abe1ef4ab4801d05610d5e0b280c90122179c1ab876b23fd0d5e0098091019230040b2827906ae179c2c888491112223446e850d084e45f400c90c7255a45943c38fe120ca0e3453d450d82ca14342f348dd8122555c260488d97ae2fbc5b8916516b237a4506885306ea0dfc8358b3e911331c43b5c4270981179e2c8801306ae30045bf884900262e1c5be8b8d170637a45068853281e30143c394851661164606488492b02164421393228b23059442495810a1b0244260c8a12689121e109825e86af46740b2427982ca0324048801306ae09e463388150a56309c33c8db102e645da1abc16501220d5c44684870a56318c3de448786ae108c7b4435782ca0d5c40a8d5d185244c4625945c86af0d5c0488165002603244008f0918d23acc15391e3090e312c35c43578122059413cc27928b222247934165802605941ab806b909201aa1abc1650bce032404884231142224c4068dc111f1059642485e70026059460080c90a1a13045d28bb917862efc5de8b6922ca2d441ab888f0afb1e1c59b4357977a2eec1ab8cb48983212428681650bce004c60080c911ba169c652857d09822f645f58b7322ca2d6c4478b4106fe214c3b58a0c8983130442985910f0e1e142c887370b4e32cc447941d16760cac33f8ccc99670e041bd83751e9e509c588831f15eb2c1458486e1841e09922c8cbd716e245941bf8b59111e2cfa260c5a7141a282c50a8cb919be27946598cc3138e33e471e867f2956294c8a5886110ca1f0c3e28195187601a44ca89910dc21cdc82f84c10b220c8c8b08c1d23720a543f987aa8dc319fc2d38b7127da35d444786e08afb3a042be8cb5141a25cc57a832b16e532d6450885306ea46f418f877f28f235641c095271642109cb11457d9d022dc4aec857c95eb337c57a8973233e564a652cbf517de2ddc39b832b22b20dfc1bd877f168a2d7c4478be691bb0244064801317662eb45b3877f17561bfc6bb888f863e0e3465a95f104c91bfe00988a1169e50941e98853228a28343c387bf19be0d9c59a915d10ca322c33d82170cde4c3c3b1450d8bce032404884230a1a2284449880d1b8247fa286c013012230040b285e7109235e42119401019237b470588a111262034652850d0dfe1d6a286c4231142224c3f780130a1a0f8461283c302e6223c46e4ca58026238c33c866f02e63292286c67f0b4e3a042868a0d1972452c66f89731c36219419a8b5a9c3725cc8c38d649c17108c06480911142224c4068dc1218d37b621180c901222284449880d18d237060bc8965151a148433c4d79975a09fc6bbc787166935d6195885322b22834505873d0e7e337c6178cc310ca2184822814707aa1f0c6154c878e6231761bd8c869857239447088c318ba042c85b4a779872230c470891705220f3c0b383b68bcf2e2c00981651092179c5c48b7f18022df42d39581170e2e3439b8b8316c619fc53b832b0f7e55ccae195c9276a120c11b87628bcf2dfc0098c0102ca2124615958107562e1c5c18b8d17121cdc33f85e7180a4784a4293b48bcf2b7c52c8a472ae628341918cb919be219443091490bcd31b60b9954482cb35ac0b245919416330c3608c6d276e164269ac2cb05650596424801302ca54940354165909205945f5960929f1059642481652c162ef20b2c8492a4a059268bcc051a6905966158b871a2e1cdc0b28d359bfa456268bc165180930ae0098b7c898313046154cb397ae1cdc57a4c8786464562636ca15138e282c66186c1212606d43814a53807e00ec5298aaa98bb39f461c810b1ad930ae35e8cce95eb2ee45b685a72a6126e606689b8827f2e7c2478be48193004c09f80c894ef2e341958ddd16fd2926310888797ae1dfc5ea481796ce18845b646e186fe2cfa064c0c90122553c4258b7e819302440648429aa9e2e2a064c5e31092004c0648c01012210a437087670b4e553c5c38b8d1706205c44b8a0d1972221c71e89e38f9a317244bc74310a61e143c388971809253e0298a7a912f214c1ba89e316f5221e7308b88902f553c5b1476b8b4e37a45b68e6117b11d9eaa78b7c8dc3212437046e786561d22214c8490026032404e809109d210a437086e70dfe1d6c47185590ed51bfe69b87e102e62592373c09d0ce619bc0b986e591c6454a370c0912a9e56022f3c7c3237115f64438bee8863320411a8078828f1b048b140c98122203c44b80c905f220c46e084308193203c44b88928123210c37386e5012200649998017218e1b848ff80130d763a1c42480c918d2521c057801318e2182c00c8017011a02b4450877f2a4e051c429878706f641947c7831f1969051e3058971006e28345058a151972)) (q (ReplayFast.packedGroup 6 0x30d6088839900a6057461a8a2b01c607a46338c6d18e2329465a8ccd196a31b40888a2b03d2014c1cc815d01e25214605801b186533368b385110aa6545403c4cb5822228ac029839902ba038c61a8c6718da07a46388ca5008e132c8b385eb046632ce2cf8078994b181c26493d698db0444029839902ba038c1cc8053063e16641458b090a26083c263804498cf014c7a38111145607a4029839902ba038c6ab86eb18e2510c0298399022228ac0f48d570dd630d46338c6c98e308a4908801898db014c1cc811102ba03c44268ff91865319e3758021109a17ac91194de8de3132426386eb8dd6004c3784c4b84660c645844c478aba1ac261ac39901da25460f7895084e352cc03c413d82762e442e3413b8b4e2eda088c111027a0e64029813b013604540f48ff91b8609c40108c4684e304f41cc813b03d22544088805303aa17ac1a688cc8277010c088813d0732014c07880e301da04ec2fe80c504e21444264811e8bfb008411495f11a8e006408f84cd186509c6062849923ca01e418c85fc822304f41cc8053181604446b484cf04e2038c426811e82230e640298e49027a04440ea81e90126254426580ed0a2614442a991e52aaa01e2605c25b1a99164e26785930a1d04f609e8042972334c45e845fd9dd610e604e809906260a2c047845a84e30e6402989510a2614440f785530283479490c807880870e640298cd307320d4c11483512582014c138814112a210e412d87770ef6488c02189b3011a164c287855b1e6110e61cc8353045217f404c826482830e641a9827104520d44960805303ea07a421c84531cf605040ae86431722302c04e8305109e004c3758892981702342c98c0b0a1e16142ab4c0b8ab620e25c8c39925820d4c138835108a61ddc2ab414180a605045c8825b0ef602342c9851297230994558c3050aad2a3600f811e8bfb0e640298f6102ae25442fe8655109e0994009809d0dd6553a021c39900a6010cacf8ef1089e0a2a4d9c11103d23bc22bdc57b0b0e1caa05cc0b9032a30d24b0c4a9157123761c88f1e91531934884489781e60e5c32891ad02c1223e422939a911b0c8417a82f907852056444875b013a0bec40a882e91131d6c4f48839102b14147ca476787ee22a443846d185b201e22bed08117a513a607e8b6a892f090c3be442d9fd2051c5e2442b836e302a214ce05164504fe29f8496817b106caac406b96fe183c5be4033827e2ec2009c84300d61b44019942b09d210ac03586d100662054424884b0026222421680bd16ba5694abc8f37085223e2274c42b171510b6215803309d2319a215c03300d61b44a158033102a01ac36888491096004c2158f3710021304a7e842318e202bc8ff953b0c1e32d4aae8a0a885700cc40a806b0da2212421580131002224ca9d85091cbe10b417c88370b4638da284c7d3156220c2215c06b0da220047c19488885301ac3688e5f03da3cdc424801323ca118422f831905a20b2416a9373071e498461b80c501ee076a019c06b0da200cc40a880d112610a46db92968853205403586d100662034449859b0852108c903881500662034035859b111a0c6c41b4033909600cc21488f9102a1d9c009806b10922fb405e8b5d171655e40f6896116861e243c18b9f17ca168c899912d2a2201e2019c06b0da22054019842b101a36dc449442b885601ac36888152a2e00ce425889708562054214806b0a122efc5008b89084e07b4019837506fe118c18f8b4080672e244248beb00661e1c5a04033940201ac0f6842716e60cac0098baf0da20c7c4b0876b293a2d6c5928031021219ec01995490b462e72284c42b102a10a44248509177a2dfc2be91ff00d607b421386d1063e11843c2888f172514262158849085220542848896911f168c46e46ff96262b745a4450d846a3202284c01300d61b442868c4b0a12109c0f694fd0fde1bfc447873725720dd42318825063a560a447c06b0a1a07b4213888f06ea0dfc231831f167d223e42e850d084e01ac0f694fd0fde1bfc195860f0b4e1b445239159141a282c7408cdf06ce223c59f89b3225a4b4c337867311c605b48a949b395762bec53a885d2a9a2d649f687c31bf226ca447c31f111e1dac5ac93ed15ba2c8a37fcb710dfe0dd467f941c8dff1cdc03586d1148e45645068a8d1bfa461c2d18b6f2a9244b4969450980d61b440098b6718e253f43f7850925921864a298b908a13004c5d686ff10a632d43c383750a12509237fc013175a01ac3688a0d0f0e461c59a8bab111e1bfa625cb6316fa2e1c195873722b2345c1ba93b5234a584a286c06b0da2006c00c850c8857212c215881508521d9c6368a00911b01ac368888c885720546368429002621243b380af23fe31c4056860f189628342158cb49897205403586d108521d9c056842311261fbc44b80131092006c63891ff0b4e02bc39b8cdf13ca417c3bf8c4b0646549c3df8f8f1a921d6c77184ac98db01ac368859b101a20bc41b82d525a61ca4337867303365512631c7c30f8a2392625c06b0da25012500c01b002e00645004c2996620e2458a49b3864a530c1a080d31365309e06683cd1b553016023808d0ef9225e425889691bb55248988838912f10a440a88890026212444b8bc3176632945c6489788522054444806b0da21d9c634859b101a) (q (ReplayFast.packedGroup 6 0x1aec362860723660c8c1b58f6b0c7202bc3b88a4b14311a3655492091132431c1dd88f90dde214c5058c2f195a28344b183671f1e006c00c8017133e00dc191802f13fe2724a9f8ceb1846104c6a18341016e1a324ffc9f50732006c00c8017008202341e189ff05660c64165828299d7006c00c8017139254fc75749ff8032006c00b8f8f137e2aa490488990786517429b8525054e431c1dd88f90dde214c5058cad0036006400b89ff28ea1aec3758dfb19d527fe1918853141632b4617802f141a337c78e8a15138e267c4b880371432521c60d88650f7e0f643da904d0fde3b524e5cfeb12d72ba438048999ade47fc4e589ff077623e444c8d6f12d5272e00c801b002e011c6b489ca9adf35bc7984f3b863e3b126b7cf3b10f20eec47c86ef0032006c00b8047008202347838a0b195a3cf479f877d137e1fbc43e86bb063e22dc2d18d6f288a20e42ad84b09e7f010418f88b70b460a2c1439221071a08fa79ecf3b1d1a0eec47c86ef1e0e28341b3801b0032005c4f78a19063e3cda79dc5e3077623e400c801b002e011c04689ff1e7626fc79e8a0b195a3cfc35d8f410efa1fbc6cb887f18463e3c20689c9020602f27a0c3bb271d3cfe65680170032006c023808d1cd621f279ec3bb11f21bbc7834f3b93fe02bc1dd878511f13cde00d8019002e0104046828b050e0dd41c68399042e3e3c4fa832318d53cc65549208877702b4046801b0032005c0208cd50776420474643bba0ca006400d8017108a02bc3c489ff11520eea619c65321dd2aa60098e8c8b8317041a14a0581de07c40ac49cba8663a32377c6090032006c00b80470082281405786ef11f21dfc3c28f308ddf211c55489ff0c12006400d8017008e01043778c33140a02bc4e68783139643e428985a3218e47fc772861713e91bbe55489ff0c12006400d8017008e010428985a3218e14445028d690952210c07e8a190dde182c30391fe95532814057801b0032005c3c489cb108e47fc309861b218e23b44fa4a058032006c00b8aa9108a2812554c609109a2aa2798d52713fe144428984a90b46286431090c69e0f214c0568eeb86ea006c00c8017008202347754aa98032006c00b804700824ff48778aa89cd71fbc3be48eb99e222d480a839110b5030e4568e6a817b47fc5058cad017a1b1c43e40bda3fe282c61780bd195a28041918a0d1e4e0dec00b80190036267c4b8803701860dbc1b5810b0832307445f873f12e617a443e40c3a3fe282c61780bd195a28041918a0d1e4e285c1bd80170032006c4cf8971006e3c1c41d873f1e62307445f810b1b7e3e4420689c92232058c47580c3019a033c50c89f510fa1afc4df90c70c9641ea798ccad1da93c1e79389731e0e307420c90b70bd22212793c5ad0e7a25ca783c98f13ca25cc6de85af041222fa778d1ff1bc21fbc43c80170032006c023808d10a23bbe3be884e9dd70dfc66989ca9dcb19440298e7b073e4a0404d809922ce20b458286e18dc20a32771c1ad0d6d3b1e2a985590e512356325903a8bfb348407988d48227190c0298393022a044c2fe80469d832ed433f8bfc9d670cac5bb4e99907e0e1c1a04e8781e6444a01ac3f70fbe00d26a2ca311109296e42388450ca6168c4588d4514b602741c89139240e39c62c285129ccb22d48fe4e61871a527a72fc8b31f9538ee57780131615387e324907a9c372e3c705c013170137be6ac8ded8026355a35ac0730d69370e14a83b29b83229488e83ed10e2348496681a122e136e65dc85a71751324635f8d131922333a6bccfe900263532279c3c9078607442794d75881a0f0c6afd3df16c535767a592cb06e1356670f8bfc9aaf2f245e887c117992af655e8bb69a9b04ec5d34d49813a0c821e0c3eb0781165e36785970e4534c60d281c703f5345e6118b6299f34c4c03c4ccd8ca249f2665c0fd17a532d623484c2994b1b548fa4c7190e221bc1f78a6a9897430c19387cb186b1cfc4b949b396f22da45b68b491e822c4a27fc1d70dd50c4e265849d0a1d04f603c8ce71d69044602983991816011418f8cd31612096404681e902220c4c03982d905960b5c11a93f508ca556c0ea8421084e22b445b86090c9e190c0ab80cd01f6465c09e877909fe49d209ec6b90a1e162c410840d0f6e420c6af8f4d110228c45178a351cc6337c4e389b3027a2eca4d9cd312a050c4e0298045063e0e646698b0904b204440f48079047e0c4cacf84cb093a143c7f3876b08ca07540d4815686270e6407089b2822301d403b859f047e129c69b8f070a1d01161cc8053022231c41898c0b1c92312c03c831f19a62c2461a808d03d2055c07180450996567a61ac59f0b2620242ad88328627010c1fb8c71186a193c32a8399063e35ac69094cb220a15543584043862603340214c67863e2c12189cc350c86193c32a86590c120e640298313096a13fc7fc831f18ce22847488af498cf319c5e08c6d880e2ef2633cc6717622fe45ed92450cfe332a633c707110e169c63389ad1972171c9c3867f295d319e6aa8ccf0efe1afc5f8431398e231b4189809d18cd31c6088839901da07bc7784c6d8132319e18f8af587322bd2189c39900a6319c071801702820c4c1458b010b3e20cc2ad850e98cf014c1cc8c71008b0e64029951500f20e64029831f0b3e2c1428784990089) (ReplayFast.packedGroup 6 0xe3478f91e519f1025604b8095008d33fe5068cdf10c22f42501c38d06a24b04898855b0bbd14065fd8cff17be14046fd87bf0f9e1f447958bfd14062de47288e25141a337c7738861171e2d84760838d1e3d39461c0928d16562e3c0f791e511ed280e6fd87cd17d2140467f8bfb171e39443c58e2514062e8a728c7ff063e20dc2c587d123a21f4c7958bdf1416285461789c717a605cc7288d5b0f623bfc0889233078e2134206906c9ca32f4ca998bd30cee19e48d786bb20e21bf2712cbfb10a621344c54dfb8a021ffc8ae8b8e8a033f3c280457780ea4274a7f450199fe2f7c5fd88b90a021efc3e68f2b0fa621344c58dfb0aee28344298a0387024a340228b2a8aef2ff466f8bd30aee3b044304577978a0c7c6e091af1ca22cac1c0810911f2282c61785770936280c96085db16c213ec6d982431ae5280e06680f301d206a45b0906d140635f42068edd16f115de2ef9407019a2d848368d7d081a15da6fdcbe919622fea280ccff0a02090c18f87ff106637045fd884d0f6a2f142ba8e2502222cac1c0810911f2282c617837106de10341958bd30aef52a45bc4501863e1ffc4198dc11ae615dc2d287b70a0213e466982870dee0e3450d4dc18ffe1f44419854b0f6935be0b6867699ff33fc45b8b8e99ff33fc18f8b8e9ad31f442d0882e99ff1ffc5fd8831106e1f342d18ceb97d232c63c58ba2992b474421084608dc3194402b86e1051531366bc8bc5202631347ec4c69901620240234c418e521c9c2d18660980b4074a108c1c8e3321e47a68e9b1462275438c4ac580262f3a554cac52ac529061958b6894331e1c5984a09995a30bc56685e91f21097e107825e940346bca6441138992044a4ffc785170d27d610d80091aa60cfc0ca8f78939b22fc80484690b9127268d794f4937f00ec01e8db2933f21f4178888092e30e6467f49158c2a1c0247cc61d10a522663ea87b990de1d6c346c5591481164607f8c40877b568c4ba418181360604ad443bb813a10ca141c3ed07924fac0398077059e1ac469c40af914a02ba05ec5d70bb6156c35940af87da21cc05780bd0d324202057c3ed10e221cc2ae80af003a040c794807921a2031c8d4410380e606ac73f40bd87da21c4439855d015e3c841678ea100f216440d582111cfd02be1f6887110e6325467387eb03424b3411893ea815b0e441ca8375015a0fb46e088a5213502b638c89b512ba2c545bf810916c63e4481c40479e62005e1dd88f90dde3c1c02380170f721a3405783bb11f2213405e408d8f8a0f6443140378d0e006e3e18860802f0eec47c86ef1e0e282c65687b910fa1aec01b840d077a02b434680af0036006400b884d23fe37848638103137d011e1dd88f90dde3c1c5058cad0d1a02bc00c801b002e011c0468283015a0ef47c783e100360eec47c86ef113231a47838a0b195a283434680af0032005c20689150fde21f435d884d1de20f0c86389bf133e2804159912d12e1267e153948892e3461c4e64915802e006400d868d180a02ba1dec01b0032005c4e484130036005c00c83bb11f21bbc7838a0b195a1a341de80ae9133005c00d80191d1e02b23dcc0170036006434680af008e023473547718a7e1712346c68d20ca0eec3c388f88d1b001c05643bd808e0234141ce4f0ef901061648286806f0eec47c86ef19623c1a003c01700360064003838d13fd001e1dd88f91dd63e3c44c90c7077623e455492090dde006c00c8017133e25c401b8853141a282c66f8367195a30bc4df8323000e041414189c900820f8c1f391d1079a31a429b833f15ba218c78e8a190f7e0b1447083bd14023b6c43f887d08321b0c73e43bda35e1494a3a86770d760ef443e87ef0f71010600d801700322aa49048f8f000e0a0c4e489bf0d1a010450083bb11f22aa490486ef10a6282c6568a0d06ce21fc554920910fa103400d8019002e1aec1e182a7063e51d479b8a1880833e3c003868d0036005c00c8aa924120eec47c86ef10a6282c656828313920484020808d0f2e21fc20683c305660b2cab7468d9552482400c801b002e011c04687ef0d1a28043f88cea8d1b226486383bb11f22aa490486ef10a6282c61783231e32006c00b8019050627245068cdf137e04141b38047133e01044b88037011a1a34206831f1ae635ac0578c690ff20a1c78e8e7d042e0cfc1ec88e10a6e5172346c7ef077623e43778853141630bc1b6810106d60414656801b0032005c4cf8971006e22042b986bb236602bc4fe91b727922862141c3bb11f21bbc4298a0b185e0c8c0828cad141a258c1b3801b0032005c4cf803718463e44209833d1e961fbc78c8573183a46cc48a8939015e163c533825107723abc15f829a800f3e3c1dd88f90dde214c19180170032006c5068367008235a404689f5000e0e641e6833f0682085c0668283089e055a003c0190036005c3468a091f1e27d41cc80071132431c1dd88f9155248243778853141632b478b8aa9081a482444c90c706461dc2675c77d015d27fe020808d19a51dc61dd88f90dde214c5058c2f06d60db46568a0d0036006400b899f006e21fc68985730fde3dac8d980bf015e1dc44b9468d93ea226486383bb11f22aa490486ef10a6282c6178cad141a3e3c00c801b002e011c4cf80371ad21a34206887f1a2622042b987ef23fe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c4ae1858c80473a041d0815901fe047c0ea913b1bfa357c1de89991462266c44293772b81001684488a510de21c40d68843108a211c01180050ab201e466291cd059a0b5c1698d5f107220c44f487ef015e489c2e786a30baa3d348018dcb10b657fc3dd8375113a141c40c8885050e026451883a103f622f42c8903c815f156425980f90b461ac2011c847108a210c452886f10e206b433d9089004601dc29b8c6f1d261a9c34e86ab0aaa353441782fb01921d9c0578e27072a216c30484490302474c0ff809b02922064879835288932de444c8be9176a2fc419595e88303210c452886f108e1a744228bcb015e2294437869d0d4e3d343b38d5f0fde221451886ab1a9a42240c08a41118a2eea0c0c9d51cc60e54057876710de1aac34e8d4d0d4e3d346378871035a19ec2f885ef01fe12d47b28181019a37d45be418185f60d4c879822904fa2064049815703010326452882f0fde211c6a688431e9a21141e6867b2112426468f8449063e113c42d90e50c1237f44238845207e2d645d68bbd17c22bec55d8b3f16e20ddc7ef8413019238ca81fd03f16ae2cf45b78377049a104c9478f4aa07f18246fe88470e5e26644a089731982266c4a38a2f110a5654ae185c714a600b424480cd214a2d4459b8aeb16d20ddc7b99021207d42963048847199e17c425a80ff2136579c66b509ba9d6197284cc1ad1c4e1abc2004023908a22944378871035a0f348448079213a33148e682d31072008c34985a3179257d45e543bd9bfa0ef45c34dcb85ee099440c80211b95008e45288310fde37f44218d5f108e57fc01186b11e9a193442d85dd06ea22740668885146231cc1a08b4a804721144529227004542263ef88a50f711a36346886e8b1b2d9c5d2925d0b1941c658c8b2516461cdcae142f7860a0bdc41850139112404c3ae506b83ea22dc2325067862e1094231445190661144417506596821f0459e4fd189461d827bcc55d22623de21fcca6b07f23f4282cc1f50caa1cb26eac6a31ba941561c9942ca07322bc43b4c4790e6311c438501f96a22d4c35f801316c1390e084837d1c86381a453c8a7253d11e60768478a037128403c486b846e33d4673886b2859405e0ec86eaa0272054168832081cf039c04947eb8fd6050a800cd831c4d1b7627c90c08db71b6c36e4fe98b0e1baa7f0c39723d51b7636e80469f97160c0eb804686af0d5c4cc4cd18eb61d748798a3b200616043db4c4d80420074acf875c8f5f200c40280468f5b432c0684437989a2d821ddc09b077500563e687d11e561f3c40287af10061ffc40d881f0f5a200402381d1002a334421b8bef17ce072c2328783168a4c5c1cd8bf899a320043ff87cf1e561f343d688051006011c3e880150396074440f881b0f5e1fbc3df8cd117d22fc47e58fe9085e3f8447b90e29fc32de42178bf117d210345b08783168e0e6c7f08ee69fd31f3c3e688050f5e1ffc4008803008e074479587d10f5a00541e44fcb88ca10da668c8010ffe1f3c79587cd0f5a201440180470fa200540e887af1f9610dc0e5881f10361fbc206842108ca3fa48008cd10f7e51343df877f20260e6c99350138f061efc7738b2ca0032dbc3bf8b75073657b27f4c7ef0f7e10347f494089ff30cac8788f4a9fd3072c0ec81d10cf606bc9358a7f01e62e427e5c1cb03a2207c40d87ef081a2f8421b842108ca33447e588f707222cfc3c68bec9f972dc43df937499a3334450e4437879210ba00ac1cb03b2207c40d87ef0f7e44c49358a7f079a10347f48bd11ff22e048e8843710b63f2c42386510c9a1b8400a4fcb97223f2a7fcc3eb07ea10ba7f0ca1d195a21fc7f0932a9fd30f342068bd110c62874656887f1fcf2fa47f0cbfb1f9f1dfc5f84fcba31e2f4a7d3c1d9008d3e5e423923e9f1f03bc0d685da9ef719441cb80f102b9226644c8bb50c9a3dec5b088a51e053dee1ca80af108e2de45e288a5108a39ec42d8bf11656182432686531af203f4a5e8f4d17d21cbc2c648998b6615f23cfc3c90786074421946afa1021e7c45286ae8f3f42045e38f8f0f3e211c44c9081176e420435780af16a6420433d8f7a91333e3c840867b0d5e02bc3cf88471a9a39ec422884317a62d4c5ca8bb717960c8c5108f93179222645e64f8fa1022e9a3cfc84321021e7a7bdd11716393de61e28c2d034201e27b7c6491e62176c81d80e981d2024a7b5c5d70bb6129480a8f69a3a20f1262bc3231ef50d1e1a38c5701253d86a6981f89eaf0abc1e44f498ff6105443f4f41916e543a79fc4a923b501061138041263d3cf626588138936142a12ec04704ba0aac40983089e6f4bd45e08b270c362e7a794cf29164e18247759109173e21348524f31a32647ea794ceeb0c12442442692f49e431d743ad8239095601e2783c0f31de31a942ed4eeb909a4d4a048c09125e53a3e16c823c8c4f48345938bb10c4e2e7a73fc86117f9394621083c285ff45ec17f8e258842011a67cc3811655280e56092b110a5025604b855b0aba50ec1c6809509ab096411484d3863e0a1204ac095012e156c2a8838d012648dc50180f1069a015c8944095871a0d441a780eb0452134c049c0930129134e04b855b071a43fc2a892370aba175c1a880eb069e08a424084d500ae302c2698cf9008d37ee48d81e499f32114a458662812f) (ReplayFast.packedGroup 6 0x26ce4d9839b16c526ce4d988b316c526ce87588a916ca2dc442d8847108652f430486490ca22da402b84bd13662d8c87ac24319a943ae5b78b7109d243ac5b295ed0c9a43e45b150eba1d62dc2878c8a501f943be6568ea8800f0c7c2d18f3b10721f3c3ef87e71a4235ec7a081f30b0e3f942308307000d438e69187df198a1d7443b823514d5436664083f520a9035e34480d71b29432e5238a0d19be1a1c6f2854710c1431e0dc81e2a1831b140dc8700a1671b148c150a5837e07149504a299dce28a4a114dc38c6a4422207c32b118622fc478840f1b85426e32585db20760392275c4e309d61712281c60f0a05426600991249dcb579c7724c918c16324232cc6170cb102e601480b89b8f1afc6e34a07900a281a7cbc5b31f2d422619190d882ab0bec0aa4f9982ea46620bdc6231f3103e63ff8ed881d7004c07c409381d6024a0b7c16f012505a60b4809282eb05d404940e181c2024a072c0e50125038e071809281f705ec04940c7818e024a059c0b30125007e00f80fa82ff007c0bf411b803e046a00ec01d02fd046600e8118823f007408f5071967e41a63c88b9aa07f1e1c59c4d1f871a347a81ec84317a540963808bc686130ab418450078d4a3dba7f0cb1506fa2cc27bdc40d08bd3d967608bde9ea72f5c8308b229cf72a4496c47ada5a61eb20b8c171012538ceaf880e706a109ae1358b2c803338cc00c4e458a5a128c4e44d198b4e183c68c8a469c670aac9154e31834e1182710c5a70c1e340a70ec0131c9a3d5c96d4de58c1e169c7228a469b9712749ae4ca58c763292666c83f0c42171a44bc3e7015621c42ae845f08ba069c16a80788ac718545058563195a267a376c191033224520e4c0ef0d36176a098c0f1072e016444b81c9108e049c25590ff02620d4a0e4cf7b072e194471881c9199a1bb408f4d8981de1782043c085010e1ff24b5c6bf134232e47318cad1a06270c7558ea9133e25aa6bfc42308bd34ae695833e9a3f0fd422d4c45a35e175c2ed9229094a1aca467c01317e22e8c467888e94f303c489048cf802652f46f248c5918a2f5a44cd0810c9222c442d9081073e0e5444c48c59ea62f7a453c39b21f222cc18f864d0dc2027450f48a5872a19440789169250e4fbc1a948999c3e56c434794f2822f40a4471857500a6045a446c379163d1c6e634877c8dff185c8bc46b18d6219e494992128d63007c04d94668d5f06a416b834d0801196638188cf1c0d0c0e18182628b230c1c023458982d60f2a29ad201169512ce38d83f888931a9c66243a180ee01cc35894b885ff2e5459c8789179507eeaca8bb4834b362435194cf20d1032e04d80991031008e59d8d13166d001606580051a4222940118873034a38741fd91d5223a1f3c844884503f6176c3268e9483f737f44228e811086357c42380f91a9a25d45188b8f05fe352c74a40cb800a1f3c4528023223a210c8ea8dfd21121f9c4398e1d01962114740884701f235344ba8a311a420fec6af81fb114e0bfc5e941fb800a1f3c4528023223a210c8ea8dfd21121f9c4398e1d01962114740884701f2353442088d71a420fec1e68b7d16a62b7458a40cb908a176c32685df10b2194402b905d004235fa064c0cb012502b637f8b668047210c01180051a4206ac3f38ea1188a42243e78d7b2262211c056831f114a1abc6af8f4d1a9a19ec8448845015e3a046fe80c912ea388451882ff089102b684480050f9e1f9c6bd8c45108e3d3475080231056207c69081ab034e068489887e50f7e229442280ad1e9a353433d83a1096607ec74a44b39d021ba47a68d4d0cf644ec4468e4d079210f421082b310b6011c00e80210c12047c29a909b0b12196425a8e130b210e866fe8d650756223472683c50792103421e8421051e0acc42d801d0742047c84d865921ca12cc53c8aff16b62f645df8b25016a2eba3b3d02516ad1c6625a84968b232d445d28bb91636401c441458d884e1182288c783167110de5e587811729040e5bc832516c1008e0028d2103561f9c7508c4521121f3c6bd91311086211c7a680ad114a008c41b87ef000a1f9c7508c45108e42243e78d7b1086211469081ab034244c433d87bf020610dc28341039a9a3d348448e810cf6229435780c91bfa38844ba8999089228c44cd888508265462011c0050fce3a8462288471a9a42243e78d7b10863d344228e811a4206ac0d391310cf61f944528023020638842d2809d015a141c35784491bfa4afc15a897508c235d451882fe8a0f211474a44b38fe22214a1a8c8e815b3f840568350820700143f38ea1188a211c6a690890f9e35ec4218f4d108a3a0469081ab034244c433d87bf114a1664064843702063f841a8802100aa216426f8510886f211c6a688431e9a21140fd83c50792103414790e5108a3a0442182ff146228bc4ba89e506462d6cac787a4874321141918b5885ff210c4238f4d108a22145e687f1179507ee7408dfd12ea2664518899b03f6579c6af8881171d07ee91f896d26b24d5c21b818188264a52064c6af1cf6226491f80af1bfa25d44cc8a31133625b49ac8413252a4d5a057c39506a1008e4238d4d1af6210c7a688451d0206ac0d381a1226219ec241851b12ae14142cc8507003e008442d8103113a02bc01186af2ba61c62057c4612bce0bfc91f83c91bfa)) (q (ReplayFast.packedGroup 6 0x2adc57b958b22ee28345098a0b142a27944ed8cad138e376476f8a670d8a010c8b18ac1226a0bb41748d150a7a1eaa89ad1e3187a39f434291348087385c8c3885d1bda35647bb877f17c645dc5058cad1dbe1b146ec8c2f141a337c09f91bd23c6010c6d692e11aca3c748a09196a2ef37b409f8f770efe562c8de831f22ca45ec42e8d591c2e461c501919b15ea190c584804300a60e646ef809d0132286c6b2828b22ee023c58093a7048646ac6e2841323f60f1c8ce937101ca05728cec4c90936111a1b1c36312e5459670b885d1bda35648b291871eee04fc8de877f17c6562c76f8eb7146234348cdca0300864b8287bc8b7063e3ea62d188389eef04fc8cd4e17916e04fc3df90f7027e168c8d44def862e355e407883099db166c8e341b7864633b456e413f90ba013442293aa809b4e446f7918723b637bc8c3885d009a201c6ac87ef036e026c6ab8853027e141c1c091730222458a6abc1b123c621745068a0b19be32b46ab8c2310fa21fc8fd86c3081a10648fa8c3d1e3a36b209fc85d009a201c6ac81b70f1604fc8ce4def90ba01344038d59036e1efc45b81ed1bde385c18f88390b4616848b98f7710a60dd41bd846523ca36b27bbc6192339385e42e81b7009a201c6ac8def0a0e214c304884d1f5245ec30791769bdf07b445b87ef0f7e21745058cad184621f48fd86bb23a6298e0f688b7104a168464a404d8f7e01348c388b714c620ba026c85d1bde1bd40db885d10f2355c70b867b009a0264210817923ea19cc6d691ad1eee45ea70bc85d1aae476c37a81b723da214c5068a0b19be32b44328e17079a47f62108179078947b60db809b10ba1efc2838381063e458c41981111dfe16942aa80d0836f21740db8d56a3b718548ce41b78f7e247c00981b7009b47ec026919c9c2f47ec1958413230e1d944298a0d1416337c617914123d91bb62cc8046809b21746ac918722ca350c30a8f77009a3e1c6d691730a0e0e040229162836f004c3df891f18d2385c20f80470ac221348bd86ed22e616640db91249c2f004c3df891f1c2e36b47bb919d909a45ea7bbc85d06f635648c391e322ca185475b893510a628345058a151a1a337c6568c2f198643bc4e38eab133e26fc7bb8c3d1db615c45f18f1b0f92413270bc0130f7e247c63483e1184a0f0c0b9884d22f647f404e85610dda45cc8da8599233a385a376c85d1ab245948c386ed009a1a148ed51fd808e1bac18b829f24e220cc2aa8078a3eb05e461251dba3c63c5c8ed51ed8ae622048f186c5187a016c82291f523d947ee5b991f58f822dba8f6cabf238547ae0d8891ea3c71f1c3e18be28dab1b5436c8046a3b7267c61e4eb78c2a3ada8eacc69011e1df28e9c72910720c749698d56836f1114419413f8f222cf43df885325c24e4409f831f291622dc0db51c7914250428d9d0811132229a8d6c6e30dbe011a8d4d17328f2500a8d3c83113d220628cdcbe10f822faa6f6c85d1bd93ed69be88d191a2350a1cec84510ba45c41ce864921f201548328be111661efc423878922e6168c6198fb5050143de87b91bc873b214442e93ab23360e745c2519b90ba4eac8b8865100222e128c5c6fb09d13ea63df891f03da22dc7d488390e5a0c748c94fa9a0ca168c8c54a6390ba1efc42293ab0b4645cc45b915d0f22419248fc8b718d2298c48f4c35916e1b5436c891f98d2011c18b883083730cb461a41b7aafe20e20dacc69106504fe5f187c30f8a2bdc5388ab7230e4594376804d0d0a21f44708ea9013d01368c38a311a1a1e2c53886ed0d0a18648b28a35138e4cf45f18c6311be1f144ea8fcd0cfe04fc270885d28f22f8455b8a2f13ca262445e85490372141c13387bf170a0c7c5018121009a247c0d88c691066162c38184f7036e06d425a85f10efa20fc2f3491f8f8a232c48f8069132223847e6809f03c61c0c76584ed187a17bc41d8db519270a4c6de46ed837218648b29187233628c45178a3513aa337c4e3878b10ca4cf47d486fd122a13b453882c70dda17d446581291925466e42e81b90a0e18648b291870f7e21f43f7919b0dfa162c3c58b85233b0c7c419519ba30e18648b2887d233622044cf885d0372141c4e289c31cc6343466f878b10ca2f8c5c2919d208a3c748a48b6f1b5a09fc9c98a02a33b1f0c20d8c3c837318648b2918710a6282c50a8d0d195a271c7558fa9233a3fac0dc5187a30e2f528ced1650c32214c2a48a0b195a21f434281b923371fd43c58be2837318644298a0b195a267c4408a15138e330c61e81b903821c0c27685f4987b465c5f187c91879465e3e287c11f7d45962f186bf232d141e8b2850720c9465e8c39242a3171e448b951878f822f628c1c655215d45f6364918aa2f72efc3e08bbaa2ef2ebc3e08baaa2e72e743e08b98a2cb2d14283d17322ca0dfc9d595e70a0d45ce9c88b8ca2e303f46ab4dad9b5a2d5a8b2d165168a0df45945165a0ca0df48b1cb250f822c828a5c8b723ca117c22e81f322730c7403c51298db6224a892c599105d1c2638485d709f24a2a2c6c1ed0b190aa627482a8a2431f8c69341e583720792886c37b064600ba885c31f22ba20cc45b8efe8e9b07d445b89708b871d342e150ff8c3a3ac2875c8270a2926ce3ae8f21047208c480344e9908a13a48758b7113662cbc3c488a916c9) (ReplayFast.packedGroup 6 0x508c06092069dd30de494e8acc912342041b38cdf174e2e044488cf11dd22c72448c85d17222242904c75d0085481e8488dd1810a059a49ecadf127a2b9c9038b03014602941b392091916085c8ba8ad3043e2bdc45488471cbe2b8c5758acf1c7604249be861b1ba145d687c839b063e19443269174a413210c585920d010643e43289208a41b33c4904c379159d481e02f805b00fa01fc02e807b240e3efc1b38cdf1dce0dec3a88c8aa40f0d9c66f8ee70f7e48061bd9200a4071e1457252019f4a322a49eccdf112216cc577893d21022c0a49ec36707a60c9449e85bd264924f649e832507a60d9c8ff80d3264947fe192897319be3b9c03e807b00b6258c8ff89171276059c0329308a3ff0c944b9805d06ce0f4c495908d23f70dec73a508d8e96423249eccdf1c763b9c03e807b00b6258c1b383d3064a0e1420983412846498c06985bd02ce25cc48c893d00c947b625486470bb9403e0098aae88db11b480751e3862e22dc0fa906b08c644c490551db80ee01cc35b51d3a1f22e3a8e3cdd11b65229645280572a29437686e888ea35356143b1519ba96e011a8cbc787168d461e165917b81f60f22286d1af0d3614328bbc88f168e0e145fd51738aba575a666c33519990916122836ea2e353ec064516599be37e27fdcffb0eb9458e06886eb0cdd24b649682249adf06b40d48d6f0a5a032289ac0e50bb9419616b81a900f13fee115823500f205c4a0c4ee38b3a129c28a4d4582de0f1252dcddb0faa43cc3ad9003094e127404e85f70779223e52d888f115215f265fc8b31e05296e42290e4913b08bc03c439781e20e5a297c1ed19290ef63db87bb0b0214ba0a8c653108a211c8b3414b9162168c44e814b00ee156c713414b913a052c52d86531162216c2d183bd1a961c8c0a881eb03e23d1c619804708f632fc69b84b0877b22740a586531162296c4de85a3000a210c422884701fa3b8c35b807303e2389c39583bd0f9a458c903857b10310ef60398e27096243f41de8021148602744fd83bb15d90ef635d8d4d0de602647979207171e1fbc1de4c7b80ee1574713489d98f622c42d1865310b6296c28a81510e56160c35d872d029626f44218845108e03f475c889d1a9a1bcc010809903b2074c7d092070fde20641de8ffb0fa244ea1decd5f077a35120a5ca5b0ca622c442d85a320ca17740a58514a0cb22c4423884514b6194c42d85a31086126c25290651866052c0a88e1f23ee1cac89a9163813a02643795135a40e15ec29792211032207c16487baa0cb43b404e8585240d296e458865314b64f0a7fdc5a3116232fc57688389fc302749454ee987a62b7270ec7ff0f6d386e07380c89bc71d0c4288ef30efe14045f84c5b98b6393433986770afe011a62dc17918b5350604e825724ed33ce1ec8df7219d0e5e1a9823919e60d421b9c6bf1c3504c606f80092bf502be0988a31015e3fea098c013171e419407e40af80262e3c07e8b87117a275405795b117061afc0989135286246bc58a81090c2e3c6c7038373072a08cc927834f16c60b4c7748eac86e72cc47f0824d153902be4ea8b8700262e3c07e83730cf61754347869917062e3435f813109522e148328a2f19be21941e680af1a8104c607e8b8716f6440458a90f102610dce45d89d5117a2e1c0098b8f01fa296456f93cb162a0e5c08486bb0d7e1b1c3648b831bc62dec25e861b096e3a9c41d883f0b5e31941b9887b0ee5378e4589444872f27546f188bd00262e3c58a810922022dec252864d093601e42ed80931c3a08b45b1839726fa3ab41a78fe104860b4c1425101897a186c78d4de380262e3c079869b0bb6387c30486510c9a2e0c58a8de316f538760099163229a44040b98e1d078944068a68079220249441518b1516623f846ba81092829458e25284ab2bc144d62ef85d701e218243268b151e36444e25e8b7a9eef51c467b8f76a0cb4de474d88811d0a1034a388f778a4a1f4434b8677276603ea1cbc375072e4df458a4ded9eee3a841fe8dec9eef3ddc67380f307fe444a7bbc75b095651aa70bc791166137b6750823906aa3a8411c86ad19ce17543b04dad8f0e2cb26acc84d16a1010612c80409a8f0c1c96b4a7983da011a539c37706fa2c42409cb1d01b22e9a377ca2314623c5c76d46379162192442d453d872629e20afd4471a29044e26484cd00a61824089815d02be038c0f582291a8e1bba1cec4c91025010e9c88f771ab245cc42e8043275614f46f6863722f612f4328805722c618245398dad073a1e2478090f520c937b642e8043275643e48328d5922e61e247bb4d5994e636b442e8043275614f41ce8f77027e579c421864d108e458c6ac90f922f641942838109049a36cc45e87831462562c43e4a738a7a217402193ab072229cc8b98c3d8c9a0042539c85d00864eac29e884722f6397c8b1861b1eee217402193ab0a7a211c8bd8391073a22cc8f18ded13aa28c4421885b1ab219247548a73133e461c7558c3c9bdb217402193ab0a7a37b472f91629bdb3ddc42e80432756211c8bd84bd073a3c6a29ec85d00864eac09f9170873b217402193ab027e45c442e804327563ddc29e9187073a192487c878320c914f642e8043275637b46ac86bf108e45ea021cf7728f2385c8c38f77027e3a0442e84e11bda35648b2877f17c6))) (q (q (ReplayFast.packedGroup 6 0x1e5c025808304ce0f4c432854900ca0b14015893d12c60d9c19285b306f60d0448788cb11d22244481893f12e604c405d80d599be3b9c1e988650a920194162802b127a258c1b38325070e035446588e9137642b448c893f20c2086c9a88a0b02ce32b478a404b99be12bc00b8ee707a621942a4806500561be449e8325164e2f6c78e804b112225cc032802b19be3b9c1e988650a920b1449e88cb123212bc4b1833107563abc06081670b1e4294774404b8662099c37d4017895e244c5938017095e0f4c032821f17ca0d9c1928d8d17620e0c1a080cd23da2e7c02590b501aa086401589631d5e2f3c5d88ac30dea1a3c82390c90c122f049be810912b6342c4cd8137096e06cc61c8dfa802f12bc4898b2706f2244c2578b2706ce0f4c192834101b242d406a85bd0dea0194015893d12c6337c757841328460af44db88671376337c1e98325127a12bc03285bd12260d9c59380d5216a0d0406c8bb112c63abc2099423040a0af44db88670cf603345a1831f042e0cc41d5853714e6245c49d8167036202148528105002e424445e8a31110a06043f78bed1d8a096caa14a73958600ac49588c3044a119c3a19194936f2d0c18f88b7042e1efc8ae90f700ae0a1c58081b1136e1f1c3ae8be4936f00ac81b49138dea0d9c66f83d310ca180c1bd888d921e1a2e192893d00ca00ac66f83d310ca3b9c2a4889112e60b1437a8367197e0d02301c06519be3b9c16283d310ca1524015893d06ce0c94a9783850682243c8568cbf0c0516f62cd88b700ca085c66f8ee70f7e20bc4019208876f00a434385bd1de22392160c15702b6195402c419783ea41ac2cd89e9106e27ec8988a7e80cb0d9c19283d3068a00a449e896319be3b9c4328549032e01943a182c1076e232c856891912e61e74446460399be3b9c4b1832512e6104c3ce9422876f0c9466f86f9095e258c81783b706ce0f4c8fd43b788262fea160c06506ce0c941e9834519be21940cb867b1dce15243df80cd1cea12bc49e8963075616f405d8a7305761f14160902f076e06f40b18167122e244c48089b701be1a2c090838707061bd45f98bb1179e2d0c72290470eba349c339822b0cc6180c0644a73817616f40cb85490052232c4818c1e80cb0d9c19283d3068a337c4328197005239d403285bd017629cc60fc37901bd29ce66f83d310ca3b9c2a486f9127a258c19288fd1206244c46590c5058240bc5f480cf876e105c0b3406586ce0c941e9834519be21940cb8ee70a9200a473a84af127a25cc0328387019e2b0c5f29127293101961928cdf1dce010c3cb836707a60d1473a84af066201949708be480cb337c1e98865032e3b9c2a48029127a258c19290c52186232c4748919120624fc098935119be37e41e988651dce258c19285bd01a625cc0b381bd2846498c6e8806494df4244a1146f98df2004c49e836719be0f4c1928ee710ca1efc2a48e0b14e61f1460f8a6f19320d044878c6300d227c47448c4b155e0c945d385bd01a63bc67ea897298971f142a48c4b0b7a2e9a744c6f919be3b9c3df8e0b14e6307c7448a6f913e0cc41ba8f4f063e33b4418880f008e109c5374e8999be3b9c2d987c507a621942a486f5127a0d9c1928c9926c937be83386da997f16f44dd4c1f895e2b12384c70d0e112a665618a7d183d29ce0098bcd0df2227c4b18801153237bc89446f98df2004c257836719be3b9c3df8bc924022f3a37cc0130df222845c046f980261d0c66f84af179e2f1c773804310020f4c43286f90cf61efc4b183250f6a29cc54cc40d1fde508a539c013112615fc801837b199122461629205211912be4488845095e004c07e8a73197e2e3a539c4af06ce19445958a73111d1d2e25783670e962244009888f108a03f43288b2b14e70de4645821722ea2e3a503c4ab2bfd2246257903c911b0ecc1db81bd1fb91d2e257836719be0f4c42e832510863c0c77388650f7e19ec3ae8217068a03345c785db116a3d92257c891095e19241b383d3064a22c43a58a07170a216c1ba8c8b0682085c066888c940f12bc448874b06ce0f4c1928a0716620ddc54c4a078c920cc447685350682033483d8b808e9712bc448864906ce0f4c19290f919e21d2c6458341042e033483d8b3915322f24446c6491de232023a5c33114e63bea257c89106ce0f4c2578b830e962f545038e751cbe2232503c217043e45d459d474b895e2e0c5368ab31122258c1b383d31152397c4238b97163e2ee4757841302120de430d9423089a322c19e90b5040a256c10b8d0b133645d425b8b3b1186012c48b960d026d12be66f8ee70f7e12bc7d284af19be0f4c432867b1dce1efc4488367064a39d41a280cd11520cc42ef85db0956194429a88b32bfe0c7c04144af99be0f4c4328ee70a923c7449e8963064a010c3cb84af14e242b4209902e895f337c77380430f2e0f4c43285491e3a224449e90c5095e29a45c088e9119624fc481874b042e087c8ba8b388e9716cc4b1836707a60c9473a834506f204c2257ccdf1dce010c1e988650cf61efc4488367064a0eac9d9874b068a03342ef8e890bb619342579029140e4bbc03a807722c64614068858703260ac492d474b99be3b9c1e988650cf643143cb85491e3a24f44b183250056086c3a588e9119624fc48c935102c619cc35d8413192e) (ReplayFast.packedGroup 6 0x405408480d915d6441c57349b795be029c5698f79063e425a4b2c8af07ce31c47bc8872927b244c495c6591f11245e32c885292271afc71d490f8f0a2b8a46cc07f00fa01ec02f805b00ba480a32ccadf0cb20dec56b46598cb20e0456747758efe3efa32cc0a715a60114571877523ca1e2c32c8af7046e41523bac0a715a6011457180750cb3029c569878b15ee34dc67a43f981e2395c11991f686ef0fe485740a780f601f402e807f00b6017c0538ae506ee1e1c58143fd942a271ca55437795be01ec03e805d00fe016c02f80a715ca196456b877507fa01ec03e805d00fe016c02f80a715ca028c05295e7108e2b3c1bb8aeb021209348e3477580f601f402e807f00b6017c0538ae511b2579c4238acf15d6184457388a90ee919660538adf0cb22366571807b00fa017403f805b00be029c3c48ae48cb30e4405280a903ee579c423801110862bcc5678aeb0c9a2c2c35f80fd1a9a1962447c0fd15dd1dd63c18fbe87fb1e2457142418936175a053c05d00fe017c03e805b00f6029c44742199ad62bba053c7eb2086086410b80a7014609048998845160621244268b0b15d60dfc1fe8af3243e2b9c5238a13141633bc656826f04861df43f78c6910fa21fc61186bb081a2b6c577817912c90ff605280a90c2a1afc46c87028483134457584cb099e12d410c8241226614c442288490eea2c0c585837f07fa34645739483243e2a9499e88d9981e214a1fec6bb0d7e2bbc579866f0b464b4c168816484332114581878d15ee211458183fd15ae0e1446c8b0719021d743af87bf0f222b8c2548ae7121e283466f893d15b6218c43083cd0cf60864577490f948e1f5246cc8451606017403f805f00fa016c03d8f8b121d0ff63f5805d00be01ec03e807f00b6243c1fe80cd11b2028c052914306ea214c50a8d0b190204e40768ace87fb244c583835507fa0ffc3c6879115ee04f4571491392262b3c1c488d904820d541e68eb10f7e4822489cadf071e0d4a487c78d1f7d2366428878d15ee3ca48a1838f15bd09063f58adf0482028c05288510f1a1e4457b8ae30f9a44cc426814327fe2bac5678f2907122b5450a8d0b1123042409b4241848201fc03e807b00be016c02e830b111f3efc422888e8483099c51d889104820b6470e48cf8f9a3872448c26714761bdc3ac8e1c8fd7211458147d5909a2baa388cddb0e221fac3ea875b21e6296c2a692a51d4251aa388c7112871223e3c68b02911b4c64a1b475584221d722b2c5650e011a2e0f6871f0f5e49b232ec38f20d5180e5ef8621176916f65f4857d8262378c5fd44b7a32e2fc21dbc2a707910e0e1c6812a867b191c68842c580f2464c687421982e6316a098c1310af906f63ad875d095608ac11a900700f104c609890dd0c6d06ce11582351edd04c644791d3108a15f432881b302622d820d9c57d0c9a233c5e94131836604c45c741b3842e2e3c8ba888e8263332c2d9864d1ac62e8c2f18bf116560de4447839b064618245ef8a851616138432e818d128e0cfc1e688b3063e229c098845c831b12f40848379185e330c6d98ea7096e44044d7953882630c1c37040cf9a6e1f8c9b5408187a60c9419883670df2005c04091770df60d0406680cf067a3dcc5958bb50c9643a2067c36707a60c9437c8017010245dc1a080cd095e2fec5a3952f17d20cc437d8065042e337c067813110ce1a1c5da91ed124504c63e1830b17ed033e37c801706ce12bc5fd8081168e54bc5f483d300ca085c66f80cf11b2219a067c06500560d9c37c84af002e2fec0408b471f7624f4465891911d224fc470952f17d2033c19886fb0dea0f4c192917706820864565896313763ec40698973043a0edc39c8bf726a22fc43e691eb02cd033e37c8017171d0206067826700ca00ac49e896319be0f4c1928ee710ca0b142a488cb112224644b9813101020024102935a830343dc89880d58c8e42ba067c6f9002e12bc5fd836719be0f4c1988865251a243a00bc0cf01aa337c1e9801710ca0d9c19895db1ea2020c301888c819f337c1e984af002e21941b38267019e585c48740cf99be3b9c1e988650a920194162802b127a258c19288cb11222464067413180ca258ca1182050101035625780171715012e325863f2781005e257804b1586005c032802b127a258c66f83d31dce2194162854901aa104ca1182050262099c10f90ad0f3a01940158cdf1dce0f4c4328549058a24f447086f9064a0cc44b986fb1f624212098ccdf1dce0f4c432854900ca00ac49e8325112202044b940d5895e258c1b383d310ba0c9419883ab030a1a140c6890f17b60ed41ba88b703ea10349b3404b86ce337c1e9886500960dec487404b99be3b9c1e988650a920194162802b127a258c19288cb1232012c04182671122033e4b980810012081406783b28103019466f8ee7058a0f4c4328549127a00ac474893f11ca24ac465891912c60c941128dcf26a203040b38085037a29ba025c0650056337c77383d310ca1524162893d11962464470801712c60c9419886f5116e07d430188910d1625cc7a78971081a508c9318205018226ec0b380811f61005e66f8ee70f7e019410b875d0096337c1e9801710ca3b9c0328cb900861e5c09892410eaa035433f8afd163d03561b383d316320e1c85a80d48263337c00b8ee70086)) (q (ReplayFast.packedGroup 6 0x963b285ff004a33c454f402581fa18dc1ba8e1f019a178c01e8039007600fc54785971546186c0128135107e26ac4854597916203f43478e1f0c92168c6a5859703460a0486645ff8eca03f40098acb007a00fc55986bf0bfe26c44da89d513b625745188d15157e19645478d130c2e10340098acb007a00ec01f8f011d5a2a5c7bb84e88cb319448b68a9e8bff004c5658ab30d7e00ec01f85f50c26185c5518a8f2bce2a7a257c32d1f6d0cf63048ca70c4d0bde0038cc32126042c6568e211102267c1b29078815305c406440a7a54e2e4c3128ba48147407c5aa407f855e0a9c0ba816b0a4601e203ec0990f3d01ee6b58005179d017e2748c23146228bc45e84af1cf50176145828d04b246aa02dc75f08f631fa028c6871eb5009e00380271fe60142003c0071606016c57780fd00ba192402f405d800e2c0c02d8aef01fa38ec03d805d15d6029c5698af31226185c99e89c1195a37843f788a715bd017e003805f160501ee02d800716062b3c44780071606194402fc0a715a643e456f405d800e211c581405b8fd6001e0038af300ba017c03d807d00fe016c0518fbf0efe2bec3ba87d4800f017402f807b00fa01fc02d80a31f7e1dfc57d878b15c602a432c80a715a6168c0038b0715be0c7c45b82191e7643dc58587ef18d21de43df81ed1292134456785ff10a5001e02e805f00f601f403f805b01463efc45580a715a61e2c571800715bd04e645b8461106e07b446c413787ce030a051cadf067a029c56980a9116e04e458580a322ba0bdc4038c4d04c9028e0538ad3067a22dc09c8b0b04322b8c0518ae7063e348c05482430cb2033c4878acf10962bac09b8109121630bc6d98371294e2b5a09cc33d01462b9c0538ad3116e0c7c69180a5160e02a4121865902721efc3f18d37232607cc06a8ae3121e214c7588a0b079a30bca4a846115ae103491e490f81462b9c19e8631019e2b3a268ca0d1416337c65688631b3e21fa1fec7ef103a29fc39686bb0c1232a443e4139916e029c569831f0152090c32c915d13d220e43f78b0114c62b6c19589a2814b1f7c6628dd481470cf40538ad3015219640518a4710a62bac312862915c62b3c4a484d115be0c7c79d830515e9028e19e80a715a602a41218659014602945058a15185e342c56f831f116e348c71d8e5d15b632348e88ad7291e2b3c06c862902710cf656f8af3121e22b458383fd0eea2b9c575833d1b862b8a19ec775067a2baa487c0a715a60c7c5798659121e2c1c3ba8aeb122e24f43df8d3707fa2b9c4b08ae30c56214c4958eb1141a282c1e68cdf195a21845778e3b0cf627ec35d88370fde21fc20693390ce527ee0538ad3063e16944fd809715ae020475e8ada92c318d44b043fd8cb2188433f83fd1bbd24f60538ad30152457417b87770eba08ac13249178eea2bac0538ad301521f8417b88390aa61d8c115884d04c9243e0538ad30fbe44146c18cc510e123662cd80468d431a8484f47758c2a24f22ffc6090c3a1cac36c8aea8433168c74886db1e7643dc18f880d008e07b42c691310e5102a671d8adf01522b6c03d807d00ba01fc02d805f04322b9446c8ae310a221e442785ff15ce19640538ad3063e1dd4429862918951dd60538ad31416285465689c718461fbc79d8af30c4252ac577867f1ad62c1a2ffc07f00fa01ec02f805b00ba18d43ba4007a1ee001c3f28cc48433213457580a915b6086457186190bfe282c48b45ff90922c2c4268aeb0c322bfc5188d4315e6196456f80a715a630bc5048f910216245c506878b15ee365c5168ad723fe2c1a10ccadf014e2b4c0548adb109a2bac10c861d159e46d40884219814e2b4c4248b0b109a2bac57f8a311846350c60740a9815217fc4878ae3081a2b7c2118b0b14e608645834a7395be19644298caf183d243e2068adf0846107c210804710a20cf44278aef1ad6243c5838a7315e5243e63488b71b6d0cf603f807d00f6017c02d805d067917fe0538ad30c12243c57386210c1e18943148af315d62b8c56785a3129217fc7f18ade921f029c569890f109a2bac30c861d15c62b3c8da8afc921f01fc03e807b00be016c02e8ae50c12243c03f807d00f6017c02d805d0eeb44243ba4c4b959e0e645824c1f814e2b4c539887f181f2bcc3f78f3a95ff343448b4afd82222b7a539c65900fe01f403d805f00b6017449588530d76244c5058a1515d632b44e3884d109652ac5728b0b0cfe299c43f8aef15ce2bfc3f793c8867b213490140a9814e2b4c0548adf15fa0cf4571862b0c6229ca57ec0a915be029c5698ae70c4218a4539caf30e9a2b3a19ec0a715a602a456f833d15e618bc56789658732319a19ec0a715a602a43048adf067a025c3a690f71ef23daa054c0a91a162592054c0a912cb285448b489182de01e209bc6590146029444840a9938e01fc03e807b00be029402d80a900ba2b7c09b8af30e0652ac35d89130cf62bac577884d0ce605cc3378ae512ca30b488a49658cde19cc0b980a715a61dfc57b875d22a608d49d1413795be196403f807d00f6017c02d805d12ca2c1c4298a0d19be0d9c09b83cd07c2218c56b87bf06460cfc10b875d0ea23efa09bcadf116e04da537c64b23ee26de0778f30826f0f1456f89b70cb2029c56980a3014a0c7c3a6845d159e0e3409b813915ae) (ReplayFast.packedGroup 6 0x15ec7e586f302b61de43ff8eb9004246023bcc34d23ba032c2658779042a038a3bac38f06ee03f432c859d03ea195439590590aba0f8422f8421008e161c41746598caa479492b837f03ea42bc8ed93fe8c3730bc7c88b6a86ff0dfca2a458f948200ba283c3b30772062c2c7437f871e1b3c369804706ef19540fa85a323c642ba1acd149237103f632a80fc80730dfc01c4181914607d46f79452807719540fa88b7215e3f8c8f1845f03021b6c95f81d90de500e60228039166a00ec3048621167607d48578045071e00ec3048039166a183c59b8621167606062d18fe323c61b5207ec1f5071e22bc1bb403b808a00ec5a28d6b0a0d00ee01d8045030200e430d89ad145e2ce40228b3501fa011459e835900262d1c32c8861143a21340128b35149a2cdc83e917d05ee1aec35f94551675196659e8b3500861d3c3a2803d19ee41f4597832b2b85186e1ac8045167a2cd466f8b390c362184021884d19ee41f43738b2e8c3703f459a4359808a46ec59e403b80760e3c1ac83508a0f011459c435981c603340228181167a00ec01c8b35071e0d3ca2b823d1d1e0b4430d8b3f1672004c61b8b4716821cc432e884d1ad62cec59b8b450a0e37741ac812c8c371dfc59e418180760e3c1a7823922664ffa01fc50b029a143a01dc04500720f84597832b007647941fa8d371d6900ee02283f7168a47941e6803b007e2d0207ec67b0cfe2cec032c1f5230500fe8de87ff0b3e1f44228403d909a46f201dcb3d1b9e1cc451191bd12ea213483e4039808a0e3c078925706a60b5c5008b38804b00f45618a9f0072009401d837f07022a4c0228a8e8077009401e8659158500960128abb111e0194559803f1416330c01e8ac30c2a00ea032c0390c3603f40c08775152500fe01f8a9300ca2acc0c0c0390c36191c54f802515760c7c45b85a31e7631a40f6818108af3f943954065807a2b0c49e8852807f00e401e8ac30c361e3455b8d2712b2448469b803f1f1a2aca01fc039153e186c3239193275900e601e8ac31546009455d8039153e186c01f8a97012a26c201fc0650faa0194551803d158600fc8538a8e807f186c01e8ac3154601943c58ab715c22a7c01f8a93063e24ac5638399137e25540408a9b23a241ac559862b10a5019601e837b158500fe01e8943158500e6551803911b22ada01ccaa3007a2b0c0128abb007200fc3ae875b090626d4559862b121e31a44ae80650b1613dc42689851556330c01d4065807a2b0c559862b0c361d6c251875d15c22a7c032882f1066268c18f845700f238cc11d490f954600f456189b5156618ac4d5861b0eb6128c3ae8ae101363e540328a9f0c36257448b8a93046a01e40f389dc80cb009455d861b0eba085c570892b158e2a7c01e8ac323ca47442288a971536201c03286fb141a214c6d1890e936b009455d89ab0c361d6c251875d042e2b84551892b158e2a7c01e8ac3123e07b44da807912ba03a44ee91f7220e47948e88a8f25ea2a5c54d8da300ca28324aec22b12b927760748169035d26d654f81ed116e186c01e831d05ae44b411a84651fca41fc1d349b18f222a4a4d5c61b0eba2a8c4d191af155d243e4878a8e934708d44aec9171525256630d8dc3155524f601e8ac3004a2aec30a888e92572a7c671861a922f00f43c88ac28eeb00f4561878d156d186e553803d1586186c54786290eea3812489c31f21c5186e30d87758eea2a9a46cc03d0f162b0a30dc61b15262a9c01e8ac311b22a8c31288530f162adc54f890f807a2b0c1bd8a97121708dc86c48d9804a2aec30d8a93154e00f4561884d1556291c54f80450cb30dec54b461b954e00f4561802515761e443c68aa3156e186c32c8a0b148e223e4268aaa8cb32a9c012865915751dd60128abb14161966661884d007a2b0c555860f14a5186e01e8ac307120e145478a97153e17fe8998371a25a4ffa07ec9ef155d00ee01d803f0bea1afc30d403d804a211455d402581fa2b0c30d8371151e0e042ff8ab30cb20e043bf8ab7007a00ec01f87851546009455f8d1513ba25747568db315362a5c6468a9e804b0094555863b0f9a442467a8aa7152e18a446c437186e22acc2ff837b06fe2a5c54f8a93008a365ca3c45ff8cb200f43bf8ab7007617fc6d9888f152d17fe01f803d0efe2adc4ac895d13b6285c68a8853157e1e1431087cd1546349c55343718eea1d9401e803b007e17fc3c287870efe2a8c5498ab700a6242c487837112b222f44ed8a311a2a2afc3e68e4f105d243e206874d153d242e1ba837b14f62a5a2ffc5a30bfd23661c3803d007200ec01f877f1b462adc5098a1513b6342c68a8135157e03643e68aa71a4e17fa447cd97153d1dd654f8775152e03f456187850f0e1dfc5518a93156e1fae11b838d195631648f2477581fa2b0c1bd8a9f116e2acc3ba87d5941630bc4df477581fa2b0c3bf8ab710a6377c304862b154e442455146598f0e2a4a30dd00f159503f68158025804a2aba050d049046a3a82012c025158603f4559861500262b2c01f803b0d7e17d44cd8a150efe2adc01e89b113b6345455f87cd0f0e2a4c67a80a1152d17fe3c28aa281fb009456180131596178c01e803f0f0a2a8c07e8aa70c1e294c3c3877f13622a4c55b89db1a2a2afc3e690f7153d03f60128ac30f0a2a8c4f7877f156d)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc610086e1246a211c42280eb235e210c098839f09d2104c0028eff205212bc55c940701de215437d9429105e150435d87bf171a4b0c67246e18fa628fc3db8eff28d10e7e423884501d64f247c18a95246a05cc33b8c5b035212ba100c845073e080466e8bd6873f211c42293af177908060028845189e001c012884302621afc4228e81108e03ac0218e9504ce1b849bc8a31145e274c4ea8cdf0eea1bc4878839f2a0a218443184e90cf61a1434183cd170a175c24181170eae458c10b802b05860274470879f29d20a1418d82b304024cd46da94488de32dec30986f10e3d1de64ea91011ac11dd630486510de22c3238fcd6116451bc635f8f1b22262e1a370d0f923660e6c18f8e5f0dc2015c6a7466da02a316a32cc40d110116263dd87bd1e5600542c487ae8a83229c87c839b063e201432686e0895f177c2ed864d20511226010905c88df3fec11a822b09fe19b403c80e9019111b64238845077a1edc1bf87af111a40643d640cb908a032c3d743af9a6e3c821bbc8430f3e49e41e1434791da579c0a541a7abce22cc0fb8f970722210c0989133225a34f48f2807911024b8c0d18f7a80db22c49e180cb108e210c0d3857b0de601b20d3c71f034e31eca8d807880db22c49e180cb10b600142bd872b008e2074180875b0eba0d1c8ed806d141d0d1e10b88430cf62dec8c982d709e613a41a38b450f122fba1a3c37518222d4a065c65719e222c442380051086026c06581eb068e0ddc3958727103a0dfcaf2830b0eb628ec80187ba86ff1a3c0754377909e195c02c8cf103d61b4c0ec81d703a6056486d8b7b06ee1f346684377abbe2e1a1a3c8b11379094e1f08e5084934e641d742458f162e820c0c65519ad05fe8c99106828f0fb48708c4681bb0cac5ba403da6522fc201dcbfb16ea2fb45f2872f192d007601d91e5008a0074899803c80770e3c1a7803b00ee011406e9133047903f60f4811502b50376118801d008a00f201dc01d008a0e3c426834f27fe08e48de40399f562cea00ec03b00260ddc00e83f701fa1f5200ec03900760ddc0098045071e04841988851030230045c88853003a0d1c0bf840d084a109c0238b6b004a001c2b088511802214c50a89c71416330c6178d4d09c20cac7a5836d048646d48d18f9d028e042c1228e7d1326037403381910ac9037600380251cfa23f406e837e848b09241298b3e82ff004c1a383cd114228544e38b9110a2300422f845d03ba07a418b8047101a224c35d9024803b2284009838f07c2328421182451e8607a40bf801d076b038c1a84347941a337c5c8834683030e3c0c0434790ca2f42122c3e11afd00ee3ba803b14020fcc92b403b800e00943ba803b007201141c7812109c221446008779111e214c5068a0b142a32e46568c2f138e0d1c12293852a463aa41da91411e4e11b45d48bb30d7e3adc34286830fea027c574946288db001c0128cad185e45047548cc322b238842d38d510e7e1cdc46388f11306225c46143b5aa464e146618cad10a2300441f8d0308da2ea41da8bdc88db20fc35f8d1306ca17c21dac007004a0cbc196883f1d52214460081210662354434483b508320d9473e8c1d0be623f406e89cc876b001c012832f107e21446008121066221fc3fb809f11fa17fc06e84890b9109164288c0110a628544e38a0b141a337c6868659048a0cac23783cd07c221945bb434790a230044298a15138e283466f8d0d141613841a383cd23ca0f8429283b50cb221947598244876b214c50689630cf64dbc19584131f0e0ed435d81630ce10d1e4288c0110a628544e38a0b195a3434270854108da2e945d486590d7e350c440936f081a47f4742945d078a0d1c07d86f109322a0a236c4e110a230042a0846f1c9621449c28c0110a6282c7108cad1d52283465c8d510b4e330c27085c909061514236832b26de47f425786f7091112be16f8419133e011c43f86bb0a561fbc63e83468913001c012832f065a23c460e84af139a12246aa446d800e00944298a0b1c4232b47548a0d197235442d38cc3185e45048ac846d1cfa231c60e8977130612547ff872f112f042c847454190a230044298a15138e3434505867b0cb211be4298a0d19723184122c025000e214c5058c2f195a283466f8cb9005e45041228bb917ba29b471090cb10ca21844bf8d06848b001c0128853141632b46179141005e28544e38a0d1fd639f44788c1d12ee241c2378a65166e2f0c60d85410b56402408782448a8332e42e2874908da151c24a446f800e00944298a0b195a30bc8a0802f142a271c7f58e7d12ee283465c91591b42169c6a88dff0d7e11bc2a082f7092919666568ba517522ecc87786bf0cb1223e6b587748ef304842708d6b000e2f145da8bdf150a21446008f6517fa214c6f28a0d1416285465c8cdf1986271c4328e7f12fe10b4163854718763d8c4ca85648eeb00ec01c837717a621446008f4d02421dd445687788fab22b48d08c468ef30e3c4298f87141632b4440840d112e2daa3bac85118023d345c88853141628546868cad138e220420d8bd1178e1966012899f1d56272a1bbc64f01e2495c1bb91e486ff36545d34377894a177201dc8b700750d66003860f1aa20d6201dc38f06fe03f432c859d0eea00ec1bb90590a9e157432a81f5245a1cac03b84510a16) (ReplayFast.packedGroup 6 0x1c05a47bd804a36d2007c025001d1eb6003802528c90b8600382e08eeb001c8af471f804a37ca365c007004a1b2a378c007004a470a04fc025000e027a370c025000e27f2358c0071f5d19b600391b88ca3001c8db4597804a001c8b54589804a001c57c4541800e42e229ac025201113760128fb0898f001c012900c895f0094003901c891300940038af088df001c0128f7e88db001c4dd439f804a001c8264395804a2ba21bfc0251ff90dde01288c886e7009445f4347804a230a15ac02518710aa601280071839091e012800711e108be00380251cf908ae0128007118d07e6012800711cd022e01280070115052e00388ca823b001c4744069800e01a2075c00711c9032e0038c3a818f001c47040bd804a3db2057c007048d02a600380251db5017e0038c648023211c42280eb108600441bf8e1f2b62192402f9229271205e405480bd05b60b6416783c3015e40ec47580c724620852057d5b111320c0c9ce80fb09363a52054c847108a03ac00895b106fe017c91486491c3e23ac054889902963a52054c19d20763cc480c80c680bf0044423884501d61924ad8837f00be1f3481d84ab061606f44d98a3b08d9017e423884501d6192402f88ed0c6e165c1ca8a8a80bf211c42280eb0c9256c402f81c9068e032c813405f908e211407595b106fe4d84876864900aa30cc54590291e0e03443d78ed880232114423801100be049c057405f800e2114423884301d6017c4548011023a2d2c19180a902623b9429a8b85170629645c38b7f162a049c39781090c2e3ba425f84e9073e1fbc3d78de1036228c445e89d512ea0dbc4d79520823b211c42280eb023a46bc05488430d321bec27482a70cf600440988f830b121fbc3d784f30cce0f34784840d231e2e3208ec847108a03ac02f864d0bb6004405488a91086001437d84e9073e1ebc0bc908321b50046423884501d6017c326811d108600440fc86fb09d2474411585db18b6397c80a422b8152211c42280eb00be193408e8011000a22a442181f90df613a48e891fd28ba107c023852b081a04c433d91af2abe4b7c3f787bf281249320fcc847108a03ac2a080a8823b1a5c6874011908a211c075805f0c9a0042054c847108a03ac02f864d023a004402f8845023a211c07588a90152210c09881f90cf6010c67e820083f3211c42280eb0c9a311403b85d70bb648a424d9389018e4534151822d06ed0476423884501d6017c45480a90c9a31144218131023a3b94af386fb055207e4115867b08de175a115c04310c22dfc50e8cad26f2492435f95be83f3211c42280eb0c9a210c04e85990776098c57690d703f2142c24d80fb054638249ce41f98b32131c2c280fb10660b649ce411d80be211c42280eb0c9a311403980771086047418e88b321f2015437d84e923a247f40fc830f008e16647388836823b211c42280eb00be22a405480430c9a210c098811d143a32b4100d379024f2e0c1b98b7e823b2184431867b079a4dfc33685da8153017c0028847108a03ac32688a917de2f9c3c18b4521f22e32008c3910021017e02f81270fc6017c3ad8201024e017c3ae823500b208bc168823900ee02a4423884501d6128c2e785d504560324aff8857056a3b24358811c856b211c73b8e5f250108ae423884501d6017c25181270eba08d41178239108603ec8c54201824e017c3ae822f05a202a4423884501d61d6c91484a3018e176c42a8888824f02a402f8847108a03ac42191af024e1d743ad92290956128c03c86b302e205cc0b685db0456215442c8815202610d47a1412780be02a40938847108a03ac8d780050f7e080491484ab09461d6405e807910aa2164328817102e60ad4237c8e322c50ad6421813109d2104c6fe8163108a027495f82b51e8608545c685350486485cac78dc484031efc02f80a9024e211c42280eb235e001442185df0bae033442a88590ca21d7c9e39015159219dc85480470aa214c40ec81cd20ca008488c845f09d22e3429a8d7d1695049e423884501d646bc09382010cee48a42a894728403211c42280eb235e02f442c95f10402501c2ef9153018e458c766866e840312ac3ac913c824f211c42280eb0eba08c43ad9229094605c479040a980be211c42280eb0f9a1d7409391af2766293c8b1852500f208040798231015205c427f94188403211c42280eb00be1f3409391af149e458c29293b30eba11bc03c88430476462ca3a8173202e4e52093c05f0f9a1d74421823504720b2c11782d7186e45ec8c5405f908e211407588430402122440184dd00be01dc3e985a5095e458c96f87bb260613a487994e9059a0b2437080590df6049c1aa915b1506024a370c83910ae0a12257c20109121ebc3f78005108604c442287b3095e05e41e583c9081a07641e686730cf6463c62744af840212243d990290a5a200c02f80770b4a1f4c40287ef000a211c42280eb108604c42748c23145e337c25785d70bba19ec37086fb0a824e045c646e1908e21140758093045a08541318395114912be421885510b220e418d82d105a60d3c37d405f840212243d787ef000a211c42280eb108604c48d780d10a4a40a43d984af00f24d3ca0380ef1f861aec274805f159a2d445a68b590ef228c2244c201108e2114075839f0dc246bc37891630cde1ed44e484891485)) (q (ReplayFast.packedGroup 6 0x410405891630a62238c23f84468163014c0588f47022e19ba105c60918122144600840720822a9402984792c32082c24d80e50d6a045c8b18f470cdd1ad603987dd054a3fb443795371c3a20848b34479808218545e3440790a2010430a8c01080e11e44288aa51812014c30486b5110f22d408846b58082185423c8c0910a22a9481188868a7b1dfc5eb4479808218545c14407a35e2f1a0acc0410c2a21445528c01181218242038b3b00a60e4c02281592991101e4288aa51802182460980410c2a21446048c01051312a40e4c78d17a901064288aa5180230243048041154245a400e80f10bba12a45dd8f81038f014c1c9815988f214f2020d10917763e044598159019a01020acd109177605643bf8bbc82b3176c0ac91af176d0566029815905120e645bf41598936096c12c8053116a011c73b8159038e0322020c407177a014c24d84a5039201e435a85db0082039235ac4a506f6072403c8407177a442424d86b525da2eda45ac4cf0b32144a35ac67b06360c8c5e186b512222dfc1e683d312ca2c245b48259230d07260e48bb6880f442420348b3a2122eec7c080530bae2ae422385150aaa01e43bf8bbd0996010489a428985120b4414548b18efe2f22454c67b1bc9229e0028f708a5f49b42cd85a10a5e011a452ca3b27ed226604e80990dd5225e0f58e7702b1224e1be8c50911f331481c45fd8bfa375226cc09b013213640108264908f01a44bd484583b2383a421c6850e011dde4c680c681431ab405047559f822584050cce701411ad603b86b48e97024c2ed46f39cee0322357c6ab0fca1294a36435381e20e4c11b83528caf389caff8d490b49174625585d08ca701cc95446498d5e1d8231bc0ef035d17ae5a68ee716c917463f0876289e708a41c1446d964618745de4279a29a3932109c19908d904fe3bf8a0281a32fcc1bd8b5a809b010c430401182f20344339869909e6506400990d708420134153807d05ae44c41e6840d0cf600443db87ef027e08543bb8fe7231e4c5c5fc413f809a05e40689419054e19cc00990d7084201f489887b70fde004434c84f307d20b4c16b83cd03aa103433d80990192174409f884d213209945548ff5231e439209fc0131c3a213a068c04d03b2075c9f885eb01a10136008809b04f207649f880d10a6201d40bc83cb1f320844109828f24523cbc37180130bbe175c304804d0fde04fc6ce864f09ae3bba09fc013079a13cc0bc91f519f603c44278b8d027e218c5118d0d1fad013600981792452175c30485df0dc6034428b83cd03b21aec27986370c9247d467d80f1109e2e348f0804d1d61192600981792452175c2ef80d10a2e1aec2798d9d029e193c0a68289049218de5fd8bf317fe46fc43e459797f2373c5f244f382f2026c279859721ae0f2c8d7941901a2075c2f585311f3215443aa45eb82f20f1486b8525272a35bc03c45978b2e1f3461b93b3054e46ba2cbc02109e605e48cc4511804202648d782b301a2177c8958521239a06a48e8840a89e705e40ec941909e656640bc81d92832075495d84a30f9a406406444f382f2076433994190baa566222ac0bd110110de27987b6873703744a043919f9203221a4c861208a0bfe3e287c3018d0bde562924485033d3cabe8b42834f08c485e40058a2200444238005176d01b61528078800b069c191884300220014423806d1e9a04c44228bc717962f441408d4d17222e9c7c9860b222e2f3458e88591bfe120caf38bcb172a288437b8bc8850300444228bcb00da2f1c0d38843108e3d341408b950c2612f472f8b1d00ae1e2478090f516710a0600888451796193445482f71791069e008884516a60e440d388dd075e2f2461e8436834f00140088bd1108a2f2c0368bc71086211c7a681311a9a2e9c30581a7031a26b44ea8cb919be165a0d3c06d00222f1c5d3860b000a2e444238d4d16a60e444218bd1108a2f2c7a695e7034e2c745e484db0e5e40120fbc10b068e091a0c6cbcb1b362e520a8c34d06920a32036c011031a01b44478511116a3be403682670a22211c42280550ca622d42d18c4318660544140858308aa1caa036c01100da2e9c0c681f70a22211c008806d1a9a21145db8b3916a60e6c7328b95097a0bfc90e8cf100ae2c742f58ea7042e26b41b38c5685ff399470841f78a2207dc17f851121f214440fb88450cae015c1c888b5063e3354146820f2b6a099455894a48a2300445c041bd856a031a0d9c22f018d01b600888450c9222c428888a91126225c0d988ed019e29bc3ad875d2032128c16880e5106201b42ed41b3912e224c288863706ea22a445880050c9200444218131108e211402b93c3037a1f3469b86a50bb606cc0d481a30e5a42ec2cd882b0d761bcc1438f2f048613a46af8d5d252225543a58b52912f192487c851111520bfe008884505fd224e28886491e0e0eba447c789172905462d18c331d8a16140a845118c9200444228bc917962e0417bd0f90a21063642280111795009601282f6800f001c0c6488d800e2a62444c0072159216e0038f6280e3009400380708ddf009400386ee881f0094003840e90b300944b54857800e27d242ac007004a301210ec007004a087205cc025000e02e240ac025000e446a406c007004a29da281c0070a051f8e012800718551f560038c62816b) (ReplayFast.packedGroup 6 0x44cc3ae83130e521adc1188d44878322dc4838389000a2f3c48b831f062e2ce43c887870f1a2e545e58bc9003a168c0ce8f29109a01544179133174e214c55e8d4d062634dc3e691e51416186c4738e3302de3c8c21e83c0922f22dc0028bcf106e155c76291e5172a19743c8805704e22ce2487c1f31e55241e6c08bd091e3365c59c48eb800a2f3c1c488531a1a21745348bc717220dfa474c8b1179519d6674874a8a6707d432586a123ca495a1c4c005179e23a459c8f55000a2f3c4748b3917020e2458e8675167200142998bce91d3001433a8bcf11d22f241c08b8112162c72474c675000a2f3c3c58b95000a2f3c1c08b81008a2c72461c77f1795222e02281c78c9e071ca644675800a2f3c1bd8b528c9b001415b8bce8adf0c7c8354511800a2f3c59c8ad5163a14441c28b8116a614ce3c885ff172914460028bcf10a6291c30c8ba70f0e2e540ce8bca839b2edc417888b107220bc17d8587008e07340ec86bb0fde2f4c71783cd170200145e7831f08be2ce41ba8a470f222e9c6938b948a1b0e4c4a7447990922f2a099cbcb141a0d9c66f832308f204cc1b4c3d91bee0cfa099cb810a1a09441218a69000a2f3c5e987871672282c6568c2f221a0c8c5c08a0d19be37e450a8d0b0b661e143b68769172a21fc4a0896506d2194426e8813163a04cc6ec8dfa8a1b29a40028bcf17a61e1c59c8a0b195a30bc1919141221a283466f8df91426276c65c8db30a1a34b46ec856f0efe1e145e38d1517922e5445b8bcd063e1f347d4450d8b6608bc15481f9018e19d448490cb10c2402c2a38e5b021d11e60028bcf17022f2c81f8a0b195a00145e78bd3185e443419191410c1e1884038840d0c522c743a68bc6856f1e145ca4283800a2f3c312862904e72e5400e8b1c84d304341b681c52115081e4298a0b1a06432c0d941a18646214c5058c2f195a4504506836719be25cc6798df906de0db40d08b1b219617942a0908a8343214c50a8d0b141a0d9c19180d918ae365409a8269040d067669387cd05063cfc2548c0d2212193c3268609243e370c3af82172b32349c3df84e10fbe34dc47588490a6609cc7a6819d078a230c15b88f0833b06840ce89a4856f0adc5e7951f11d109ce2998d270fbe212490f91090c9a0a0c69b88eb030a12a46068f3f04ce193c3048dc30ebe085cacc87bf09c21434a7389a50d762b2406680e903460acc2658c210a22230c47884791aea1ad418f846104e6206c3be44799bfa241c43188611dce4c441ea868316ba2d4458880272a3e042423c48f196be2f0c5948bfd02123ba2299cd270fbe212469b8ae105063cfc2548c0d2212193c3268609243e370cacc875f0f7e103448789a501d2132c91b88f123aa14cc0ec94e691e34afc29488f0921f19ec34d8f4d19fe185443089079446287445e8cad110241b2475c1a922622692141d1090c9e1934304921f1b8612a43af82171a4e1efc27087df15c234dc3e682830462084442488eb11e323c42ef913121c123c680a9065079123b635d8f4d235e539a475c6fb25364da446142839a4e1f3469b8ae10fbe4424327864d0c12487c6e187bf09523e8407994070bbe19ec89881a106a20dd442490d1179e0a0c511886117862ca40848bc317ba2ff41d18b7691872dd45bc8b4916ee2dcc5b48b1316da295446148e9979e00444298eb1141a0f3466f83c31569239e4298a0d197208c43af875d09061efc2e48c271d6123963ff883291c3175c2ed84a501d201e246ec053050e305c12c804701ca225a46cc31f1b82025a0e5c31f08ba23dc8ae81cb18d1234648880cd1f3d0dfe4e28a2314623aac37e886110ca0dfc2a1866c8c2b2fe47028b2885073434429940f012e3c3a0a3cd372129002e1f68c47028e4b340d082110505000600580010c2919d65348ba70d0e032a103c6890d0e0d9c65c85c906860d042e1820707b219d407542718b36168445b94a523ca23dc0e581f3011e09c2465c7df11931e2c5e448c790922f4a44fc89f062e207c89448c3a0c20e1c5068a151d623adc66f8f25138e0f643fb87f500361c7a45fc39918bd22ce50a89c7141632b48604851a4fe29aa423c31f291d1ad622d882908bd0c0e45b831f1d064572131c2352091006e341801a803f007ca7d426184c2098c18183051e89185642384948c23302c023448789062b6223ec3d708dd07fe0d181fe88f30db46e48134888f0d1c49d40b58c22390c05a440782ea0f12201c09f018d018e031822f28c10e8e4688f9085fb0bf4243428988fa1d6a105c9390551072606980db0379045e07294fb02b9010607781168023004442880410c2a30041058289074634dc0e443a38d362f1a0c1c6ab1d421a648e681831da10a260088851008218546048c010f1a349c5ea420b841621445528c0101de0044020861518121e341d18bd48417214400880410c2a300460486090512178208bc39912a1004600880410c2a1824604885118022cec2038aa500a6045c2f080ef00f205662cf8514822f21445528c0100223024252807901de010430a86091676101c2ed40b184ca53a440287b68023010430a8b3b178e01dc2038851154a30240298c010c1202c40088f471e0900463048c0910a23004552840700ee02c4105815922c614b418d87d30bb603941139491292e2c2400884028163))) (q (q (ReplayFast.packedGroup 6 0x214c50686a7176e2f1c35686f9101e06746f48ba6901f1c5435386ad157a00145e7813b00222f441c488531416330c6178cad141a337c3cb8bb7178e2f24026878d1b9e2e4459c83cd071a02540e588a117a63d346898eb71dea090c47348078f8a0f54758474b813e308a38ac84d0d4d1be60028bcf172a015c3c8878b16722f241c6831f1c451ab60028bcf003a2e543c8878b1672242c5e4427382762f1c0028bcf0c5618bc139400b915a02ac671800a8d4f00145e78bcb0efe1e1c4788bc881870fdc061461b800a2f3c1c4885285e30bc438a41838d5a060a0e6c61b039a3dd45c041cd8d4e00145e78389039a214a353c61b027600145e7884b002107365e8861b039a1d2c5e486a716d6108c5c046a7941630bc5068389000a2f3c30d81cd081a1a9c5e586f906562d4c3c3836d04622ce44258e571579186e0e6840d0d4e2f2c0028bcf17a6186c157833d141632b443f87ef0f6e1f34458433d871204ec5e38005179e214c304833c8f4f0e2409d8bc7000a2f3c5db80111a091d2e0028bcf0d4e230a389c005109d186e3538bcb000a2f3c5b5861b116107363538bcb000a2f3c45880210c362dac76e9395033e41dc0e684ab0ded186e30d8bd119c62e0230dc6a7179600145e783890c36283442987850c121c4a30dc08116a61a9c5e58005179e186c3bf934716723cfc5e44713a2122e5219ec62b0efe0cf45ca46a7909204ec0028bcf17a61a9c20683890c62214c5058cad11021aa64268f4c8d4f2f4c31887650f2e15ec5b587ff1e8918c609d8005179e164642680108af70cac2098389000a2f3c09d8bc71f0e214c3628a0b0a5332b4617844fa2821bc21fec62b1f0d04ee09d8b80877b0d541a8823726c5090612088e0870b09043a5433da2122f22141c8310e2620ca0e6d45b077904f60408ed2827704ec45b813d103a0cf45e882830cf60e140e68728870b04ec1c28bd3101e1b6a1c2c13b027a0cf45e882830cf60e2445b8005179e07341fe433d903a207c45b87e51a42331435481f308c21ca418381d90b0e011a141c389027604f440e881f0f7e22dc0028bcf10c2288c68688530c120734396857b0e5644c47f2859108c1073609e813b000a2f3c0f981ed1a6e31a4474413d916e04ec1418b53000a2f3c2278b9521ee2ce41c285290cf61e1c30d8bcb174e31a40f68631027a514c19e88131b2904f60028bcf027a2f4409d844f172a43dc59c87871796201c5e9878d179214a433d85a3116e1fbc35d8c3510fa32bc0e64631909a3532294c44f172a168c45b9059163a43dc59c813b0fde0a0c5a98005179e1e1c30d8bcb174e201c634862917a607b43948e551b4504f60028bcf089e2e5487b8b39116e14a4a5c887707f61e3409e8bc88a53113c5ca85a3116e414c535444f800a2f3c22788c88a2322dc796888e889f22dc09d87ef000a2f3c1418b530f221e1459c8bcb063e201c4898c6910722f4c5e881ed14c60e245b58081141a28bc429887f0c6210344b88b1c884b0c7c691424b8646450209dc6a702762f343e6824a827704ec12543038b4620ba125c4250a521a9c1818b39116e00145e7882f0b46092a09dc4250a521a9c1818b39089e2f441c488b7000a2f3c1418b5314d21efc69b818503e6118444f8bd30f0e186c5e58ba7109a04ec5db860f0a22432c7588a0d14160f6466f89e5195a330c71080c7019621843bbd17d013e0aa443e887f0e2b0ba422146a7979200145e7878b0f1a2e5479d8b388a530a0c5a9844f17a214a42d091d116d6020450685a3172a10940028bcf0f222ce43a68b1d0c62368a294c3cd089e2f441c488b7000a2f3c1418b530a521efc89886a7179234dc0f983e50e5a2dac30491448d4f113c5e88389084a00145e788a716721d3479d8b1d172a18c47584529916e20ba227c44f17921f7c74f444f884a113c45b85290d4e3a7c38a882b08c11a9e29488b7084a00145e7885110ee34840f98461063e3d62294ccc50b421f94228444f916e14a466286a70b421f94394844f106914a645b85291d3e34844158ece8a5322dc42888771e82348228fc3c500ff0ab4153807f008e147c2948890896700148868bce88871e943d3873d0a7615ac3bb8518884b00145e7828316a60dec206828316a61bd40028bcf084a2f4c2598bd10886166c2d18427172a2dac191808112aa2834517910d2282214c30c8070888722dc22188368967110c4578837000a2f3c2d18b9511963a7a213c41f1c4910962218427084a011c451859b106d110e2218005179e0c7c2d1824b1671110e22182f90db61b545db86bb063e2ce42068005179e3d545e98881195e1442221c31f1672110c21e8445000a2f3c1418b530e561ca430484b30cf62f447d18a0d19be42ac43048e7976e00144838bce850700145e788e716720a0c7d64907963a2af4788879285070a0c46348e785062f4c23c88b705062f4c10c864c878300143c28bce85070e240028bcf078228c468688530c120a0c5d3861b167214cc58e8631172a3c1c87b8d37012a23a230dc005179e1e443c3878d172a2f2c0ce8bc8878322dc0028bcf07821fbc43e887f18461aec2068b6b07c21adc59c87870c362f2c40f905718d11ade18f838d08b9186e1f088b7120e21740028bcf16721e443c3878d172a2f2c5e4801d0b4631a4693805503da) (ReplayFast.packedGroup 6 0x2d3223cc699000d10ae4ea837e87bb28c43778de08423084469a414982923d82105c20b05310f06009813087431a6c00340138026001a1c4d0d5000d03ee07d800685bb320c3ab42b781be0d12120c4e916e904c60988bfa8477164442941cd86360b720c6c0cb22dd001e0038b8082d71f34693813b8f6a3bfc4174133a09e3bf2055c64f1f3d017e29f8492801721d41e68cc8800f001c5e588c7000a04ec5e78389000e2f2c3188853141632b443c82b702762f1c00280ab17a22f3c1c48007179618c44298a0d19be002c5a9805f1e3a29a45e6801b011a032c5058cad1e2e046e0ba86c30551017e0058b5301562f44002813b179e0e240038bcb026618c44298a0d01022dac50a89c7141632b466f8bc714d21e5c4248bd31e3a063411d8863079a0f6408e80cb13ee07347958087048231e415683a105520e7c378856119460484206805f008e07740b581db109a046a120c005179e04ec5e3800701562f441c48bcb0c62214c5058cad0f2e002c5a98a0d10922f4c0c68a6919be3c7411d886307b204744fb8087056e0902043c6c5010e21f2120c1cd0f62001c5e5800b16a602ac5e8800502762f3c1c4863110a628340408b6b10921f44534818d178e337c78e8bd30476218c1ec80cb04822e4433d8797142a271c5058cad05520e7c3788561024210348018fd327a5073609d800501562f445e78389000e2f2c3188853141a337c0058b5301022dac4248bd30476218c1e68241172207343ff8797141630bc65687b50f6e01fc259832322821bc420683c4847704ec0558241172207340058b5317a200145e78389000e2f2c3188853141a02045b587ff1f06337c3df87b5078243145e4819d1dfe08ea1e0c00b16a602ac5e8800502762f3c1c48007179604cc3188853141a02045b5884917a61ffc3df87b5141632b46178241172207343db84b300fe2a1c42f8bc7031a337c78e8797142a271c1b38a6901d6032c444893107420aa437885611946103474681dd13b2076c10f821b01fe09546d943a1800a04ec5e78389000e2f2c318885310922f4c5058cad056f1aa44cf4241831a001c5e5800b16a602ac5e8800502762f3c1c4863110a628344248bc719be3c745e98a15138e282c6178cad14d222cc43088651fd60b1c065824b055106360038bcb01562f44002813b179e0e243188853141a212450a89c719be2f1c34188610a861aa437e4175941a282c66f8cad015221f2099c0071796213409d86e9000e11e2055c133176e001c5e5884917a618c40028bcf00162d4c09d8bc706f6214c5058cad0b7e02aa09bc85b0e0502ae0038bcb10922f4c318813b000a2f3c0058b5306f604dc7c38b6b19c602aa09bc007179604ec09988491e9904ce0038fb880bf3b741e283c302ea0ab47464007800a2f3c0058b5302762f1c0038bd10266017c5d38621031a10342118bd306f6214c5058cad14ce04dc5e6418d800e2f4402f8133027602ae45683e7188e3ccc0554133800a2f3c458864d0266001c5e8889b000a2f3c3c38b390fbe0c7c6f58d25198904ce02f800717a2002c5b5876502761bec1e08b9514b622b43ef831f074245748d38d25060e331403c8e3110ed017e0038ce317a1001e0058b5302762f1c0028bcf0712001c5b5832501020f4c7858a0d174e186c0c686090c561dfc33d8b9511a22f22003c005179e22c4003800502662e9c02f818d141632b45e78241056d08ee3ae8833063e08ea19ec7b51dfe20ca120cbd3027612a437b8fbd179a3d3476f418d800a04ec5e38bcf0c3618ac008877f172a3f045e4405f82662e9c19e867b02662e9c0028bcf141a337c43087bf0efe2f2469382b6800f001409d8389179e002c5a98bc714d2212c5db801110a628345058a1519be30bc68589c70646063478e805f000e0904090867b10c2219448a86fd07b210ac2a1885a80bf16bc2d686bd0d8217a402f8db284830634002813b179e0e24425801110a628546858a0b02662e9c0058b53000e1e140028bcf172a193c82088b0800f2edc2d785ad198630bc0028bcf027600445e38a69163a239c22689af000e0934128805f0f7a236c81a418d80162d4c191800502762f3c1c4884b0022214c5058cc3141a2edc2118133174e1d941ee867b20be2f340e684c110021aec0c685f11f062af4327824087bb001409d8bcf0712212c0088853141a337c2118133174e002c5a9886110ca1efc1e6832320be2f340e688010f6a147c1e141338af600145e7813b178e002c5a983891bbe283465c867f19be0f7431085b30eca29a443283d9091e353442581328af700145e7838902762f1c6ef8a0d19be32e433f862110c2151c912884b000a2f3c1c4813b178e377c3b2800b02662d4a247ccb912e6171c39d873903910f7666688648017002c35343a382021b820c8c4191b4d030e1638969132627b41ee8067032a064406187ca84e70f841aa8351071a08f2061c5cd091e1592005c84900162f343ff876501862f440028bcf071209cc4298a0b195a3434198813b178e29a45e9857b16d60f844268f4d0f4e23ac1bf8e85081a4e4c33d9151184a01fc4a98ed90f6a233403a8e8701e63a3c95a40c38016030c5e6400b8d4e00145e7813b0e2a2edc3cb8bc70df2002c5b586ad163a2af41c083a3118d1be60028bcf02761c540088bd10712)) (q (ReplayFast.packedGroup 6 0x1eac6de8517132219bc03481e11e3a1932105c2e9041527ee37089ed0bd21efc23c887521423312438c6f910871e242e3466d8df21e2430d45c79a4e1aa22bfc69f13f515261a8834f08d303dc4fc4467909a186a215c8710d3a4732151c5430a92151c6d08d3f1d3902e637080dd064619344f685e901720e3c1f087bf034e0ed41df886882f70c8c32640b993da17a43df80dd0646193405c817b03c31a5c1d0807904724f5415192b51fa2024a0bdc0b913da17a406e83230c9a0f84197832d0c621bbc36086e90f7e280469c86ad002604c40f0817b0d0a0bfc15a846708560f1400386730afe109a215c17301f608c477082a327a9078635d867302e63c820bdc6c10f860c8c195883f0dde1ba41bf89d51c0e1a9c426861b000a3b7c7178a350cda271c0f0884281730c8c32680dd0b8e27b42f48c8d0df20f8434c86ef064619343df8d390d5a19fc36087c30f8a02444f6832f065a0cac31885e90dd2004c098842b109a186c002824d02f602e435d86c50d86299c339841908d1280ea5a8daa8b8f27b42f480dd0646193464686f907c21efc2e38d2f0d59171e33d80910d3227b4191864d065e0cb419586310bd21bbc36086e90f8a1f0c00981310856213430d8005049a05ec36286c30172299c2068419078a11a644680f708ce36ac07d40b9907e28c45178e631176337c2e385c51a2a219423480b882f71f0c76f8e2f146a19b44e3817a88570c8c37786e90d4e0bdc21584da9403182404890410c5927f62ac876293f71a7403c49f98792393410849f78ae60aa24fac099042201f24f7c09f10fd23d63c786f8852722b4a28424f8e620a4c10d824f11e927b63a189d991361efc4e586e0939b213417b49cb915a2726438886f0d3a33124dfc8ad22b926f642686a693770a5c12888f2936b1e0c37c49b393261aa24d8c7810d5126be33792f7000d26ae7e388e3250a19ca4d2c64f1a1d268e4268992932b446444c867293271e0430d498b82160dca46dcb550c9a188431588da92a3547c3a6828091bb074c023461d873211940d4815a89330c94afc403f8932167c01f423f96fe1b84304806b002218740ce85a3162a252402986770a2a1294113919300f207c44a8872503ae3f2c08f8315047e305a113c949099e014c2d18f3d0636237416c82271066039444b8c68930b07c434a872492d7192c0d2451f9076147a05ac5a70169000e19380028ac71afc2b145c3907a170a03fce4700fd19de1fc888a80e701cc8e040078cee001a337c66f000d19ce339800690af4c64003417182e2001a333c667000d149e29380068d2f1a5c003469f8d3e001a335c66b000d05b60b680068cd319a4003417382e6001a0bcc179000d148629080068d3b1a7400346e38dc6001a369c6d3000d1b3e36780068d9b1b3400346958d2a001a349c693000d1a4634880068d1f1a3c003452b8a56001a36fc6df000d147628e80068a5b14b400345258a4a001a28fc83d0a3d2036192880c816b1afc05a41138726044a001c00310ad092e1bd824a83970e340e5484b9096355242ec85d1b491eb6a5087ac88fb0f5423e4197916e065a384c5790e11035e31480d6834b22ac0d24969940617a2435c7070d310b169de86ac825b182c096421d8d36295a0e4c647058900a601481c880fb394403e41818302142a015c02b043920561c9886a805b00b440a495d80ee4d32007c02d001d010632780408433228410c48a3813235022c6c8a30b190e7631a839c92b320248924141871a05024a8c64b14090c3e03b830e8a7f14fc34d494fa9b21ab249ac9350dd11f6635590b088db11b430d41438fb2050a280c0130a01250e95e86ac82ef05dc377406b80d61b8240bc817048124f6a9686ac927753b43264939a84e1aa2498d2e10bd124aea128698922f50fc1204915a51a04c2489d2f10481242e88786ac920f3bcc09848f1958217a2475cef70df11b7623d86dc91d3354437446718ce2001a473d1ad000d19e633c800691c3522400348db9c1a2d3a468c833105e0c5c35e44b3a9f612ca214c8530efe3d4ca76413f827e10a2465c07901ce4a8c960823c802f2b3400b8a2e800b00148284615800a18521dec0050779034600280d0919300149414281800a0a0217bc00505ed165e0028596873700141cd48c7800a4cc206ec00501b92236002888c80970014025403b800a00ea461c00517fd22e60028c408a03001428048b1800a3cda457c0051dd5189e0028626914f00147944091800a024244fc005155100ce0028032913700149d54891800a3e1243bc0052681214600293f2909f00149cb484b800a300a41ac0051fe920ae0029352903f001496a46d7800a1b5a409c0051315203e00292649003001492f462d800a18b23d3c00515491c560028d868cb7001432d43a9800a0ea237cc00516851bbe0028bda8dd3001453e46e1800a2e2a32fc0050cbd1b060028bf2874b00141d243a7800a0e9a35ec00511711ab60028bf88d5300145cf4663800a198a353c00517811a6e0028c008cc300143304665800a199234cc005176119360028b5c8c630014593461b800a2fb22f4c00517c915ee143839900ad14fe0028aa51116499228fc7330e6a1f8a274c0530caa459a260c00523c22e2a03fc7b700fe1ed2259c0e10191123e11589f881571dfc3c28b570156) (q (ReplayFast.packedGroup 6 0x1ab444d86e101ba1b0437487bf035a213430d8005091219bc339851702c63cd423f818505fe137414b83b913d61eaa23fc2411b32104c03c81890862181c37c863f08fe224c318448988261a4434a807908620c7437c847f18a2224c1ba906b0c6111fe4aa8081225a193222ac61b0df20fde3c486a8835b1a642d386a7035a067c34c85a70d4e1b341fb8691226610ae973866e87ef0fdc03c41ad8d9a19cc34881ad23ca10241fbc2d719010f061bc8630831311fc0c443458d7619ca151c6e1001222dc3df89c885131cfc01440a582e2032204cc6e10f7e0a8c3ad82a3051200243df84ab014a1ab404c86330c961a9c318834523a24794120864d01020de44aa937d07810d1635485cf0ba612ac1fb831d00f207cc0d783c1068a05b448f43f7916e27a4418883911c61c343908461060e011c186c1d10ce1026615184ab001222dc14487bf061a026409883f719da16346ab804687ef22dc18e8317232601e436d81f30e4d026604c86a9068b21e425588b70cda0c7c8ae8431234e0c1c76740998956128c45b875d123e07b404c86a5232617542188f21063a406402c8465112e0e9a04cc91f03da026445b87270e5a3f9461a8825063e47e412f877c861b002415187bf09561a3c2ed90650eb90a8e00487bf05450a2600487bf05120a8e7fb889a8513487c00440b99a4e0c7c503875a80570d441aa8237075100261e089ed01721b04004869900560a2432682a30f7e17a4149875b0906273442686a70b4e37fc18689a085471bbc3df867b0cfe1ab443a83f70dc10a4e426869a851300ac4f686c1017200241448241109a1a6437786e90d4e0bdc34d85a705460c344d089c105263a7410880bd0dfa40c443e899f00c6138c3cc8e1285271efc33d867f0d5a0a4c370430d995a25043cc887c85130a2404143018d3e01e2144c9ed00561b84004869901721b0442686a705ee1a6c2d385e90f7e33d432686ef0dd21d6c24189cb0d5a19fc05e95c30f323782136c31f0af6134a108c6ef0dd21a9c17b8454840b202c12d83150efa20cc36e875a805700ac37041cda34e20c41838301078500d639b80351d2e081435d88e71dbe0c5451789e5042209b434f869d10da01e411a829f039909b643a8007239a145c2a587ab10660a3c18383ca842319a407d8875077e4732102ce97040a05cc07d82890eb610c42ac866e840b19cc33c869f0d3a0a24298957500f215d40b2c31b02c900ae3df89ed0bd200ac108820507ce21d434f869d11de01e2102c9ed0bd202e4004802b0d821a6430d8211191a193413380050dde1ab439b86e904da28bc5338dd91e2e1064115822f0552264417f8df907b6036c5118a2518e63fc44ba844b068a14d41028dbc84db19fc3e187c50dd232e466f905f1bf20bfc3ea80cb09ba2674136826f94ce376478b8419055109b612886e9146228d445d89c71a2a1e5427784ed09ce173437e870501b21b1442d421193da17a4004802b000a1a6437782410dc2308c5178cdf04221ab433f8d97103d08463df89ca809f08ac4468991123900ae01586e0806b10ac8e4402b93da17a413682410c361be43c486a910e202e401f84190836103412680090d321b0437786e90f7e00d432689cb0d5a19fc015804f01b60f6c488404f8f861f1417f87d5023a08bc46f89450d863764027830d1f2628c4244893304dd00ae06c87370f8619fc488888307b616ac2d482ff005608bc6358cdb1bb100d6120887913da17a43df83e10bce24846d58355047245441e2803504223a8c468859f02e601e2490c34b0eb9179e12083e1001227b42f4812b06a2179c23448718df20dd41be82810c62179e8998868807f1be430d824d000a1b045338dc514620dd41be8281117618c41f08d15034e21a41a88789096a038c01f86a884db1be4360861b0e6e0014004869901721bbc37487bf0826093437089cb0d5a19fc7b3918f184637141eb8a3704da0bfc4dd84dc801327b42f486c10f7e1b844fd86ad0f8a1f0c00482410b62186c35686ef1a4e1d6c35484ab0bce1e2437c45e78c361ba46cb84310c9a061404080cb145e299c6ec84ae8b63090435686ef15c216c404b864d010228bc4268d430d4d16c6570824110f21bbc42686a70df63c848968f1f27fe0dd47da8630801327ec35686e113da17a405c86ef0f7e002442684459c722b848e8819d0d821ba435381e1191a0c7c2188e970c9a3a940b780e907ba0f1406488bd081a108407f85e70e3507860ce8ae11c7247443ae81e10842107c634825f0e3647e47528445105d07863ae8f0d1c7222941e2816f1e4100264fd86ad0dc227b42f480b90dde1b0430d800500121a9c17b960f146222f40f09393191a18c437c8473849a55ea0f0d60f145e337c51888bb0bd21ba43df864d1e3a3e4c17f87d50f7a26744218795097a00361288d148013186c35687bf0bc621c430d8737075616cc37487bf1b2e193471c80091d2e02cc07d815f146228bc006897482bf21f453386bb081a19cc1e2869723a1003639b87c30f8a337c4f28f1d05fe052c49b85b108ee11cc0af40098c9a1f0c3e285b30dd21efc4eb8cdf20be3c740f082ff0012003449041e193b628cc43e86c51bb2299c4eb89e50e6e0eac0f0820b08ee1eaa0f0c73707561ba44eb89db19be2794519887d14ce376435d86c50416) (ReplayFast.packedGroup 6 0x19a40ad41bf86ea232414088250182547c1bd8013028a2d8482d87df16be06fc4958d3703de061408887e101a21fdc3fa838106f2011c0d88395087624e4495862505020dec464831f2a3e0dd422d8951079a2d5432d867f123a1aec714443b82221f8469b87df063e109c6fe8b49087641ac426865a887710345af87ef00261efc1e6843b10c61f545118a1d0c7e32745a883b30b4e1e721bcc0c12a3e0a0441288c906f6004c0a28b6120b604441ba81bf063e1fbc12d877d109a41cc32d88b720d635c4898870d0cdd06fe69b81ef0fbe2d7c08887e1063e004c5b087bf019e03bc5aa81bf0c722d444388a2f19be218c1d083cd0bbe1ad431b928b02da47520dfcd3701de07bc0ad8f8f15721ad43ac81d5011e134a0a2c0c12a3e06fc4958145290624e20a2c1bf125603041bd951f050223241ba8d3701de0c7c43683a10bbe176c3ac84a309a60a3412c8145014906fe060837b0502547c4648375037e03041bd801316c20dd4464951f081a104c5a482b79a6e07bc1f286b4803f190c029892112660584023801f035210e20dfc01316c21efc18f87df16be21fca048a2f0cfe337c5aa8863079a41aa060c8250e860a0446483750c9a0c8c1bc86310026245418f87df1a6e1f843e686ad03de0ce406881850c621ba43df826708c6109c120808107a63b9c90b8a29145e339451181bf05220a5c14a887f0ae631cc11782a90f4223f44938975044a14d406082b688c707bc18f87bf08b6118c3a683cd07ca206c4318ce50482287435d82f7145232b448e828f10fe011c8a3800492cf05b433949458efa41cc3374933822a24863218a2a923b07a472c811505b655ac0ed464180a6190246fc31905b6523a1fdc3fb117d21e6295866e904b1efc14088c906ea0c7c3ef8d370fc21f34009882510f219343778379032e18c243cc28111920c7c1ba951f06f6065c5aa4825922a034414088c9063e0274412951f06f62d7c43c884d15ea226e436893890f323240f78915013a026c1ba8b5110e228bc66f886110c6462433d83cd125618dc22d8173086921c66898d43081a2d248e8845a90db1e145ac482586ea193435683790c6207bc19c812d0dbe213430d800514ce1cdca048a2f1c0219ec04085170ce205cc1204339881a104c22d91d1048104b637a82f70d4e22046728a2f079a0ce41e98cdf025a0904430869902e619ec31b480b8b9e19ba3f2c04718d208144688ae10b491f5618f8a11117e287c1f292be8f3b1e844ba479985461e5629585118d9e19ba0bfcf3101de05fa224c5250cdd0f9e45b8cc507f60f9c69084490b424afc9058fa70a211d2e33d866e803f375c00f47218a561ed236ec965063e0c1457a880902211b6e18f809d0b3206d457a466d83d231a2334c1ab0ce5179ea8f828111922544a2a8949108a25922eac8ad063e44143f28d21198a22fa1e0c3c10c99172e21383c48aeb3a5c22ac0fb0ce50be617c83070505111e36988b8884b1aec33742fb863a0a8e348869500f10826289858522cd080e0f68c68836f015c145418f8da61b3c02340b78da6247a04cc8b70849002600487bf016e1b844ec809907c2063c0c5c6910d2a062a0c7c8b70af6247c0c785a3060620e417d80470d9e1604337418f991a115204cc6e1001202dc3df80990d221a548e8818b80f20c7445b89e91072109c9ed40998c9a004c09886e1001202dc4ec8a2d0d5a0a8c36087c50756026434c86e90f7e080c20684470aea18c456e894d13b6112c2bd818b03e6247c30d8737036e169c35386cd0ce619bc104818f1a2a12d4303863b22a9062e2bd88b708ba062c02391d1062e348a2bdc1790da619ca2bac8b703ea11742ba80470da60e9c39485a123a115d60fa88b7062e348ca5b445d8b361b3c3944447802604c4101841b0832103432686e1001202dc4ec8a2d0d5a22dc04c86c10dd21efc1e683db05fe08bc2b0818b03ea4f1402383a782f20f120c5c8b7088e011c0c581ed074e117a223c013062e11741d382050399080e3df8009016e1b844ec8a2d0d5a16343268323002604c415186c10f8a026434c86e90aea15ec1e683db10fe371417f8a31117a3fc41b680ff088e18c462b810104060ad2223c8b7002604c40fa8847007e247c0bc86d3088d163632688b705020de418f863113d2109c3a6457b864622dc51686ad0f861f1400981310f7e15d456e83410c6207d4144857b0b4e012c35386cd0e4d15ee191907485131cf41444575802604c41d586e9129a251c2258cad185e22141b5836d0d7603fc10489410e6e186c48f817903da111e21081da841320ec2d585a90cde145c3d590d30412111a2acc2df0531152e0b9901b01f50b2616483110f3d138e9e280468913106411742a3801222dc36086e90f7e1fbc002891f106220bc0d8831d0b42027c03c818505fd062e45b831f03da348c64a4163881a1d3205bc01302620a8c356889b0dc20374120809900121b043df81630912247c271873d0e7e1e643ce841318461a6437487bf146228bc731896307720ecc0c5885f0eb60bfc24182b5016e172a271c1b10dd221044ba89671462138c20983b90766062c3a582fe89c725d4518879b184512260b182410262104c36080dd1ece186a23fd1e50b424fe20d6c16d0ce1058e00480990d32169c35386cd1076090409884130546)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41ac00a83e3127221345aa867f0c42104c5a88801192221642738e9c87c7044404d86da81c30a0400983ab08120cec05583cd002a06fc4648375083624c41f180e088370c7c8358ae1033a38e43ad84311d2e07bc077845b257e1f940ea89dd0b9e056a204c8c906f300544e5433b86f62d6405583cd002a06fc14088c906ea0c7c3c2877f127224c402986dd20462bd421c883303de32ca061c22b13e208bc33f9189058e030c3e59045072a413a0c3c7b51f06030629280788157061c3f780c105020dec00a81bf11920dd418c8e391d2e03940558b59033a23bc8fb875b0eba12ac03c831f1066442c0f78f951efa15e43be82751016058218cc37b002a06fc14088c912621e2c3bf831f106624e45ac85990221061e060837b002a06fc14088c906ea0cec0c389310f16179c49c41878c9607d471c8e97030e03945af83190bb50cee060828106f600540df88c906762d7c1bc8cdf10ca19ec2048e391d2e03942ef8741015612ac5ac88ef00f21d740f781710ce6001c31b88991f8e47442fb8e1c88130dec0df8281119224c43c5877f12722d641f1c0530c9e221a1e0ce390ae90de61bd828100262d8400a81bf145e308c43e8b4901460de471c8e9729f603ec07280c886f30dec49883738efe327a19dc0c119c6232218cc01316c2464c18c867b232636148c78b49081a0f8c22d424fa9f6039498e41e38dba45720c3c6a30c96175c255888e82a732b47108ea905510306495828106f6004c5b08015037e04844648375063e03048358b550c42272c5af867f10ca28745138cad138e3fac08f80a3030e2d240a9845b1cb20774382858b10661b74634889a82a70a041bd88c9002a06fc21384210db6054c49c418790ca28746568f17144e271c64e84130656361475783b30fde0bac419822f0b16246c382818703c503061bd88c901822d7c66288c9115a0a0418f8015037e1754692855312721e2c3ad8930818324ac1bd80c116aa1884140801316c2232418f8015037e0dd433f8865143a289c65689c7023e028c1278939109a1b7457a915d013a114c00f424f86f6054e3c28c9e823f21f470186fc81830dec140801316c200540df88c912a222dc0fa840d07ce2d7c06088650cf61174213922f06f623242f38939116e005414087850f1645745ac893118d21d6c218816d0da64a9433840c1943a32b4716887e802b06fc14088c906ea0304498831f05b20054070c78b1271005600980150dde093c4648281037e0f04356837501820c7c16c86a90c9a24c43df80e11256187c0a940e191920a040df83c1122a047c356864d06ea030418f82d90f7e0cec3e88f2b03de03bc19c837319ca0f341e98241074203821b9c6bb074219bc81485e08677232414081bf0782005448a824f0d5a0dd4060831f05b21aa432689310f7e034446189a302590cde20c841b073d04b637786a906461ba41ba86a705ee203c1ee89d3131227544ba87571f9a16bc19b411f802a1bbc12788c9050206fc1e086ad06ea030418f82d90d52193419186e912621efc304811f114224540a986990c721a9c17b812d01a2230c1ee897513a626242d685af0eae0cde10b833704360a3467283730092106420d8ad1055104b63df83750fa23cac0f783390259054e33f91891446274c73185c50b9a20ec19d8756823f232414081bf07821ab418f87bf06ea047c00987d11e5624540f788bf033e0ce41e69131068a339208fc8c9050206fc1e0837501820c7c08f89711422054c03b8df0823f030446180d10c120054377824f11920a040df83c10d5a193437489310f7e103408f86990c721a9c17b8013122a0f7467289d3066e1d5a08fc67f233e288c4e98e630eae0cec2e6401591920a040df83c106ea0c7c45b81f50e9a41ac46f9131002a1024047c45d084d00560df837511920a04060831f07821d3483588b7011e44c487e819f002a19cc3868836811f0c7c8359131116e237c3a681f5213e42ec396807903b2166c30e808f050a46ac366811e849f0dd414081bf0182232418f82d9090600cc12788b703ea41ac32588df0d4244c46c48078849f004c1ba88c9050206fc060831f05b21aa449889a3122a0dd44648281037e0304326831f05b20de437786a9126212341e086ad0dd21a9c17b824f138a270c4e089d519be32b487790c51e3a344c4cf80cb06be0aa421dc4bb0be9093e17b837511920a040df80c1063e0b641bc86ef0d52093c0ee84f10e05093e46481bf018224c414083c10c9a0dd418f82d90d521ab437783790646245417b843b09ce1a9c242848d0dd21efc09086b5081a33946898dc707b20f6c518812d021a042c07580c71e56216c1a380d11d96093c117443b85ee1a9c48a837511920a040df80c1063e0b641bc86a907821ab43df83cd10c63394511835f13aa0fee27385f487830c7c69088ad07f50de60df80c106ea0a04464831f06f20b660298df105b20a321bcc4f50d5106fea8f83c083570434085888c828b37744e88cdf12e6431443194a11e3a16b4034833712f6124c3ab40e182e63d5c0d780e10a5a001a060c7cd028a0a04060837b00262d84a8f88250f7e23241ba905b063e1f7c69b8b5f03de06fc0d5845b12a20adc1e68b490826339442680a2835707bc088842706f247544268c7509ae2a340ad81ab135d0de60ea81d103b2) (ReplayFast.packedGroup 6 0x12942ec44458a42024a21dc1cf000d10e6260835f0cee37b41fdc6e106f32e141b0c78b16f50d7e9da86e086331b1c21d430d83ea192c3504281838a39b20f1c5db0bbe1c3c2a6866e83bb01e475085db035221d2057c6e9048e02bc4c087730f12130a0dfc6a90f0217a20d5c49b246d051681485de826f0454096c6bb11010456437887305b619bc3398c6f2ad503f6354878f0bd1034634882a323ca0c743e9868b08c902ae3d487a50fea146203dd1d70125012e29287ba802b232414081bf002a02ac374864d06460c7c07e86a70026245402586ef00f60454309869b101e520c1f1896515ea078c498861b04ae22b435680b101a200240a2960e822b02ac07e804b05ee1bbc00989150502232418f864d002a06fc1ba811500a60f8c36e896515ea078c4198257115a162c2cf86ad025a02c4002412d90fa04f451a8241138e474438181dd0871045603d80ab01fa012c17b8013122a1a9c354812d0fde04dc3ff81150c3504de09687ef00f602ac07e804b05ee004c48a828111920c7c3268015037e034400481370c3631a443e8a2f19be27943d18517035622b4356813d10c609041e68318835707a418f88392bfe0c344b8413780262454055812d0fde1aa403d80fd00960bdc08a86a6825b02ac354807b01fa012c17b8013122a1a9c00a81bf02420a0446481ab01a204b430d8005022b12f475d89d5117604542fa412d80121bbc353831f0c9a0c8c4df88330d5a162c6ee8699025a17a422285b0825b1a9c37786e907ba0bdc35489d5025a12341fd835f021a344c6728a3507b20f6c4e381368357012c00980ab1192245400a81bf06f20a0203dc0ab01fa012c17b8013122a19341918015037e0a0446481ab101e01ea0d5c83b07c61b744b2861b29d23e4c3db86c080f706ac0258013119202ac354883b01fa0bdc37789150d4e193437487ef10fa28c451789d519be46442f88fcd0c36042c3ff80d100f61cfc046801b1e3a06f20d5c0ab11920054140915d115a1ab4025831f10663bfc25c83610d5220ec07e82f70dde004c48a86a70c9a1ba43da80d10e7e1cf41ee89d50be20bcc0d5866f000e0b7c2bc88dc897302ac00a8281119224c4461871507cf442c3da43618cf620ec055804b0dde004c48a80fd0d4e0a04464831f002a06fc090875b0eba45cc24182352bfe01e445683a10d5a24ac1aec8591c79012e00980fd01561a9c3268323002a06fc14088c906ea07d487b856f0e9a1aa41e683e70d5a012c33d82a30d2a1a3c16b82cd125618342d3835d1bfe570c7318a2310ce00243dd8c3f254a1c543b185e886bb120c3b18032809723241408015202202ac4648375050206fc2b781f500261d341f386ad0c9a023c8e88241010228bc95f840d116e005487b89150fde0c1c44280470d760744393907f0ce218240258517254a0d7438a875b0bd10d763f780ab11920dd414081bf0ade07d4009874d07ce1ab4326808f23a2090404089d7002a43dc35480fd0d4e0c8c4ba89e706ba186c3ff80d100121e8a1aec4bd06ae04561b08772811f22dc348808f245d01ee03d86ac81fb004c27a8281119202ac0df837506ba01ec426811503ea15bc45b863f01fa1b3439382a30d2a530207ec63f0e9a15bc18f87af1006351c36c842101fa181c917906509b20a1208ac0ab11920a040df801509ea0d7448a864d022a0de222cc52d0f690de618f837910650c662108e58822b01ec35687ef0f5e200c09e81e9022a090421386e306310de603d86ad063e193477f837900ea165422c8241027a1fbc76c4459863e109c76c87af10421daa1bcceff2bfe20843da435d909a0d72186c55503b20c321aec91501561934002835d048204f405588c906f21ab21aec0ab11920a0418f837506ba1164356435d922a02ac002861b1192002406884f50d52193400a81bf02420a041ae858d0ddd0d763c085e907561cdc2f183230dd20d745188a2f12ea337c4f2808d1e3a006c43091890f4a052c08e8575206624fc2ac88e686bb1cdc78b8dd910fe3b7c1ae84190d760aa4117898f123615d44308a2508961e8c66f8dd91386275c68a84ef09da12e438290c700ce14622bac67b0cfe0f0434c44f58502232418f80ab0c9a00540df837507c61b744b2915d09762bd4584883329d2095cada88a1115a1b6c2cf89150d5a007c8d587b7000a04f4269c3c30481007e811948300f207bc00f44bb83d224ca0a2c145145d121603c869f10e9116ea7494d6803313c42929181000e19bc0e9801888570a9c96f84270cd64f4a20dc52b084d102632585db11de26da1bdc3c108550cee29580730f310c660bc81da81c32a1c72387b50a5614b42928427008e474420340ab890a106c1bd80e11692102419d80ab079a0a040098015037e23241ba831f0632109c72c8c69008e1f9412d91471436134a18cc2810676232418f80ab079a00540df8375101220cc2ca84bb08b607bc03c88ef063112ee00a828111920c7c19d8809106616542c5841b22160dec24284bb16a224e45aa862b01c22d240098b61081a344c51a8319138e3684218867b071113c640887208977213419d448586ea232414081bf01560f342b740c181821ed2231c71d0ce5106e4648281037e00541f1833a81c30cec46481bf02420dec140801316c210245af80e1125602ac1e68375063e)) (q (ReplayFast.packedGroup 6 0x13d41fd87df0eb6120c346808305ca214ca0788c9102a0d7a172cd5f107a20ec3ef8115141a282c65c8963195a171468b8e9b0cf61e849b48875079a0eca041c83b0fbe020c4648853141a32e41b38b4b10761f7c7c5875b042e120c86782e50b89020e1f68d39180e19ec34f869d1b2a020c03c435b8df645fa01acb8f09ea0fec3ef81150ab20d6c2ba88c910a6282c6568b8725321fc401a8d5e8aeb0fec2ac87df170e1e1c67a8b30806b00d450c435b824e2dfc5c393790b4e1dbc5188a2f12e60d6c6c8455989ea0fec2ac884d16fe31745a545598fbe1d6c2418cf5109a04541af8853141632b40938e9b16fe22a469c454da21a1b2a27ac00b16f90fee1fd86e089df1e3c35443fb971e0fecac044b997b23b7c5eb43fb970a2e2439881151706002c5be8621097213d41fd878d281e214c598884d06ea23240298b7f2a2a39242d384ef192e2d8a27ac1151706002c5be8a59141632b478b828d109a2dfa277d1e907da4fac34e86b306a112e625c958086c719441b144b9909a0454093448f8d3a112223cc93514a110064748a6487fb2df43108b8287e3183c63642d796ae1e3459641158dc2045416b43ef8fde0c0c4d3411591561a4c366811486e7418c5ab42d785ae22ac3498dae826f37f400a8a0b195a30bc68b857316fa04dc5bf42d785ae1f7c45587b885af002c6c082d196fa2e245c28b7f190e2d2a166c59d094e14942af428d8b4e009211ec6d3008d078e0b8867283bb163c0cfc6c9021a422a060c7dd0181064e1578406826f09a478c80a1891e1ff2041c239137101f6a5a80f721a1002e3708013032604dc464800b16962e3c03e8b63064a020c0cf8b7b095206743aa80a11992004409383cd10a6346c277419f80fa002c0cf89fe80fb01f400587df0326232423c8875079a473425585df0bae03343048de7042e17420c1d4c516b101f600581930fbe01f45ac87851c1901f6005819f00161f7c71c8f8b15c206740c991cd10ea3a840c188ef05a20b2c42688a500fa3a941dd91d4833f1f7c71c8f8b15c2067423c887529020b5c0e9819f03ba38743ff86730bf218143be400b80262e3c370800b170a1dfc0d2c84d170d053e1b98b568017064c09b88c90022214c005814d941632b42ba40e58a5a06aa005cb8f0dc2002c0c98479029a078c07286351f7a06942ed40e5826e002c0c988c9002203944298a0b195a19640a741e38c9e26942ed91cd01de15620a7c14d08f2064c0a791cd07e212944d285df202a36744ca414f88f215640b983c4829b11e42a640e588f2064c35d867302e615641f791cd094a23b2005c14d0dc2064c00a8137001611e407286bb029e06a41b08b9907fa2dba0d4cbd50f162e5a0a7c14d0016064c23c80e50dc6239c0d4814f0dc106a623c82ad09721f3c29291ce829f064c09b88c9001611e407286bb029e06a4304862d0bb603bc0668559079a21349bc8a3118e632ea0d4c00b032611e407286bb1192214c5058cad109a4de20a7cb57028b1e2c5a640e583c619cc33786390289002e072800b029b33ac09840e588f2039409b880f03261f3c43a83cd0352100474582cd05ae08f42ef85d7019a198c0a6814f051a1bec6dd8241169223246f3400b8dc204dc072847909ea198c40781931192214c5058cad0016177c81485798cde1aec74d400b832604dc464847909ea174c0778d211d3611e40519369064a002a072c47901ca15363e78875239a13b62928007087301fc0bc87ae81cb1b846758193026e203c464885314160ffc690855901ca176c2ef8663205215dc8e5866f1a6205e407d85f90d763fa465681cf10ee11949bc40e5826e0ffc2ac91cd07de348488e8193087215348148577239619bc0bc80e51132011c7f4858309da09222a6c4390bae053c0a682491be220b4411855f20e6148407284ed9c6e119612c877c8873198c80a85770bad0ffe0b985770bbe175c0778662835306a40cf85df2052001a09bc01312d604da11ed0290f75078e816866e826f1a8c09b86471156168c866872d0346176a0d2d0150aed04de35188ab225e069409b86e0834b18cc0d241379162357c0c9801510a6282c6568c2f026e41b20a2d0150289074e0d4819f0aee177a0c9c23d213a1aac370819308ca13b41bc4193802608f484e843903261494357419383c610e411e909d0fb60fb435584ed07fe14944d7866f000e177c2ed81d30aa6198c0c988e723e6231a0f1c439047a427435583ed0a4a26bc0f14439847a0fb484e86e1087236042a687d90f4e214c5058cad171e15d60938e9a8a9b1b8411e83ed213a1aac2768d810a9a2134a72454d8cc613d62a685da83c71aac2ef81e30ab6477a11ec47909ea08f227dc8d30f5108f623c823d0aea37b4370887310ea15642ed85df1036126c27d83550aee05c4114820f0efa46f22bbc0071f8e19ca2bac47901e6156669088748a9b26bc4d585d6847b11e411e4511a6be2f5211ec23d09eb1f3c43a423d802608f2277ca0b195a4de2246c5270a2108f66c084ef1bda21d469080f3091a1f9c11e44ef8bfa1b8490d8ded0c5a10e443a84ef20522134b088853141632b4212937889df177c0798d2088cb03c423244eda13a0fb43f484ab0c92177a26cc67500f108f607891690bbe41740108577047a4e3225cc7af2361123633185da88cb) (ReplayFast.packedGroup 6 0x1aa4019801501fa1be4370800b0c9a0c8c3ff86ad116e07d418f83990e9a211c6b48197067220dc213805d0b160904024808112aa261c1b584f7048612d46b940c5811e051411e86e0811f005400581451186002434c86a70b4e04c432685e90342031401980fd0df20c8c37088b703ea0c7c1cc874d108e023c19c91d109ea0902062c655018a014c45a81110dc103162d186a70b4e1be410f8323124a1b8462a94550eae1aec24180c51c250516009884d03be05140d080a70c122eac3c682d11669077e005814517662d3c00a81df175509a613f8b7c828b21340a2860f05021ffc0538bbb0f1a2cdc79d806a828b21340a280150b0609a45f48bbb219631740cf8853141a282c65c8cdf06ce32b46178e2112fe33cc1258fbe84d316c42c18145002a0a043ff81a108f2214c5068a0b1972337c6178cc3218a37e42e18bc51af201441918c5d04d2147a2e1c853141a337c6fc90c51416163c45b8249108e45741e68a448b7b214c5058cc3195a45f410345b18b06051414085b1047a2e122d8c01508f2214c5068a0b047a337c8628df90b3b15f42c7cb7f198630bc65685a7219638848be80cb04960aa22c1c00b17ce091414087ff034219542d1854900a6252428a84cb080a3afc258414596ae0a040a2823d16950a060d08281109a183c30480a717761e3459b82d180a622d4088806a85030054426858300860a041688a7117c62fa45dd85a72196214c7588a0d14160f641ed8cdf13ca32b46618e210196031c3bb804c85a3160c0d0858f0492010c75883cd05a20e642b7458f8342163c4a484cf02220b422c7c853141a337c026867b00ca4ea22c1c00b05022f0c98d8c5c8a93002c48542818502183c6ac428183420a0400a88528503002c5af8a0d19be0a040268b4d0cf601945a541a1802621340d041bd8646337c1b38a4b12e600dc6a985a903790cb6005824485031e2c5ab41a1801600540d086ad0bd2193434c863102621a9c37088b705021ffc19686f9063e457479d88371e5600cc2cd81f3065e18f4120432f87ca1522196c78f047a1aa2140c3230d321a9c2d386310bd220ac00486c111860a044b98e5310f638d20d0c00b002a20ac19681a117562ecc0efc85316fa06ee506808116ce09fc0ef41a180160cb400a882b037629c45f381a117d106ee3b281bb065e1404776432f865a1d940dd87ff002a20ac197847910a628345058cdf06ce30bc6618df9218a163c2c1832318ae2dfc3a391588b1f2c6c865819f0a3e31722c1c8b7105600544298a0d19be43146fc8a0b198630bc65684790ffe08f4124915d0f7e1e2c4308b930d0e3174886851e847b22dc3ff85a31d8a35a4284831700f20a8c0f98f4108ba08f2197c00b171a002c3c6878b168a3cec5d0432d8eca06ec00a882b16c22d3c5888b510212214c8458a0b0d7630bc9be8b4916961ffc7c182a3116e038448788b88377002c00a882b065a06ec5d58baf17661f043c68b35228a2d9c13f82d083770054415832f0b062fa45fb8d7916561cc40dd458380860054758847910a60f641ed8a0d19be013434380c70b0606865908bbb0b4e04240d045838b062c946438b1a8b07214c5068367197203646a984dd0b92170c2c1432f80162f9c98d8b2925a206ee19181ba865b002c00a882b16be29445ab876716b62d3c5888b51026e010c08490cb01ae3ac442991590bca2834195832f065a27943ba878b057e163654487a88b1305e42bd90d70545160e0dd80d7064e0ca401641bb8c5203640dd457f884e011c0f6845e8ab3024400e93b88017156400542818d4e18c408483230d3220ac06c85a712e621047298115135a235c14084131ada354c1a082bf041515d619180d919720d9c56e83431aa60b0c3a984dd29de031a09ac83726aa1bb2080c0d90646266442088831982342c46b867d0d02172462b82210b12009c08081348ab322b44e487e71a4215fc6b34549884e1182247c9a1135230bc46b8e5d18ae090c24744f5924a3fe462a82430eae123e10b826c825f04bc72e40018002003a242c38f03de03b40b0442b894605c21fdc73f1019019e7f586fd0e02018c033839480e710ac295807287db06241c443df842e34ea1e3cb2f0f222d921afc01124863e1a180c8e705c900962d38cad1e2e0092172c8790ce605e402342cba6d225b2152ccc3195a2b344b641ff8cde19cc30092dc83b7214c5058cc3185e3e1c96583df16d1060625a8e6a826f2d3c2d38b508017004c0054115ac2a1e92062c4b5030103061d48548806b35dc5d6400b8dc2002c01a80c1026e1c443e7811511922d8c37d8e972b66376c3ad9133046a12742188171018a1aec5c783fd1f0d069646782050bed030606086e0826f00d43e78137006a1f3c21c81a503b649bc68441dba39a0f1c1538484834b1f3c21c91cd076e031209bc69d09d9031624783010ce5030608a800b01821a6c4268a49022a002c060869b109a21aa060c0350b7a560400580c11192214c01a87970eca03146af884d026d031601a87cf0ffe1ed4292845908722a1c7238187239a0f14684869f08a90306ac080350f9e04543ff84f1223e11643db8525213a51ac34f86670cd603040c382a505960a842178355008e038c06281ff03b5020e33e8770806b1b84005811507fa2e2401a80830e6e0692041cb8f006a))) (q (q (ReplayFast.packedGroup 6 0x2c5ab8b5f0f162d3405a8b1101fa028c4308a231a1a23e46ac40a380162d3405a8b1116be1d94000867b02322d5449d86830d0a214c7588a0d141627444f28cad19863c5c0bd8797109a2d440518f1b1d6e267c2b880a082f72d5c52880010b662d6c3b3817b013e25dc06382c3057e13ec3ab417b98461e9415f877481fb2d5c3c58b4d016a1efc07e90f7141624ec429414f8f624f4a08cc0d504063cea080c59b03e60cba07ec00b185e32b45ab8b5f0eca1efc02187c10ffe03845a48dfd01af104c017844e80bb0ab418040338f7e0514021402d8c8e0194985805518d222d47628029862e011a000c015000200a43704001802600a401686a90bd2264c000802902621bbc34c802d0d52187c019864d109a002c35686ef0cfe1a9c07e85a706b900b600580290c9a000434c802d01221a6c19186ad0dde19fc2f4884d0c361cbc3c186f9063e1b740cb805307322c2422d82170f6e0024026805d144616e46398342805b004c005802d0c36138435686ef0cfe19342f487830df20c7c06b863100a625941cc8af51612116c12b95b5042e46ac60884d281af002c356832301ae04c42f4872f0dde19fc37480d9020224442d585a907b215d44aa89c3145e04147f5865106d6106444684c7197a354a016c0130c9a00b437c80b50c62213407ec00b0d5a1bbc33f82f7222e1a9a05ac19707c500b600586ad0dde19fc2f4821f0646035c69583d9109a002c19181310d5a1bbc33f86e905ee1a9c2d380b510b21d247ae89c3145e0cdc440402980522eac016894a805300540058001005a4ee40148a7117ce49045ea8b571732214c5068a0b142a32e466f9165195a30bc4e3804d10ca21843cb801307b222245f4848b209e22cc7f585cd01b2092c1ca4029805a0d8401494e480a3002c5ee8bfd195a3c5c540924b051a2f0a016c015005901263bf8b22805b00040168bab00920a4c4bc4049805a2eac5be800b17662d3c0dd8852805b002c0008049005a29c45f3924117aa377c3108a0d1416285465c8cdf22ca32b44e38865009a21841ec8797002622245f490cb0a8e413c4598feb1776173442680d917c206441ca402d800200b41fe8013005a565c000802d10a6283466f804900a248ec0218853141a32e4426840119be37e4862859d141500b6000804909c200a401686210a7900b6009800b10a628345058a151972337c1b38cad138e03f48628df9005a4d0c3bf8bd7265e2fc460d94a111663fac89b818d01b2216c382402d8016214c5068cdf1bf2431465c883f064e0ca4016877f265e1712014c0010526004c000804910a6283465c8cdf06ce04640288081218a00a4426814e805320ec39a8028829f002c66f9159270a2da4430804d0f7e05163ff80e080a304640008853141a0d9c9a1884d00162f745fe88531416492c0128bc280531ccc02880290e8e0d0a08cc001064601265aa8ddf00162d7c0098b610ac6053c5a84001802a00042f48049136601240bd80010bd2186c39786990c9a05143c186f90dc243dc08c87bf0b6e1d4c02e411980160004024861b0bd21e0c37c85a302f6182439786990c9a1ab445b90f7063e06843df882b0c6203640de821702fa16d436687230e5644c415181ed059e07141e98241078610fc213841f050a329408c8264838b0d0460c886682fb1e0c37c872f02f906f61a18cb70ead06860cb90f682f700042f480490c3626c400980150016012400085e90c361cbc34c864d0d5a05140bd87c907b2088419f894d128e31cc62a894114461d5c2dd886682f70514000804902f617a20cbc31f07320b620bdc61b0f061be409886990c9a05ec370800b0d9a1ab445b90f71e765154a2587bf0fde18c433d82a301b22184a0487d31afa288c51286c118e6112c7158c77191e354c0e2856b041505f600586ad0dc222dc87b87bf1ba61b3433d944a82f7002c35680d70262138430d872f0dd21a9c44885a7147228c44b98941121a26b44eb89a122fa0144065802705521b843fd899f10fe1aec17694550ee618c42f69086828b00040bd40d787b61a2406d8910818b0f6c34480db217d000600080490e0d0006009804900025392047c1731e5610e2000c1450092168c8de80010c76023c31480d71641023e000863b009203140a28be9237a168c5f0808f01af014c4a485150992255c0328b84811f002c5f3817d141a337c0cb867b009a023c5c24001809203140a291bd0b4613845f080010caa014c1048f3b170900060058bbb0c1e169c5f38b2102fa0e1c06b8a0d219632e466f83672096068439c873b0001068662e8bba832f1b3431d85a328961c9433988b7289d00066798000828b0124a728049028a065c3bf878d0caa168c59f805312921454264895700ca2e1a0cbc1450caa168c02491bd0efe014c1048f3b170d05160628049002a03f48de877f16462fc453a80d90646479c8a78b87141a0f641ed808f1d0206f45f541118c76168ca25872d297e1b5207ec00b262903160248372811f22dc87b831f1e761efc79587ef0f5e079c2684049802621340a286990c9a068435385a7009218343548015011e1a64353860d0d5208f4035405d9282273c4a3805c811f002c19185e90d5a002446189410dc2273c50e8947116e019433d8867079a211c37c821f00bb17043ab4049828a04c40d0808f018a) (ReplayFast.packedGroup 6 0xd9ca508f1d218a03ac48091bd29ca0c7c0438a311a1a10a48308b09299a0f7a043c02700be084ca7291bd063e20fc04382df15ea45046188428810f00042d9802700be2d6400185e319be431453a8bd729423c740a5821306ce46f418f903301022dc4a72878d018e263449b80cb13e624bc4f28255053202ac5f58087011e1bc4087840d08524e54584814f15e902ae41d87c10f5211dc055410f942a271c5058c2f16e229d40658905107e046c3788ae517d61034047836f017e043c3178ca302460f141e68e98842700042d9802700be2d6400191bd29ca0c7c31a8213141a10a408bc39912ca46740298af504ae045a109d4e50c6a337c1b3832312e61d143a388611e260d0a001ca7517ae49240088bbd10a628345058a151a1a274466f8367195a271c75594a1218a267c07580c705c6084c41d883f0b5a1ef410d8003067e1e2c38f84931fd6217c3ab4213998632b48be93e883b7239c33c41bd881a36fa051c67b00c9017e3bf805f004e2e1a02fc77f037a017c18f88b701fa009c0008b59014628340408b710d1e15ec04787af0ce6001c38b86cf0a4a466a051c0270002076c05194e4841b002c00086470b463cec87b81a10a1617842c290fd231a137a0dec1bd116e009c000868f0d9a4444a7241bd8efe017c18f80fd004e00042d98a7516b22fac0ed81bd1419076e013885329ca068423641bd80861bd466f89e5218a013443194e504263b1429d87ef18ed0446319868f0d9a41fc88881fe81fb002c0139314814722dc08891d921ed02863238f3b26161eba014c8b70f5e20bc418859b0051017e01391bc805b191c2d1802d02f6464c16d82d5106e31a40f68456804f004c02f8be91962002c02f80fd17be2a145f48bfd0146138405082670a02213411d804317ee2f144098a0d141628548a28eb10e620c8c66f8c2f1a160f641ed8f2712e639e45c785af0d0602d401380c7165641b44b782b5041240d420e82ed05d2083207ec05f17d232c400580010d1e017c5fe884d178a028428080fd0232089c0218b2b26fe43fa050cef300bf02845c2800b037a0284051800103b6087c35e805f06c10396429807f941a02045b1405f8b661384426801110a628345058081195a091402f807f0f7e3cac75883a1071205cc1e6941a80ff03943ff8959030e01fc72383a10ce603a427f80c880bf00444298a0d19be431450a89c71416330c4e88043009a3ac41ed8a5916fe2e0c5c4805f29421cc43ab8209018d09169b48e9a843f087c1b0822780021a3c2bd8c6901fa191c2d181df0d9e011c12d831526aa35c41d2828b09fa1c2a10fc00126fe0d8407e86470b46357c0ef86bb0da61b3c67280470f7e47cc02141df8d1e1c94a27867283b702840e2c00b171906f60508b8501424ea20c6c7ff02ab1edc284883105ea0c8209cc7ff0f6e168c181883302aa39ca050c0a3037a04e4426800b031a2f545f38a710eca2eec921801106be3adc42981db141a282c50a8d0d1d62337c6568c2f198643bc4e383dd1d560f644308d130496028434183370ae2439a0c6c84d00160004347811917322f9c0c688b70dea359418f8a710b662eec30c88531d6245145068a0b079a0f645b78cdf185e523c4308b2120de084c084840d0a6e0dbc1d384610486247c0f986d104d904e60de80a303be213409c414fa356393209cc1390022214c23c8a0d1416285466f8081195a30bc66189c7218a076c43088630cf60f6c0e294a1018e032c78b824b073e08bc08d86c30ae621f4206857121ce2da45df81450fa23cac1c48173029d071609c801110a6283466f808103b6218c1e688610cf643145058c2f195a27944e88479000216cc5dc8213221a14ec2a281a906462db400080b5163e314c084840d038a0dbc5ec82430ffe05147958edd01ca1df40b980e908aa363c7e580c883b700444298a0b195a0c7c3df80430066370427888e516da2da49b48dfd0b4a378468980b503b5077e05181bd0272213400580112496214c5058cad185e330c43e87ef03be02d412241df80162f0c59482c50e323c6a0e2c73118ee1d5c3d487f50377086c1054139838a00040c6884d0d1e046445b85b30f162e4c09c8853116206ec3a6907f143a103468041398646297445b831f0dea28345058cdf13ca30bc862886110c617ac1e68213108e14ec58b8c53081a04e423083a7173a07cc795891e838b002c000868f023209120b1c00b058a058c1b541bd8016000405185b3038a2f9c59e81bd0df62dbc0198791109a002c5ea8be714e22eec92180111d6e214c7588a0d141628541ec83db19be0d9c6568cc3138e21844cf868303be031c0a587bd0b5e240c60a80df0e3e328c2b881230be9077e6618cad22fa340c7df41c5909a071437d80a30eca00042d9854903be1e2c0088853141a337c43188610332431450a89c71416330c65689d10f1a293459b8b3b00be5284063897d04121d5c41d87330989082610d874706661ef44b9405f8332151410980eb0d7e0b8c644805e83bf1efc02187ff01c24f720e2c001037b1a3c016824882731cc445b831f18ee1ea43f7828f0aae451c8e88138837722dc43088630cf60f3408c8847116106363df80430ffe40420bec407008d05ee45b802d0b46414c8c940a385ae2d840518b4a81fb191c2d18053044e1454252936c8147)) (q (ReplayFast.packedGroup 6 0x1aec05a8d3702e60e8433940b59d2e38e405a876282b3244c07240b5842e08d405a40d5895218d47e089611a6e098c824807902b209f474940b980020c7c06a8b6116aa02e45a88eb70fde416c3e68d27067902e606a8b590172531210dcb59044a2d246fe92cf082639747c88797205e141c128829a817302e400040d5800203540cb81bd04360b440088853141632b476f824f0f9a349c106421b81aa06f400080b9041b1e140a741bb8f9a0cf206ac7130376000406a831f00060834255821b00ae0a2c69b8e972bfe128c25591d1051603ec1e280790882277a186cd37051705cc1d08576843710c407783a10e81083600081bb041302a43168853141a0d9c3ad875f1a6e085c1d08208816b03ec10683a10169083631685df0782033447391c51bcd08262ef80cd1a7502a631c80a880070c7c3e686f700063a5c71c84ab01624744218816f09660f1402b8441051506ee00080b90e25035606a956702030204506885302ee18ac5d183731735037e04680c681ab12a437b80b9002224d44298a0d1a1a02045b68b7916e60f745b440b99f82258469b8263016b1a5c03c40a9957234a2001c7cd0171000600980d5000604c437080a9000617a400088b7029602d4120810101bd02d600180a9116e02d44de414b916e1be401684ee81ab000c3708003044e1934098861b06e6090405480010bd21e0435487830df222dc0a580d4816b000c113864d010225549be86310152000405a81ba82330274401852e81bf000c05480df0d4e0004347864d063e04640dd82410af631a448f8557106e043c2cd82cf084e451c02341bb86460c7c1138081082625541b5836d18a6090c07f863104da192c186948f20ca47ba06ac0df00021a3c06a911121ee08340f986cf094a01e42138c2c81bf037c00041018ffe22dc18f915d106e0404795414b8d1e03f206fc84d01d502a6009800301521b8205dce4f106102a600181bb0d4e0bdc09886ef0c9a17a411386e9000216cc05d839f04820e9c1c386c1118602a45188a2f13a631cc4ea8cdf06724314a508f1d00d2052c063897b120608243ab832312e63c9c1a194cd0926185c2738f1a8153000c00082270dde04c40dd82f70d4e193405d839f04820e9c1c388c30d8217a437485b3133e21f43fa80a9144628944e98c7308960c8c754897504de091c115808b0b5a16bc47e8991127e0d1c10d8d530eae0cfc8b083d907b61ea4a6690d30dfd02a609882f710fa000411386ef0d4e0e7c120864d074e0e1c36086e91d5202a205dc6a705ee04c437785e9044e1ba42d9861b0e5e1e0405d80090d820014b078e2b146228bc341868513a6337c4f28339218a31dc0638069041225ec70c40bb87be090439786a705ee04c437782270dd216cc1c387c90f8e1d4406f8a31145e31cc45e8cdf1e3a052c481832312e60d0ca6695b901750f7e0988373044d0e9e0198226873f04c41b0864c870f0e1c430867b01f90e1e50e8cad01bd06ee00180010bd206ec233426f813e3b5411742219e2e02a443e887f0d8612220ddc1310dde193411385b30eca1cbc3c0839f00121b040028387075609bc5118a25143a274c2258cad191e31dc6ec8edf14ce320c3628757044206ea137c3ab0bc6089c37490c529423c7408e8069019624fc4c1826f146228bc45d89e5191e31dc8698d150ad211c4261439f804e0e1e326822704820dce0408955027a0da63b68e5c86c3005c113400b801623421aec00b129d0d0600586148673002c2cb433780163d92199c00b1cfd0c0e00592d085e3002c76042e38016250a16fc00b26350b6e005955085b3002c49e42d78016548a16ac00b1b610b46005924a858b002c94442c380164dba14cc00b10690a360058a90850b002c997428180164c8210ec00b043901be005806e84af002c87e425580162a02127c00b17e908ee00586bc844f002c356422580162d7a10fc00b1651084e0058bb2837b002c5f741a180162f720cbc00b17f9053e0058ba08237002c5e1411780161ae2088c00b0815043e00587ec8157002c5f340a180162d12020c00b16ed009e05d808f084e1b7c02040038026000c5c280ab116e000c5f4802717c2000434780eb177646f4a3c81a1014244445908be30d7623e46578ede81fb023c05d841b000d03ae45b81108157000c5c2800b00062f545f38be9004e2d5c00080ab0022490c5dd88531d6e28345059255010232b45b780df9102103405dc087011e3da2055c00317d2009c5f08bd5000246f4a3c80bb11e2214c5058cad1bb22d5c5068c2f16421e1c2f18a7101be02ac41d883d0ed204141d1836e81bf002c5f48be717c2282c6568dd9141a337c78e89e514e2562c5f1804d008621f443f801b011a1b141788fbe817718d418f81168157002c0018bd517ce009c5f08b57000216cc66f836701022dbc043808f23a23d5c6b28973017625a41b480aa817725940cb80b08157002c5f38f1d141628546568c2f138e37640c8802f055207e47df88ff125240cc341822510c234ec05d80df0c5e413c09181bd0789000e00980272b2e1dfc00140878d2e1f44276405f811e0f14726842711ce01062958678800703f402f8027000216cc5ac8bf10006021c5068429237a0e64a72831f160a467425d80411612083c1274087842600042d9802700be2d6453a8bd719be) (ReplayFast.packedGroup 6 0x2f43608009000a1cdc8c494091446289450e844b195a1e943d18dd91dbe0ba428b86bb0d8a0aa433c866f0646263c0b982d51fe201e429b8518817b0c7c37782270cfe1ba43a187cd064602e435382f7042202f443e8177881a1fbc0be40b98f9a02c41e691d11a5613b410b89fc8163023c0458f570dbe239c0588427100a0c22027c6ef044e19fc30d864d0002090440f832507a602046088a23144a244451782170896034c78a8dd906161b04002873714ce3fc420a804e803f000c0008743003e2fc45da819717be2a141788b610c063c2c6ef8b79141a282c50a8b8f1972337c4f29165185e271c1998865058e0f34666805d17ee1cdc17f905f12de263426e85a904a20dac6d981c1083a02243f98c9280bb1e5c444854300ba1bf200fc01f1706000c00f80b907fa2df40e2817590a600043a18c1b1696283466f867f10ca0f341638cb9118245942b18b7f02ea05645c44175942a271c5068cb90f2e222404785430a8e3d5c37e85cd0d76033406c8679162a14b48b840b997060ff44298a0d19be2d2c01389e10389009e109808116cd007e001802704fe007c34d8853141a32e420080b917ae2d540d08bb91b72047e4298a0b198632b48be8a0d19be37e41b3819118ba33cc10340b98006007c34d8853141632b4013827f063e00043a1811f0172158c0548b50823f1a6c4298a0d1972100450a89c71416330c6568cdf0f9a047c0de811b05a201bc689899f06ca140a08fc67f10ca047c1e6805d8d76022a00fc003004e09fc18f800100ba05d45188d0d10a605dc048801f083e2bd20bac027000609fc02e817517b2231453681a116aa2f5c00084b910fe103400f8853141a284c66f89db1bf200dc04680c70646064482f8541001b003426e401f863e4ee4048839915ea1b7415b809d0016167c00f417584fe01745aa8bd700021f340ba8853141632b46178191221a178c0478071081a05f440288e706020654045417d811e4e543db87b5030e1164156852b07ca05f20bac31f2772024457a86dd227d01762f1831f00021d0c3108853141a284c50589db195a30bc0ba8255044a06f46ec805d049e1cdc76f8a670d8a0c8c8a0836312e608ac68a85a913061e14261405d942a271c5058cad0c421f34047805d0d76022c33981958cf2153c8e8405d90fa047c3f7867b00ba1eda0baca15138e282c6568a1313b6283466f8cb90c42178c1d5831f231219fc46087bf116621947f5811f079a0b1c35d808b01522d6c5ac873714ce006c0c883630eea08ac68a819513061e1465a85cc8153283466f91890cfe21941638621141632b450a89c71fd622cc65c88c122ca08340ac8621118219fc4448547209e06442e680d90729022e04786790a56172a013c0030116009c34d885301be02a45a7822502d7158c5a840a98d36214c5058cc3195a0c9405481bd02360b441099607199d037e5b380410ac62da2045cbd716aa06841b98b6c804f000c013808b14a22d3c1128b5916922d6c6ef867f0c42306c5068a0b1a1a0dfc40387c319be32b4361904508de299a045c08b015206f412782130c42214c5058cad051a299a045cb670586010440b8a5516e22dcc6ef88b30e6e28345098a0b02ea32e466f89db195a1b0c06f886514ce25f41178ccd0f0a0bb429c8972804f000400187cd004e2d3c1128b591692236c6ef867f141a282c4598cdf12c632b46178dd91e92022c0fc893f1232086a013c0010f9a009c19280a9037a084c3108853141a282c4b18cad185e376478a8f4903f224641468f911846297c28340a99e160dcc5d6402780021f345b382c3102e377c37b875d1d2e28342418235197217348c080d9254a14ac2928b130732007a001c0270002193400180a90e2502fe3e6884281531be430d80011b860fda001c6e102621c4c05483ab0c361bbc37482270b66178c6e1800306461b0400480050e6e05ac5188a2f117a25d466f89e51e3a006c04680df0f4a1e8c034893708ee434c47d80bf06dd05ae39b83231bb23c5c533826f083207e406f8a23144a31cc4ba844b20661e9410582bd07b20cfa06fcf1d0036037a0acca0d1416337c65680b59e3a0562054c241044e02a4002813c81531f3437b8e971c7212ac1b084310d760e840f14027816a12dc01380b50df600048bf80a90022214c5058cad0402040611d816a815302d401c80b50df6009c8bf800104c6214c080862f095202a458787871645098e11d8a0b195a05ac6e181c5141632b45068cdf04c611e45bd8785041a2d62131c62b16f505ae0b587ef100a21f443f86bb081a0b94043808f227508861d08078804f1c4c05a826b016a12dc05a86fb004e04ee0de80d58f0e0282013c0011b8605dc000917f004e370c0808a0d1416035409d8cdf195a24d43df8f1d041a3ac44308dd907b21a0c78b8191036504ee8bf80270275083678e8beb02b3023400d8221018d04ee000875b0eba38e4255828b1476474403c83c9203203ea080c85301ab18ac85188ea816b02d438940b9837a0b4476f824e816b02e411d800101aa060c00080b90476035405a80e9841a06f205ac001017208ec06a92ab000202e411d80d50202056405a80d50956128c074830d01aa12ac25180e92bfe0c6c145807881d31f3409d84311d2e1ebc0b780e9072102d637b80a90c5a503c5058cad26f2)))) (q (q (q (ReplayFast.packedGroup 6 0x19416d853b05c101fe45b85a30f9a005c7d481ed0da60c7403f40bb916e00042d180df1972337c05d8a51169e2d645a48b51026e291c307897f141632b4661917d1e92081c15d880705462d6c00b81ed0da61ca205dc0810175037e45b85a3141a28bc429882b28aa019435d8695054621f469b87ef212902ee92c8b7114aa2da45b3860f023d01fe15187288037006c0e2807f0306000c00d81c500fe178c37a80df0176559a06fc05d0036071403f80df000101fe00d807f169502ee0408a2f26f202045178955064a357c2b991410a9901fe00d807f01c245fa03fc01b00ba01fc00080030c761b3405d80e186e62e1a05dc5a316ce479c8998b13130a10c200dc003000202f40c18001000602f40748001000602f407088b70d9a017400d810110a61824313891703ea02043938a2f0d2a0a8c18e84131a6e02ea080ca0d010245fa00dc003116e000418f81010f7e34dc34a81f32176182400d885282030c7c00188b722ba469c18383050e9a189c02b8853050e283410b8367004e02046fe8c6b162502f645b86cd289602f434a8d3681c3017400080030f9a02f406fc7cd224502f645b86cd28960bec7d4405d8006017400040678f0e1e14599405d8e261a3c90f8633220e1b3405c805d00ce40640bf40b98d1e18cc36681fe815f033c20440679a6e068c85d405d8d1e18cc366909b03fd013e0758712803f007c4294029863e026445b91d1039a34dc0f9845d065d007e50680812acd006e8a2943d09a1005e3e680288007006c370801b044e1bbc00b86990cfe04c432680010006007c37d82410162213400486a70d360bdc8c485a71c2a288c50e8a271cc6275465689c71c7a437c8be899f09ca019a00fc2270dde1a6433f864d0dd200043a1805d001246245118a271cc6271c42686a70d360c8c6ee8e1508ea368200bc01b0dc2000400d81310006005c37d803f015e090200bc001033a2b843268227063e10c400f83a1109a0bdc00b83ff0481006e027801b1705013e00d8b8f0036013c0e240b58ac62dfa037c923168d013e0008003009e00fc00d80b90022214c5068a0b19be32b423c8b4b016a2e22027c01b171e013c00d800300de071205cc84d000501be4268b4b0526214c506806f10a6283466f8f1d141609a423c867f0b1e0f64432406f99be4e045a5867f004d013e00d8b8f00360714000800315c210c41d0819d003621340088853141632b4027810107fd013e0088853141632b45068b4b0102091200dc01b17be29b40d08b550002000c02782931752214c5068a0b19be02046568c2f198637e45b680b1109a2f645dc8db9011a45f41258206809f006c0018001009e1bec01f80af16d9013e000819d15c206845aa831f0862007c2c883a110a628340408b6d109a0ffa00dc01b044a065c12a80010006013c109829310a628345058cad198602e437d804101622134127811b05a20c0c0378e21133e45f412383230372042c793834681730a4c4298a0b198630bc6568a0d0426065c12a805d049e092c191884d02360c0c0378f2702a606e44c5404f8036065c0018001033a053c3158853141632b402786fb007e02bc020404f80020674570831f0862007c1d0884d0236350c1ff804080370004001801b0162013c1498853141a337c42680b9176a0bc45b08bf71af2365443288610f860cd4163828912e502e61498853017205ac5a740b98526214c05c847902b102e65d78563177d02c63ff87cd01c1006e027801b0df6000c94d881710a6213406f404f80360004001803f009e02be0ce884d03c234dc1d083fe809f0004001801b0df606741e3403f919e28ec185401b8006013c1498853141a282c65c8cdf185e330c00d8bb505e22d84280886510c245941ec8ccd17ee1f0c4268a851af22f1421681b91e4e1f8a00dc0010526214c02e801b04fe11e42b1884d177e05645a8401b90a6283466f803f1692411400d403f941a0d9c64d803e80bb1ffc3e680e1034a0c2a027c31f0002000c57084310b22214c506804f16c214040408b79033a0e84145820907fd013e0c28001033a0e8400f801b051605cc2eb83ff0bf619ca00dc853141632b45068cdf08f200fc5a48b5b1e2a308c403801b080500fe506808102b22dca00fc7ff0375000e0008003003e1bec027864d02621b8434c86ef044e19fc12086f90c3600fc02e86c10012001439b91892812288c5128a1d1cc622ec2258cad2042323c6ec960f1dbe0ba436280af06463fc202ec6ef044e19fc12086e90e8602c45178a3519be45944e3918910ca0f341ec805c816309043e686ef044e19fc3a1832301521a9c10881771bc102a604780a907ca47440c38525100a076a054c0a9016100fe34c86ef044e1a6c311860b064600fc5178cdf017a00248c4403f844e19fc37c861b1bb23c5c05c86c10012001401f8737231210646e98a230b5216ac45d80ae81733c5c6ec824d0cfe02f44aa8c511b6610640fc89091f3602e448840bd8cfe337c43280b9879a02e4054c08b062e239a027c04f171e007c01c8003003e013c01a86fb027618840ba8b62809f007c25b801f0072007c09d8003003e00d431088530002306c1ad826b141a337c33f8865079a0b1c3108cb9118228544e387431e3a01743a180a8803f000c00f81310dc21a6437782270cfe186c3268001009e) (ReplayFast.packedGroup 6 0x1b4c0bc80b70af619e406fc69522a902de0f581790da6026c2d186551b9626143928d370d220a8c05b88e50a6219e204cc08518d202640628047015a1a541518d3701b30c44418871d106502b66348047015a023442680af019e05cc1c490730efa475417e83ca819f34dc14182f906220bd408883c2818b166c36780af0177194c15140b785a60b22057c6730cde05cc8aa40ad98d22134056804704b6081438d8d3720e61a541c440ad8b361b3c0568165054502b61bd867302e634da04ccc69010a02342d186551b9602648998653007e0a8c03c8985071202a63678530813319542d1894900a6133c28a804704b6081418a8759113d0236038808988421622038c8b718d202240f98070811322dc634802700e334dc41788310b4244e2013c8b70d2a0f9422e84e28037000c000801b032e2d845bc8081141a009c5e288f9148e2cac0428bb480370034001801b109a2d2c5a88b490002003c5ad8071162201ce47c8a0b185e4df2038cb51044a2944000807100ba029c5a7813710a6201c8658a0d141632e466f8cad198638844bf917d040e11bc3fb887e80370034001801b038a009c001800d00360004039808911620392044d37f000206744158853141a0d9c04080ac80e701cc04280a701c90216570868f0c96033c2ed875d213603bc44e4073833a0382013c84d0019006e37a8001001e213400d825502360104013821305b201cc0a78085043e1e44050828d091e312416d828107a20f3c24582e0810b006c000884d0236003c0208027042601cc0a782d9060600a40a78041064a0004007824f0236095445b874304ce211c14683cd211202144aa89ad02c63e441798243021a09b410b8e75128e3274a61873d0e7e103a042c32506ce258c79381b91cea0ecc1bb82bd125901ce45b85a300ba087c1468a3c80bb168c45b945500ca1b4c34a82a318d2051a013c11b116e0004570819d0d1e053c30c8027043e1e44050843103e64df422e895b1336017435d86d31e3631a407a804680bb1a3c45b8ae1086207cc22e831f03a619cc337846102da06248ea40278d1e067445b81f520fe033c46a909b08ba1b4c3ae84d7041e1c6a00dc84d0002006c0138a0d01be029c429402780362134000800f1972337c0408027080237e45b9925916d200dc046860f148e031c2de8a0b010a0224656826e80372134000819d00e2006c4588cc680370004347819d109a0d9c0408c9b16ca2da430c88531bfa017400d40718d1e22dc83f80cf016d01765058cad16d23aa46618c2f033a2d9430c800f16e62b8445b831f086202bc0c281f316264b2c226836f0632090c1378ef505fe1342014c7910141006e3c88b2e801f233c3e68f5f1559003600686e100ba003430d81310c9a006c001800100e2001401486f907ee1a6437c801f0d4e01c436080090e8613840398631001e25541918472801f169c39b8cb913ca417c82590df0f460c9c194854508d6003a00fc0bd07ed003600d8003000200345c78bf100e200a48cb400d8036000c000800d16962d6403880291b59003602e801f013200345c38b7d16fe2e2439b8c5c801b007c5c3801f038a007c73780010006017400d801f01322df400691e70f0e18ec2d186cd162a2cc44c2894900a6190426684c91dc6238c03c8679046a05e407d88a3008d003602e801f01322df45058cad26f2283466f8df9185e284c4ed8a5917124a64191824b006e023482f8541001a031a04cc01f170e000c000801b003e026402e81c516fa02a40538853141a337c6fc8cb90802282c05387cd06764fec02386d3011e19cc15182bb0b1d02a65be8a190676028c4158853141a32e45bf8b1513c6412a051c5a309d102663e6808f0d9a19cc33d86910d2a0a8c0c382a70fde10dc1e583cd081a463c2188298803f006c02e800300021d0c0388029003e29d40de8beb167e2eb404c8bbd0b4e432c3078a47141a282c65c8cdf13ca32b46618e211bf202348be80c700d2081c04f897b10fe0ba483484e100e62c8c8258c85092a1cf43d54099817a41a200fc0010006006c038802900ce006c000800300e200a406a80010006006c038802900e6017400f882b01be32e43c38d7708022cdc83e811e80e722dca2a81f500ca1b3c36982a3061e011a038c7cd0676109c0be87af0af61a4403982a2803f006c0018001017a007c0338029813200a48e886951a6e062a00fc7cd0151006e02e80030002006c5f88b6116f2040c5c78bb50262065c3c28ba307a602f403f8d7917ee1cdc4a084990f0e251c06c8b4719162cac18f82171611006e02e80030002006c11386e90c9a186c34c8241064a02044d689d7145e1b8400f86a900e21a9c2d3860d097a0bcc06280a30d82002400287371a2a04544a082e70522268442a8dcd0195028e00087cd0c9a1a6400f88b7044e0204517841310fe1fbc8ae87b70f6a28ec952876080e3178c3268241044e1bd40408a2f12aa0c94209813d005e3c64038401f844e0f4c192861b017a01fc35386c10012169c39b88910932288c06c8867014618c200dc05d003602ec0748183014e007a05dc01b00ba000c05d81c5169603865b18081141a01ac42940bb8dea000405d8255044a06f4109830300820c9403f82c5049e1cdca6189251342251c2258f730f0e028487b87bf1a6e1e943d186950522)) (q (ReplayFast.packedGroup 6 0x337c4f28cad185e330c6858061006e012403f8109065601cc62990b717be2fa420890450afa01340218bf70d06218c3988807075a032c3d287a90ada0aa203fc01110a6282c6178cad141a337c5e28bb917762904a4d8f15294241142099141019627da024cb2b163e350c58d403796f22c4c9b48b6910fa381c78d87ef096a125c54e40178026005a017d1a50001005e00b80370389005e01b8b8f006e2e1c38980371abe02e400b87850f0e01245058b7b006e214c017800116fa2cc4314850d162901266569298802f000403f86cd006e357c05c802f0f9a159c0628a31117a343400b88530f0e4d1c30486290286168c0248b0f130a01e2062c6cd0bc61bd468b8e9b0ae61fbc3fd84590f6e1ed436585250a5606c402382ab05420a8c0f1807880ff00dc05c8b870f0e01fc5988001006e00bc286809110a6283466f923b0f7e02ee67a8000817300bc05d921f2556000401b80bb0d1e4dec017921f017222c44298a0b195a019c2b38d5f170e345c5339591287a01cc59240bb806e2e3c01b802f170e357c03f8dc30952004437b8853141632b45338b8880ff4eec01bc02f006e00040de8d9701a900de000803717e200bc6cb9196807b10045304037800200bc6cb8037018a019c27080bb116e487c03f85a3003a20ac4298a0b195a308c1f793a51a6e1e1c34a8f410d7600f205dc01110a6282c6568c2f18460da405d40e1817a000434781f307ea03cc0d785df1b5610aa05ec3af000102962af84450bbd00de00080c5005e1d0c6cb8067017a00746e1855910a628345058a151972337c6568c2f1a16271c00b8061015a3e4407f80a500723c5460d867f10ca3fac07080370a8e04cc59281230b9903861ea80c7111211f44f740a580021f3437b91330eba1274069823101ce0292033c06720e1005e5d681fb2a81000e000800300f208e47ed84ad22ae4a8a001c003002d037e00082311b564b3406dc0f70ce5008683b80db0042199408b81fe81b7000483b80df094e53dc06d40df8002050c03c40db80ee41dc29291808043000403b8525265a4604473802129ee283c33740d9869e0002069c001225a01e2062c02f00022dc43c38d97165d030e000838f0c720e5a017c02f170a565c017c001005e030c5f08be916de2eec1af8787167a0c7c45b8073164214cc00e948f014e47947c386910b421aec42740c39f9e0314017877f16e2030c5de8bad033e0cac209885322b2282c3988528818b000401780c50d1e4dec3bf8b71177a01cc59140cf8002191c1c240c5805e00444298a0b195a1dfc05dd249007902b63448fc4805f02040178b85010200bcacb409b82262522017c09b0bc602b437a80bb17d22dbc5d580c5005e282a062c00110a618a4a72801d164100be209832b195a30bc0178acc81773f3c05686f50136178c3bf80c310a602ec50540c380022eb49e88629003a2c8a05dcb7108260cac6568c2f007a00be8a08573005d02be00086cd116e07d41c7863f01a21c9a056c00100ba026c2ac8853141a282c50a8cb919be32b461789c7015a2f845f48bd516de29c49958bab24823d2478b8dd9065639747c887f110ca030c32883a2815b3f3c04d877f14ea214c50a89c7141632b45068cdf1972285c3bf8b7117ae2eb4a4d8c1b0cfe411478a8feb2942032c063874f0ea21d1415487ad0b8a21fc41f84dd05d60bbc479402f805e1b2a054c001046608a48c984d8813746f4ac0800129ca026604b86972161021600080f124360e8434b8140810306f43bf80aa80bb0cc400040498d221f5c166403f8d9a2382018c8c114c1006e2bd8795008d005636484171101000600a8000801f0124590400180260002006cd371e7201e2001c1ed116e168c36c863b0e5500060018001001a006c007808d0dc1003e00d864d044e0004006800304820c941e98099036200c4354803f0cf61a3c34c884d0d4e18347ef85a701a6036c370822704820f4c19286e9001e00243608867144628747318ff112ea32746e683fa807f003400d82270c9a09040408955026200fc0548630807f006c0008003001a193404c803102621b84000884d03d6021436982270c9a09040408955116e213c2d08e5d0486251440e86730cde05b40e892a5235201e2018c22704820f4c192884d033a1a9c34c803f0cf600c402e403f833a2134369803f0dc222dc0f688b88133006c326824100020034001809901361a5469b891f0dc1026e006801b0262026c31882270c9a02044aa80a9909a4df4353409b80361aa400682270c9a02044d6895502620004001884d010a1a9c34c85a70c1a3974121871b096a41cc21285ee8133089c120808112aa04c442686a726fa0176318803f80ba1b8200dc001001a000c00d8099007e1b4c0bc809b0af619e434780de813705e4369809b000202342d1857b0d221a541518d370cf202a402a8139062614c2054c31b046a2394734403f813231a4054803f0d1e1a541518d37018a0364023403f8152015c634808d015e011c05683a5016e00fc05d80cf02e6074c72640bb8ce619bc0b986e4816f096c6c540af8b361b3c057867315c205cc9e740a998d2168c05d85a318d202dc02a8313226600fc329807902e60e240548672816f067463480b7008e08149aa87cd1a6e1f841f640b7a36a1b3c246825908a9026604680850132) (ReplayFast.packedGroup 6 0x2c08180e915c201e407983a10bbe176c251860910a6283466f80f5046236ac699875c814f00dc005801702020434000810b1a6e07cc45b83f502060a8c426810500b2031403f845d008e0c5c230840d11721aec0538853141632b46618881022d043600581012772005c4248853141a337c086811110c1043600581012772005c01b884910a6282c6178cad141a258c65c80e90f7e1d6c4268483043a491c01e87c50f8604346d4811f08263e446118acd07ae15cc3fb81c30365047e02e8b6706b22da2086c84901d20434161411780022124082805902060a8c4268bc51af2042c69b83f503e6031445c86bb1fb1042e3ad92a50215044e2068881178a35e47ec41118cf6002c00b8a0b185e32b419b82c31cba308c56682430fde1aec4268944821b1efc3ad92a502160cdc9c5885f0826308c195879b0765042e3ad8103116e247c36981ed01aa3b1c03c41059b2e0002080c017001600dc070c00115c24794081807901e603841d083510bb60e3c426866281d3040c3ff88cf06161bdc30285f7109a3f843be4037802600da06dc84d014d00de01b800b06f1031600088b7071e19740fa8317063a117422f804703aa1b4c0ab884f01da510201bc00b0492000400b838d01b600dc021800b018a029c4298eb1141a0f3466f804d0cf603bc45b856f00fe1adc02b80e881df49043c5941281d34afc30840db81b6002c12440e7a4ae000206dc00b01ce03a46c980da81d3000400885331161036e00080370086218c1e6925701b5039e000800b01ce288c686885304920c7c042805701b618b40a8868f220d039e00080370086002c02688630cf60f3490d824901b700040058057002e0e3404a8cd30396090c45b862d10a6282c6178ceb0016397414e4037801600dc12440d788b205b49838170806f000406b80170026002c28080db109a029c01b8853141632b474d86bb01ce1efc7958eb10d2a0f3433994ff0336198485d40e78ffe13c43da87b708b241cc2328d7304b61814023831b0a12215c23188e481b700043ff80db1e561f4c07983a10bbe417492d847b0c0a35ca06dc001109a1ffc3da87b708b241cc2328d730126096c986860481af002c12480010016005c1c6831f1b8247940368f2b0fa6035c02b8cd31c92181463c852d1195035ea7f800080db1ffc1f34015800200543db845928ae4a8c079806d012502e619580d680ef280c000406b8466232a00cc0010ce619bc07b816d0a4a050200ac0770d2e0062005c013000202e400a87bf002e03a400588af10a6283466f88610cf6282c75883cd01ce0ea44268b8f054a1aec06d83508017000400585a3017203a40738017002a213432a81010f7e03bc69b8dcb03e203b434a806b1d620f340d78dab02e104060008f2b01da07c43e687bf085e005c4c286950da61b3c396882904ba3a3c03590fb1d61005600080b9002e03a408088af10a6282c65680e70752015400581390b46213400a8b8f2266040c18995f11d3601e415181710689040600b800b0172039c09c80e9109a04040778103a25a000200ac04300290406000800b0caa005c42680b901ce04e407485a301de44cc3ad875d1b9601e411882a301eb05c42bb40ef808601ac00ac853141a2e2466f801510c1039e07480b90016005c07787bf01ce03fc4578853141a2e2466f80f510c103fe00085a30caa52141c980532a2a14542ad810e81cf000407780e90172357c00580170eca1e5c42685011e56538445780e710a6345c5058c2f1aba0bbc3788ea903ba2e92077c00101d202e4005801719ea03bc02180e5115e214c5068b8919be4b9407ac0b9002e03a4457884d002b00545c740e58002168c32a839300a6252472488b509960394071889681df03a405c800b0b46005c28088e5063603bc4578853141632b474d86bb0546239418d87ff09e21ed4072852512ce01e2077c0010b46239418d91f30726014c72482b11c3903a600b800b017203a4067c0010b46191c3478f07019e4dec2eb81c9045a0ea40ef84a50dae44f436982d3036903a600b800b017202a2073c0b9002e28c4686823f10a5039663491f1008d02a600085a30c8e0fe434781df1e0e033c36980a903920964634821506360b3c14140d585461b4c0d640159d6206644298a0d197200f45058cad13ca2d8c1ea8b7f16fa00542d38207133e1fdc14a844281970004896913300f21a5406a40b98002005c005801d116e00b445785a310a6283466f80b90fd6015418980cb0f7e218433d80d5800244b4899807903e6213445b802d00fe11746348047062e3b0a065c001225a44cc03c91e51c6607cc48f875d04620d2c0b482a3035d02e600080170016007445b802d115e214c5068cdf047a2134021804d1d6219ec1e6807300aa01fc04fcc69123e3b1412b8317063a01e4023855b0b2501fe45b81ed088d01ce0008f3b04065252016c001005a025487b400b8026002c0628037971e00440a688528017000400b80b9003a15644298a0d1416285466f8cad185e330c6858061018a00dc024807f0fd6002c04f807317be37a45da409f86562f145dc933b177e308c082809f0691002e3ff88cf06161f3437b82fd0bee1df427c800a80ff214c506807f00e62f7c5f48bb505e235e437340c5909a005a05cc001002e067400e884d0022214c5068a0b142a))) (q (q (ReplayFast.packedGroup 6 0xf34000804300a619542d18515090600bc1fc8707013631b42d385c91a3a218a06ac6cd0cdd026e000802f07f21c1c04d83f0807f00041c980532a2a538403c802f007e023c00780a2804b00c40128378816f214c670804c80970004047804a807b00c41bc402580622e3c000839300a6545401881c70476002c06a805f2b02213405b8e4905661e7c1e6885d144628740938e6316fe2e0c5c2803d0049017e000800b011e012c005808f00be0f2472683c51a1210cc33c81d50f6614b43d88133030d03560008031038e2df2025c2af1eae45343e8804a813349043bf828480bf000400583cd229a167c005808f0fa21494276882f0cf219ec3f786bb1c5d00c6000800b07c200c41c7886906a2069c07184a10fc21d6a02dc01d0e2500c601880d5049100c6000804500b6000400583e1008a4e4c1c7856f005a53940d480ef277209fc0198861144628745138e6313aa271c0188ceb109a017c9218b991c7e212a02fc78b295a00945c9402d80020c7c1f08ca10846228499c401d80020f8402f400b8026002a007c6910d9e1474338400b8002002c1ba801d276a4694005801d001e00b49da84c106f200be00094e101ca3cac07f402d8002002c00e81c5171e4ed4007802d109a049c08083791d3633d451787bf19be48ea016c00100164ed40e284c106ea2134445948500a6049c05b8e492a2a3a6c1588a2f19be48eca8987bf1c390076000800f00160dd4088802d1e1e0074017853303ea026408195f10246202463481370b421f848b9875b109e12840eb80e3058104de00081f5229601e46a380ed0581048e45b810f0b421f84417410f86e2000204cc001001600b4091402f800200b40058f0f003a01640078375022200bc32d84850492040caf88d3700f21d6c6c184a101c60ed40b0866d08a100be0708248805b0004088800f00160dd418f802f116e0124016805704e220dc41c8c69017202542ae81ed0cc2427a016c001116e01cc87b8f3b005a47942ae806b80fe31a2024c001116e0c7c02285330e9a15bc8f285a10aae3a4c63481d9109d00be007810500160dd4064811100d6016c01780410cc6025c04c867f0092013443087bf00d90126005804919f1025e00080750d2e19d203ac097000100be007810500d6016c18f802f026e010c67580750fde31a4087840d1cb20f3442e8a1d195a308c14e410f81de502203ac10f001e0414035802f022204dc67580750aa2146c09e8001021e003c082806b005e002c1ba81110cb633ac03a855d0aa20c7c2ab80c901c610ec000815b08a64a1a03ac10f063e003c41985530aaa047c035910b00160dd40648111005e196c09b8075020a04e40f4813b027b016c24084b5027a03bc026413d944628744ea8cad053a212c566878b295904ee00080e31cee056a09cc0470dd6096c38d91f90c8a19c2087c001001e0414035800b06ea04dc06491e502724c4c08741398002479418f88330b4a027495f82b9119a07bca3e8078826f000418f806d1b823cac8f294fe805f0004088800f00d6002c1ba80c9063e025409b883318d204e4000802f093e1a5c428402f800203c473b802e827300040f480f123ca050472c81d1074206ba09bc00101e2045c0a085a503de4afc68f4117800215542a9885080d7000400781050222002c1ba801d014a197c08b87ff00d5045e0058041022e026433f8cf9009a01265118a1d13aa32b41658381009101ae000831f1b82479409b806b09961df413a834e80d70c7c6e080c9020a00048f2806b069d04de000831f1b8247940828cd3016e545445a8605008e01e40f388f7026e132c3db84b121d504de28988271c3904ce70d8000814b00040648095012e00042cf84a50d2e0292091cf0f003a092208fc8090b2a20ca08bc381043d0446426800e81931354000402f90ae0322007c00b06ea003c9da802f2b01026e04d80008203000400584c1276a0d4c0e3837881b7521400040d5803a000205cc00123ca5294a4a92bf060e29e204cc381163100de000863f03ea1d342b7803703b210d48f285a123c6427a01bc00108fe15ba007c00f01320002007c0011b2e00dc007800a8133002c787801d00cd01061c08b1e801f0e040074037803a5392014c599100620ca00bc0990001002e009800b006e005c0e2814f020a00a200bc00b006e005c0ce8213032e010412a87650656213408d82d9148e067c8ac8f87141a282c3638cad185e02e48a08f911e4e1cfc0fb4037801602ac196800b032e02ac02080170eca00dc109884d02360c0c5238a0b195a30bc19580b90e62250201bc00b006e010400b80d50152033a06ac197109a0b8c1688f86806f002c01b805b865a02aa01bc00b006e010400b821300b608f442682df2572046a02dc21301560a4c4298051941621340284037801602ac1968001002e00dc04a805a814f22dc016405b801602ac3c680a0806f002c0208017006e43dc0bd40378002065c00e835d1f0e2134168400b802600dc0058101002e029c088811701b6214c7588a0b185e016c00580a71c2e2dea02dc001079a040c67a8c0d046e357c69b92a500b6035438d884d048641546ae4117814e002c91d93b91b25044600080370016040400b8103014e1efc67a875b254a043415180db10a6282c6568579171d043611d90010cad04060008017006e) (ReplayFast.packedGroup 6 0x4d2016ce4d078a34243394029823e0036009802d001600340de8787014204f40e24027800e002c0a187cd22663b5c0a68079075205fa006c027005202f40338007185200b400580a3009600d4000800b029a1a440064035801600d4033802d000e00e40488ddf141a32e466f886510c20f343df8ed7016a001c00580cd01ee17344fc8fb28097002c0a187cd011e012c02991331dae4fec11d816d00f20c840aa813313d2351a051c00b006a019c016867b0cfe00e40298077001a04040c289f902e603ec69b8ed6801b168c003805500160534077800d0fc23b8c0518ed71c4e1c3c22a4077800e002c07b814501b60032014c02d007e02f4003800b005201dc060869102a6456c3af40c1807e001c00580c1020203dc0a240c1801600fc0768c8080ef00b405e8029001606a401f8027000e168c00681010ebe03dc72683c50aee0eec151881902c9003600580ef01da0032014c007017a0244016803f004e503c5068cb919be2df40148865079a0404243875e8053009c05e9238804f02f4016800b027a019c014800b01ca001c04480271a6e01dc76b818b01f60512013c1f3004d00a601680bd0052002c09e803500ce067c00380390122214c33f8a0d1972337c43087bf1dae002c07280c1016b061408080fb016a4faa060c00b01ca001c07b80c113f204aa060c0cd01aa3ecc2e64029805a002c09e806701ca06c40a182610f9a44cc0b18ed700f205fc09c816f008e049c21e8028817b00b4005810700ce12a4060809981e602f2040c053001500b6016958080bf08ec02f402da9ca46f40058081043200b2040d1bd063e002c072808129ca04640218099116e3b140d287ef081a109c2c385812c221d2ca044099810203f43838007013202440268ce1027d046604080fd0e0e46f4003800b0756046404c8091025a31b409f8a0d1972337c6ff886510c2151c0c1412d803a002a07ed581237a03f400594e50062051c0b88189039200b400380750b3e065c049839d002204fc5058cad01ca4fac4a9813b02ee5844206812c8237084c003821f109a023408d82d109b506be005813d01ca06740038ae1020601e442680f303c204043ac85dd0bbe1a94331408d811a002a0cfc007001604f4787402b800e01846568b7d17122c545bf8e2112fe067c13782ff1236218c0f283cd00563362017c02f16f906360d487cd00a608ec0c641778d2e1484337402b819a00aa083c03f0176174469b80f302a5030606085de80a7014c0778106823322dc0d880e500620462083c08f076e014a07ec013020e1c4a07cc013001605dc01280fd01ca1c4c04583a10cce03e20c9c089013d0516726818f0ce5006e0058007036205143df88610cf619fc172801b1b721aec99d8793163d045e0728031031201d40d78697034e01ec2e985210abe12040d5866f0e12045a012c00b004a064a0d9c8b5084d044e005801d022506568da88b50b32133c12f850f0ba604020aec179236a1c6c9cf84cb01f5047e00580e5000e01d418f8095023e065421388b702ba0f120c9c087011e05341e4945702a105de043808f029a39341e48301054e088209cc0e502ee10840c941138016001c41580e5011e022c09386bb0225046609c831f0afe07cc79581188363107c1568186820f01d43e88106835f05c40cb415d92a604ea083c00b02ba001c0728031063e062403a819700f64fec24f85230902099426481b6804b002c003802502ba021c047814d00ea01e41e280f30742041a060c6970742054c05a80788003030400040d181a2000203dc07b000100ae0158000835b14fc0004149829200020d4c5670001069e33a8000834b1adc00041a384e200020d0c8d90001066e1c28000832f09cc00041958396000202ec05d06fd06462998000831313cc0004187a2a200020c2cdab0001060e02e835882ff38cc000417d8bfe00020bdc383000105de12980008287050c0004093812600020bad1030001025604a800082e339840004045808a00020b6d40b000105060a0800082d725740004169aa2a00020b1c8950001058602e877482bb51fc000415ba92a00020acd2cd0001055e9c9800082a74ad400041518dae00020a7d1e5000105368a68000828f3c7c000413d991a0002095c12b000104ee4668000827323dc000413787ea0002079c0f3000103c60788000824f3094000412380ba0e2a088c05d044504061aa800081ff0d4400040ef87d20002076c3eb000103961f0800081c70fcc00040db869a000206ac34b000102d611c8000814708c4000409b8466000201fc237000100f6114800080630e34000400f871e0002003c013000200f4005800f0062040c051809b220600fc151875b000e152c2bb40a3801e002c06d803d020600c401f810c8137000489680f115c245341de403f80021f3469b83eb02e603b46d590d0807b002c007803f020600f4029c2a3000d00fe00780310016000411d9485007a1f34025808f1dae055407186f30f5d00f60009133225a453403c817301da36ac9f5400f801e00c49d48b84800f00040478006805f02d45c1400f801e00c40e2400f801e00f2012c00128fe023c1518007800e006c2928278801f0004005802507f20e4c029802f0caa168ca7089492a2a145403c847b0546101401f80d501463ae40078455039e08a40ae834f019a)) (q (ReplayFast.packedGroup 6 0x18c4056902f015e1bbc8c488890a6e043a001c001001a1f3400881050df204c430d87ef0ff21fec3db87b508b20a3c2958525002e1b3405780030d2a035c33940178002002c003814f0482104c06e86990c361bbc33f810f0c620244449895512b622f466f8963138e017482283b921661aec0fc80211232037c05981668023000400680eb01861bbc3188001000e003408286f90262186c008805b0d8200240028737002e5024430840d144a061c2258019851e1e9200bc00700161cdc1d586850d06005c5178cdf13ca218c3d282bf02c1005e000815f02e61e2469b85c68023000400681050df20df430d824d0262090406e84131b8a02fc002400d80021b84000861b0bd200340088017136a000402980e5116e17a430d8031063e056c42381a51cce07cc213818f0f021aa487b8d5b00fa19bc3488140802f000430d85e9136a000409882410826037400886990c3617a43978267002e1b04004800500321a9c44885a713ce28c41cd81151c821e8c4e78291052e0a5436388551252263c08891610ead0066000800d0c3617a44d886cd116e3ceca2586910171005e000803101ba004434c800d116e186c2f4872f01a2005c35385a7003218c4415807f02121ebc1ab8f3b097a1aa200cc001008a26c200bc8b70062034401b86cd0ce6112400c9267029e03fa008c04f001b002c00080070bd204c430d86ef001a004434c867f002e28bc3588cdf0d4e007402640178002039400b808f003a049c2df86a6802f0004003861b0d820024002804d14ce2894206844b07860a3c6474011800217a430d89b5000200340ab85b301ca186c2f4872f026200c40c4817b00ea03fc10b8697010e069c03d86c1001200144fa814902ee04ec35d840d084e220470085610dbe28c435389d30ef20b72006c0010c3617a4098824101ba003400b80111369005e00081be80230004003800b0dde1a6433f85e90e5e138402286310122005c5188a2f146a398c45e897519be271c05691892942526c00880690e9e13744cb85cd04a204bc2b240178002001c33f84130bd23c546ec887f0ff61db4115822f132e00445118a271cc622f44e38e5d1d5a049409485cd09221592008c001000e17a4a508001000e002c2f480ad2936031a006c0010bd2186c4da80070016000406e82410dde17a4098861b04ce003435381ad05ee350c25f803b146228bc2d788bd19be5284a4d9045018e047415a895f04a23974756810902450036000861b0bd2005c4d8400b80021ba2003c2270003001c00081c4800f00344248001000e002c45381af0236266c50a83408017002c006884901ca00040038549015600a401a8213115e01cc02883408003004c000802500de001c787800d0022229c011802701021bd44298a151a16282c5068cdf1972006c426802a804f001c0128f0f001a0044453802310a6283466f80010206006c08687bf10c2213402040238016004400680b101ca006c000817502064fac0b980fb1a6e0efc0694001804e008c00891330016053400d8025000e0002013c011001a040c89980790036001c01280550016213404681730cbe06cc093402380220094006800b0162009a00dc011004a0034003800b15c202640a680ff035e0ea2008c013004a0924270800d000e006c00888af03fa008c426804a8047009400881fd000e003400d8043049201540058f0f1836064c2884011804a001c0168c290036010c4838249001a213406780111d62214c1e68a0b02a232b4a2b8b851aea1e34011402d80360094124800700aa003400580e5014e3c3c2c880b70cf600b40178179007202740ca4039801a002c213939f28ae061a017c00b01ca0924006800700aa049c7268195084d00b6005819b005a065c2ef816b093603ea016c00b001a03cc2e98093246e132c911852700f2109c093818702f20a7c023401b804a241c0068007109a03e4457801b1852020401788528037009407c81fd000e00344578f0f0036214a012c00d1092009401f8c81001602ec3f08153020e001c07b80ed0352040c016921d27d500b60058025027a003405d87bf000e229ca078a0d19be218401f87e102a632040ac8107109a01dc0204025802600b41bc8039005a001c0068025115e138401e8b7d0097001c26080b70d0e503c50a8d0b00c228344f280431d620664006876500160eac5c28b1516fe2e240b081090b4e1cc415f81b90bca292c2c64041800e0034457940f005e0cda01ec84d001900e6016800d00161404029805f06f100b6012802d006b00c401a80070062002c006805719a60324072801d011e01b4045812707923cac28d87b11d9221142408132805b002c072800d00e613840188025006600b44308a23143a27546568113006b002c0728007025611a407f402d800e0034005803304fe22bc3b283ab0cfe1a1c3449241163e010453688531d622834505816113ca330c15f801b109a0b5c5dc8db90e621ea408481b90be6292c544401b9416330c5068cdf001a002c00e801a804b00a40068007004a2134260802d016e004405488b0805b00a400680250086213433d83790052001c260800d001602a411d80111d620f34016817918d200d42ed80ff0202177c282827b106d00d6006800b01e600d404d803d00f203ec29081aa806b0034005817918d203640ae877b04ee) (q (ReplayFast.packedGroup 5 0x409880010016001434c800d0d4e169c00388b70006002408286f902060a8c0078059021634dc09b81f3018a22e4318807f0d76390c0388240801f001c004800302fa032a005c001001a1a9c00480050d32000c457860d02fa1aa2003c0130002002c00380050d321bbc33f80090262003435382f70d36169c6f4805d1a7a26b44e18e63133e45f46678da1010613ac031400980021b8400085e90012003400780110d52015c47a88b7000a000c018831f034605a441b82a300d50046000800f0c62001434c800d0d4e169c00480130262000c11e88c300221be402a837d013e022412080dd0826394a008c009000608f4007800d000a01cc79d90f701c631a46bd807e801f000400680090bd2000c00780490df213bc00785a328aa01948f1818e80130004003800b000a1a64377867f002604c42f480090c62024400686a705ee136c4ea805c801300040038003000a1a64377867f002604c4090800f109a1a9c34d85a710b237d4066800901ca03fa004c001000e169c33f824101ba350c3a48a2e800b004c0028ae1020601e404c83a10bbe128c00480f503a60612004c009000600140ce818d01d100260018005033a0382002c013000a000437040058002001400180090bd22134008814a800b00043708001001a00242f4800300221be42778001000a18c40018009001a004437c837d0d4e04243d382f70dde04c400a8a23143a45e44ea8cad048617d40c08de0802b0004003800b00060024006801105ee1bbc0988033070e1b041d585e92942218419c867b0d0a058415d801500f203cc14585de802b000c002805501ca12942cf85930a1e109c3bd83c50786515c0ae4011812a045a004c0010dc2000400880090bd2052c0014011800200243708003063e025445b90111072168405c40098002002437c86ef048204c4002863106fa00347da86a68013000400286e1000600c406480a5109a198c04b400580021b840098001000e00140ab82410262104c0c88009001a0bdc67283cd01cd003642680028013000400187bf13b21ffc00a40058002001c00181a100120644098800f02ae090420980f1010a0bdc67283cd01fd000e009871300021b840008011001a041437c81310c36000c072801d0d82002400287370036000400386990cfe4624a048a25081a112c00c83c280070004008800d020a1be4098861b0482000c3608009000a005c00dc01f0ddd005e000800b000e1cdc34c867f231250245128a1d089632b43d28dd9052e0ec425785351ba5000e0008007001609040088699001a041437c87430262186c3cb80dd049a104c0018c231b8a28bc1be8cdf12c6) (ReplayFast.packedGroup 0 0x437080031092))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h45 h52 h58 h59 h61 h64 h120 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2834 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3837,Z792,Z792⟩,Z1528,Z2214⟩,⟨⟨(R u7 Z292 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z994,Z3935,Z994,Z994⟩,(R (R Z1687 u105 105) u113 113),Z2342⟩,⟨⟨(R u27 Z477 27),Z3415,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1152 71),Z4006,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1832,(R Z2458 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3645,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1385 27),(R (R Z4093 u32 32) u45 45),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z2000 71),(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2893 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3875,Z863,Z863⟩,Z1563,Z2235⟩,⟨⟨Z315,(R u120 Z3299 120),Z315,Z315⟩,⟨Z1034,(R Z3954 u32 32),Z1034,Z1034⟩,Z1725,Z2366⟩,⟨⟨Z527,Z3479,Z527,Z527⟩,⟨Z1210,Z4025,Z1210,Z1210⟩,Z1883,Z2479⟩,⟨⟨(R u70 Z668 70),Z3707,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1422 u91 91),Z4111,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u120 Z2051 120),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3899,Z897,Z897⟩,Z1620,Z2257⟩,⟨⟨(R u1 Z386 1),Z3320,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z3970,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,Z2389⟩,⟨⟨Z560,Z3536,Z560,Z560⟩,⟨(R Z1292 u58 58),Z4043,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1920 6),Z2511⟩,⟨⟨(R u7 Z703 7),Z3758,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1475 u89 89),Z4129,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2132,Z2758⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z948 u91 91),Z3917,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1637,Z2273⟩,⟨⟨Z448,Z3372,Z448,Z448⟩,⟨(R u7 Z1116 7),(R Z3990 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2420⟩,⟨⟨Z579,Z3589,Z579,Z579⟩,⟨(R u27 Z1330 27),Z4062,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z1958,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z752,Z3795,Z752,Z752⟩,⟨Z1508,Z4147,Z1508,Z1508⟩,(R Z2169 u122 122),(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2838 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,Z2223⟩,⟨⟨(R u7 Z297 7),(R u123 Z3244 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1001 u116 116),Z3940,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1701,Z2348⟩,⟨⟨(R u27 Z484 27),Z3427,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,Z4012,Z1158,Z1158⟩,Z1843,Z2463⟩,⟨⟨(R u6 Z638 6),Z3654,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1395,(R Z4097 u32 32),Z1395,Z1395⟩,Z2005,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2900 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3879,Z873,Z873⟩,Z1575,Z2239⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3303,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3958,Z1041,Z1041⟩,Z1733,Z2371⟩,⟨⟨Z533,Z3489,Z533,Z533⟩,⟨(R u57 Z1226 57),Z4030,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1890,Z2485⟩,⟨⟨(R u70 Z676 70),Z3715,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1426 u91 91),Z4115,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u57 Z2072 57),(R Z2725 u61 61)⟩⟩,⟨⟨⟨Z141,(R u123 (R u121 Z3036 121) 123),Z141,Z141⟩,⟨(R u27 Z903 27),Z3903,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1624,Z2261⟩,⟨⟨(R u65 Z405 65),Z3325,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z3976,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,Z2401⟩,⟨⟨Z566,Z3564,Z566,Z566⟩,⟨Z1307,Z4049,Z1307,Z1307⟩,(R u6 Z1925 6),Z2547⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4133 u45 45),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2141 u58 58),Z2771⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3198,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,(R Z3921 u45 45),Z954,Z954⟩,(R u1 Z1644 1),Z2306⟩,⟨⟨Z454,Z3378,Z454,Z454⟩,⟨(R u7 Z1124 7),Z3994,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,Z2429⟩,⟨⟨Z607,Z3598,Z607,Z607⟩,⟨(R u27 Z1339 27),Z4080,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1971 7),(R u52 Z2598 52)⟩,⟨⟨Z771,Z3806,Z771,Z771⟩,⟨Z1512,Z4152,Z1512,Z1512⟩,Z2183,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2844,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3861,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),Z2227⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z3944,Z1013,Z1013⟩,Z1710,Z2357⟩,⟨⟨Z501,Z3437,Z501,Z501⟩,⟨(R u120 Z1193 120),Z4016,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z1849 u116 116),Z2468⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1414,Z4102,Z1414,Z1414⟩,(R Z2034 u56 56),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 (R Z2907 u116 116) 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3883,Z880,Z880⟩,(R Z1583 u91 91),Z2243⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u120 Z3307 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),(R Z3962 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2377⟩,⟨⟨Z549,Z3501,Z549,Z549⟩,⟨Z1269,(R Z4035 u32 32),Z1269,Z1269⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨Z686,Z3721,Z686,Z686⟩,⟨Z1439,Z4120,Z1439,Z1439⟩,(R Z2086 u45 45),Z2736⟩⟩,⟨⟨⟨Z164,Z3052,Z164,Z164⟩,⟨(R u27 Z913 27),Z3907,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1628,Z2265⟩,⟨⟨Z425,Z3333,Z425,Z425⟩,⟨(R u70 Z1095 70),Z3980,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1780,Z2411⟩,⟨⟨Z570,Z3570,Z570,Z570⟩,⟨(R (R Z1318 u89 89) u122 122),Z4053,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),(R u52 Z2554 52)⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1487,(R Z4138 u45 45),Z1487,Z1487⟩,Z2156,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3206 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3925,Z978,Z978⟩,(R u1 Z1653 1),(R Z2324 u105 105)⟩,⟨⟨Z463,Z3385,Z463,Z463⟩,⟨(R u7 Z1130 7),(R Z3998 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u52 Z1811 52),Z2433⟩,⟨⟨Z613,Z3613,Z613,Z613⟩,⟨(R (R u27 Z1347 27) u59 59),Z4084,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1977 7),Z2607⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,⟨Z1517,Z4157,Z1517,Z1517⟩,(R Z2193 u59 59),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3866,Z847,Z847⟩,(R u27 Z1552 27),Z2231⟩,⟨⟨(R u71 Z311 71),Z3293,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3948,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1720,Z2361⟩,⟨⟨(R Z521 u91 91),Z3446,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1200,Z4021,Z1200,Z1200⟩,(R (R Z1874 u5 5) u45 45),Z2472⟩,⟨⟨(R u6 Z653 6),Z3697,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1418,Z4106,Z1418,Z1418⟩,(R u120 Z2043 120),Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 (R Z2911 u116 116) 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3895,Z889,Z889⟩,Z1616,Z2253⟩,⟨⟨(R u1 Z376 1),Z3313,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z3966,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,Z2381⟩,⟨⟨Z553,Z3519,Z553,Z553⟩,⟨Z1281,(R Z4039 u45 45),Z1281,Z1281⟩,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1454 u61 61),Z4124,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2121,(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z190,(R u123 Z3088 123),Z190,Z190⟩,⟨Z928,(R Z3913 u32 32),Z928,Z928⟩,Z1633,Z2269⟩,⟨⟨Z437,Z3341,Z437,Z437⟩,⟨(R u70 Z1102 70),Z3984,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2415⟩,⟨⟨Z575,Z3577,Z575,Z575⟩,⟨(R u27 Z1323 27),Z4057,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u70 Z1949 70),Z2586⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1499,Z4142,Z1499,Z1499⟩,(R Z2165 u105 105),Z2786⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3211,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,Z3929,Z985,Z985⟩,Z1661,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z471,Z3401,Z471,Z471⟩,⟨(R u71 Z1144 71),Z4002,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,Z2437⟩,⟨⟨Z622,Z3635,Z622,Z622⟩,⟨(R u27 Z1378 27),Z4089,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u71 Z1993 71),Z2639⟩,⟨⟨Z787,Z3825,Z787,Z787⟩,⟨Z1522,Z4165,Z1522,Z1522⟩,Z2201,Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2835 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z3839,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,(R u123 Z2215 123)⟩,⟨⟨(R u7 Z293 7),(R (R Z3236 u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,Z3936,Z998,Z998⟩,Z1693,Z2343⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,⟨(R u71 Z1153 71),Z4009,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1834,(R Z2460 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3651,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1389,(R Z4094 u32 32),Z1389,Z1389⟩,(R u71 Z2002 71),(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2894 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3876,Z866,Z866⟩,Z1564,Z2236⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3300,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3955,Z1035,Z1035⟩,Z1727,Z2367⟩,⟨⟨Z528,Z3481,Z528,Z528⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4026,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1884,Z2482⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1423 u91 91),Z4112,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u120 Z2054 120),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3026 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3900,Z898,Z898⟩,Z1621,Z2258⟩,⟨⟨Z391,Z3321,Z391,Z391⟩,⟨(R u6 Z1074 6),Z3973,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2390⟩,⟨⟨Z561,Z3545,Z561,Z561⟩,⟨(R Z1293 u58 58),Z4045,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨(R u7 Z704 7),Z3759,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4130,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2135,Z2761⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z949 u91 91),Z3918,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1638,Z2274⟩,⟨⟨Z450,Z3373,Z450,Z450⟩,⟨(R u7 Z1118 7),Z3991,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,Z2421⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨(R u27 Z1333 27),(R Z4077 u32 32),(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u7 Z1965 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z760 u32 32),Z3801,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1509,Z4148,Z1509,Z1509⟩,Z2170,(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2839 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2224⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3254 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1002 u116 116),Z3941,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1704,(R Z2351 u45 45)⟩,⟨⟨(R u27 Z490 27),Z3432,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1163,Z4013,Z1163,Z1163⟩,(R Z1846 u116 116),Z2464⟩,⟨⟨(R u6 Z641 6),Z3656,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1401 u32 32),(R Z4099 u32 32),(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2011,(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2901 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3880,Z875,Z875⟩,Z1576,Z2240⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z3304 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,Z3959,Z1043,Z1043⟩,Z1736,Z2372⟩,⟨⟨Z534,Z3491,Z534,Z534⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4031,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1892,Z2486⟩,⟨⟨(R u70 Z677 70),Z3716,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1428,Z4116,Z1428,Z1428⟩,(R u57 Z2074 57),(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z161,(R u123 (R u121 Z3037 121) 123),Z161,Z161⟩,⟨Z905,Z3904,Z905,Z905⟩,Z1625,Z2262⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3327,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z3977,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1775,(R Z2404 u45 45)⟩,⟨⟨Z567,Z3566,Z567,Z567⟩,⟨Z1309,(R Z4050 u32 32),Z1309,Z1309⟩,(R u70 Z1935 70),Z2548⟩,⟨⟨(R u71 Z720 71),Z3771,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4134 u45 45),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2142 u58 58),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3199,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z955 52),(R Z3922 u45 45),(R u52 Z955 52),(R u52 Z955 52)⟩,(R u1 Z1647 1),Z2311⟩,⟨⟨Z457,Z3380,Z457,Z457⟩,⟨(R u7 Z1126 7),Z3995,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1804,Z2430⟩,⟨⟨Z609,Z3599,Z609,Z609⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4081 u45 45),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1973 7),(R u52 Z2600 52)⟩,⟨⟨Z772,Z3809,Z772,Z772⟩,⟨Z1513,Z4153,Z1513,Z1513⟩,Z2185,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2845,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1547 27),Z2228⟩,⟨⟨(R u71 Z308 71),(R Z3261 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,Z3945,Z1017,Z1017⟩,Z1715,Z2358⟩,⟨⟨Z504,Z3441,Z504,Z504⟩,⟨Z1194,Z4018,Z1194,Z1194⟩,(R Z1850 u116 116),Z2469⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1415,Z4103,Z1415,Z1415⟩,Z2038,(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 (R Z2908 u116 116) 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3884,Z882,Z882⟩,(R Z1585 u91 91),Z2250⟩,⟨⟨Z368,(R u120 Z3308 120),Z368,Z368⟩,⟨(R Z1053 u69 69),Z3963,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2378⟩,⟨⟨Z550,Z3510,Z550,Z550⟩,⟨Z1274,Z4036,Z1274,Z1274⟩,(R Z1902 u69 69),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z688 7),Z3722,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1450 u61 61),Z4121,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2117,Z2742⟩⟩,⟨⟨⟨Z187,(R (R (R Z3075 u58 58) u59 59) u64 64),Z187,Z187⟩,⟨(R u27 Z916 27),Z3908,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1629,Z2266⟩,⟨⟨Z431,Z3335,Z431,Z431⟩,⟨(R u70 Z1097 70),Z3981,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2412⟩,⟨⟨Z571,Z3572,Z571,Z571⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4054 u45 45),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),(R u52 Z2557 52)⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1488,(R Z4139 u45 45),Z1488,Z1488⟩,Z2158,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3207 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3926,Z979,Z979⟩,(R u1 Z1655 1),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z466,Z3386,Z466,Z466⟩,⟨Z1132,Z3999,Z1132,Z1132⟩,Z1812,Z2434⟩,⟨⟨Z616,Z3620,Z616,Z616⟩,⟨(R (R u27 Z1348 27) u59 59),Z4085,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1978 7),(R Z2620 u59 59)⟩,⟨⟨Z781,Z3820,Z781,Z781⟩,⟨Z1518,Z4159,Z1518,Z1518⟩,(R Z2194 u59 59),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2887 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3868,Z854,Z854⟩,(R u27 Z1553 27),Z2232⟩,⟨⟨(R u71 Z312 71),Z3294,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3951,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,Z2362⟩,⟨⟨(R Z524 u91 91),Z3469,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u120 Z1202 120),Z4022,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1879,Z2474⟩,⟨⟨(R u70 Z661 70),Z3701,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1419,Z4107,Z1419,Z1419⟩,(R u120 Z2045 120),Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3896,Z892,Z892⟩,Z1617,Z2254⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z3967,Z1057,Z1057⟩,Z1751,Z2382⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,⟨Z1283,Z4040,Z1283,Z1283⟩,(R u6 Z1914 6),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1456,Z4125,Z1456,Z1456⟩,Z2122,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3104 u116 116) u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,(R Z3914 u32 32),Z931,Z931⟩,Z1634,Z2270⟩,⟨⟨Z440,Z3351,Z440,Z440⟩,⟨(R u70 Z1103 70),Z3987,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1796,Z2416⟩,⟨⟨Z576,Z3578,Z576,Z576⟩,⟨(R u27 Z1325 27),Z4058,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u70 Z1950 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,⟨Z1500,Z4144,Z1500,Z1500⟩,(R (R Z2166 u105 105) u122 122),Z2787⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3231,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z3930,Z988,Z988⟩,(R u65 Z1670 65),Z2329⟩,⟨⟨Z472,Z3410,Z472,Z472⟩,⟨(R u71 Z1146 71),Z4003,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,Z2439⟩,⟨⟨Z625,Z3641,Z625,Z625⟩,⟨(R u27 Z1379 27),(R Z4090 u32 32),(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z1994 71),(R u123 Z2640 123)⟩,⟨⟨Z789,Z3830,Z789,Z789⟩,⟨Z1523,Z4166,Z1523,Z1523⟩,(R u123 Z2202 123),Z2824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2836 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3840,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1530,(R u123 Z2216 123)⟩,⟨⟨(R u7 Z295 7),(R (R Z3237 u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z999 u116 116),Z3937,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1696,Z2345⟩,⟨⟨(R u27 Z480 27),Z3424,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4010,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,(R Z2461 u64 64)⟩,⟨⟨Z633,Z3652,Z633,Z633⟩,⟨Z1390,(R Z4095 u32 32),Z1390,Z1390⟩,(R u71 Z2003 71),(R u52 Z2655 52)⟩⟩,⟨⟨⟨Z35,(R u120 Z2895 120),Z35,Z35⟩,⟨Z868,Z3877,Z868,Z868⟩,Z1569,Z2237⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z3301 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z3956,Z1037,Z1037⟩,Z1730,Z2368⟩,⟨⟨Z530,Z3486,Z530,Z530⟩,⟨(R u57 Z1223 57),Z4027,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1886,Z2483⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1424 u91 91),Z4113,(R Z1424 u91 91),(R Z1424 u91 91)⟩,Z2059,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3027 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3901,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1622,Z2259⟩,⟨⟨(R u65 Z396 65),Z3323,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z3974,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2392⟩,⟨⟨Z562,Z3550,Z562,Z562⟩,⟨(R Z1294 u58 58),Z4046,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1923 6),(R u52 Z2542 52)⟩,⟨⟨(R u7 Z706 7),Z3760,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4131,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2138 u58 58),Z2762⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u91 91),Z3919,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1639,Z2275⟩,⟨⟨Z451,Z3375,Z451,Z451⟩,⟨(R u7 Z1120 7),Z3992,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1801,Z2422⟩,⟨⟨(R Z601 u5 5),Z3593,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1334 27),Z4078,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u7 Z1967 7),Z2594⟩,⟨⟨(R Z763 u32 32),Z3803,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1510,Z4150,Z1510,Z1510⟩,Z2177,(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2840 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z814,Z3859,Z814,Z814⟩,Z1534,Z2225⟩,⟨⟨(R u71 Z301 71),(R u123 Z3255 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1003 u116 116),Z3942,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1705,(R Z2353 u45 45)⟩,⟨⟨(R u27 Z493 27),Z3433,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4014,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1847,Z2466⟩,⟨⟨(R u6 Z642 6),Z3661,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1412,(R Z4100 u32 32),Z1412,Z1412⟩,Z2016,(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2905 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3881,Z876,Z876⟩,(R Z1581 u91 91),Z2241⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u120 Z3305 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z3960,Z1045,Z1045⟩,Z1741,Z2374⟩,⟨⟨Z537,Z3495,Z537,Z537⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4032,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1895,Z2487⟩,⟨⟨(R u70 Z679 70),Z3718,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1430,Z4117,Z1430,Z1430⟩,(R u57 Z2078 57),Z2729⟩⟩,⟨⟨⟨Z162,(R u123 (R u121 Z3039 121) 123),Z162,Z162⟩,⟨(R u27 Z907 27),Z3905,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1626,Z2263⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u70 Z1091 70),Z3978,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1777,Z2409⟩,⟨⟨Z568,Z3568,Z568,Z568⟩,⟨Z1312,Z4051,Z1312,Z1312⟩,(R u70 Z1938 70),Z2551⟩,⟨⟨(R u71 Z721 71),Z3773,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1481,(R Z4135 u45 45),Z1481,Z1481⟩,(R Z2143 u58 58),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3200,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z966 52),Z3923,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u1 Z1649 1),Z2317⟩,⟨⟨Z459,Z3382,Z459,Z459⟩,⟨(R u7 Z1127 7),Z3996,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u52 Z1805 52),Z2431⟩,⟨⟨Z610,Z3602,Z610,Z610⟩,⟨(R (R u27 Z1345 27) u59 59),Z4082,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1974 7),(R u52 Z2601 52)⟩,⟨⟨Z775,Z3810,Z775,Z775⟩,⟨Z1514,Z4155,Z1514,Z1514⟩,Z2188,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2846,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3863,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2229⟩,⟨⟨(R u71 Z309 71),Z3291,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3946,Z1019,Z1019⟩,Z1716,Z2359⟩,⟨⟨Z507,Z3443,Z507,Z507⟩,⟨(R u120 Z1196 120),(R Z4019 u32 32),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1851 u116 116),Z2470⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1416,(R Z4104 u45 45),Z1416,Z1416⟩,(R u120 Z2040 120),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2909 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3885,Z884,Z884⟩,(R Z1586 u91 91),Z2251⟩,⟨⟨(R u1 Z370 1),Z3309,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1054 u69 69),Z3964,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2379⟩,⟨⟨Z551,Z3512,Z551,Z551⟩,⟨Z1275,Z4037,Z1275,Z1275⟩,(R Z1903 u69 69),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z691 7),Z3724,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1451 u61 61),Z4122,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2118,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z188,(R u123 Z3084 123),Z188,Z188⟩,⟨Z921,Z3911,Z921,Z921⟩,Z1630,Z2267⟩,⟨⟨Z433,Z3337,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3982,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2413⟩,⟨⟨Z572,Z3574,Z572,Z572⟩,⟨(R (R Z1320 u89 89) u122 122),Z4055,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),Z2560⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1490,Z4140,Z1490,Z1490⟩,Z2161,Z2784⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3209 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3927,Z980,Z980⟩,(R u1 Z1656 1),(R Z2326 u125 125)⟩,⟨⟨Z468,Z3388,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4000,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u52 Z1813 52),Z2435⟩,⟨⟨Z618,Z3629,Z618,Z618⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R u71 Z1988 71),(R u123 Z2637 123)⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,⟨Z1519,Z4160,Z1519,Z1519⟩,(R Z2195 u59 59),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2888 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3873,Z856,Z856⟩,(R Z1558 u32 32),Z2233⟩,⟨⟨(R u71 Z313 71),Z3297,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1031,Z3952,Z1031,Z1031⟩,Z1722,Z2363⟩,⟨⟨(R Z525 u91 91),Z3470,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u120 Z1204 120),(R Z4023 u45 45),(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1880,Z2475⟩,⟨⟨(R u70 Z664 70),Z3703,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1420,Z4108,Z1420,Z1420⟩,Z2048,Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3897,Z894,Z894⟩,Z1618,Z2255⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,Z2387⟩,⟨⟨Z557,Z3522,Z557,Z557⟩,⟨Z1286,Z4041,Z1286,Z1286⟩,(R u6 Z1915 6),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z700 7),Z3754,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1462,Z4126,Z1462,Z1462⟩,Z2124,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3158,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3915,Z937,Z937⟩,Z1635,Z2271⟩,⟨⟨Z442,Z3352,Z442,Z442⟩,⟨Z1105,Z3988,Z1105,Z1105⟩,Z1797,Z2418⟩,⟨⟨Z577,Z3579,Z577,Z577⟩,⟨(R u27 Z1327 27),Z4060,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1951 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z739,Z3792,Z739,Z739⟩,⟨(R Z1502 u32 32),Z4145,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2167 u105 105) u122 122),Z2788⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z3933,Z989,Z989⟩,(R u65 Z1673 65),Z2340⟩,⟨⟨Z473,Z3412,Z473,Z473⟩,⟨(R u71 Z1148 71),Z4004,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1829,(R Z2456 u64 64)⟩,⟨⟨(R Z627 u69 69),Z3642,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1383 27),(R Z4091 u32 32),(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1997 71),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z790,Z3833,Z790,Z790⟩,⟨Z1525,Z4167,Z1525,Z1525⟩,(R u123 Z2206 123),(R Z2829 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2837 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z802 1),Z3841,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1531,(R Z2218 u105 105)⟩,⟨⟨(R u7 Z296 7),(R u123 Z3243 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1000 u116 116),Z3938,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1698,Z2346⟩,⟨⟨Z481,Z3425,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4011,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1838,Z2462⟩,⟨⟨(R u6 Z635 6),Z3653,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1391,(R Z4096 u32 32),Z1391,Z1391⟩,(R u71 Z2004 71),(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2899 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3878,Z872,Z872⟩,Z1570,Z2238⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3302,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,Z1731,Z2369⟩,⟨⟨Z531,Z3488,Z531,Z531⟩,⟨(R u57 Z1225 57),Z4029,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1889,Z2484⟩,⟨⟨(R u70 Z674 70),Z3713,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1425 u91 91),(R Z4114 u45 45),(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u57 Z2067 57),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 (R u121 Z3028 121) 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3902,Z902,Z902⟩,Z1623,Z2260⟩,⟨⟨(R u65 Z399 65),Z3324,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z3975,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,Z2399⟩,⟨⟨Z565,Z3563,Z565,Z565⟩,⟨(R Z1295 u58 58),Z4047,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1924 6),(R u52 Z2545 52)⟩,⟨⟨(R u71 Z714 71),Z3762,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1478 u125 125),(R Z4132 u45 45),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2140 u58 58),Z2770⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3183 u58 58) u61 61),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3920,Z951,Z951⟩,Z1640,Z2304⟩,⟨⟨Z453,Z3376,Z453,Z453⟩,⟨(R u7 Z1122 7),Z3993,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1802 52),Z2424⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3596,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R u27 Z1336 27),Z4079,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1968 7),(R u52 Z2597 52)⟩,⟨⟨Z768,Z3805,Z768,Z768⟩,⟨Z1511,Z4151,Z1511,Z1511⟩,Z2181,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2841 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3860,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),Z2226⟩,⟨⟨(R u71 Z302 71),(R u123 Z3256 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3943,Z1004,Z1004⟩,Z1707,Z2356⟩,⟨⟨Z496,Z3434,Z496,Z496⟩,⟨Z1191,Z4015,Z1191,Z1191⟩,(R Z1848 u116 116),Z2467⟩,⟨⟨(R u6 Z644 6),Z3663,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1413,(R Z4101 u32 32),Z1413,Z1413⟩,Z2022,(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 (R Z2906 u116 116) 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3882,Z878,Z878⟩,(R Z1582 u91 91),Z2242⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3306,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,(R Z3961 u45 45),Z1048,Z1048⟩,Z1742,Z2376⟩,⟨⟨Z539,Z3500,Z539,Z539⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4034,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1900 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z682,Z3719,Z682,Z682⟩,⟨Z1433,Z4118,Z1433,Z1433⟩,(R u57 Z2080 57),Z2730⟩⟩,⟨⟨⟨Z163,(R u123 (R Z3050 u91 91) 123),Z163,Z163⟩,⟨(R u27 Z909 27),Z3906,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1627,Z2264⟩,⟨⟨Z424,Z3331,Z424,Z424⟩,⟨(R u70 Z1093 70),Z3979,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1778,Z2410⟩,⟨⟨Z569,Z3569,Z569,Z569⟩,⟨(R (R Z1317 u89 89) u122 122),Z4052,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),(R u52 Z2553 52)⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1486,(R Z4137 u45 45),Z1486,Z1486⟩,Z2154,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3205 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3924,Z972,Z972⟩,(R u1 Z1650 1),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z460,Z3384,Z460,Z460⟩,⟨(R u7 Z1129 7),(R Z3997 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u52 Z1807 52),Z2432⟩,⟨⟨Z612,Z3606,Z612,Z612⟩,⟨(R (R u27 Z1346 27) u59 59),Z4083,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1976 7),Z2606⟩,⟨⟨Z777,Z3816,Z777,Z777⟩,⟨Z1516,Z4156,Z1516,Z1516⟩,(R Z2191 u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3864,Z845,Z845⟩,Z1550,Z2230⟩,⟨⟨(R u71 Z310 71),(R u120 Z3292 120),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3947,Z1022,Z1022⟩,Z1718,Z2360⟩,⟨⟨Z513,Z3445,Z513,Z513⟩,⟨(R u120 Z1198 120),Z4020,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1852,Z2471⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,Z2042,Z2700⟩⟩,⟨⟨⟨Z88,(R u120 (R Z2910 u116 116) 120),Z88,Z88⟩,⟨Z886,Z3886,Z886,Z886⟩,Z1614,Z2252⟩,⟨⟨(R u1 Z373 1),(R u120 Z3310 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z3965,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1748,Z2380⟩,⟨⟨Z552,Z3517,Z552,Z552⟩,⟨Z1280,Z4038,Z1280,Z1280⟩,Z1905,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z694 7),Z3742,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1453 u61 61),(R Z4123 u45 45),(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2119,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z189,(R u123 Z3085 123),Z189,Z189⟩,⟨Z925,Z3912,Z925,Z925⟩,Z1631,Z2268⟩,⟨⟨Z434,Z3339,Z434,Z434⟩,⟨(R u70 Z1100 70),Z3983,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,Z2414⟩,⟨⟨Z574,Z3575,Z574,Z574⟩,⟨(R Z1321 u122 122),Z4056,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1491,Z4141,Z1491,Z1491⟩,(R (R Z2164 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3210 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z3928,Z982,Z982⟩,(R u1 Z1658 1),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z469,Z3390,Z469,Z469⟩,⟨(R u71 Z1142 71),Z4001,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1821,Z2436⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,⟨(R u27 Z1377 27),Z4088,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u71 Z1991 71),(R u123 Z2638 123)⟩,⟨⟨Z786,Z3824,Z786,Z786⟩,⟨Z1520,Z4161,Z1520,Z1520⟩,(R Z2196 u59 59),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2889 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3874,Z860,Z860⟩,Z1562,Z2234⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u120 Z3298 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,(R Z3953 u32 32),Z1032,Z1032⟩,Z1724,Z2365⟩,⟨⟨(R Z526 u91 91),Z3472,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u120 Z1207 120),Z4024,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1881,Z2476⟩,⟨⟨(R u70 Z667 70),Z3706,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1421,Z4110,Z1421,Z1421⟩,(R u120 Z2049 120),Z2710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3898,Z896,Z896⟩,Z1619,Z2256⟩,⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),Z3969,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2388⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨(R Z1291 u58 58),Z4042,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1918 6),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z701 7),Z3756,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1468,Z4127,Z1468,Z1468⟩,Z2130,Z2753⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3178,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z945 u91 91),Z3916,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1636,Z2272⟩,⟨⟨Z443,Z3353,Z443,Z443⟩,⟨Z1110,(R Z3989 u32 32),Z1110,Z1110⟩,Z1798,Z2419⟩,⟨⟨Z578,Z3586,Z578,Z578⟩,⟨(R u27 Z1328 27),Z4061,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z1952,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z746,Z3793,Z746,Z746⟩,⟨(R Z1505 u32 32),Z4146,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z991,Z3934,Z991,Z991⟩,(R u65 Z1679 65),Z2341⟩,⟨⟨Z474,Z3413,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4005,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1830,Z2457⟩,⟨⟨(R Z628 u69 69),Z3644,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1384 27),(R Z4092 u32 32),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1999 71),(R u52 Z2649 52)⟩,⟨⟨Z791,Z3835,Z791,Z791⟩,Z1526,(R u123 Z2213 123),(R u120 Z2833 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
