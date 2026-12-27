import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2477964 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 70926621139033) (lf 548869) (lf 548869)) (node (lf 8486285992611741450374) (lf 139649252048936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298010295745849426076) (lf 1826911)) (node (node (lf 1543675923) (lf 2105473) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 126459138850916) (lf 4228259887) (lf 4228259887)) (lf 5033730115) (lf 4280113054993776934948)) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 58829979623499) (lf 128108608430249)) (node (node (lf 10805813401) (lf 15704342535) (lf 10805813401) (lf 10805813401)) (lf 136902151184537) (lf 5839151171) (lf 7449927727))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 117659958689846) (lf 128104447402121) (lf 128104447402121)) (lf 69823216672815) (lf 17114587295)) (node (node (lf 10268876947) (lf 17249067201) (lf 10268876947) (lf 10268876947)) (lf 1450033) (lf 125907840344261) (lf 1892455)) (node (node (lf 981886983952629915) (lf 12080021509) (lf 981886983952629915) (lf 981886983952629915)) (lf 100617327796375) (lf 1053962173398221003) (lf 131407546245323)) (node (node (lf 15235080355) (lf 12482723857) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 4353854988144777674774) (lf 1144045712696983726))) (node (node (node (lf 630801) (lf 4722929499901061333084) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 138550948364346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866527) (lf 14832771233)) (node (node (lf 100615582834835) (lf 3260685) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 14832378013) (lf 15704342533) (lf 14832378013) (lf 14832378013)) (lf 66524279136297) (lf 15906480325) (lf 8389501035)) (node (node (lf 125906229436579) (lf 16643981329) (lf 125906229436579) (lf 125906229436579)) (lf 33539064504349) (lf 52233044189211) (lf 958563))) (node (node (node (lf 1302663) (lf 69826438225983) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 136352864600136) (lf 3288703013) (lf 3288703013)) (lf 141300197744829) (lf 7181459523)) (node (node (lf 3246879172297385738248) (lf 3162411) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 2213861519564692815892) (lf 3837319128084159954952) (lf 57731273269289)) (node (node (lf 10671579287) (lf 12214255623) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 14966972619) (lf 139104127639725)) (node (node (lf 56628003266595) (lf 128653061865496) (lf 56628003266595) (lf 56628003266595)) (lf 103916399665325) (lf 1810651) (lf 8121131061)))) (node (node (node (node (lf 1597575) (lf 70926621122617) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 109963242962996) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 69825364451359)) (node (node (lf 10403094675) (lf 8658083961) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 13624729795) (lf 128108474425509)) (node (node (lf 10404368998033204142098) (lf 3342687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638441930791) (lf 113813212455107) (lf 136904835670185)) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (lf 9150449853405433594008) (lf 14832672917) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 140754200363192) (lf 1122439) (lf 1122439)) (node (lf 128104447385737) (lf 128655075131446) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405487) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 17249018049) (lf 99516339658901) (lf 99516339658901)) (lf 91880723694654925561987088) (lf 1630279) (lf 4353927054535982596134)) (node (node (lf 4093878299) (lf 12482723845) (lf 4093878299) (lf 4093878299)) (lf 828762948696850582) (lf 5436448837) (lf 130307900137643)) (node (node (lf 1351717) (lf 13422362641) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 14899929238) (lf 7449976937))) (node (node (node (lf 1679505) (lf 4612235521360850026556) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 119859653066816) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588751548590) (lf 140752388325536)) (node (node (lf 118209782161559) (lf 3244303) (lf 118209782161559) (lf 118209782161559)) (lf 12550840499) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 16912449541) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023605) (lf 5436465223) (lf 59930565189677)) (node (node (lf 125906229502117) (lf 17046683665) (lf 125906229502117) (lf 125906229502117)) (lf 35738221977645) (lf 121510733373595) (lf 974947))) (node (node (node (lf 1695903) (lf 4722938507099913306174) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 106115557171361) (lf 15369789635)) (node (node (lf 84122774184073) (lf 3211569) (lf 84122774184073) (lf 84122774184073)) (lf 4279914870218672078868) (lf 128107132035271) (lf 66527500738633)) (node (node (lf 14966579351) (lf 12885426183) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 16040845519) (lf 1135037413930598572)) (node (node (lf 88859811084653856798556166) (lf 98967321215016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021021) (lf 14832853197) (lf 8523817079)))) (node (node (node (node (lf 873787397950718084) (lf 4722911483303528562776) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3837174991453258285064) (lf 126455917625396) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356211743) (lf 14967070935)) (node (node (lf 12013756563) (lf 70926889590849) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (lf 55530505183301) (lf 130307766132901)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 4353710855362368028694) (lf 129206375243971) (lf 1117020816129196200)) (node (node (lf 3422871587) (lf 10200743953) (lf 3422871587) (lf 3422871587)) (lf 1531963) (lf 1605780) (lf 140203773485287))) (node (node (node (lf 1122313) (lf 8389615675) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 105565599039546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691372703) (lf 9371950412022486253726)) (node (node (lf 6641530511650192507012) (lf 3195139) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 56630687899719) (lf 131407277777123)) (node (node (lf 6241361941) (lf 13422862408) (lf 6241361941) (lf 6241361941)) (lf 35737953558581) (lf 14027432139) (lf 129207851638955)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 855787295844221082) (lf 66526426882121) (lf 576521232691560528))) (node (node (node (lf 918828892453732484) (lf 141304224522429) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 136352327729216) (lf 129204361715875) (lf 129204361715875)) (lf 9371806279240076607646) (lf 1859683)) (node (node (lf 118209782210711) (lf 3162391) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 8486466157489704943750) (lf 66527500755045)) (node (node (lf 2080595991) (lf 1105937) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 6375989323) (lf 7315693613)) (node (node (lf 8412526040113556504708) (lf 100065759117336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311901) (lf 122060556427418) (lf 811091))) (node (node (node (lf 270353) (lf 141304358887615) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 141300197695649) (lf 15504007331)) (node (node (lf 101715631349909) (lf 3277117) (lf 101715631349909) (lf 101715631349909)) (lf 103915996995733) (lf 128106595131529) (lf 8121032745)) (node (node (lf 35736342749209) (lf 14362001415) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 5436448841) (lf 1135037413527748780)) (node (node (lf 100617059377319) (lf 109962437656616) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472877) (lf 139103053766813) (lf 8523800679)))) (node (node (node (node (lf 1122437) (lf 4722911483302723125304) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 139650057355316) (lf 101716168335525) (lf 101716168335525)) (lf 34638576148511) (lf 14967038159)) (node (node (lf 29139004465171) (lf 17249067261) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 138555109113976) (lf 12819226791) (lf 12819226791)) (lf 13758931139) (lf 1062977070778040484)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 101717107957911) (lf 129207314800843) (lf 4501501009324950700106)) (node (node (lf 12013838499) (lf 12080021521) (lf 12013838499) (lf 12013838499)) (lf 4501284809600976371738) (lf 52232775721031) (lf 140203773485231))) (node (node (node (lf 7379382255801213173892) (lf 8255266907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 17248805073)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 118210990497987) (lf 131407277777063)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 35737953558569) (lf 14027432133) (lf 1062978719843958954)) (node (node (lf 99517145063587) (lf 15435874321) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 1549304248486395928) (lf 576521232422928432))) (node (node (node (lf 9961593105864873607174) (lf 140754468700348) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 119860189937736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4722659250934043246624) (lf 6778806307)) (node (node (lf 7896026205551489900678) (lf 3227941) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 6863008549520194945170) (lf 48933703852101) (lf 7047274569)) (node (node (lf 10805829787) (lf 11274616839) (lf 10805829787) (lf 10805829787)) (lf 94300641405253634983526424) (lf 14027448519) (lf 139104127639781)) (node (node (lf 56627600613411) (lf 117657945423896) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187765) (lf 1810525) (lf 1859763))) (node (node (node (lf 1319057) (lf 140754603065534) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 9445602264933595480224) (lf 1876069)) (node (node (lf 828750302635278484) (lf 3195211) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973625493) (lf 1044945627757707400) (lf 128108608659657)) (node (node (lf 106113677910169) (lf 15301640199) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280873) (lf 14027448521) (lf 7449960527)) (node (node (lf 127005338427555) (lf 126455112319016) (lf 127005338427555) (lf 127005338427555)) (lf 7084401006900703232156) (lf 16980353229) (lf 7986798647))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70926621139001) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322021408760414342) (lf 100067638165556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9298023808193998979228) (lf 69825364451415)) (node (node (lf 1812127763) (lf 70927023841401) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 128658162139236) (lf 4228243499) (lf 4228243499)) (lf 13356277955) (lf 4280131071041755185188)) (node (node (lf 50031738724379) (lf 3227993) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 58829979639883) (lf 136904835899593)) (node (node (lf 12953329821) (lf 15704580202) (lf 12953329821) (lf 12953329821)) (lf 136901614182553) (lf 5839151123) (lf 8523735119))) (node (node (node (lf 188423) (lf 17181909176) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 119858981978166) (lf 128104984289445) (lf 128104984289445)) (lf 69823216672799) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 17249050873) (lf 99516339626131) (lf 99516339626131)) (lf 4362477615) (lf 15369576645) (lf 61029808365607)) (node (node (lf 981886983818403986) (lf 12080685108) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642742935) (lf 1679437) (lf 131407546245291)) (node (node (lf 12013887651) (lf 12483436602) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 4353854987594686316566) (lf 1076488969238724782))) (node (node (node (lf 9887797121271134814212) (lf 4722929499901061333052) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 139650460008506) (lf 96218878664867) (lf 96218878664867)) (lf 140200551833775) (lf 17248788641)) (node (node (lf 118207768879251) (lf 3326221) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 118211393151171) (lf 1071984270166999238)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 66524279136281) (lf 15906611405) (lf 7315742797)) (node (node (lf 99517413531813) (lf 16644186232) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860085) (lf 52232909840411) (lf 958547))) (node (node (node (lf 1433735) (lf 4722938507100450308190) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 138551887888456) (lf 4094042157) (lf 4094042157)) (lf 106115691389089) (lf 7181459491)) (node (node (lf 3246879176145877778440) (lf 3195179) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 4279914871868140961828) (lf 114912455614661) (lf 8121032805)) (node (node (lf 12819095707) (lf 12214919222) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 16040714443) (lf 139104127590605)) (node (node (lf 56628540137507) (lf 136349643374616) (lf 56628540137507) (lf 56628540137507)) (lf 103916399665309) (lf 14832853197) (lf 8389566565)))) (node (node (node (node (lf 1335443) (lf 66528306077753) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 117659824472116) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 69825364418639)) (node (node (lf 12013707411) (lf 70927023808577) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (lf 15235342531) (lf 130307497681093)) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (lf 4353710855362368127014) (lf 120410416455883) (lf 1117020816129425608)) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (lf 9150418326558640242840) (lf 1802436) (lf 69826438291535))) (node (node (node (lf 1237127) (lf 8523849851) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 136351656640566) (lf 128105521225897) (lf 128105521225897)) (lf 106115691405471) (lf 140202699612319)) (node (node (lf 10537345173) (lf 1157564759124410560) (lf 10537345173) (lf 10537345173)) (lf 97318524526761) (lf 47833655337027) (lf 4353900032388126785574)) (node (node (lf 6241361947) (lf 12483338298) (lf 6241361947) (lf 6241361947)) (lf 855785096552431766) (lf 6241787981) (lf 131407411962059)) (node (node (lf 55528894275619) (lf 13422960712) (lf 55528894275619) (lf 55528894275619)) (lf 102816351084699) (lf 14430027926) (lf 8657952877))) (node (node (node (lf 1417373) (lf 4722929496601989447740) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 125357211287616) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548574) (lf 1153043565163184288)) (node (node (lf 100615985488019) (lf 3260687) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 7896134315035445444742) (lf 1071983720075411622)) (node (node (lf 1302559) (lf 16912523388) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 6376005711) (lf 68726792478797)) (node (node (lf 6641602578041397330052) (lf 17046839422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221977629) (lf 122610245001371) (lf 974899))) (node (node (node (lf 1695919) (lf 4722938504900890050622) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 126458199326806) (lf 11611234469) (lf 11611234469)) (lf 141300197728441) (lf 15369789603)) (node (node (lf 101715094462613) (lf 3309873) (lf 101715094462613) (lf 101715094462613)) (lf 4279914871868140847124) (lf 114912455614601) (lf 66527500738601)) (node (node (lf 14966841503) (lf 12886007872) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 8781650092566125297862) (lf 1067481769849749676)) (node (node (lf 96218610196643) (lf 100066832859176) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 16980353243) (lf 8121147495)))) (node (node (node (node (lf 1089541) (lf 4722911483303528562744) (lf 1089541) (lf 1089541)) (node (lf 3837174995301750325256) (lf 128654940913716) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823350956087) (lf 14967070927)) (node (node (lf 801725406134829203) (lf 8658067521) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11745452199) (lf 136355146301546) (lf 11745452199) (lf 11745452199)) (lf 112713432342723) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 4353710854812276670486) (lf 129207314784459) (lf 1117020815994978472)) (node (node (lf 6644097059) (lf 10201735192) (lf 6644097059) (lf 6644097059)) (lf 4501284810151336230954) (lf 14765555860) (lf 131407411994831))) (node (node (node (lf 40134926082057) (lf 8523833451) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117047) (lf 14967087313)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 797232803100295312) (lf 56630687883331) (lf 128108608643271)) (node (node (lf 6241624093) (lf 14362386518) (lf 6241624093) (lf 6241624093)) (lf 31339772813353) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 855787295844155546) (lf 48934106505241) (lf 576521232691560496))) (node (node (node (lf 253969) (lf 139104127525053) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 138551351017536) (lf 129205167055019) (lf 129205167055019)) (lf 1581121) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 3277083) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 1646665) (lf 57731273498697)) (node (node (lf 6375596055) (lf 1187975) (lf 6375596055) (lf 6375596055)) (lf 66524816023593) (lf 6375989319) (lf 8389501005)) (node (node (lf 8412526040113757855876) (lf 102264782405656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570810925) (lf 999920078253801626) (lf 811059))) (node (node (node (lf 401425) (lf 141304358756543) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 7121298999747529801888) (lf 15772442819)) (node (node (lf 101715631349897) (lf 3277119) (lf 101715631349897) (lf 101715631349897)) (lf 99517816152213) (lf 128107132035209) (lf 7047028777)) (node (node (lf 35736342732825) (lf 14362402902) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703129) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472861) (lf 1810637) (lf 8523800663)))) (node (node (node (node (lf 1220741) (lf 4722911482203211497528) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 102266795671606) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705591) (lf 17114587351)) (node (node (lf 29139004497941) (lf 141304359002305) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 139654620758136) (lf 16040452263) (lf 16040452263)) (lf 125907840311491) (lf 1044961022799544484)) (node (node (lf 120409073868947) (lf 10201636888) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091735) (lf 129207314768067) (lf 4501501009324950700074)) (node (node (lf 15235063971) (lf 12080783412) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 4353854988144777773126) (lf 140203773452495))) (node (node (node (lf 7379454313395251101828) (lf 8255266875) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 126456320278586) (lf 58827831877675) (lf 58827831877675)) (lf 105015911309471) (lf 14966988961)) (node (node (lf 47832447049751) (lf 3178765) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 14832345243) (lf 15301910628) (lf 14832345243) (lf 14832345243)) (lf 35737953558553) (lf 14832771277) (lf 1071985919098699946)) (node (node (lf 125905424130211) (lf 15436226662) (lf 125905424130211) (lf 125905424130211)) (lf 35738222026805) (lf 1794139) (lf 576520132911300656))) (node (node (node (lf 1302673) (lf 139104060407996) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 125357748158536) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4722659249834531618848) (lf 7181492323)) (node (node (lf 7896026205551422750854) (lf 3162407) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 3246987285079943315464) (lf 7047274537)) (node (node (lf 10805829783) (lf 11275395112) (lf 10805829783) (lf 10805829783)) (lf 94300641436780481776779288) (lf 14966989007) (lf 130307900350669)) (node (node (lf 30239724216359) (lf 119856968712216) (lf 30239724216359) (lf 30239724216359)) (lf 106115557187757) (lf 68725718605901) (lf 1851570))) (node (node (node (lf 1450129) (lf 140754602934462) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 136354072559706) (lf 15906349229) (lf 15906349229)) (lf 9445602264933327044768) (lf 4280131071041755430980)) (node (node (lf 828746454143238280) (lf 3293515) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915996881045) (lf 1044949476249747592) (lf 128108608659625)) (node (node (lf 10805829785) (lf 15301927012) (lf 10805829785) (lf 10805829785)) (lf 136901614280857) (lf 14027432137) (lf 7449960495)) (node (node (lf 127005875298467) (lf 128654135607336) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401697964) (lf 16980353181) (lf 7986667575))))) (node (node (node (node (node (lf 1204359) (lf 70926621122665) (lf 1204359) (lf 1204359)) (node (lf 8486322024707362447494) (lf 102266661453876) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1564735) (lf 52232909938719)) (node (node (lf 3025491222364862709779) (lf 8658083965) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (lf 13624713411) (lf 130307766132963)) (node (node (lf 50031738740763) (lf 3277149) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 58829979607107) (lf 136904835899561)) (node (node (lf 12953329817) (lf 16643981319) (lf 12953329817) (lf 12953329817)) (lf 7084382990303170461848) (lf 6107586627) (lf 8523735087))) (node (node (node (lf 319495) (lf 16712007864) (lf 319495) (lf 319495)) (node (lf 101716168319113) (lf 125356540198966) (lf 101716168319113) (lf 101716168319113)) (lf 96111964126363120197550110) (lf 140202699612375)) (node (node (lf 10537312403) (lf 141304224751809) (lf 10537312403) (lf 10537312403)) (lf 4362477613) (lf 15369609413) (lf 56631493189671)) (node (node (lf 981886983952621714) (lf 12214255621) (lf 981886983952621714) (lf 981886983952621714)) (lf 855785096552530086) (lf 5167996997) (lf 130307900334283)) (node (node (lf 15235113123) (lf 12885426193) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 122609976533143) (lf 1144045712696787118))) (node (node (node (lf 1286289) (lf 4722929499901061201980) (lf 1286289) (lf 1286289)) (node (lf 102816082665643) (lf 109964048269376) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833759) (lf 140752388325584)) (node (node (lf 100615985504407) (lf 3162383) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 127007486173379) (lf 1071984270166999206)) (node (node (lf 14832345237) (lf 16643981317) (lf 14832345237) (lf 14832345237)) (lf 35737953542185) (lf 8707854109071898132676) (lf 7315742765)) (node (node (lf 125905692598437) (lf 16912449553) (lf 125905692598437) (lf 125905692598437)) (lf 68723570860077) (lf 122610379350219) (lf 958515))) (node (node (node (lf 1695879) (lf 4722938507100450308158) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 139651399532616) (lf 7315267629) (lf 7315267629)) (lf 141300197744825) (lf 15504023779)) (node (node (lf 3246879176145877762056) (lf 3309867) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 4279914871868140961812) (lf 128106595147973) (lf 7047258185)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 14966972615) (lf 139104127590573)) (node (node (lf 56628540203047) (lf 138548666662936) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021045) (lf 16980353243) (lf 8389566517)))) (node (node (node (node (lf 1597587) (lf 66528305946681) (lf 1597587) (lf 1597587)) (node (lf 3837174995301750325284) (lf 119858847760436) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823350956091) (lf 69825364418591)) (node (node (lf 10403111059) (lf 8658083905) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (lf 1017924579749298371) (lf 125909316706469)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 4353710855362368126998) (lf 129206509478091) (lf 1117020816129425576)) (node (node (lf 3422855203) (lf 17046683655) (lf 3422855203) (lf 3422855203)) (lf 9150449853405433495704) (lf 14765555860) (lf 69826438291503))) (node (node (node (lf 1368199) (lf 8389615723) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 138550679928886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117051) (lf 140202699579599)) (node (node (lf 12147957909) (lf 3162371) (lf 12147957909) (lf 12147957909)) (lf 106114751783085) (lf 56629748359235) (lf 4353927054535982366758)) (node (node (lf 6241394717) (lf 12885426181) (lf 6241394717) (lf 6241394717)) (lf 855784546461073558) (lf 6241755205) (lf 131407411962027)) (node (node (lf 29140078370853) (lf 14362001425) (lf 29140078370853) (lf 29140078370853)) (lf 7010609527555859234970) (lf 122060220711062) (lf 7449976881))) (node (node (node (lf 1679517) (lf 141304224653533) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 126456722931776) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751483038) (lf 140752388227232)) (node (node (lf 118208171532435) (lf 3293455) (lf 118208171532435) (lf 118208171532435)) (lf 12148170899) (lf 8486430125394151096454) (lf 1908841)) (node (node (lf 2214846487) (lf 17046683653) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 7449747535) (lf 68726792478765)) (node (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723839311925) (lf 122060556427466) (lf 1007715))) (node (node (node (lf 927837191354318982) (lf 4686022498755334094910) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 128657222615126) (lf 12684992683) (lf 12684992683)) (lf 141300197728433) (lf 15772475619)) (node (node (lf 101715631349911) (lf 3326257) (lf 101715631349911) (lf 101715631349911)) (lf 101716973740197) (lf 128106595147913) (lf 57731139051561)) (node (node (lf 8191210140627843104918) (lf 13422362631) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 1712209) (lf 1135037413930401964)) (node (node (lf 100616656707747) (lf 102265856147496) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138589) (lf 14832853149) (lf 8121147479)))) (node (node (node (node (lf 172037) (lf 4722911483303528431672) (lf 172037) (lf 172037)) (node (lf 3837174995301750308872) (lf 136351522422836) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 69823350956079) (lf 17114587355)) (node (node (lf 1220629) (lf 8658034753) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 138554169589866) (lf 12819226795) (lf 12819226795)) (lf 13490495683) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 1105925) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091763) (lf 120410416439491) (lf 1925227)) (node (node (lf 11208532131) (lf 11274616849) (lf 11208532131) (lf 11208532131)) (lf 4501284810151336230938) (lf 14765555860) (lf 131407411994799))) (node (node (node (lf 110512261243017) (lf 8523833435) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 117660227125306) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117039) (lf 17248805085)) (node (node (lf 47830836387863) (lf 3227907) (lf 47830836387863) (lf 47830836387863)) (lf 864788446912544912) (lf 56630687948871) (lf 128108608643239)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 31339772813337) (lf 14832738507) (lf 1071986469458690218)) (node (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 846779546229620890) (lf 66526426882073) (lf 495455339618631728))) (node (node (node (lf 385041) (lf 140754468831452) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 139650862661696) (lf 129205167022243) (lf 129205167022243)) (lf 4722659250934311747632) (lf 7181475939)) (node (node (lf 7895918115861830975622) (lf 3277089) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 44535120453701) (lf 57731273498665)) (node (node (lf 6375858207) (lf 10200743943) (lf 6375858207) (lf 6375858207)) (lf 66524816023577) (lf 7449862223) (lf 8389500973)) (node (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 120960977551514) (lf 679987))) (node (node (node (lf 663569) (lf 140203773386943) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 125358956118106) (lf 15906250925) (lf 15906250925)) (lf 9445602264933595545776) (lf 15772442787)) (node (node (lf 6789122479188201341064) (lf 3350935) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 1044949476249747652) (lf 66527500509225)) (node (node (lf 10625473221738958618640) (lf 14630469639) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 136902151184565) (lf 114912858317001) (lf 7449960551)) (node (node (lf 127005875314855) (lf 119858042454056) (lf 127005875314855) (lf 127005875314855)) (lf 139100905971885) (lf 2072797) (lf 8523800631)))) (node (node (node (node (lf 1351813) (lf 141303956185273) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 105565330604086) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705583) (lf 14967038111)) (node (node (lf 86321931657363) (lf 17249067257) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (lf 15369543875) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 11274616837) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107859607) (lf 981897982156300482) (lf 4501492001575335968810)) (node (node (lf 11476983971) (lf 12214255633) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 4353854988144777773078) (lf 140203773452463))) (node (node (node (lf 237585) (lf 8255135803) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 128655343566906) (lf 58827831861283) (lf 58827831861283)) (lf 140200551866551) (lf 17248805025)) (node (node (lf 84022336846697872777953286) (lf 3195149) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 118211393167559) (lf 131407143526567)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 66524816023607) (lf 15906513101) (lf 1941613)) (node (node (lf 99517413499043) (lf 15704342545) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311931) (lf 52233044189267) (lf 974965))) (node (node (node (lf 1433745) (lf 1153060608667254972) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (lf 106115691421881) (lf 6913024067)) (node (node (lf 1253401) (lf 3227943) (lf 1253401) (lf 1253401)) (lf 31339638579237) (lf 3837319124235667931144) (lf 66527500755017)) (node (node (lf 12819112095) (lf 12080021511) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 16040730831) (lf 130307900350637)) (node (node (lf 56628003282983) (lf 125354526933016) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187741) (lf 68725718605853) (lf 8389599349))) (node (node (node (lf 1712273) (lf 1153061708313116862) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 138553095848026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9445602263833815416992) (lf 4280131071041755430948)) (node (node (lf 828750302635278472) (lf 3342667) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163571364) (lf 1044949476249731208) (lf 136904835915977)) (node (node (lf 12953329823) (lf 15435874311) (lf 12953329823) (lf 12953329823)) (lf 106115288604825) (lf 941365585509941392) (lf 8523735143)) (node (node (lf 127005875364007) (lf 136350717116456) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697948) (lf 16980353229) (lf 2039929))))) (node (node (node (node (node (lf 1335431) (lf 70926621122649) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 105565196386356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356244535) (lf 69825364451407)) (node (node (lf 10134659219) (lf 70927023841345) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 15235326147) (lf 128108474425541)) (node (node (lf 50031738707987) (lf 3318163) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 12175256455500821782594) (lf 128108474212521)) (node (node (lf 7084274890716363292816) (lf 16644104312) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433594024) (lf 6107586579) (lf 69826438324327))) (node (node (node (lf 581639) (lf 140754200363192) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 126456051843126) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405495) (lf 122610245099679)) (node (node (lf 12147925139) (lf 17249050817) (lf 12147925139) (lf 12147925139)) (lf 4362477609) (lf 8412634141899923931268) (lf 4353927054535982596166)) (node (node (lf 1286173) (lf 12214902838) (lf 1286173) (lf 1286173)) (lf 855785096552530070) (lf 6241755211) (lf 130307900334251)) (node (node (lf 8338730055520019054755) (lf 12886089792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 14899929286) (lf 1144045712428351662))) (node (node (node (lf 1417361) (lf 4722929499900524331068) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 117660629778496) (lf 129204361732267) (lf 129204361732267)) (lf 7084410014100092207262) (lf 122060556337312)) (node (node (lf 118208171548823) (lf 3211535) (lf 118208171548823) (lf 118208171548823)) (lf 12282405043) (lf 127008023044291) (lf 1044962122311188646)) (node (node (lf 14832607389) (lf 16644087928) (lf 14832607389) (lf 14832607389)) (lf 35737953542169) (lf 1695823) (lf 68726792478821)) (node (node (lf 125906229469349) (lf 16912621692) (lf 125906229469349) (lf 125906229469349)) (lf 68723570860061) (lf 122610379350171) (lf 1007735))) (node (node (node (lf 1433759) (lf 4722938507100450177086) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 119861129461846) (lf 4094009381) (lf 4094009381)) (lf 141300197744801) (lf 15772459235)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (lf 4279896855820162596884) (lf 110514274869385) (lf 7047258153)) (node (node (lf 12819095703) (lf 12483354682) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 16040714439) (lf 1135037413930598604)) (node (node (lf 88858040197222780681601030) (lf 139648178307096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139100906021037) (lf 14832853149) (lf 7852564533)))) (node (node (node (node (lf 1597603) (lf 70926621024313) (lf 1597603) (lf 1597603)) (node (lf 3837138962656239321096) (lf 125356405981236) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 35738356211759) (lf 12913148743045081579550)) (node (node (lf 12013723795) (lf 8658067577) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 138553901154406) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 4353683833214512447510) (lf 120410282221763) (lf 1049465172316979368)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 9150449853405299277976) (lf 1802388) (lf 110621361574202983892762670))) (node (node (node (lf 1630343) (lf 8389615707) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 139650191573046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691372719) (lf 140202699579551)) (node (node (lf 12147990677) (lf 3187075) (lf 12147990677) (lf 12147990677)) (lf 106114751783081) (lf 56630151028807) (lf 4353927053985891008550)) (node (node (lf 4093878293) (lf 12885991488) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 7315628109) (lf 131407411765419)) (node (node (lf 55528894308389) (lf 14362484822) (lf 55528894308389) (lf 55528894308389)) (lf 855787295844221098) (lf 122060220711062) (lf 8657952817))) (node (node (node (lf 1679533) (lf 141304224653501) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 128655746220096) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588483047582) (lf 140752254009504)) (node (node (lf 118209782145171) (lf 3326223) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 8486466157489772093574) (lf 7047274597)) (node (node (lf 4228128799) (lf 17046741118) (lf 4228128799) (lf 4228128799)) (lf 66524279119897) (lf 5302214727) (lf 8389501029)) (node (node (lf 8412526037914533249156) (lf 98966247473176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723839311917) (lf 999920078253801626) (lf 1007699))) (node (node (node (lf 139273) (lf 141304358887647) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 136353804124246) (lf 15906218155) (lf 15906218155)) (lf 141300197728417) (lf 15504007363)) (node (node (lf 88520954912905) (lf 3178809) (lf 88520954912905) (lf 88520954912905)) (lf 101716973740181) (lf 128107132035269) (lf 8121032777)) (node (node (lf 1318945) (lf 13422878792) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 5436465225) (lf 9298226494919463764140)) (node (node (lf 127004935774371) (lf 105564391079976) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472885) (lf 139103053766861) (lf 8121147447)))) (node (node (node (node (lf 303109) (lf 4464643554372395663416) (lf 303109) (lf 303109)) (node (lf 97318121824421) (lf 138550545711156) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956063) (lf 14967070879)) (node (node (lf 29138736029715) (lf 141304359002361) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 125907571876035) (lf 1062977070778040516)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 101717107957927) (lf 129206509461699) (lf 61030076604459)) (node (node (lf 11476967587) (lf 11275477032) (lf 11476967587) (lf 11476967587)) (lf 4501275802401721630746) (lf 1761367) (lf 140203773485263))) (node (node (node (lf 6198790635083801870468) (lf 8523833403) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 119859250413626) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200686117023) (lf 14967087265)) (node (node (lf 47832447000599) (lf 3293443) (lf 47832447000599) (lf 47832447000599)) (lf 864788446912512144) (lf 113812943986883) (lf 131407277777095)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 66524279136309) (lf 15906480331) (lf 1071986469458493610)) (node (node (lf 95119098552483) (lf 15302008932) (lf 95119098552483) (lf 95119098552483)) (lf 855786745484361882) (lf 66526426767385) (lf 576521232691363888))) (node (node (node (lf 647185) (lf 140754468831420) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 117661166649416) (lf 837765199746654370) (lf 837765199746654370)) (lf 4722659250934311747616) (lf 6778806339)) (node (node (lf 7896026202252887867526) (lf 3178789) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824083) (lf 48933703852103) (lf 8121032807)) (node (node (lf 3468267126628559306774) (lf 10201653272) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524279021593) (lf 14027448523) (lf 68726792429613)) (node (node (lf 30239321546787) (lf 109961363914776) (lf 30239321546787) (lf 30239321546787)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 4501537042519412064306))) (node (node (node (lf 1187977) (lf 140754603065566) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 126458467762266) (lf 12684992677) (lf 12684992677)) (lf 9445602264933595545760) (lf 8634112179769926238370)) (node (node (lf 720660063086346376) (lf 3162443) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447573) (lf 936859236700815496) (lf 136904835916005)) (node (node (lf 106113677910173) (lf 14630838362) (lf 106113677910173) (lf 106113677910173)) (lf 101716973658265) (lf 14027448525) (lf 8523735147)) (node (node (lf 100617059360931) (lf 125355600674856) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971869) (lf 1810589) (lf 7986798679)))) (node (node (node (node (lf 1613957) (lf 17181909224) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 109963377180726) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705567) (lf 17114587343)) (node (node (lf 99516071190675) (lf 141304358969537) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 13758963909) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642841239) (lf 1053955576194228418) (lf 131407546245347)) (node (node (lf 12013854883) (lf 12215001142) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 4353827965996922093590) (lf 1144045712696983758))) (node (node (node (lf 368657) (lf 2072701) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 136351925076026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866543) (lf 17248788689)) (node (node (lf 87421443301523) (lf 3244301) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 127007486189767) (lf 127008828350631)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 31339772715033) (lf 14832738501) (lf 7315742821)) (node (node (lf 125905692565667) (lf 15704662122) (lf 125905692565667) (lf 125905692565667)) (lf 33539064504365) (lf 52233044189259) (lf 1007733))) (node (node (node (lf 1695889) (lf 2089087) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 128656283091016) (lf 4094009387) (lf 4094009387)) (lf 106115691421857) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3309863) (lf 18143619768341) (lf 18143619768341)) (lf 33538930286629) (lf 3837319128084159971336) (lf 66527500754985)) (node (node (lf 14966595743) (lf 12080701492) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 13893198023) (lf 139104127639757)) (node (node (lf 56628540153895) (lf 126454038577176) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472891) (lf 1567303803656044572) (lf 8121131109))) (node (node (node (lf 1204243) (lf 140203706269886) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 139652607492186) (lf 3288719399) (lf 3288719399)) (lf 1597507) (lf 3984965149814424109092)) (node (node (lf 828750302635262088) (lf 3178833) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163571348) (lf 1663051) (lf 136904835915945)) (node (node (lf 106113677893785) (lf 15436144742) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 6107619411) (lf 7449927759)) (node (node (lf 6715398561535624495238) (lf 138549740404776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808194401632412) (lf 16980353181) (lf 70926621139049))))))
set_option maxRecDepth 524288 in
private def p2477964 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6a65dc7870d4d32e6160830c996f0d8c16382fc996b1f7c3f586d1102132ce202841b08f20f7c4d14cb18f0e1aa2657c357103132b63a388489957101c1864ca98e8e210a562c83b1589329e3ef86550e7e1b8c33d48b1922622c2463c8c700b1329605b830e99470aec1864ca190661e1c2098b3a991f01ec03c8349066e323c4d3409b81360b9264fc7eb102d2b761a482bd07762b7264ec7010d8522ee45d804299371ddc4e54c998772211264bc3c31089325611a81f5133d324e3808357132d2bc620283ae915f22bc5784c918962166a647c99f191b10cc23d4c8b879a22444224c898e822102643c88d081a21a247bc7470cf50ff648888f687f70ff402583fa990b20ac4224c83811e034a640c36518ff07d411a4b7b87e62dea63ec53d0a721a5a63dc365064931e654286e5154613045304c7598ea31de2fc876310a931d65cb8c7098e7060c2fd864898e3215442b85fb16f531be594851c98db21dc43d8437166d31ae37986db14c213045464c6998d227c43738a5a98d31bcc37289f698cf199434d4c6587e6216257fc5f115fd318e219887a98c30df462fc18501f931761f782fe98b712fc3614c598dea315e1a9881898ab02ac2fb859497d716c45f54c538b622ea2628c4970d35313e1588236989b07ac1194c4b83da0ca2624c6dd1021311e41b8866988b1864621c4bd0b5931063f08812987f1b344094c3d83f60ca261dc63d01f930e63f78812986f1fb44094c3589521b2a619c6f5103130c60ea830a985f09dc0284c2d8dd6204a615c41310c930a63788812984f19b43614c2588260c2a479c7f511e5308e1bd882498430dec41148f38826219a212c059084a232c48588f2983f10344334c1d87ea215a60dc7ed0cb61b5c60cc4b10d4d305e33387da982b0d3c5d94c138dae22243f48810982302bc2c74c0f855e11ca606c2c907b20bf2605c6ef103124263f78814919f242445cc0591172233a604c3c30729301e15e8014969f1f945a74c058fb21cd2601c40510cd3006197882297ff120c266478b8fe21e2a5fec36310492fee1f2885a97f31b7c4094bf787de21625fac7e910cd1e2e3c5886297e71df44314bf18c3621ea5f7c3cd08ad2fb6251869697d71fb44084be988662e1a5f3c77d17cb194c3534be389621a0e32986aa8cff19fc3e086829757109c5d54be183ea1b125efc2cf087a0ec25eec7f310cd2f6e153821497b318b45ebc79b10ed2f5626086c297a707d45bc4bd1853201b25e7c4a90d4d2f361ba8822979718044314bc98c2216a25e3c7dd15792f1626085ac978717cc5e0c49f0b152efe160830a977b1c245b94bbb8fde22445da4bb982d6113a5dbc8670aaa21925dac7dd10292ece3f0881497631e0c4314baf87de0d7423b4bad87ca0ec25d5c2cf064d2ea63f68814974f0bec34e4ba58c06219a5d1c36310452e862528050973f0b1c1b18326973b0ef44224b9b8c4614642eb4b998932162a5cbc76500a12e5637f837f10412e4e4408862972322a440f4b8f8efa21925c6c37510412e2e2168ade971318042d44b87858e0d741934b858ee61b125c1c61b0b512e0628d85d696ff17842e84b7d8c0221b25bdc3f100a12de6163835f06512dde452882296eb228c4114015802e00541734b7386f220925b8c4a30bea162a5b7c6c7095213725b6c88910312dae3ef881696d318942d74b6785a60b4400848dd921e2372175c36910410b8617087c505d52d9644d885496c722945b0c36910452d7e25184fc96bb1bdc40f4b5b8eb2215a5acc4c10d8d2d5e450861b0c992d56163836306512d4e26085aa96a31f8440b4b4f857a0f0c1714b4d9106204a5a5c6530cf92d2644e8822968f029c2c74b298a6a2ca259bc567166d2d163ce856700d92d0e12a873a9683195439f871a967f07bc37f86c6967b220c59dc7e910c92ce632a87470e312cde14e806c966b19c40084b338fca0f344438842966314dc1378050965f14dc2ea4b2d8d9e1f343e38b2b83be1aa2594c53710a92c9e1d085d0964b19c43ed4b238cd61f6a590c1e303ca2b2e5658002963f0cf44094b1d83521a7258dc08f0fb52c66220862f10fd2c5e04a82e6962b0ec40b585d09627046c2e84b1188560ec2587c0b706192c360ef830a961702dc2ce4b09867a2af2583c3a50fb52c163968878960719b43ed4b018d3a1a5c38281ca95ff17bc0284afd87d22b9257dc2d505ae004257cc7350e7609ec29b805095ef0a640d348c7918e22f602188b3916622f257ac7750d512bce1a48ab895e322b40014aef8ce6146c39c4aed8ce619d40084aeb8006010c456891111752ba6371867c95cf0cf455c4ae58ec21d7c0284ae38a322b8631485cc95bf0b241ec83b095bb1f841714adb8dae204256cc7d915752b5e3fa8ad588362192569c74f15a30f344214acf8982169a566c7f70d4d2b2e02c88b11226231a564c8c700b12b1e080809501252b1616087d69587121c242873290370dac07e481990361ef440c4ac189521aaa55fc0c90b552af636b87eb10252aee0fa86c695731f7c3718812956f12742c84ab5815a1642559c1c70d352ac636b8a10955f0d2450e4aad943a2aae1a989ea9553287c2d88a20954f2a9450e834914052a9619b833d140d2a8e5508a850d9e2a32550c6e30dae2a0254fc01b011204dc08e805b00a1) (ReplayFast.packedGroup 6 0x180c425807d00f217d432688811366271c417805d00b6011c022886711e61014206899f13460b3c1d783b1023e002c60b82589ac3131c2d34d5f80fa01e43264b5f80fa01dc5af4d5d8fe2333a6adc8a3103d336666c899a9ab322643264d57894626aa6aac665038e1bec34d4d53881a21926a8c2bd05c9353e32a867c9193232402c4d4d8962167a6a5c6ef1021352638389969a7f15fc2ce4d198f0e218a670c41b10cd32563ef867c99170d5c64a89969753226c6314aed95da10f44cf842d134e220442589c7113a270c3f7833d0fba204c55e8ba90dde26ec4d78acf1355322627b89aa95db22745764b05905a3222576cb051096017402d8047008a21fc64583af07622bb408f800b19c21f6a576c11b15da1f6a645c84b10fe270c44085d90592266c3f088991142271c4d38d19137e20b46454d198592266c3f082cf133e0cdc68c4d218a362bbc1d585d69a331e4455e89ba991f0cdc55e4b0590a20ee4440889d138e270c3ee85d91a952bb602f805d12a6246459a8aed0f45212e31a884b133e2c146478ba3138533863968258960b212c4cf8ce11a3217d402d8047008a266c2018d2113462f7c167843d0b8e047c005863500ba011c3ed83af160a0962690c5f5138e33844d387e51a4234d62ec8b9c909718d44254c9980f201dc1bd8d289097323c4e1881f1a7e17643008c99135e17d44e38d21191e270c67089a71a6a212c4cd8d3f191e270c64c89af0c02178461089b3132615fc585484b879a0aec198884b132e3524171484b8e0a212a6a4c7fb035e35244db89ab0dee26ec258859b0f9e211269fc5d90c0232644d785f5138e348464789c319c2269c69a881f1a7e264c610899b079a352e2f089b3105e21126a4c703109726dc3a7884a9a7f32644d78c8f138634842fa89c70bb216cc4d587030bc226dc4d9874f105e210269ac7c30fc61f944db899b1a6a207c6108703132616cc4d54d35984234d2670cd19191e270c2fa89c7113e33843f28bcd133534d6585899299c3346464789c31a4217d44e385d919c210b44d18831192e21144cd83b906ea3522670cd19191e270c44f85f500f601e4023804508f611e41ba8401077234842fa89c70bb22114425882d105e1cf43a789bf136626dc33385c50fb60e7c39c4c8f9a4217d44e38c99135e1f7469f89a7191e351c69a89930fda01ec03b8ba910220d0c1ab86cd0dae267c67089969a9301ec03c847310e611f269acc8f1a7e269c03c80771a69351e03c80770b6a264c69ac0ad06e603fa647cc8f1335325e4188c96991f17d44e387dd193226bc6908d1917520cbc31a8c8e99c332044dd4ba98fda01f403b8ba91572204c2d889b70d9a34d266cc33d06aa33844cf8993018202b466c4d3f8bea271c3ee8d210bb22e744d18d3f1082322c3a78741133626dc6a2c9bf1a870b2460b4d4185921f6a69fcd190bea271c417861513652eee19e8bba973b20c45ce4d3d8786212269dc7dd1a6f16d45d44d218bea271c690888f1385348644088230bea271c64c89af1a421fec69b4d39835e0842690c881103e32644d786010bc226cc6908d37933e0da469b4d219102348469bc893134d3486197837f179a0e044cb899b13260aec05b8d2113561bf44dd81df061d348605b857f0b66167268ccc9900be016c2f086309933186c4e585f5138e221431a8c991a32208c4e14d199a42267c68c861b0bea271c4e58d2d1a6d326631a8d211a32186c2fa89c7139618042ec832f1932270c69bcab9136e1f7403e8077169a1b343778d3596be26aa64cc99f1056207c64c8d25136d34ce3a7884099331f8c415807b00f2219c4798405134e326423c4d258dee3492698c7a70e6534be16483b09a5b01e403b832f066e0d0c695c99b132634a605680fe9a4f1cf44204d218c3617d44e38d211386272c68c85d90c6a349c19787dd110634a44d383651852265a694c32f0fba20ac5a68c8b0de2266c1af89969a4f220c41587dd00f601e4422884107721d3c3a0847d136e26fc4d3866719161f6c163899a9a4b2fcc4dd4d219a42348e31a88229a43186c4e585f5138e20ac2ec836906c6269c4cd8d1f910e34761e68d1b8fca211268cc61b0bea271c4e587bd0f8e1fa43fa87f11386267c4dd86351746208c40f899b06d21bdc4d389b7110e2b4a68bc07900ee03241b780fc9a2b1dd4689c65b0d4d34462518ab9136d343e15d82e29a1b10143d9877310f1342e053830299cb01e403b832f067a0d54672899e9a131b444094387870e02b41c64d078fce06bc5a54d05835e1f9c1714d03835e1a02680c72d076d333e4198cce99ff1cf433d4cfd89821bf427d4cfb8ca62caa67cc2bb0fad33de44688f299eb06bc1714cf3854e1152678c8f3133d33be0d7867e99db194c3eb4ceb81920d9c07e4ce980f201dc197834f19c9339e336873299cb264c06480fc99231fdc6484ce38016003433b4b3592a624643378b3499c301e403b832f06aa337e07e899299bb06bc1734b0b8ff62c2a66dc2a70425336603c807700b6254c06a80db06c203fa66bc2a70f6533561dc82e299a71d1c33e4cd180f601dc1b68c7e999f1ddc4314ccd8caa332e39f867c99930da44cf4cc786da0ca2662c3791041325603d8077065e0d0c64a4cc383f61b2a660c1fb0d8d32fe2f2885895d31f7c5744cbd8cee)) (q (ReplayFast.packedGroup 6 0x2ffa668c6ff19a1320e0158c8289a300bc26844cb805e132a267c02f099d133601784cc807700a401d457d80fa15f2058c01b01610ace03d82b2856f01ec15b418780f2061a01bc029006d00e60148038966f00bc59b40d38056034a06ac02b01a9036601580d881af00ac06b4205805a08120ffc02d03fd036e01580da856b01ec15a41d3803a074a101c02d0405081e0168206840300b410044a7803e129a0e8c01d03a1073600e81cc839f00740e741cb803a072a6d3c5331b4d22b6329865d0cbe000c0da88ad1222235a739c269056939c61678dfa9cdf013c2014e6d806a03f2735c5190b9939a637188109ccf1fd4732c40510c9398e26486ca9cc306143274e5f8a321cca72ec7e11579396e28c866d0f261cca72cc82b10c9395e1bf88a91c19395630086469ca700d407f4e5183aa12a43634e4f8e461a62726c60310c5392e1bf8e0c9c93071434c4e47826a11da722c4970919390e0b283b09c8309341d748c5918a016271fc26f04b138f630f887c9a2712c4689428987aa2112143c289050e0c2a098c13105c938ee301857f0b3538e64168e378e82210a71ac2a10f6538ce38288249c631d3c3d848e99056210a458c8b1000522ce1548043116623a2602cc05075d38be12983ae9c5b02541724e2b9ba62162714c3df10ad389e0c2847a9c4b065c0e84e23833e06741d74e218772210a70fc26b075d387631e847283c71fe40f1865f0d51386e2bd86469c3309541d74e178972169a70ac3371571384e312887e9c2316d460a4c498b623122707c5b11021380e70186a69c1b1c144104e0b8e9e210a413c709104d382630c85a69c0f130c2d34e058a2e1232701c7d10b3d38060e38c0c9bff128434b4769876e0ebc09c8af88ecf1d9c02787689bfb194c3f8877d0d5137ee0fa83249bf31b9c66b4df795ae21946fac40d143937ce6f987f50ff629ca6f9ca210fe628ba6f8c7ed0fde28826f7ca910fe629aa6f6c1fb065937ae026804b0ed537a62f588591bcf17442e6827b02722ca40284de58f861ef46ed4de382ce112e0b585a88893112c03384489bc3108c6efc60d10cd33063388cc09bbb22244094ddb816e37662d9859e9baf0a9c20684549bab0a5c12c4dd38bf217ec0284225844e089427e4dd188d611841924dcf809a013c1fc4dcd82d611326e5c7410f6134263f587df1a11372621880c5064d371e3fc865b0fad371651e83bd149d33261f78cc89b87196c3544dc18582101c1854dbf83761a626dec2c10ff22c326ddc03309b92f460168bd09b731fe43eb4db78036007c2c84db584e60fe26d9c61b10ed36c615e82bb143536be0b385ae9b5b15fc3eb4dab8ca619545454ac58ff62b126d4c1af0cf9231648888c49b4f121428f4da5812a03826d1c01b003e164a6d0c7df1021367e15e82e29b3b10f41964d9b8fee166a6ccc1df0d59365e44b88769b2b0aec5874d7f905a35fa6c9c82b1081364615387ba9b1f123c33d4c8980fa01dc25484b119113636367867a9b170eac3ed4d89859e1f6a6c3c3bd108d36163ba87189b0720dc56b4d81913e208a6bfc747108135f639885d69af720ac68e4d79814e0bfa6bbc83310c935d639883b69ae71df43bb89bb0cda26fa6b8c091023934863ac8d2096cf24644a98b669adf19946b5c2c70fb5358e2f080449a8b1dcc3d84ced8bca01162fa804499d3162407b4cd980fa01dc4a9805f09f613f424a84d099930f942234cb380f601e42028cb3199211ea659c07b00f232ca64cc57f19d92f9e36787f117cd2bee1a48ce519b10116425807d00f2193444089b3138e20bc02289b70fc617646994aed83de1b12022c84b00fa01e42ec85f5138e19344408c990bea26cc4e3882f008a2bb442585d91a8a270c3ee8afb1376358c6b5899b19d22d326b5c5d910962bb46b54d638d9a1b746b14d6b95f6270c03e80790c9a271c2d387dd110235946b58483097216444d580ad132616dc4084d6b93761f744a9805f099a128c5af85910e0e02b44cb899306ae2af257dc9c300fa01e432689c70b4e16a42638afb1ad6266a57dc5a7098e1f7403e807915f61932674cd2d19d2267a57dc8811232254c64b89a315f6305c58289be9ad7270c42f89c71156359448c89531ad635bc06782c7002207ec0e0832508c20bf26b7c7dd133e34b45a64d6b8fba0cbc5a64d4580fa01e43268881115216a44d385a7016635143e087c50fca266c6a38d6b0dee20941978363133e35b6209830c9ad726ac25489bb0efa1b643534d69880a0c926a2c82f173a268c68e8b051a8a266a6b3c6f70d892bb6425807d00f2193444089c70bb22bb44e587e90fe21fd44e189bb133e22a437b89a7104a0d8c68e899a95db212c3de807d00f2193444089c70bb2228457689a7173a268a6a4c5b710310116425807d00f219344d780451a4b1fb43f989c3113a272a022c84b00fa01e42fa864d1102271c2ec80451933272c44e88a115da270c4d389a30fba2e72022c84b00fa01e42fa864d138e26cc41789af0afe180c64c88810bb221141dc8044993322043ee87e51386266c64c89931a4a26ac6a3c70316bd34962d98b0b133e0d8c6928824808b26bc425807d00f217d43268881138e01144d388a913861f746b28b4d102216c46a389ab13362d7c1a68d489acb1b343778d6396be26aa022c9af1366) (ReplayFast.packedGroup 6 0x92c39a4f5582be11e27a9c009000a00b27a8c6670eba1a727a7c1af1b3d3d2e1f98b7b165215042ea8f4b0b25379e42c8de710a93d3657288569bd315846d34da38bd6216442a827b1b4637a47a4814300a22ca42ea8f4b81123aaa7a4c5eb0b1d3d1e13b81ca9e8b1ddc6c14f438efa360a75bc8231e0a3d0c1c08eb69e87338450e4f4194961bdc5264f3f925e269c527885710b23cf62ff8ae49e77307c4f74f399dd2204a783c82306d23c1a79bc9b912fa231a79ac6f514b53cce1a6881283bb03242d441d983ba07645654add83522b72798c69b0d2e09e40e54f2f9e3227f278fcf1f0b1d3cb62c5885d094a2dea795c3671e5303241934f218eb23c846e988549e4f077c6584f25945e254c52a4f23948a0da450f4f218eca199c42b827704da1a7439a8739093a158c6374f1f8b16025434782e50772217278ec48f0352319a78dc703103d3c66153834508a920a61c088289e2f106c1864f158ace132a789c6650dee1b0a788c49d09193c3e33286969e1b107c20e88c69e171f641934f09928e270c77e8a929e0f33845164f0590460da41b789d49e070dbc4114f01820e2baa4a7c94f13962a5c77e8a549dff1bf440f4efd9dea17fc638c5fd15ca31c24d9c9b30012001400388f89df7194c32a8a770f2229e277cca890fe629a277bc837107a29fa77ac85510b20fcc5724ef385a20802778c38110453bbe536879114d53bb61dc8d9e9dd73bac1a9834913d13bae4f7834d140d3ba67748341069a280a774c9e9066e27aa773c34d1029259e1dd89669dcb20dc41a8a369dc720dc753cdf51d4d3b8612387369dbf18b431780089dbb156c2b284fa9db73ae424585aa9db3101c76bc3bd08a93b5612a87689da702bc1f682fe9da33b444f5835713a13b461a1834113993b3e40887e90fde28ba766ca890dd62802765c4a50d393b2614b829b034d3b1e0fc86ca9d8b28ac51f8ce115353b0e03585611d831cec4ab82569d7f20c44168a3c9d7b37c44084ebb8aca15842464eb9805e00ac2d540d982d2036275bcce113a13ad62d98b0a9d6715942684eb1905e20b453c4cb18cb61fc46584eaf881a106c50e4df590ce33846fa4ea99d522a5c3a38a889d5b33846678a289d57059408e4ea9952e3a8c54448f79b5623da753ca3111e6286a752c915120e3a8e32a867a99c31fd46704ea18cea3a7e16587da9d3b20c44158a429d3719cc3ed4e99893e13da74bc49509ed3a5633786c29d271b9c3788a849d230b2c3ed819b05f93a3e17f830505960732746c07700753a2e74489eb06762732744c35106722742743c7410e9e2a0a742c94713860142741c0ab0b1d2a7e333849d0a36164c39989570baa1d6c54f4e8193fa28fc50a897f150939fe4ed80b7144539f600781a30a3a1cea73dc01f093a2db2739c591028a162a712c2cd0fb5171642585e90b8933d60678326995320bc4188a3698eb0acc13a82690e6931262428499131d30de4188c9710821d3c5074b6d85b200ac016832a969b00bc01686ca931f1ccc4ab877093171a744a8c19712a1261e3788c369307199c39a8699034625424bfc1af169d25ee512836f13b917162e285ed12ae01424bbc30105fe09dc0e649738a36144c2e284a70b1525be37e882492cf0af41a28cf492c7101c19c845492bf146c246495b8e0620924abc73304de1cea4a9c7f91295254613581ca92970b0420383391619250e3f58c48927f229c63a493b8dae2db249bc89315a524ce4168ca892631f745a6401192660042495c92f12cd248e49389629237252c4af4919928e256a48bc94f12ad24564a18952922724c44a8491192462452487c91b1225242e49f8910920f24ec4874903923e242a47dc92b120d23e649b890291eb246447d4029922e23e200cc0190051004e00988f492d70074712406d851639ca01dc019007500de00c80368073006401c4009801201b2003c00700d90016002806c802325cc008496792d600424b1c9630021257e4c5801092b7261c0084957931e00424a9c983002125464b78010922b257c008491392ae0042488c97f0021243e4bd80109217256c008490792ce0042481c977002123ee4a9801091f32544008406380c60042030c061002100be0178010805b00b400840298052004247ac915002101960328010805700ac008404391ea010a476c8f511d9016648380588007241c00148e3920e23ea460c90b118122de48588b6916b243c45a48e1921e240a46cc90f11b1236e48988f891a3244c47148cd92222382465c91111b5230e48888d080b3233402c48c191960162021c8c3008522fe45f8042916f23040214003916e000a45ac8b500052d0e33a8b429cf31fe43564e038fee380a590c025164139de4478ab898db00bc6364ad38fc62b4a456c017115937863fa8de09bbb1fa46ee4ddb8ff6376a643c837190d32a63f18ca89943222c6504c1b8eea306a5a6c7e9169937f63678dfc9bdb0b446f64dc986ce372264bc7e5192d2eb61648bac9a0f1b546834c6b8de231aa639c8a718e52d160178b4482eb01c40ba42a980e60aa20d9c017036506d600b81b4817b008c05e41e9804a07a20f3c02503cd15ce03a8572967f19c459f4b3390562cca59ec82b16792ce64168b389c4b09ac7124e29914a38a273ac375181939ce03d8e729c030dc47004bff805e))) (q (q (ReplayFast.packedGroup 6 0xd341a589e319d6178404a80ab0b160ba40d78a85094a3a145428863199e1dcc549875d153d247e61489c092030af41e182e5012a3e2a467c5d90b1d007e00f88cf13fe240430088a30722247c80189f50c063ed44f942a38546115248fc8a3123e265c41b8efd16c227ec4f5877715a93c1e0c28648920320dc4808f3a925f228c2fa85950c9e19242ad8539103e13bc2be490191462402467c01f125e233c80888a318023c1a7dac8a30bea3fe42d48fb501ce19227dac8a30bea3fe42d48649010e04f40584f079e0e0af47da83bb201340241724fb594963ed47fc4f07857a228c783881ea0071794324885510b204fc659c27b07f1233e45488cf19662a1c0d7900314e222a430082bd1722208c19782e7012a169c80ac58f0b2217cc809c4e5201b120c25350038c0629f44548cb3150e2d845168333035e0af4173809519d717842c74cb3906e2d845ae8a2d151e106c5c749278dce401a467c2bd11522d8465989271b061ddc454884b201a006e00d8efc8c1f233c30749279096249c5128efd0dce401c5144cb3a00618044548b61109632cc3bb8d83124e33aa659ca291b062e443be86f7151524be00f8cb3125e40467e08a52a01f12242af84ca9e7f17ec42c492f9f8220dc1c888a310c6333c3be8a4d1dfe212c2fa8f3f10aa373c497813f1e3f1924327855b0af93c1e2fa8f1e8b3716cc2cd4cb3803e32cc45488371e0d3ab62f984a6996732cc756500d91522d845418a29035e0ccc805c2e7201302547fc5007835e3332756c8a91d5932ce454883710ce33846598efd16c2249a802c6f705d5400e454801d803a1d646b188549fd7218c667877d15153cbe4548f1a9d5b20dc5b08eac803f20dc15e801f13fe27f479789ef1dd610341dd88650ee61ddc3be89fb13f219b455c89f70eb21cd411c83929e5f007c4ff88a71e5e18047f589f3114e247c4cb88370bea3bf432489fb030a1ddc56b900313d53fae48f899713fe0e443018f4b13e93fa630e86191ea53cbe4538901923e265c77e8ccf13f5007e79789011fd63fa400f86011f4e251c4e185f519d631cc32486451ff2162c0c280b10a720034253500398e63fe42d480cf0161400601080251a7225e27ffc07500e61ee27fec837083a3f9a675cceb18e62e5e3b18b969ff708540d789b49e5b0614784c5f50c913bd61a5833313c631ac5154d5f827a193a675c5f51e59007e6678fa71e1100767fd86670eb2007400f869c9097212c6af401b8036007c2fa8594909701e403e884b0c9d31c6252857c98d7061467549019fde3fac1c889010c023e9c4a389c315323bd46398c6b150a3a4c0d78c71199a2a4a635ca6f1386251c7fd8a930b4e12a463584c1151a32ee32d8cba9deb270c4a386031e9629ea638cc711de93fe62fa858e9d8b009c011859e92033fac7f4883707223fe47d389e3030a240263ac5e50c221922480c9c3128e219c4318ccf1d8a10143b9877d15260d9c23b8a8d0cda11ec1f98af9051631d2021c573008624027fdcb5b07e624fa7fccff9106e218c3bb8f089ff30d2c6144f9f8cca3e7a7f5cfeb1e5f3fcc6148a51081a3cba7f7cff31fde3fde2068ff09feb17842e686470a32144c2be4ff3869a0d145284ff1877633ca7f7cc2914a13fb62f08f829e5f29441dd8f2e9fd7229c7f4cfa71531166e25886a70fa2166a7f3c78510c93e961688fa49fcb0f147f1c75510853f867ac8a069fbf1bdc34c4fdd83be2efa7edc58b1fb312147ebc533094d3f5677588129fa73e8c2c941098df2042246ac5eb1f0505d646a81749fa3325c2e0c2bd0b820e5273dc6670b1e162c3ed80a105a239ea7e7c48f09b93f3629985d49f9712bc3564fc997623c327e3c4a30b213f1636688249f871bdc41245a1804e008c2d04f59881a311a04dc34b01363d6445e4fc1881a3c661dd8f189f1f12a424643bf857a0efc7c74fbf8b1e3e8c2e84fbd8abe147a7d5cfab0b993eee34e89510e713ee616987da9f6f2a4c32a8a849f6b025466e4fb38b523ec6059830c8e8715c43a187b09f5f0b447d6c6750fb530d60ea8c349f5705942ea48d5918223527d4c1fd0d953e9e1a68c289f4b07dc1924fa3826e02240584fa1826e164a098c2bd02613e7e37c8bd487831d6442d4131878204c27cec3bb07293e6e3ac869c81370af41e0809a9f33107c20e8ac89e2f0b0478b4983933600140048007122105464c187da821319945f6408382a2020c084412b857a0f0c64b88430a5e3d647cb812b07293e5e2ef88b712093e5600389029f27001c48c40e38166038a7c8c74f16953e3e0d682e89f1b032419385ab06560b44169858b090600b254fc9c3128e2a142c78667153e02ac050858b0e6a2464252824b00a13e2e2c78f898bb2325a7c3c0950b1d3e16251869e9f07128c2c54f81893a162a782cf0513a13d2e2f5885510b23d2c6f34f7f8caa284a7bec77d14213dee3bb8a129ef31dcc6c14f7790b2215c3b28afe9eeb199434c4f738cb2195c4584f718cce1a627b7c19d04ad2e26186886701662e227b6ca55080e28ba7b5ccdd15113da616882d3122d3d9e0648b529ecb3d8c0fd85af0c463d4a7b1c1fb09923d4a10ac06f00e6085268bc99f1326345c4d7492f925e2b947ad4f618efa29327afc77d1e813d763bb8a829eb71ddc5274f59877e06b46cf4f578cea) (ReplayFast.packedGroup 6 0x3e6a73cc3e5060530c615d833118610f2625881df0efa39e2130c3c905c6098422a4cab85760cc465550a584a60eda851c6b30fb5428615d83311f61427e14e844ea13b094c21f83b6a13709641da50998eee35da84bc60110ed425637f88248c1f219c5db860ea127208c40f8705070942463f28842a11f07fc365508d8abe1b2a0a9c7f508460c340a988669fc70f4c7f1508b8ae2231a844c6ef1261421e2fa8858a10b106c478c2c1206d12062408506916f118c32443d7916e23c41eb50838c561732840c437114241fe310887a87a31b9c1e8507d8bea215283dc88f157941e63fc8341185141de216887aa0eb0f641d75073865e08b2838c291056541be3c1860b10d541b644c8876a0d70e7c12b4bb18c162ec2834c2af053d419e21688a120cb185443d5063914e2162830c1f1085e0caa82fc2530e69354e41b8d52a0bb1f84616505b82d605941d9505991161fa41a48bb292130cf448450578bb2211282ac57f1589414e20383b920a30ce4679504f854e224c76c4b898fea2e2232bc6570cb222ba826c1df0ff21aa2825c383104541264158d329ebf186c7af50478efa1eca575c6570cb22baa4b1c2a712c541164548bcca06b12c432d9034a08706bc3738fc8a0830cbc81b503f913e24aa81ec6d30ca62b362588acca07715842ea5039867640de3fd8b0ea06b1dd45664d4f8362353a819c75d0eb60142818c37b205f02b417f476f809a012c3b74ad18fca2b42816c7f70b3d40963fb9024a05712c46ed5029896612d4565502787ea0fdc0284c2f90ae215434c8147185d409625890238dc21aaa810c4b11bc9407e1f383e91ba601442a08854a03b368c2f5885910aa0f9c1f4854100a1405e13b9016a037044c2ea50198906134280bc1390805404613783b4a00f0ec413683b6a00705643234ff79a5e0ed414a8e3e9feb071c34c4fef8fc60f341a281af1f913f4632884e189c219ea295c6e71d450f463f3900682e70f440b9845a8087210c42083d1079e14ac0214fc98cfa1f4c171497399d617847d185d112e61752497c5f510aa216413d892f00a214f4322864f08d2057e0af8186925f04fc0a1892e9f6b10f41d74fa7838e1d743ad82fd0602050c0284f8b8fc60f4c3ab88428a53194c36787f10efa14a4353455386c60c92294c82b110a1df43f888630aa63e9c01388651f16055436786530e9e1f8c7ff87b1118a23fc33d85530a5215ca7d3c77d0d9e194c442874f0fc61ec426a867a9f170a146fe4f5f98da169a7a7c37318193cee316879b10fd3c1644f8ef09deb22845f84ec182c2034a75bc66f0ce22452742c155159112ae2c084ab0b3d3a060fa836d04650afe04b82bf05c92e862c78591028e2e8273dc707006a13e257ac65b15e9301e3ec8ec095ab001c004802a953f1b34498478b8c0e1e2a4a3c34d1e9d247e2d5856517fd177e2db85b314dd1386247858a877f01d403784e1135105463018a688263021c058412b830a11da01dc5f50bc229f200fc01f002a00ec41b812b13fa21943b987770efa27ec4fc866d078620dc421873d0e9e27dc37b8150825720dc4338865078620dc42185df0e9e1ea44fa89f712623fb47758ee9069e04c44e6403b883610344f589ef05d227f40958601081a27bc20d89eb078620dc01d834f139a07744f9860313ea06141df884292031b8c4fb43bf8e9e1d044fb89fb1fda3fd201dc959123a265401d41319d1a27c463586ef1c1e27ca095c9fd02560d3c4e6832f078620dc64b88430e9e1d044fb89fb0bb2106c4f58405072239ea095c3c3106e210c43187a91261005600f801502620efc095834506660cbc1a583c3106e21947058901120a3d7c412412b980e04ac4bf89b511c226e45ae88a91fee2692470c6db0b731df47ff43bf826216e41df45c1932217044ce45b9878620dc705840d08360d2c19789010c020f0c41b8c97108617643a085b911523c1a2dcc40d080a0e445258eaf1cf6293a1dfc1310836103447083bf0b7200ee1e18837192e210c7f2803a920b22a4778490193aa22a478245c191523c0a095c3c3106e325c2e0812a826320dc43388370786210c3a781311f8220dc5f9834b065e20dc75b882511523d02098c41b1f8204c4470c9a505d22672098c8370786210c3a98c971fca3f0420d85b9077e04c47e445b9924a0ba449643bf92d22584174c8a916c1005600f80151f4e18041df834b0666278c51582e90c06077453742e99f4e180453d8ff3078620dc64b88430bb21d3c3a08a8505d22a4a1dfc3bf0b72177e1e188371fa116e67d389c1128a20dc09543bf9f4e27044c28945078620dc64b88431fca1d3c3a08a93077e2a142ec840d14a2180417443bf94f6181c54f42e98b1e17447f68fa3030a3fd201dc1310ea622dc78689050c0e177a00acfef003e20dc1748867080a106c00a832f069a0d2c4a389c314de28ac4f18ef5019200ec193832b05a20b4c2d584b90059005641b8863123e1e0c3be8773057a0f0c00a841b106e0e4461489851d0229bc5158a8d1f323e7c7468c6b13c6026c3a9884285d3007c41b8901069a0d2c4f1818510ce24041a6834b13c627044c289c3128a0cbc1e18837057a0e441748a7b0afe107420f883710c61e0c46488e1077e025407f80f9007602cc26985b90b390efe1df8c97153f176c2ee8f0c85d3)) (q (ReplayFast.packedGroup 6 0x406664489bb16bf1be45af4d9b865e03f464589929913217c2cb807d00f2016c02f8c890b6226ac8ad89b71fda18c40228646991345a42cb901922b21fb465a8811136e1f0c6cd84b11aae32228b4c07d00f2017402d805f0c02180c4d985e10c8d4066350807d00ee017c36686dd203226aa8b3c7e922cb45648b1c7df19014586056858ea2bf07bc1184c818b2e01ec03c807700ba016c02f881310220cbc2da85b1132626ac07f80fd015a02844c180db06920d344d389970e02320280cc4fb203213f28aec8a70a52271a8add1590da21fa43ef807900ee017402d805f10262044197884b0a5216d44e38993114e03fc4d380ad0692260a8acc8811095455e3ad849b0e66159c2464adf884e455409b8adea2ab0d7417f515385920b1c50e83bd1435454637d8770a29f0fcc572514d87ca452e16483aea2931cfc38c51479112218a7ebcac31fad42d619490b5064d45163f88d76a287095439c513b86020bf40a1913aa2830b2417e913f87c20f8c028513d859619ac18082fd0d321a6c0a18541227709ec028490d9172243289cc6e31d9d2bde33a872104f22bdc3b4513785aa0b5c4915135887e1e6443f513385023f9a898c6ff16e544be1bc837b006d261e3ef8895130d44b644987b2a25716cc64851298a86051c028512795ca0fdc42c512583e61b12891c89b22431e7421a8878a23f267c00380050012248a88ec2cb059a443288dd11914a6222c54e51199106224452a5117859a19b41658b4d058e0b246038537090a122436581ff1aaa1dc281dd03b0ba144564c9800700120014487511385760cc41855111828602c2883c775142544166de87fb06160c340ef80b713bd40764a98a049b7b29ac6de8a349b6f36dc80e501f9b6e407a813cdb7204d3fa66db8fe895ab36dc56a4b979b6e2e5a819cdb720653d366db8f4c9f4f36dc7d34c2f9b6e30ba5d0cdb7174124be6db892e9bcf36dc6f34f779b6e3dda7c6cdb71f193d8e6db8f629ea736dc7a94f659b6e3d927a5cdb71e953c866db8f209dab36dc76a40639b6e018a2e2cdb70b8901866db8060805736dc0154b6d9b6e2db2032cdb700c900b66db802c805f36dc0174b4d9b6e2d3276dcdb71db5374e6db8dd28ed336dc3b4493f9b6e24fa5bdcdb716f52bfe6db8afe966336dc5984b019b6e2c02028cdb700a12be66db8af895cb36dc5724afd9b6e2bf287fc14702760eca77ec4b117cd39362a084a695e336dc72689070bea441447a858b091e15042538af115ca444448a88591146329c48c4af19b6e44142fa858b0a823934253848f0b1e241c39e802f003202bc0a1891110b22bc427d86cd0fce19ec677865312061c044854af19102393448388a30c722bc448c4e4d9b6e17d4882806511ea2e5c3b18f830afa163c726813d0c8d3ae636c90349c9b36dc03291050eb21d8c28f88f5172e17d40308eb90b1e04dc0a185d510b222643184af19b6e00ac01785af002243d457889130b6243fa708c8351c992bc68828efd1c222bc444c89169c2336dc015802f0b5e00443f685f5220a23d47158ae51222163c0558e11121d3bf66db86790bea441447a885922223bf4883892aa22309ec887cbc10ed544162fa9104a21b36dc75c510590aa228c42d8855220a24ac8838918a21714cc28e506b84da41aa884c273056943d66db87d9005a00bc36686d721e9441e2c783b90572025417889110fc20d2417251059b6e0fbc230846b07be2db2881c139023944062528592a1ff206419790ff10221f743f0891b122243cc163892b067a248a87fcdb70fb200b4015802f0fde1fa43f587ed1246245c485801106561b2c87ec8750b5d43ee37886e31206071c48350f984d6095a878cdb721e143d6363890aa1e7229c8794af18fbe2bc2879c3ef210d43be1f7814110b143ae09e8478a1cb04ec08f4f3d866e30e2742c54b1d092bc633c86e30ece37746db891510661ddc4448b3b080a1fa4016802b065e0cac491841b08260cdc47d892b12220b241ef8af09c5736dc47a87611c56374c87a4e2b9b6e43bc3ac89071c5624643ef88f515ca0fdc016802f1e7a4394875892b21e62af448590f78cda1e4436550f59b6e23d457283f71c562464877875921d624ac87990e5120e245c3f48ab8a1e70cbc1aa82ff0152243a877ce2b12321d6448382c712461fbc79e90e521d643ba878c7730efa2d3448550ef95ce24aa79ecdb711ea3cf2876c2ff06060de40e64e2b9b6e1d8447a8ae5114636dc1fb8e2aa1d723d487150e98cda1b2a871cdb721c52bc66db8063122a38fc5788d76831f063c0f450e791322152872c881111e225448d8bf71255438e4538efc9ce30d942138e70a1c310cc86fc365065543760688326a1b710cc77a505f8cda1e5482f50d98f2221e286bc16101a943563018cce9fdf1b9c7f750d38c4e16a2868c4cd0b5d433e85786a892cf1f9c4b350cd81a20cb2865c57f0c061672864c43d10f12e9641a8ba4a18f12c48164e818dfe3a02862c1f51bf642fc11650c38b9a15a439950c18f2e18a443f50bf851e0ad285ec3c3108542ee1a48812a1730d9c0648baaa16f03245e450b585320802859c2a70db61eca858c367030a11ca857c1d5065942b64188842a15705f432350a98eea1eca853c3491579064614290a6831706440c582e2a14f09fc22a4f9b8cce) (q (ReplayFast.packedGroup 6 0x1244d1807b1386265c47a805d138e20c48ac8d6300fa01e43238601183d265e3f687e922f6272a03dc05d138e01244d18831109645646b1807d00f2227432389cb0c0201ec670899e80f7334402489a311ea212c44e89cb081a01744e383bd22b20c1c4d78d17132e01ec6794cd18092268c47a884b113a272c20680791ac601f4323860100ba271c41891591a4a219a4d7c84b19a20db44dd8e331c1d0126425915900ba271c02489ae9a971f74408407b80f60cec4cf404980f2358c03e86470c0201744e3882b009245646a58862a2d71f944df4e0fa2d626da6a5c0450fea36244cf4c9b8e82335a4dfc3cd05760b92024c84b009226fc6a589c3113a326a6a5c05d11ea114c42587fd1a9645ec4554d4b80ba271c3ee884b22b234942d88d4a8093212c8ac805d138e01244d7c9cb113a270c3ee86ef22f6349470740498ee6358c02e804500fa01e402d805f10be191c024863119d6162c3ed808b189245ca024c0791ac601f432380450c2201243ed48f5909601744e38077134e228445489cb13861bbc47a85b70b62264c4d78c6b133e34b449848f580ba271c42589a71152270c3ee88a11aca272a024cd6300ba011402f80491cfa0b5c2c588f5189312746244e038962380a8c1c7a70e6946064158866a2ff0dbc412517d867a0c42779c3271de60caa8bdc07d00f226bc6b1861b0c8d45e61dc884893371bdc410407b80f601dc1978351068e265c4cd8cd1137614a44db81c70e0a08da8bbc3651bf545d63798bdb80660d445ed517385aa23d28b8c831077a210a2aac54b0aaa1ec28b6c7771aa5017642588a31386220444c805ca2cb104c5874d738a3617326b2c7e91112352a686c889199d33b644a8d4895771bec55d4c919a1a115202ec07919da01f472a88a7134e272c3f48ced00ba016c02f8c91136e35cc20689a3199e26fc1e083e513061f841a48d6496bf01f403c8b5f0c8d35963f48d65102535ce4e58c91136e1fa4022805d00b6017c667886710d626fc41b88350ee61d644d189b30e6a17941e083a30ba22d7e3088b5f135d33663778d489923229c4d386e30fbe2d7c4d78ce51bb9122e24584cc966b122c268404791322162022c047138601144db87df1922271c676915900ba016c02f8d73090e163c59a8cd90cda19d44dd88f50da2028405389931306456e1a78812a0e70cb410f8326966b32444e3804519da163c0248d7319be011c4e187eb0fda26ec4d78b35010e2d4a66cc9bf009201146b98cdf008e270c4db807d00ee33644d7907309f612a426089bb0da21dd45f2507399b226bc64889c7008a33b42c780491ae6337c24384e50b56021c59a907311e933666b98487008a33648ad867720e7066c0d08045136e011c4e1915900f601dc38690731571456e02289b7008e270c371916499b3011c4e18597009201146b98cdf090e26dc8ac8cd922b62ae26b9cc91138e33b42c54045808e270c6b987e1133619ac64889c71ac601142c54d73808e270c33289bb0fd6199c4df91590ca201f403b916d0d9a1a1c4088d631ae645c427b516d808e270c33289bb0fd6199c4df91590ca201f403b916d1022358c6b984fb22e312a43ba86a6a2db19944dd80470dae270a648cd63192145a608d83b4992301f403c8c910c8d458e3ec8365064d35ce4d58047138601242db89930b16163c050848719be19ac47a4c91808e270c64889cb0fd218046b94d578afe249a648c58b0c3632444db80471386123c3ee86510dc645ba648c047138626bc300805d00b6017c33289bb0c2a26cc2bf8d57124f16c464840479ac601f403d807700ba016c023805f0092162c2c7848722c626dc25391690cda19c459a86fd137e029c27d898303a21afc3f38231124e265a8b4cd630b16121c8b189b70b1e123c425865100ba016c02f89bb0d9e45b433a88f5014e260c8b889cb22d21fc46b951718fce225c4e3916f8e9e19ea8b6d163136e26ec3678d630b16123c42589bf22da272c44b89c711ef1f8c47b516d9ac645648b48d5ca2d7228c44e89c70a52272a6b9cd7322b2333c43189bf106e268c33689bb0fe219d433988f522b21f6402e805b00be218c4358835080a26cc08d8d750ba9459e209886aa2c7199c4df86651376212c6b1915900fa01e4323889d0c0235744e55019823617526cdc2a72259337e24384a69913121c7264c818dba205a5afcc89137632042d889ab16be26dc3719166990332244dd9159190202cc6cd86cd20321bec4cb881900f201dc66f5019a2c6366e64080b3203226ac64489bb22b2366c6054045893a23d4053858f1e9201126cdc07900ee366a695c0ff01fa021c06d4c81a2d634ac02285eb138e1f746404d2ba2d61fb48b4859d0f86320680c89ab191226ec8ac87ed0b2e01ec03c807700b6320440a86f5065e322c8ad8997046a264c00681f501b603f2640cc89137645643f6807900ee320440c87e1065e322c695516ba2d61fb46b191690b3945ae3f69159191226ec36687c31901458e3668c89137645643f69163136d406664489bb22b21fb480c89b70fbe45ac3668c8099bf0cbc1ab8cdea2d7322480c89b70fbe26ec8ac87ed0b2e01f403b84fb09fa120c8ad8814a2d301f403c8e54a2b701ec03c807700ba016c02f832f1916264c07e80ff010e036c05688f503f6260c11a834d132d) (ReplayFast.packedGroup 6 0x51c1ff525d84f609e41824e8f81520dcc747525b808a2b9439a4f95808a00247ca51ab808a0ca436391ab0d894966377925786aa206292ac74122e12b6e3f58adaa4a716a4928c08701a5493e21f83af052e21fa721c16b1c85340e36a86530fce340a926c7d90d8e3a54925c29b03fd492602285f30bee0142923c5e90ba9459e4469166a48b490c54e882f14fd490e415883514f949060228005001238aa91fc7390e660a5c12b523d808a001c002800911f548de0229127246e0fd46e9523b8e661cdc33a9239852a095a91bc045224e17ec7a65127808a449c42a5235a2362a62919c04509463e0c34b869b1ce6150c13c8050a4630dfc84a8a111b0228644118e33114a4832811c1df204548be2af84890a3948b6007851704b148ae022851300a2179c08685d096b31c045ac5229819e0cb2913c1bb1d91489616b82d51221488e033806b0996488600680d4a43f1e7443f51d182c2474290ec13d030d486e3a08a12a433093439a52178c32485625e85a6a427176464252118f0e284a907ca15141616c40c28a09006a34aa906ca0f0a52285a46bc3431405232e46588d6963f1fbc58f520b888a110c4c15209941216c450552078e9e45c2902c3cf054a1152901c1850c99480621b8435130547fe0b5864aa3fb186430e8982819b033403051fb8bb2364a8fccd83140902fe05f8060a3ef15f432251f5905623ca8f9c1f118f547be3e491eea3e307bc11951ef8dca46828f6c19520d2074a8f5c277075d2bde022851b0a26044c08d805115ee018a601c82b180547a68b88a04a3cf0da419251e583f2069a8f1c601199d47866e38a12a3bf28141608a02a3bb14d428f51db947206bc4f651d986620d144f551d782ce111a8eac5d70b9a04ec08e51d38e9e28e28e8c08d0239473e022887b235621da8e6c045000a2b528e5c653239536363298d8ca20f441c50851cb8d9e1a9a8e4c24f075d471e06385a8a38b07c419251c38286100a8e0c1d50aa546fe22191b8a37b18b48ddc79710ed46e63cc8878a36f0e0423b51b59a0e27fa8d9c29d0f4546c619a9036a35f01140038009000a246a8d6c73d0e663a1a8d5c167166d46a601a8236a34f0a6c7a951a581a216a27a9c0451ea5468e3738d9aa2cb1d3c68350438fce410a00ac209002939a63f18e688a571cfc295401f90be007a8abc67322ad3e4619d916491ef1c5447b4d95866a36526a7c6cf1f211d263a48d4e99771fc465d4cf585a633d23d0c045026e01423cfc79f00d61e82821c3452085005642f8014a25b1d3c89651a18fc645ba734c88f1cd1467e3f68bb4a053009c8145047910a411a00fc2db003d34664198d1883b300940ec51578a12455a8b2c7f322c93f263f38fc88b371fdc2cd49478fbe251a82ec34d20b931262438c489cfb1f6473e4f37927a3cda771c3911dc537de41b8df6a33b224c68b51478fd2451a8a4c655229130963fa8c249b2b1fec6ca506f8fe641ba7f1c7e51fc53cf63f08f3c9f231f8c7c84fe590623f926a7c7e71a9d3b0e2b48ec29aff1f8c6bf51458f0e45125d2c7f31749432e3f990ca9d0b01d4742478b906a1e2a6bdc8871af53b1e3388ec699c320dc67051438cea450a830c36520c13ed61678fb49e2319a47884f6f85263dba02dc55f00b532263458c88a0d7068c83550f9832e43e2760c08d1d813ade3368eb6a33713e42ac84fca333011400380050012242a8cbc74f232b224c8b85193808a001c00280091255316e62d9190a1af023486b5191808a001400480071699463e4fe81f515192f460228bd09ea7001c7a9518d86de256a8c5c3df10b146261ae84330649461e20d8bbea30b1f941e68d0f8662343a8bdc41322e7077c889515d85aa1f6a8acc8a510a942f60ef865b20493b9e3ba87b09c1f1f847734d63859e10f41924d478a421232696c2c701920d841944d25801602c2666c8311999345e1de89629a2312742c94cf18e0a324a672c0ad06ee0c02668c08b0fb533363f290bc99730dc417e4c9387062092645c7dd1081314e2099112987f0b3c60b4c2d833e07fa5c2c1d51709307e2448c0696cf065c0e64b5f84aa1cd2587c0ad06052bee0f68324953f101c65c49cb86ee02b472949c7885a21e24e1c89b17ed26ee3e9867c936f0aec18749af8066336a486c3551a911e3e486878e935710cc63d49a78dce268e3f1874f1d45267e37187df1999265e2c789939de22f3405848f5801a02c2425c09501c9154e32986a880fb0b1c2a9407b832a073203cc35300bd01de3fa86530daa2caa02fc7df185901763bb8df880b7122426640498fea2c3a022c07d00f201744e38d6322b2212c323860100b6270c44e88a91396269c4158cf100fa01244d5884b00b6270c44e805d138e351c4db89cb0a5226ec03b86fd09fa12540228b670fb5016e03c8d6300fa01244d58647109601dc02d805f00f6272c5af86311f0626dc47a8ce51a5a269c4cf915d18d626ec4c98c93191523d602489ab1ac601e403e864700f6017c02d89cb16be18c47c189b722b223d42608d09137523d602489ab00fa01ec4e5805d138e01dc54f84fa80f7265c02e89c70fba01f402489ab1096456403b88a1134e2bec03d8c3f09f901ee42588a1134e2bec02489ab132e45646884049a2b201744e388f500f6270c3ee8afb0092272c629917a8093))))) (q (q (q (ReplayFast.packedGroup 6 0x21fa992d1cd08864bac547888f261232bc4fc5309858e0d7c8e252d58436033c98b92d526161b2c26485a526114c8e028931d894a162a98ac04d027a4c462be8646a61719c4337802aa5ab086c06781fd15aa3d8c69ac62d0b4d086e10d92d5088634d296ac0f50fda4b5452380d5010e1fac53593170f7a1f1c9858a711122233c6b78d3314d14c2e44c8878a5ab086c3f687eb14d60b1c1ae931b1a6b187c8e6456b84e20aca10dc0f501aa021c00587ed0fd629ac98b856b0436291c219931c8ad734d452b92d50ad612fc8e64d358d9a0b1c37486f514d227cc332835f24d5086e07a80d5001a086c69a855f2616132a69ac7ed0fd629ac98b931f01ea27641aa80d5010e002c2b58d4914ad15ae98b82c70ad6199443f831b064625dc38086c88ad74c5c96a82c70d964acc18e81f512ed086e3f687eb14d64c5c10d8a571a6a4c2c2b59308a6171fb43f58a6b097e4c2696a91cc9a6b1fb410d8a570fd629ac96a85792399086e3f687eb14d64c5c98f80f5121a276207ac2c70fda1ff41b0930901ea086c9859311018a032498b931b15aa4c5403281fb0ce21b1419286cb086612fc2ac8565148e34d46ac830103721c4a990d2490b1d4c7e44088769ab307041804d358fda28d43de80e70c9a356432388811a6a29c298ec8a110f94c6e0fe931988860c9298bc79b0f3a473298ad30b058e19bc3ed5311a616086c07a8361058e1fb45f48329064e4bd40ea81fd03f611140168bd10cde13143cd930d015a4c42989c1470b254c464f98a4706a61b0c36680fb054e00c4109530f839244ec34e530d9dbe16ba985c7eb0fda29ac07a8361058e3ca42228443233218b40ee421b86c20b1c00580c1013e0ca498590b501f6086c180530b813e03041638361065207d400582c71ade25da7b2c3bd072903d69848361058e1fac3f487ed14e62a447948d2d019207f40fa81fb261600b404f8f6701263a340b180f51eca11340bf8120a6171fa43f58a910fda29cc06484c70b554c261b082c70fd61fa43f6930914e62a447948d2d087607f47b18abea6130d84163843d1ac60c9c79480c514d607f47a9879b0c3e4c1e21e887ea457185c9155305833e06641185303859a0b2c48b5301851a0aca97fc543114a4bfc23c814100a209bc1d983af02b20b5c2f2811ea5ff150c13a805121fe0a2c15952fd86fe11d423b82b10282014297dc7370e66069412b52f986ce2eaa97bc0a905fd4bd60fa8328a5e70b1c69680c91e5237246228bd0856f01ac0348051023e146415b876704f94bc61f683eb00a1232e2c7858b02861504028426181560142105c5d10b9a044c289805083230f340c884550fca0b8c130820b03d2232c0da52ef86de0db401b52ed87ce3902023c5f5008d4bae44c8bf0a5d31c241b68824a5cf1fac3f78a26a5cb0d7c163913aa5c74b8c4ea833d13a14b8e1aa834314394b864f08355149d057e327815f0c894b7e41d8839146d4b765cb868f0286165296dc3b907762f7c51d52d990ae215496bc5fd204d4b56221921ea5a705ec22280c502d94b461ba8b48a59f06ec34d52cd914a006a965c1b905f93c563628f150d8d4b2619792c79152208a962c5d90c9d4b0e1288006a58317d487352bf88be21d432552bd9ba6409c2ca854121cd4aee37c84caa5731e7443c52b783f607b438852b587ba0f6c02852b38df2316a958c85b255f0fa4956c3e700a14aae42c885507d22e5a954c501118d3b2e5cb8ecaa54f0f9c6e952a585fa0e1c18152a3879a38da950c42706494a7e08f805102c60f9c94ec249075d4a6e1978812a5331f8c3f28a0ea52f0ea491c52958142163a8a7d14f13ee1b7c540514f8da21bac4fc4045808a453a894c045225144be022912ea277011489d5141808a450289ec0452279438e02290e29b6f01146db501f808a407a813c045204d3fa60228fe895ab011456a4b97808a2e5a819c04520653d360228f4c8037011400d4f5f808a3d7a7d3c0451f4d30be0228c2e974301145d0492f808a24ba6f3c0451bcd3dde0228f769b4701146d14f63808a3d8a7b2c0451ec93d2e0228f4a9e4301147904ed5808a3b52003c045000d00160228004801301140044edf808a3b7a6e9c0451ba51da60228768927f011449f4c6d808a31b25bdc04516f52bfe0228afe968b01145a24b31808a2cc201bc045006d00e60228038966f011459b4051808a014257cc04515f12b960228ae495fb011457e50e5876a0ebc0b190e497f31fac5fc5293897e1b22948ca7d174a2a72947c0451ea600140048007005e1b22946c6530da219ea2f6c0450bda17a4028528b815a05042c7528986aa16d440c52878b623532942c8950fc2429a669c65519a54a0e13b81d0a5030fbc17f80870b4e035293fc045045a2d6401c527d859e2e0c30d80cf01a221fc2d38567239a493c14b83b70272047a93dc36b1e5149e6338866f123149de022902710ae49d613c83029f2701140048f92a4e721e4938d1a7065949be0228dd30ed949b62a085430b2549ae02281c71fea1a6c2a0913a81b3169406c4d6d8f8a1ef46b652698f7a1efc5c752678fca007a61cc33d18714996324864d0a7615f261cc8930fba30e2931c7f91a29475e30d8bf110ee0a7422391d702ba16b4274864ca4c3011430d8bf110ee110459b85a6a27f011489f525f84ee) (ReplayFast.packedGroup 6 0x446c07a87e914321fb453987eb152230f44f3834f043603449ac891726b607f40fa8f53140200dc67686f126914d6e98580d1187a279c36386cb267a4d6c01b9355159e12546768e97091a14c43088520a6b74c2c36386cd26a14d663f487eb15224c2c3f68a7301a2446c07a8a19187a279c1a7821b03f63304366935926a32d649a853598fd21fac548930b0d964cf454b87e9140228643f58a9126aa1be41e88a88a6ab28043669348a23703d43f48a190fda29cc3f58a91187a279c1a7821b0982444666c8a64987b03242d58367098e3da461e89169ed7131c3654ccb85a607f4217922896df0d9497a47ff884e0ec210dc7e9263e1fa43f58a910fda29cc10d80c91ece16ac1b38c6b098e3a347b492f484371fb43f48a73199622043f58a9101ea444410d81f506ca2dbc7b487ff22ee0ca40058167085e02c4003813d028a18643244b6f801a131c05885a7009a04f40a288038c3220062be864e8fff3da419480cf122d086e07a87e90fd62a44665809510062864500821b0cca1f2c3de8f6a84371fa44f380f50fda29cc3f58a911102332c8888a65140200cc40188010ffe28643fe888f153a17d42c5848f22362dbc0ea81fd03f6086c7f48917019e16a288dc7130d1e12945bd885ca22313045a98acf01a2033c30c91cd2616444405881fd085e2d64365804b027a41c423c4d39a35645da676cacf0ab63a5a665c7e9111e3fe454e46bf8066038210dc49d1a722a2207ac7eb0fd21fb407a821b13ce29cc54886bf199633b426485a5098e13048868bd314ca28049aa934726ae446c0538ff8a6af0d5c99b53558b4a4d62676c7e904361fb45398ccb0d7e1fac54882c726aa33b448b9357245133b610d87e90fd61fb453993550d7e03d44f3935b02d24d7c5328ced0c324732676ca911c7a280437a8357058e07f4192835d19da29529afc6bf26b605a43f487eb04362a4433787ed14e64d5471e8a01058e186400481fd064a1b2c363835d0ee64cf437c8a55152e2a2444a935d8e7e37e29adc7e90fd6086c54887ed14e6332c9aa86bf26b30b1c196935783fa3fa29aac7e904361fb453986bf02d64d5430c8bd0a6ab1fa410d86bf19964d343f58a910fda29cc365866f122e4d4e06785aaa6a33524532534d82d615a414e9281800a002448b4ccb8d7e1fa43f5821b15221fb453981fb0ce2332c5e98e3d0b4a4d2c3654ccb8fd21fac10d8a910ce207ec35f87ed14e60b1c3fe8a012502332c9a684c90b4a0cb4194816b000e0a540d381a903820be454487c90f7a1a049a7c48f0b214d3633881fb058e33043658569269637b40b491cd1d9207043894ccb8fd2086c3f68a730fd62a44940867103f61afc16387c90f7a130466086cb0df215a4544934b1bda05a48e6933d1d922a5c0d48ccaa69715a40b5829d000d4a0636686f51982130453246bf8fd21fac10d8a910fda29cc07a86bf269613242608a65269a4d3c50086f504361fa43f58a910fda29cc9a584c114ca03d44f386bf09924d1c52a83550b6e4a0440c534f8ce207ec1af8bd30372059c8e6828f24fd4d363f480f50436279c35f87ed14e61fac548934b09924d1c52a8355098229942db84c72502245c0678bd3186628029a5c7e904361fb49a5534994ca32be2db8caea68b033c2d752818d7e1fa43f5821b15221fb453980f5058e4d149a48a0106be2f4c0b3889514aa4d1c2649280a6931fa410d87ed26924d2e2d38a72a693086c3f493450bea4d229a3c431268d4d263f6821b0fd203d44f387ff100229cc3f58a910982299401984a91f9e162a9a3cbd1058e0d7421791cd06514d164478a9ca683001c99946bf8fd21fac10d8a910fda29cc16386bf268216ba35fc2c726860cb435f87daa6870b1c9a0c0cf26161f6a99ec7950f26473298fc89514a9086e10d933d263d4cfe46c88bea67b03445c1533b8c5e034436085aea66f1bd46a4531f843611143f6931f14e2188444c887aa63f086c22287ed0fd629ac71e82c7263e291c5c3835d02b60c9499b83eb2602228423d533788e64c0413882fca63f1fb410d84450fd629ac71e89f3266e188498f533791221fb43f587731dde1bc464d531f8436111443f4e3d858e0d7c6fd421b81ea1fac3f6821b17d238f4202843d08864cdc4ec8a6b148e28d49978bd306aa1e6c30f89f3263e41b45389339877a33ca99bc21b17054cd63a08d9aa667131c2648005005d4cc60fd8671000e1e6c731532f801200140038010a4ab4a3c8c886b30b5d38f610d8be9058e1fac3f6832d24aa220471e8a6b149a4bac4488a8e9c7b07f47a9879b1c794956163821b065a2fa43f687bd265e07f47a9879b0c3e4c1c43e9327265228d444c8a6d148e4954538532f8fd61fb45c18a6aa65307f47b185aea64b1bc440c52d58de227e2703c73d1ee1086e10d861b1c0e48543f592d50436186c16391cd08864bac547888f2652293443f879915161d04992532da39a033c0fb8e1700554ca6163835d11420c948d3887ca64b1ef43e3884322e20ee49278a3a9c0f1fac96a80f513be086c52e85b70dde4c943f5861b019e0b1c996932913f20d7c19281ed1c0e00aa996c7eb0dde03d44ef8433149a0d54676532b846a08cc13882b4a6531bbc07a87eb13be16dc9948433149a225465753298dde16dc3f592eb151e223c65753278f2e)) (q (ReplayFast.packedGroup 6 0x41b451652078fde03d450e88950f7a481a95dc6650df61b12780c1031e014ace3f780f50fd228bc973879d1b6637c2905c89506a633ca83fc4c90b4d3b7e5678b530c5e18b48e64add8e7a2b423f6c66525651fae3e487bd1b51086e16982d115e103d63f587ed15ba482c4f9821b1dbe41fc07a8a0b0f8e3bbc9a2861f265e07f42218879113222845388a4715a21cf43a0874f14da29a433690f70e661b1424492baa68b21dc43f93071142101451a8f19148d3bbe222862110fd1fae3f68add241627cc3788edf04361fac3b9879b0f3a3bbc9978445268a21ec44c88a114e24cd452353538cca1be4919534584361fb49058edf0f3a1e6c310932ea663059416783b71c8609b412c507f91024cc43cd879d265e111483f5331910221e443b8443088a187c997520b9dbe2b7410d80f524152b1e317862d266207f456387d905a2446c3654ac783fa0cb456385a51d8d4cc6169800503fa48a2996c967120d482e30d9331265a482a998c00b268a4cc4221844526654cc69a282d310fe1b04914532da65a21fc8668ded223616ba996c443088a21c49989333265a0194337935b06461b2a996cad524a9482e9968bd918c621ec9b08eeb080a10f42218445241648f4998800523263fc4481532d91022f64631887b088611149a94edf8fd61fb4535821b1dbe436c52652db85a2018276fc0f50fd6284496d8a8f079a2b744fc8edf0bb20d343e587bd1f0e0b9296dd2db01ea1fac5088add13f2086c5d48a4d112a4cb4202843d1e3228ea996c7eb04361fb49758a6a9dbf4b6c3f5821b1dbe4cb49afc88f151d4cb65d4889514993b7e3f592db01ea284456e89f9069a1fb4535821b1dbe2a3c9758ba9080a10f45268ff114753b7e07a87eb14221fb4535821b0f8e436c76f52db8fd61fb4535861b04353b7e68e8a4c9c6f03241b3832a95bb086c3f587ed15ba29ac30d8edf0fda1fac56e8a6b01ea086c0ee935f1c6e297490a85a70b5203440679199265a242c16887db10fe4d440cd829109ce13941184e379dbe1fb43f58add14d6134c71b806901a2434271bcadd09a63b7c71b84cd15ba1fac3f685a714d538de9af80f50fd62b7450887ed14d63b7c10d87bd0f8e4c9c5458b8325d6033c2d38a8f1216159c16881ed1c2621f498389ab024a220452692db1c6d4d7e56e87eb0fda29ac0ee89df043611142219199242a29742db80390866293407a8a11069e3b7c2d385a9166e033c18d832312164c6c547889110321b34374935f04654dc601c822c9dbf2b743f5821b0fda29ac76f936f8c36169a9b6c1f106593b7e07a87eb15ba086c3f68a6b09864d8476f848326d700349a853618886111400453518b2239cc0584edf819207741b58edf187b07c41954add843603d43f68add187a0b4c168801126da13142419351265e2d14221921f26b221e29a8cc3d05a203d410d936115ba1fb4169801103ea4da452b86ef26a24daa9b6c0f504364d8456e87ed03ea30f43ec82d105a600449b48a570dde4d44365879b0f3a4cbc9b5d36713b20d3c6a453698e0212ec56c536786d64d329acc6350b1530f63f680f504364d8456e935103ea2c944d58a4706921f6c336866f0cca29b40088a6926b230f4221932f26aa295c37488190b6e27641b580c125e94d563809292a637187c8364c3d84364d643f6832d262e21e461e889914e130f61e6893295bb07d49aa8add064230f40058671266201ac221879d263637b493d86cb0d8a089c2d281a7048643f6924858f262a02c261ec1f515ba0c845638443266630f487e86cb261616aa87ec443266643f256ec2d305a22b729b0c1f5043603d43f68a0b26c21f6416982d11222131c365879d219a4c329b0c0f504361fb450581f526c21f6a9b2cd49139d4d8619086710cde2b1c488844326664d829b1c2af04594d869a2862f18794d7e0dd8a80a6b70024261930ca6b31114065832ca5271e6c94953558e0207d42608cc115b21b2456390fda19a43f29a9c89523254d46440935108861114997879b0c3e21da9a8c88103ea223c44a8a71148e2ea487088790c424c5a9a6c4452693031419553418e82333256ecadd2237131c0174add8fb207d43658add219b034498b4c3da68a18b40024add8c3616ba563c321065a48a498b930b1ed600aa190c4452199086e3f487eb15221fb45398ac701a2086c0fe8f631c123d4a10dcac70fd21fac54887ed14e6033c98580c9187a03d43fe821b14ca13045ac85a70d960e3c88883210649086e56387e90fda29cc06489e701ea286461e8a550692086c66c4ac78fda1fa453985a90fd62a442d584c71ed2446c196816b099203d450c8c3d14aa0d2456e8ac7122d2b76338800708720a545218add034d2b1e20287cb0f7a1f1c002843914860eec1728ac70729446e3f487eb15221fb453985a903fa07ec7f45111a6964d3255dc665157533b637d86c699971324218842f268130f610d80f50fd228643f58a910fda29cc61e800b019e0b4c6658b5316de299450086ef069a44449998dc919d944463f487ed26a629ca676cd4913cd0c863f687e914e61fac5488f69098e1f6407a8a1904360c842d387e90fd62a443f68a73098e1b1c36689e7069e4d444f3803726aa125474b86330b1530f607a87e914321fb453987eb152230f44f3834f043633b45a9911099db) (q (ReplayFast.packedGroup 6 0x50fc2e754518906132aa27c08d01a9513651f8ccd1429512e54a8787151d268e8d789151346241aa24ca5b15062a0475c8a68a88f224c503544594722ae451f544386ee0bfaa20ce2d02c650fe9f6858ea11f1bfc847543d874e1f6aa1cd439123150ee4418918a87324546538906a86f245448387471d4950d60ef8af4955f2abc515833114a12abe5528aaea8670b1c62e543188be193aa17d10310b550b609c91d0907720ec41b8833147920ee521883b152d507e07a941f153550ae07a8a8d0fe22a6aa14ca87152a27fc1e88a16a84f223c4428a9a9c2b2a6c70a8a18a8071194a0153ed81124fb2a0fc7f314dd504e75f8a4110762a52a07c08d01aa4fb407f540d9046500e231864ea7cb3a1c421529ba53608b27eac0f51fa94e7e026804f07fd05be0b79417000e4f94a01940f273d500e335869328194e7e9f2816f282e001c21f8e2d073a216c6d385cd0c02044c16a843908520a3c14a8405091e1b34a018b25283e504c9cf9425953a2234529539f910a4e7aa09d42127ee1b34a098867273d508e52583cd141d50869fa8a2f0ff22a42a0fcb2527761c3c24f8051283b06f413e541390ce2a72a01d3e502de505c003843f1c5a0e7442d8da70b9a180421c8429080a44649fb941328054f960b7941727ca001a9ecca1d14524f644f55419a832506e3ee87e51429506654c87e1142d505e0b581630ba150561538a4a9c2b03d45448e15145d501e7439407150d504e433941181ea1fd451553e5a7ca503e33a93faa7cb019c00593e51c59503616a82992817093c0d35409887e110400354078e7e2a52a02d2e31025500e54d8ae781ea2a2452a8ae7145d4ffe07a93ff15115006540914515053aa67548a9ca7ef2c8c9fb53ff940201e452a53fd9d3a20dc52053fb853a0a5439a53f9802a28529fbd3c115394fd63f887f5144d4efe9df8a9aa7e705ac0b185cea7e311142218006a7df0b449e980af037a01429f6c13702394fae33593e6a7d303d440853e785a21f6a0b7c16f00d2002c81d93e5823a04dc2c74c09857a30229f1ca8d14c22a4c75c8a6ea7c328445058a131d7228229efc6cb033e1f6a9eec64508ce191a9edc77526694f66153877527af1d043d953cd81ea4f345374ebd8fba3af29eacb7b10b54f4e97893d186ba0bf29e7c4e50b4d4f3607a87f715194f2e42d846110a94f2654b8a9d11ee2a229e3c68111ee284c0d789faa73f4a647544defa73e37bc53953c590224f0e3ee87df150d4f064158833152948d61b9902e99a71f8c6695119a23248d29dfca93228a2a329deceeb1031368607a8da0a7770de496553b5a76a298a681ca87151e27fc6818a16a77328045448a91276f459450c53b594e22a5475c8a8ea76708140d34def8fe237ba6d5cdab1506196c5404b23905620b454b416f85aa2c8c0b7539f8fee37ba0b7c16f001e40ec9d6850b0b96155c25386450c8e119c9cf53b1950e285c4ff905d81ea41729d7ca95133e2a1a9d6c6130b994eae0d087daa75319c48ae45d395322a546538a86856f29bc5348ca714d905be16a8b230c52174c0b7842d05aa002c81d83a9073a044c2e687db0a16066c66f8709056d4e9e9d387fb0ff229aa9d3ca210fee289a2e9c5d30a164ac22e9c5d3274b0e7442d416f85aa2c8c0b753a3896234520b7c16f073a40ea0b7c62902de2f5c38593a189de19127e8c0f514561fec5374af3a74628520b7c6290d9a173421688810c5210f416a8069080a142c28c8557207633ac1d487db0c8e48743d080ad0ce2066c0b7827d05424e849d18af30fc23f42579c0f514a62bcc5434fd19d0e3f44525834908b14e8e07a8a03141e2a9455c53a1951a2a4c5428a9914a21dd4896539f8a160b5400585d107520e74089885b11561c0c38487db03360ada9cec3e900a14e6e25184f8a1e343c43be87771d6e242a9ccc32f066e0ca488f539780c601840328f930fba00bc01585ab002216c46b253959106219a9c9c529120d4e462a18732a71f059c0b083b6a71b0a64227538b82c2023406d5389809a013c200538781fe38cc746538581ea1b442a95383838e0dc41824f3f8dae1a9a49fc8a71e7e24fa640c0f5069e32029bfc6650b5616a42b2848aa6f7187430c9281800e4a029b9c5390a7e193a64ac74f19294dbe157842f08f539e61648e78993f1f7c64f4e2da076369c2ea47ef8fc238b42c947e98bd63ddc42a8759172e04e40a1903b0baa369c2c940f581ea1fbc3f45119a23229444438a9aa5ef014497892f6a5cf14e42be52078a7e4bc26f8c9d10b6a28823f4d2071be21fa4517937f26f628b4447936f00d24b9c5678a1f0dde4dca9c0c79110fd4dee9b78df10fd228bc9bd816717054dce5c192b302b6274493285b711424dca9b7cdf125ce481c88f84c926dd4dfe316862f223d4df63ed82cb059a00ba9bdc7e9145e4bac6f853798fb20c02676c66503de33b29bbc6650d861b2c37d81fea6df03d46f887e90fde4dbc5175375859a0b2c88d5373a5c620629adcab5015a163c29f8dd3204e4d160e18304a567169c2d484c9018e4732903c7ef01ea481c3f48a2f25ce1e746f8861b10fd481e3f487ef01ea28bc973879d080a10d421f8a1d14364acc439920713d64d141de920aa40f03d43f787e9145e4b9c3ce92b310e60a6421a843f14364aec5129207268b) (ReplayFast.packedGroup 6 0x5140a38302a97b49a4508548180d25202a5dc35f28dd52e651a80b713a552de9789382a96b0a7443b446588c6119432654b3834e018a901c8a1240552bea5794b1911e224c52854af94a6225454c54ad8582371aa55ca6f145628546ca89e2a9530d84a375469858e51a2a53c16702c601841698092a94b3a8403054a387860ef450354a1951e2a645fc89fea93f28e45ce8a4a82df17840b7549d83ea1b2aa40c06b08a151965168a53151e254c4ff5437a35e00240038005286d50c69e18a850fc62a62340c6810bad39aea0388409347193423188228d0304ec0b1811c82df10140b789a30d0239ac34393fb22de1274a0b8b0728620644032891b122e20aca3286f70f4e3f3439a4b07a86221d45838734a86317441d38c16a2df0f041f383e90736014429987389f9b0e9460b4ec3a27e0c0a735c6811cd6216c1f383e9073a3f340284e6ba862505c340916f1cd606444d1816f080a3b0c24a890700ca245c48d949d0022503437e9480a81b245c3f9891b10565032a4ec19122193b0ea0b8601080a3f6476185d50ee615a488883a9235e20ac39c866d23321fc443654318c2a45ba735d16f0c021a044d1816f080a123c14e8429087e0a5421c93fb20be39ac76194210fb2046c2898fd9076a13bc94a913f0b1e029402883e702be220445587091a0646049dc516fa82e1a044d1816f1ae62c4c10585d10b9a018c4838065049a0e747ec885b235e45bc48b94310e6a19b4a40c529233150c648b806300ca46bc2028773286145be0b789a30d022c4c6b9806300ca505c2e8839d10b646bc3668d7300c6505c032802d005e43dc8cc86530fc6123c8b75431a7e62cf47c953f38dfa1e9a761c73707521752735c29d1586018a340c9a302de1a04343869327f61274a0b84a3094a39ac9f98681093a05bc251941713461a1c9fd8693094a39ac7618005247a101448d88312862113422882e928cb00147c980f528e939ae9fd84050ba217347358101023a146447d804b027204d491c885b0e6a246c4189465089a11449e98c09130551962e6851910e251da9f9c85527aa5192735ce6b00091a06a0b868127e6216c42a8bdd08c25196439844ca7e71a04a0b8bdd27e60014a1f903aa7e71804340816f1346505ca188451089a1014a40849528ca246c0328917265e3a7417487f327e552067ec85d5023a01340258cdf247d50c6a0b8fd78c2a2f76a1f85d08d0305bc4d19417091e0a7414a828f27f62f745618fd70ca21f64336851300c613c427284ef252a163c9f680a7010e02942e885ab00a2180430a8def0d021c240e7827d2862057c4519480a86322a4a1846818b1e021c05382990d9a1a0442a93d511021124194949b865e500c51f8a9b1eb22942a01c81324771f843ef8a0e8d03029c14782990d9a48ec22494030e1a523c11681a90d02524e5428a9b153214a45464681a8321a04409943d944a0d0c4ee523b810e029c1478295053210bc1949481044e0e3a5eec29d1dc248ea4d1c9a317ba1a1ca1e8e2ca8eb245ca06c60127e750ec43353cb8f0e4cd29dfc7f928693d9658994750b99064600285612031062e0c5819097bb3d949e58f6527e6268c5ee84a3094a4efc174845100d615f49eec8a928194efe4d184a5093a2f74a098f6527e61a4c0b784050d9a523c9df8451292a018c685941927ba18044339454a68328fc549934115315156a4a8a9b28d6204a9eec9a31eca2f749f99455277f523c251941327e61a1c20293dd0c02524ca158611277e219ca4d5493885e524aa4dca9714ca2a4460d8a729a174bc41668d0aa8ab11440359454a7a70b1c9e95499952a28b45478f2713fd525ea4a8f3927f1525607a9411153550ee309928100120014a1d91aea927184ca48c7a523214fe651f8a9b27f227f26a5c0f51a95522ea458a40a91f509c54e8889153152365208a9d2917007c50b4f7b9ef6286245bc465116d4d069a08a14a9131df451d5487a3a2173aa42ca41153a2a644ff8a1701ea00525eec9a30d0e05bc5ee4dbd944236f44f95483a5e20c0a5eec61517b93d969f989a30d0e3d94224844d00d6369ca41885b0baa04e47dc811ca9074fcc7b2844d02de0a3c14a89a30d26127425280630b1e520605380a507f609f4028547f910a224c52a547d946a499c505547b81ea204a7b2c9a30d0e05bc202849d1c5a04045ee88730fd21f6ca0982b9012224ac48d8f6511f551e65238a451d7229329f9c0691b4e4fca7cec2bd1f3951de2be864aa8832a743f88a8ea72b01ac2234bdd8fb617442e6809128e9268e0b78405282e5104716811b073a044c42d94750b9a268c2148427085a18446f98bdd1152265a5eed3f70c02184c9409395235d268ea20816f1c5a046ca3a85cd073a216c1d39417091e2f744d1844f00c6121c3ed502583be40924d1c6cd087e2b8400489a297bb18042028439087a4fdc3098611250246bc8c9932f110e2f72a3acda7090a0192a39d3ed1e9151c688d85aaa8df0b1c1805467a532519a8edd1db14094f76a0b94531b4e155c9ee5211a4222842a36ca2d142e29c46ca89e4a8d728bc19b8a18a72b4e547c9546986ba25daa33ca870fce285a5dac0f51769519631194638012001488654618b52517e2d391cd019e130c017545d9c5a516e9f68ceaa8b31394a2854579eb22a22a2acda728a7)))) (q (q (ReplayFast.packedGroup 6 0x31ee7eb948f05561a1c37d8d6f18f555c61688062aacf28641a48a54aa2b54549f64ecf9fae22acab582ab0d0e05bcab38e5b094a1f6c2be92db1d9d559e7eb88ab2ad60aac0b784a5275a55b42be8ecf8b1e193c90e80f10142039c19592b700592db6163835f05f90fee7eb82ab0d9a2db41fd8ecf0df6523c25292f1292f5064a4b4ecf87f62db47eb82ab0d0e1b34ab58711094a4bc49d6956d099a50b43ed8ecf241f022c2c74ecfaace174430093ad292a523c16c95230ee63b3c51f8a99153620c44314ecfa8325254a47858f028602c4767837d1552483c19b8c40a85b1844a165567827235c2a4dc9631455521616582cd28fe52121fdc3fb16da0aac34386cd0fb60b2c166947f00ca52160319542a85b1744a1685ac96db3f5c155868702de559c5b686fb290a4bc4163835d0a660c9435c8732a90b523c63dd419290a1f6c16882d31ed203d448c4b6daace3f5c15586930d0e05bcab5871118f64e249d6956d2ade526c1688b6caadf0d9400281f120c20abc0609370aadb4eb430b95150ba131ee97883eb058e14cc39c923f033a31eaab5c4a305553da67b482d105a623ec9338910a75b14649d6549ba9664b0c136949aa9671cd48d394b30f4d55a630b90aaaacf0aac1fd8d6f07f64e7c7eb88ab05561a4cab38711297654640a180ad0a3215f40af556787f61a4c343816f09de4e8432786170c2604fc1ff815f04da52a41b0873501ce469c195552780720e24116531196162782132c7b904ca1ec2120c397072a0a0c12050839062549a7ebcfd70c56174484185330556056403484a32621552e00281112a960142ab2c6152a8155761e68a30aa873e4c8d791931872447a5b6cd6b05a60d945b64e478272391a5d9c0f5176536f651a8a21148e101c6de5535951e29c44a18a62a1d7050c875549b80c6095aa0acda72a6218a443e533f947e27f45468a5112a628aa0d9d33f03655036a0a89f6a8070b045154bdda3223b1c5a642ab855617ac5ee8fab1fb213bc30b90030ba13b8e3f382e497bb0aac2f5816f0d9a5034aae885b10aa2f7487188810c02184c3088ceb283e54640a185131fb2014481384f104e609dc13695430e1a526ca91925b2a1e1f648399403147e3b8c54d5403aa6a4a549719402a937469ca4d822caa870aac2f5885b281a2f7467595190a26409c30983b92a8655940028007247a260c7c98f95128e241aa9ac92b12164a14488550f810e00aaa06d50f055533465128a29194e28aa155c5e10556185ca7885d109de400a155d5352aba523c2f0943102de1b34ab186130c22507ca06870b0e1a524c9c984f109de334433a8063093e163c94a9519014e0294395873100a20aac14f81f11022204cab08a0b0b6a273a668c5e12726541c2899493283e523ca18858f2a3a0a6c1488813065e08b4ab38051036e33440315567827a050c327847311555476a8385132a461cd4123951caa0f1ccc14b8738a81b54d4aae95630c22507c309948f0bc250c40b795430e26127cab28005239a001c997923d2502503400f841b1222248c1639506aacb19b43ca95230e6a091ca8e858eaac717845ee5561866e0d3c4e8555f9472360c512555d8bc21854a7885d109de191c0ac8bdcaab71df451d8ce1144d5566a7d8812aaaf06dc1165393800a46bc8cc800727264a02aaac24700c6554e0f581a6a51b00149465551aa46018a946d1af2332001c483874f2519553e0db81a6aa2b019c3d39514aa2f173428c858f17ba545caa6c0670f4d552e3cc9549848e1cd2aa3c11700c14b6e16992daaa8b1d3c66655438e02396c3368fd9094e53c43999247009a1e540b294e8a1b34e043368e5b21b218ac43790f70e6a0a4c8c84ad595aa513e0f88325065a0daca27554190fe54c42e6553f83860bf2a9ec6110b4d54ee5428ea3152554e62948a24aa6f2abc57955358bc2539aa99c2cb1649539ea738e2d2a12163aa98c5631b4d54be3098006aa5b2a243ef8a9aaa572a143f38a14aa5328c42098a1aaa4f0f0c1cb55258b56021c88655238cea4b0c39a5521aa32163aa8fc6170ba1545608681172a2a0142a8ec05104ae0294031551b8b561f6c0678675005554662e695090ba9545e2e88bdd0f420224a8acf5700c1544e9f68302a3bf36c48ef5511864e0c9401581f72399543e2f5950da9ce542e7168f492a1305949f655078fb61ad4196550593b216c44eb5503947e33845155501a862204aa7fc1fd06592b560028ad51ea60cb2a7ed1d10ba953ee5528aaf140553e6520841b145953de3c38d82a9eb173c323815928a553ce51c840d149553c67ec84a70a7e1732a77ca41081a294aa76ca3d081a293aa75c1af142d50de314862b286250daa74c0050239528654c89ff145a0d04a5054e78b9a2f740348da6a9cb101c52554e390ca53863be87771515537e1ba82fea9af169ca6b85aaa99b0b24a66509b88720b3c84d54dd912a294aa6dca25066e283aa6cc24d0e71535e31191cca9ab1f6c16b82d52219534e031844ea9a31a1c3ed54cf9d8216b2a66c2d5039d3b0e1648ec2a997059c8e654c98e8228a2a63c7751b3552f6a5e8a18a8fb51f453954598d0e396c37d8b030f22516461686caa8ff1f6c75082cd00c11a06006851b0d015096a3f9424a98b0a3c11654c397a21b2aa60c7730d955216a479484a97f) (ReplayFast.packedGroup 6 0x372a9cbc16f05562fecad7858f2b5a029cad88fd90e2653c47d586150c2656cc489891b272e245aad9c2c90ce206e40f7940aab63163cad680a7015e0b24247849f227e01441d7824d049250e2ad7c58f2b5a029c05782c90e16127c89f8051075e0934124959f0c2a3d92ad6c2c929a156ae00381f7281556a648c806300ca0184946540ba816001aad2ca5d0b6229aa685c7332a0e1e9a155c2ab1a1617acad1404985820122acfc06300ca01849c9556d951e2a1c4ff8a2d2a2f1df403b4df58a5228e2685c2ab1a1617846758df50dfa4edaa8ac1fd064937d66758d0b0bc237d49dbcfd92a3145661bf88229beb0aac68585e12b3e123c36684ef0e1256946fa945d11520ba46f7864f030a4edc8ac9514a76f2a2454e8a012b3a28626fad5a505561c242778ceb1a161784acf816f284a4edc6fa80a5027a193c323881d0c26185c30893931bde018c7d295149beb33ac2f095872b3e342c15587092b4a4edc9fe9425093e13bc67585e102de545cab693ad0c0218449c98def1d4e5094ad08df51f4a1f64ad3d50f21694ede5448a9d15224edc50055a599d6029c68585e1093e567cac3956d275a3a840319392aa2b5474a299596a2b32214a7c946c9a17567c15586870dee1c1468585eb0fd2216c25287db22b222042c795870286022c861805115e254541688f570ba2508479287730c0237dc51891671435568e45188549a171784685551d94822a3c7a18a2ca8a7499c5088f4314054f2e3be86ac9ed31df46154d0b894a0aac38187050dee1a1cacf8d0b1ed2539c17490c30afa163c04a95150ba25474440864f0c220614a29888514c627fc5388a17145a4f2c4f25453a8a629caa8ed0c3099a54f4a8e4b2b93d22cac501551da18654542e88601012a50842be88a92ada193c0c1818501620014a8e87732b4629045478a6313fe29c454e8a17145a27942588de50029568ea108e9d28fa218ca29ca0114ca286451789e7279700cc19980b70b6603827b4cd0b094a0aac38286f70d0e567c36694251ed2514c9e5949915394f2ea108f252796499cac5ca1113d2281c4a98a02ab0f54647168da7290f01a49f654538556567c34386f70e0a342ca128df4a79727b451d8a4314624f2c51e530381d6208a7b4d4251bea430c2c795150ba218047b48a9d14a628b49fe8cf69ed3508474e8ea71e4937d63ed82d105a6246c8868def1ed1342e25282ab0e0a1a4cacf8df506ea342c9e992f1060a0bf405682b92606447416588fb12060044491890f0836012619f80489beb0aac37b86872b3e35acac38d310e061bdc2c79161015e37d4a4386270c46494426685aaa82715f4034855b28a537d6a0986f72842509438187050b9a1804ac58df51e4934c6a8390c31a61561e15586870dee35ac38295871b4e01a42b085570b1e458405781870c8d3c965218a911e4a2802ac3ce251d42561aad0c81d06de057aa43d4870b51567e0b79583055556763a78ceeab371cac3ed5599950227e452689671421565e51c91db1a9e28eaacac94b1459564e3f19170ab2327dc52589531449563e163836328de1f6c0cd8976ab1b254c88f558b946628ec51a8eb9147956265268407144d561e48188fb124624ac4a9890aab0b0a9c8965583913a4192ac0cd0b29060b2c48c557f9d3a2112abdc7730d5955c6a51955d1409550e166891885571784155550d818a4732a6ec88110f5526e44794dca85b0184aa143fb9aa62942155c2ab2a1a0fea7ebc6110b990aae15583fb0d0e3f5c37d942d13fa438c51f885b077221544408a510436526aa16cfd705561bec1fd86870d9a216c1dc88551102229c252902704363f543f08a05140e27a44b18a028437086c3ed4fd785563f5c1fd885510b6128c44086930d0e05bc366942b2ad612945bd942d147e2a3454d955994a252f63be8d52a85b215442d8b7b204e50ac440957b2ab250b43f08a07081a52f2aacca3b140a4a14518542d90aa216c5bd956d21861334a16902728562204ab8942b2ab155c68618811102654141978f4901560284aad80512ae25552abec8371eb23d84431557b9432559c620556b89461c42ab4c32501d60cb2a82d5050bbe16d452b520f90ce483ca76555b9ea64734195520f8f0e483aa4bc565099952169788cb8a8bb18449e74f79a43a19221fdcf7907f65172a3ac08d005550fea87858e9edb3db4521520f947610345264f7985563de403484a3094a15f4ab44f7985563f5c1fd84a300d2369c252857d1156185ca1f85ce98f7556c4314bdd95361f7454e43fb9fae0aac349868707f631ec90784a5290a1f6c36686fb1cb651d4a4794971a163a84981937d17ba23ec7bc8922a90b1b3415586871fae31ec90786fb291e51fca4b5475a91e525ca4292a4a87f0564325520f9fae31ec1fd82ab0d261a1c0b786cd2ad61c44252957b2ada523ca1f85d10fb6483c3ed90c3292a51d4a0c82d92a46001c3b982912aea01440c18473065e204cabe5475a92a3a84a3a9302aafb28fc54d8d83145555eeab693ad0fb6521490782d92a86068c0cf9523052209f4a93957980a255de0559320a18714648615575848e55be156827ca8eb4ff447d80631246106ca3a4ecfa58652ca63dcfd705561a4c343816f2ad631ec76784a50e224eb4ab6956f2ae60b4495b92c3034d55ce015802d21bd)) (q (ReplayFast.packedGroup 6 0x44c7d583b90322269c0b7890b164a40fc314800729a21f6c0cd81a12392123c86c87091a0620b45098a8b150645944fd51c9a8ce0ee424790d90e124f9468150d9894e1c3c02784031e0a0abc1bf9370a07f0aac0c88ea509ca37a42ea83a102de269c1dc890b164a180424786cd29a223de9fb93c929c2218ca2087f1151623dc5404ecf9b124eca485cde9203224544888065123620b43f28ecf12164f92752c4e503220aac4d3816f10b63a947b295c505aa4a72752c48f1bd240647d590d90c523a9416a91c9000d3a9636689151222246c3f287411d4a242e48a874100c61b3437b870512161e8c481877510f2366c81f50d99bd23eac76782d52b913b3e6f49019091e1b3448a891112361f943a08ea52032245c36686870dee1c1448589031b123c9c49144e583220aac0b784e523ea2c4c2e685d1041643645938119074609dc767959b10fd3b3e28c82ab253619d4a058ecea537146403191350e6a1a1c94d51f58322568c0b784e50322560c8c1c16f055655948fa91832032555494dc66d2b3d460e8fa816f055655940c885611aea3f6437e91830fb547d60b782ab2aca064434386f72186460c60b44e583220aac0b78e1910b6139458985cd0416018c032824d180a560c89ac7a727e61bdc7ec44e582de0644ac184e49b170eac39c44e582de0aac70c819109ca34c480c85d52b3e19b46c587389a63172c7ec83b10dfa0b5cacf44e582de0aac70c81910d0e1bdc38290c31b1234c429985cb07620ecc16b824d04a6018402882b323ea33ac45490ea83230aac0b7929b0322139489a820b21b20f6ca57513591022154853c615291d1396440885d20ca523a0c8d29b09ca0aac4d3816f0d9a429ca5995652b8e06446ba90191232244448594591cb9064624795550a664abcab29419032244d4ad455c789ca52cc0b782ab2536429cab289a7091e571c6ba885b20325064ad455c789ca52cc0b782ab2536429cab289a7091e430cae390191a161ccc48c891110de1f8442e95a8ab8f4a6c27294b302de0aac8539565134e123c2e5885b0762506416b95a8aacb450c2e58e1e9aeb1f642e58d749c330b5470c54b3a14e4a6c27289a7055605bc36686870d26430cab295550a664abc30a8191aaaa172c70f90c323060edc126825300a2050cae394b30321571ea1594191232571c488518385ae0e7c0319182aacb0f04ab28615283250ac68585cb07620b5c91289192b8f5164409556585aa095471181a6aaab17541d187389c3f0b5470f54b382d2024a89ac62b05ae046c84e8190a14f4a6c27282ab134e05bc2478b130b9a174410590d90a3204641269419214e44d41d782d51232018c9465135849a04645898b2704ee44d4a5986752b3d44d6a0c8119226a4a347c950a7934e4a6c86c94190556082c1268b1309ca05bc34386932aca429c1d7827d05aa0b3c1588919121653ec55e50a78b9a14642e881190416093439a91a716262c9c1ed95552a9e24ac7c99199214e260aab2c2ab2536082c12689a721b2506458984e502de55941d782d5059e2464485890320f2248aab2d29b05562c9c60b543b83d60a7a94dd5652536220442a948ea5371394ae39565055650ec4d3816f253637a47d595cb10b60aac0b789a709ca571ca1d9565253637a42ea81130e163eacae583e7093e0142ae5c2d5091e519c9fb85d327ca0ee4ae4c3af2a5f093ca97529b85aa571412483af07ce09cca49870d036e1c2c278942b0d9a519c3ed81a1253555960b79564ab8f0aac343915d287557162e685d10a66570e0898050ab7728a42098a4eab6f2a4c71c8a98a8770aac4d3816f0d9a3d946f490191f56246448880630fc2516407a86151026220442a943aa8b300ac016832f066e0cac49144e5855605bcadb8e5b20be139416a8255000e4e6608c83b689cb56dc33682ab09ca570457887daa1b30aacadd820a89cb56dc27294590556417c3368e5b134e1b34a33948f21b21c047ec84a7248e40647d5873912322444016802b075603d49cc8812a1b356dc2729459055619b44d386cd28ce4364ae0c2d70fb54366a4789191222240c799c0f51e65139672d816f21b21e442728e1309955166adb82ab28b20b5460b5459ab6e0aaca2c83c107ce0fa4adac4a500a15166adb82ab20be19b46c494590df6269c36695b4a3eb1804940911f235e47d48c955b5a91e5064a4a8c1705ae56d2a2cc16f0f22384ca2c55b7ab6e0aac716811b275250e2adfc5650ad21b2aa1cc48f287156f616a940b8ce2502c0fc8006ab6f0aac0b786871c5a046cab295b6ab770f9c42d55b98492069aadbc7db29230b54a4855b59e722462ad9c2bb07a227aaad8ca9114ca29cc517902b13cd56b64428a90a9d753ac4ff506591024192a48c06300ca0184a4854498eee2a72a00ca4d0826289a70fc255076d269e155816f0592269c29f85890bda44fc70f8ec2a72f1dcc5f24eb7944a292c2099400934f0aac9cb95ad17f60b242478ceb014e512437f87db164a240c75b8907134e246aa24d39719d6029c057816f2b06458415595ad17f6123cad88fd9094e53c47d58fd70a72184cacf803917f60b243669143000e093c1d783d905f60bdc0af88810fb61c3c9da9407034208b415094490fc63aa4a7087b2ab630b2424f913f00a24a74acf55af85920f6491a4dcb8eea) (q (ReplayFast.packedGroup 6 0x598e5408a8f14222934b30c82b126d597e1a489cea97b294ca5e8a40acbb04f409f82fe9c2f385c88e565b838606e42f695d11626567ab2cc5e30af61912b2bc52914e156e616a95b8ac8b2a2454886532a5a5912b2ac2d507693d560b58f54aca70a541d856518bb22122b27c73d1a0d593695a842908f1592e1b881c3045955ce1b28afb19ea55ca57dc2d115f53f867f08a04ac9317847eb8fd92ab1591e95a9620a90b0b2402783e1038652145b68ea4ac8b585caac564382f64fb2b20c3e103860b2417e563f8eae0f14474563d80ca147ab1dc1b7049609f2b1cc37d2c6f061423e56358ce6146c4ab56338a26450ab18d02710b158be8b88a50aa770464803953a9dab19d416a8ed4ac5b450c70c962b8a264ad2ae5c2d72b9558a621d84391f25082e2f6820aa83b092ca0e4c118bda3042b13c2c9227e5882b12c07100e611627cac0051f2915262a486a6a73b5884976939cac47409c42d562187620ebc089961cac3f1d5c1e788e892bf19cc4af452f8a5e19eab0ec24d00a1586e01380250d5558662898544ac2f1b342478cff1c292d9e1358b66ac2b02cc2d656138aa21202b08c159026a061ab07c4051675583606784b9005d4c3e027930eac174b949cf8b6cac130d4c1aa89ccac0f28249428a4487f70fec51f56058bd6162a4a5c9fb1452252c5274fa7838e199c7d3869cac07030401555a7858e1a7418086690cd6569ab00c6910eb644eaaffc65d0d4d57f62e685d70bce4742afdca09066e287aafcc33f061d57de3338d6a963b2c745a755f5869a0d5c4e755f393ce57c62f09160abdf1a3c70a416faab21a3c0b74c8587863212af6c2a7208d57ae95a87feabd3285c9428a52abcf285c19b8a2cabcb578c4158a8f145a294c3be9166abc7219c431877d280157861ed826f075d577e2ec8b04abbb55943479558abb7101459e47ff859e1ffa752cea5153554ee2f685d095c354ec57055d994c612c45384aff87ce2bfaaebc43b0872001aaeac5e510b545a616b9168aba7176442055d18ba21734089850f00a1573e2548d14ab9b345454a55cb823655bc58955c98bda162aae3ce150d395716322846f0c8d53964a894e503954bde1b992f69f2700147c955bf800e0024002932f0b62244a89bc2cf226d38be9fd8e2ea3d747ac0e550d1801247348684811902220643ee89ff06ae2792ad4c1c91d8555be80385ecaacb3854aacc5e10b15550665789e4aa77145403255378a2a0022a89cd2f076a0a5412c5503951e27fc54c8a5317f30d4c5fc550184ee100aa72c277076552ce00481190bad51e652883cd14295166aac8a3e9d5f3abc7b6543b93e629ac5368a2103be370aa1ac0f5151a1fe4515542f952e284c6bd8a4e9c3b3b0c164826b1c39502e017802b0b594fce1368738a79350845488a01152e50d451753b3a56a0eca689c7f71a254dc623c881d08e54a7651989f114ba287c4a58a449d9f0a5c76751038f3a3ea270ac5e102dd064670a8a9882df06440068485090e440c0b7929ca207216c2ea8fab0fb60e84881416f82de064424284870556539a98fc37505f9265e2b487a491ef184c30b80088ba751e4527416f832212142ea81130ba605bcac188f7132e509247bc191090a3eac3098009090e0aac0b785d32b061754089860111ed242e6f78fea91ef121c241848f0d9a127424a849900a223dc122870f0fb60e84a66827d0522242a47bc6ff11ed4ab61d7828b08e940fe95a903f00a1265e454800d132d174e0c885d3253b12142e6520f91021922853d1032a2538564998a848ba70644242800d0ba638542ea8fab285d385685386151c293aaea728a389c2b064424285d50ba600347558135009a3eac0b7849d1c2a22ac90784ef0c9d483e4558613100138560068eab026a440c70a84950e25385636686010c261844004941f055e11cc197837106ca483c70a529b81ea5402907d5012a0547d69078862a393264c54d888d14a1264e444931e8ba7174c0c88487090a17544c9885aa307216c24c92ac8ba7429c30a8191090a121c15585d51f56174a70ed13f075d174e247849d2862501c36685d301ea54ea2e9c49d091e174ca18940727ee3884089849900a2127424a8713091e50c4a03816f0d9a3874a9d8613001209141d782cf10260b24a9b4e1d8562184c004903f044e387423a50d9999e139281fc2452add3b3e14986ca9d4b28ac2098a509a63292c4798a24964f06bc6694aad955a0cf41a089ee934f16c4523499387421f6a485c28d0d95172e0ff95be89cb293c4798a2885573eac8619507001106460b782ab0322139444088550b962c4c2e695c510f6242c9d08f651b4e3f6416a8b25049201ac3498ece92170aac126816f284a4a6c1ed8e188b9706440b795830556139444088550b9637a47d59019134e05bc24786cd12160b5459294250f3e184c003824f29a2519c4c98d03110a3aa24c9c2af2875172e0b781912b0605bc155956509ca06448c194250b9634c480c890b9236221448b45cba75a13944408191055605bc34386f70e06342c29985cb19d615f41d8864f05ae04f44c944e583220aac4d3816f091e139475283b9121617342e88f652b8a2c9c6d383a3164a0f9c13b806b1d9e53c4a3387091a0655049fb93e49d9f1a1c3828ece92170644ad182ab1d4a13946f485d50742) (ReplayFast.packedGroup 6 0x4e9c60c929cad9b09c413b8478a0cb52bc832968f911e5a3a6f3c5eb1bcd5a263b19688ad475a8c43e56cb911e2902b64c88f152950e6b539438ad8f0ccc50a56c59a7a2852b17c8a12c5d5b0e2f085ccabf302dcafc56c1838a09f29c8d391131d5afe21a84371f255af63b281bf0d395aee0e4869c9297252c54556b9838e52eab5bca4f067a28a2b5ac77514d54e560349394ad6701a40068515023a175ab58c355139d5abe366947a8a5f14b429756ad941e194c50856ab83862db2b54c5630f455a9e03480670f455a964508c62ad471784b334e5f8f2e397ab50c5ed24561732b4fc1810c8d5a7639781a6aa97548caa580629f4f0dc47d34d858cb63612b4dc51912ad586643d829d2c315a6657c826d07fd5a5e5258c3914495a560ae816701f9527e699949ead270014003874f120d5a461b881b906094e462899390ace72dfc2f0956302b259cab47c435086e46bab46c2b108e55a0e21a887cacef1104ae58060ace3174432594e982b204d4a7456678ba2164c0b193ecaccb199c9fd873521f21a72ae4c5192b91596e0038009120d55be2e3956eacb33f6c2e65645888621e2b0cc445235d585e30a85e70306192aa73c37d08f5521621f8ed500c542b6a5190aca8bb17448b4d3ed0b250aae339851b055535f608d8d7d22d108a61bb80ff04520c12a1cc4370c5621f294bc0c30055456e43992970bad42ee126943915de245a409d5dd102659127a5c1a9133d204e409888121763044446893b14a130464408993127717948c58f4a90273044aee88130e1642ec2f58a85247645844ee8ca11502229c525945d06aa29a42da893a994317ac42c885507ca409c2a0853718eb54642c94c1190261f7caee870b217617ac3f38a15151a1c346759559015e38542a096710ed62a4ca7394852289204e85d95dd0e161c34a158813150a2a043668c11150631d44ee8ca122b6283a650d6772cce292a63acc751496599463a86cd06ee2bd40ea8a4b228a328420294f3144a0b241924c118d9a3044507965b150230445078c75250a292a608d6711683012c608481390262d04b0b90bb0bca5a0aa2ccae50be22bf442c481390262a343be9617168242ecaee870b285651645728ceb2ab2438c7d180a5092a29445bf89190c02354c4358a3f080a387aa2cd0bb0bca204c54695dd0e1650ac70a961910b6438c957945890272d04b0b942b0d9a596485d961716821794409968399d65564b3acfa31c59204ea1590bb2c2e2d04b3a86cd10264a141a790e313a959d64e786cd21c6599c50356599422456c4ef54fb940a0d3c4e95439849a45a25a0d0bb2bba1c2c3868c7516814a5641b88629a33046c0324c7586fa00d42f288a7030a31843248c750c26185c695936f23992d0694a96831526294454694e12bba1c2c3868035217650ac2f28d531a32451451f8601080a3a9485b82cf16820ebc957857b2cb2213c70a85452cea13da5a0c83304722d0294ad5652bba1c2c85d85e50d9a50ac38696172d0600d494a95591026127c24a832f29f61daca1c827904ea5a2e0f6822cad1317bc42a56878a36018ab42c27704e608b2b41d0bb2aca59fc57256818a264abab3fc0ab19d559f6572885aacf729341a48a10acf3354c51f567787de229c65f5617a17657743858ceb2ab202bcb388dab2c2d59d6285850f09a159c62f28ae51c2a216c2f29127204e213cb0cc57b2c3159b642d944301522b92b33c355102557264ab820aa78349742f650bba1762a74aee8a89291e524ca18870d0e1650ac36685bb10260cbc9e09667143251541a789e7030a00d407f80fd018a1784b3693f71d3a4eb42139281055e11cc95a83db2b9159b6197874f129a27246668f8b1086210452183b907aa3e5c21382cf0ffe148c1d7847304d21e82b33d42b2bba1c2ca4990bb0d9a523c9e295f113ce16d4a2e8a72a783523c36688131156599cab3511d956a481c24a911ca40f2ad48b09207246942eeaee949327822a04543877d1056451c9e095dd28561c2ca189493291e42ec366966d141e596c0c286010bc259cab36d3c12bba50ac3859493291e517453486cd2be227742da93c4acb7456c4ee53c1a176523caee949328621c2c386942b0d9a4f04547882b2cb65174535967114224f1440985b5065e0cdc2f089df144e061401a80fd018a451c3b994e1275a59b48cc5671a78250acaee870b2926523ca2e8a6b0d9a4f142da85e122c2277ab2dc6cd0c02517453593c50b6a1784b3a89dea78342eca4795dd292650c4385870d28561b34294877d2cee4f14409832f2cb6595c2da85e113ca45840c28035142e03f419b8a2d018a00d40c285e122c2451c43593c127fa10149d691cd055e07c41168473250606dc95a95c9893e5722b2dd65b13ca0d3cb388a16acb71844197877d2cb559de29490bb291e5774a4994310e1650ac36686010bc24f144099671142e0d3c4f29675830a59ce32384ef2ab159c6af8945d13ca16d4b2b565b830a00d485b80ff01fa28b404380c7066e285c6c185a7148212f425c802f2cb64734b37c1eb26c559b621781f1055e0a7c4b5822ca8bb5174aac566b866e328ab34c255034d598e33a81a6a17722aca4795dd292650c4385942b2cce598c3669669149642ec50756698a5257a2b33c5e12be233ac2c580af09de057ab32d285141d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e2e5408a4b13ee2a1c54194c78db6531a75bceb715115e26a70886a9afb046c6be85d70a2644fa597c7712dd22cbabc3c40506215e16026804b0ed95e0e33382c9038259a248bd019122d5e069ad8a00aeff196cba65677859244fc8a082ff039202a4028515b8d3a385434c4e5f8cce5214b3b8441265e18a472f85190f2e21dc3ae915aacef52148609677265d5df6a4290c12cee46626cecf530012473488f91371b39456e5a1915b0e755dee8038258aef30b3c19255ff945a463453144b38fee12ccaff57778c56110443d5689912e3dde7bb9689255d331e1678cc6aeeb009c011902c95ff215457f8856aee71104b3b56f7adee59dcb2d9485a90a0b5c08d909cacef046470f9676adef10fca04844100125bdab3bc0670c565db4b3b5771887e11048c9576f8e12324abb6c51b296552163cc8253290a19ccbb5c51b0e755da64338863080a1dcc76a5657acae29a2bb3d53914595c164519704aecb20c441b8a9caec714a4525576183be57e2aa1c1c70e0e1a6c89e926b092e550abafc1c7227a08dc119828d040d479e15c91e723bd5d761658062a6234c44514575b93de4d6c50e55f7abee5b4abacc32b2eaf0c94baac2d301a930f61b58c3caea70dfc413575195121d6454b574f8e12207aba6c6d915995d2e536932f237310d48dc5749800a00240038912ae8f003400782d8ae8b00c426e51a9856207148d44b4b82f619223a8c75103622d2a946c7f519553afe9e1928c995b3afc65657438eee5b3a8b7c75922dd4a7e005929ea3db47b40e8498786a6261a497c8a3125d569e34395a6a9230b5ca4852a391264a8a9efc5eb27bd2b1e2218ac6a66305ac998485390a638a2747c3ed1d1d5d064468fc0ac3f221cb0f535b8db64efa640c7e1190148a61bb935a919744a44654f2185a648a256fc3e315bd31de3f48f20927f229c49f8c7716f55cfe3c8889d10ee1854336861f10f205ac5e886cb23220a5439d93fb0a6e48ba021c0750085514e9fa9452a51b00249464cada53232b294ec7f725392c1e3338b06adab1fcc5f954bd8fe252f2485c85f121556861b495a095cf264c573529fa53e048a8f6c96b23d92ec63f98bb0ab4f1994ad3551386ba5b52408c0f5102152463ec9490a54720b495151358ac644d2956c4292559542e1649512a81f0584a07540581ea501279cc0f51e71513e033944ea7bf542cb024c4181ea31025cec88717394e4e0049392a57f21c495f4ac78f3a2b1a9c3c67127bd49568e69254a663019c9985315828a4c5297fc95b270d214e42992fe95ef1ca457b5277809e49da747c04b1d1d44e63ef91389fef0b247fb401585b6005261bd299186d5a4e0049692ad1f5a3ca4d563f8fc658fab0fc7e32c3d38760278e1cab0f1624ac353c581ea4f12ad5c2d12b554b7642992dc990316dc64052f386c24bca64ac6e3192948164499204a49b003c9265241800e490293ec43d24f94a1e07a9286a2cf1fd48b34e6981ea39a2614c0f5185139de07a8e76ac2f2284b0b566b81ea59aaa42c7992909592e158964aadcb1a84b725083857a420a340c6811ae530264188c08a7770b2c9dd52d38c424b4a465c27b1195330e3388cc2a6df0d949b74c9f8da2327a937c61b03b9489e2a1926ea1df19ac9134f178fea3c5a56fc2c715bd017e07a805e80f303d403c446788ce43ba7afc8a11ebd3d8e0fe8f629c1f03d47074c1581ea30525a8c0f516a1205e07a8816902b03d440a4ab981ea2ae2757c3911d5d5c962299724ae331844b8c56bd8cd65af2b09c5252c252abe16d8aaea8670d74a1955058ffa54129bdc61b26f535661658d58a45b01ac91644818a4a120200ec8a700394ff642f93fca22321d4888522585924892885c485221544a613d9128a3530df48d4573d80e201cc22d4f718eb23dc2b9dcafb03da110c99541e183c21aa2b9cc77f15915cde222923cae6b29cc5488a971d7229929e4ca9127921b6c500560d8b5258342d3573399e627cab98ca9d2882522ab97c6db0d595cb636c86db13e15cae4548b8cae53071c5b6513d838244f2175c8a905d55c9e0ef89b6ae47298cb918a2cae4b5c3c19d89ceae4740ac4f257218352343ab8fd50721f21ce2b8ec1df04255c6e9ca887eae3316a42d3889d239d20a64548828ae2f227440f5715a9ea207ab89c15b030d5c4605b833f061940e62039038ae1f0cc419a89d4a0730b0481c570d868e0b92656ca311496293ca518cacae170f4451e570987a229b2b83ca0f0e7e284ab82cf772d12409ab39c13f0c91017639f805ca9eb57742f095592ce63f6470a85412827504ca7a5703912633cab70c9f12dc227caa1dd3a728755c066ca89ccadff0ccc1a589d0adfb15b43d856fba4c628f2b7ccccd14315bde0028906adeb0d145a756f3910a2102b78d267141d5bbe14c8206addb1df454e56eb8efa2a22aa6c0692a995ba62a187709d3f19ac74f5591ab2228e2b73d55f15115b96a708775152d569e34486852b4d5b8e3b39564adc33ae44fd56df8aae5b76298857cadb7543c4bb56d9816640b2b6bc5130bc617326facdf51485596e002965aab33566451d4049883601226cfc34b1b3d5b5616393472a215b4e1b18ea1058e563c3ed90b50ce6543ab68c5a7095232eab67c8871aa5565600680d2a423484450c529d948227fcaca8a529833) (ReplayFast.packedGroup 6 0x33c42c9978501614936c26955916920c5c18a8db731065df4a78800d001e19bc3ed924d06f20b62c41d559309a3f6418a86290c565144b8d9520b09b55647ec8b49062a36dcc41984f29e252ce337984d2965620e5a495591b6e0c549d48fd90c5218aca28971b2032620a6dbc81d1c2a36dc3b35883903e5dc4437866f005a1b22b8dc5e90bd6337c3b38e152ee15ace0f986c8a6c30b2476183e104d60ed2881c79b2e350c5e18a987f16920dbc1b183170cca1bdc7dc986d30490c5e5a483152ab23f64c4183170c52514488185e92a41440e2538cdf220661c218bcfd92efa53c433796b326c21f6c43d8317103a1b1ac41cfd9062a61fc1838d890cde337ca7885e90c5218ac80c80631b39620622192b8b0ff0b445924ff194a627fc5208ff1142d24ae86b832c9223110c43f490f9206241c487891111f624ac1a8897eb0fb0d144e658718c5218ac0045799879a2112bbec48329e14a8e3f292a2aeef1044814902cae2b1dd48594d198c521e5c28c95c90bae19cc68c559b8cce48caac1c7e31a65535e3a78a24a8b31d7434c53c1801a003c16c8e9aa3ab5ebc8d39798862b227418a5173a2c202b41bd93c106f62ad470a8824a1a31f8c53450c180725eca18ac3152e29397e1b68b48862b0c54825974f30e25ddca428e5f10f621e4860977d0c0218943b991152e924cbc36c859a9cbf61c47d694852eee0c54825974f080a185443b820b0f2e61dc6ce8005222a002486889831b2a004218ad8711cbe0c1c8df83152eee10f48608d9c862b61c472f9583237e111430a887729ea1e5c4108005062a566c8ea4e5fab0661fcc389715290a5164bbb986b310221dc3cb8b3730fa45cc8cc94d70fee397ac40c6250c524e9c8b9587fb0e25c54a2c986b0592305cac1987d0c2a21dac3ec7730f2e468ab8ac6152e2956367ca958d247961ee7ec873730f33f64644873ab0e361c431488770ac65b0ac3bc3792c8161d65268a47148a27bc8128a1cb0e7322470a58718bc2556430a8da70b9961be6db9604b0db12749a8586b8bc21854ac188b7169161a681284b10fa2376ac33c37f1691619624e8f30b0c72a2c1e88a10a24b1e54892586189965dc2c2fc1f506da61768d58dfab0b728c44f68a3d266a2902c2cca330de627b2c2bc7950e756156017802d00c66094364866d0f495ace2eb85cd02765aca763c00f000e132c3ce8ec6b0a70dec4b758178ce20b5400394090f3a605ac28c43f2571613e21f921eb09b1e6c26286c2b097019c03082d72ef561264998a9cb08f294c2098a2cb08b15942b486c2b0872a243728a64aef75dec1db584185220a34362583f85260a5c362583d8c6a207ac1dca011bf22a22c1cc77714bd60de7ae8a889cdf01347375835870225bac19c5190f262d0ac18c5630abe330ac17c249076960b6262848cb0575dc45e88b370d8960a614e87a4b04f20cc38c51498eee20cc8a45825805a00bc36358238012001ca055821ab76444ac0fca0f05762892c0ec6c70d860a6c3d2581b89764932c0cc3d1149d605e36281f9033a4e6494757718d8e469c3614b3f8dfe132c59f9770b02b158c2af86c2b0271b142b386c6aee3132c01686c6a347110421f97712cb646bc7ca874f234560461bd8b48a2e7110421f840513065dc46ce919922e63e52c07c5590c99331ec0791cd198d603e1b691c4b01b295454489371539602ebeb89e4b0135f34bfc58078cb61c6ac02d3f7284a2a7452997cd1459600ea128a9d150e294c4ff805d152960060738646aec75d8c8c057ff952229545178a1922e62802bfec3b911d15f06be08a9cafcb5f9454e57fb8db6366abfcc529149946d65478a87236a285abfbc57b02bd5fd65268d9b13f15fce2bc8646afe35e14bcb57ef84a61da2bf6d0d7076d5fae13c81d0afd317b4ae84d4d816e3532bf3c00f1e615f965298a2d082651b2bf1c381030a34aabf0c18302915f7e333824d20661ce2beed04b0e1e207a663c2cf06da331c5e88326afb75f3c34b853700a11afe05b86beafb3221472c5657acae29aabebc9df0a522772bb1d40108265d8abead76314995f4e36c8cbaafa344a41da57cf8d3609e434b57cda9c230aabe5ca2f2ece289ab91ca712e462a3aae5d7cb0232572c70f8060af97019c034976c95ff228c2f28cbf15fe4abc29e8644af17501cbc557c98e9e2a22906ca11241a2862be3c04d00961dc2463c941130226f44634939927225e44da88c6af8b150c3b641d383a63b22be1d0f110c9556e064836f2f223ca26bec44d2ab5036616487db1f5a00bc08d8d7d0c4e0364002809305ee594a8aec66b22b9594eb2983b4af832a3c50b8a5313fe45ec51657bf83be3092bdec0d123995eee15d84132f730cc45c44fad85aa3eb2bcec5a70b52016cbce57b793da28e403b8a1aaf6b5084af257b38e0a0de4baf57b196aa2f445cf57af9ea64caabd6cd0713d95cb6b9689f90de62972bd5c36d1c1947762eb91dd0ba15ea65268cb1149d5e9e1e889f8af4b333c54151c5859e10e48e257a386620ce44f44ca38662328abd0ca250e7e28a2bcfc44f075d5e26bc494012f123574add579d9d82175abcdc5a700b61732bccc29104695e5e13d8402af2b0324625579384ee38baa2cd45915fd5e465e88328a5fb00ac016832890a74bf4429578f8a321752bc6d35b1505)) (q (ReplayFast.packedGroup 6 0x3fb4a748aa328623ebc2854ebf9ea63e4c003802f21ee3afa08ec0670f320474031867528b953c63a789fea9d32a1454c874f28622a146c68a8ca4eb44a493a54b3950e2f945475485871208ba08ec067290a0472553caaf154e2852a2ec04d0096263c3b8851b2aa14b3e38392cea6db110c9b648d7aac2235c4e75439942a28fc6668a98a86f00442f0861516fe3fb416c85cd0ece55646d38e1500d215e42af86450c8e13ec4508135030e03bc675542d838a08ba68cd6a71a3139b61be8e6c905b20b438c5415942e3cf451654098cca1f6a9d2c3bb2e194e1e164956ea51f09ec3b55279865e51ea938d623204e49d2853c1a50fb5419654a8655150d400e25d848c9bcf1b8c5074c8f8fbe2da637193e8960f284c71c8a168a172a9ca3d4011991e185428580912dae178416c8ae30afa004444094af2ce2045e21a879910f900462f08615191e53d4583850b0122419408b86150a161784571906501222c1c0088b6914de29845468a851bce400a832c50b0c2a323cb6b85e115c615f40488b0705b22a645bf8d73147e3e4c3cc90030cce5174aa590a70e7a40cca0c91712c2e2942801c091160e142c2f0861505b22a646b98c8f147e2a14a1894f10e9e58bcb5141179ae617342e88513021a045c0289033232224626f3c773207934660b1887e991f2c1c2858091290a3464bb98f92960f185458388811bce142c04885e115c64192583c50b0c2a17846b98b7f2006323c58394f524f21784583850b0cce35ac30a85cd0a2635cc5718b7f28ba49c43cc90a6a4e3142c2f08ae30c2a1734289857d1ae60b640088091000a001c8cc96710dae2284a1650a78cce552c819869502225d748534b078a1618542e685130416589c3ae8b06991f400c28586150bc235cc5bf8c8f29ea49c493cd6a1022e1d748c88060a4e31854ab18c8f8122185416c94190a1617845718b7f0022521408c8d9d2332323c4c150038a16178457186150b9a144c2be8b7f200618545bf945b0022592428585e115c65214b7b91992b7e32d27a8c1c91ea1495633397ce9a331e5c28c8b431a312da66b985d1099a05845b4524f9136006a926c6ef27d1380e0a1908c95ab1b7440c458d8dae3cf2285c6150bc2142c440858d0c2a142c4408de7012252ba285c615002217842e6805b2a7a185428588a10bc216362e6801128721634a2e953110ed163645085e10b9a10b4a0a858a8a17004404893e30a16178467595870b1512ae25880b71bb612ac70187d10faa160c3bf86ab206e1044590450b8022185416c858d2be24ed416485e10b9a142c1f08ad5260e493cb54450b8022185416c858d2be24ed45bf90d70592044c08c85e10b9a01442858ad5260e10f49384ad58fba541459f458d812218542f08b7f0b9a04642c68aa7249a004492a9607012218542f08b7f0b9a04642c6924d05b2506400892788b1b0b3c983843d0ac654c48d3832515aa0cb41c780eb0b1949e655392550dba51ea92ad5a517694936048861505b250640089534a3bb29141a48a08a32319ac0df8698a2d31b4436e8a5a8d031b5c340508d972e014442d82770d312cc61d18b3110b53b1e05683049c270b54003824f28120eba659c37724d51a063778a5c8c530d2440a46259bd632ca176d01f10b1004600882ed0c52189434085e1270219b457185d12cce058caf7982a8d030bb40088625270218a434094f10bc22f245bf816722d118a63c8866d0c4a613cae48b1924a90bb6008862517922dfca9e808d02c213242638b45005e0bb4a048e12802300442f0861516fe2b8c6b9938102c6132c5e890f68023185431480110bc20b642e68ebd8cca60546d386972f0a5f6a008c615002217845bf85cd1fb2599c90f887f0f3653a4b6e8646967f4b8c40a4b398dde296a570c6e51509244e3718a868c5317840b785e10c2a596216cc8991bcd004616c8615002245742f08f650b15004631480910e2618548ee984f0d9a17845bf85cd16260464a9b8b3f15c219c493c89130022246c2d8888f1d792b86a9b84ff15c23b1c0f7879b21192b865708915169a1dcc59c4b3f8c561f6c33886b12c7a21fc29b93a48c570b545784629967e440c314862aa207199424e915d22061f6a315d84f29e23f64a594629967e123c04886290c5637a4c0b94512ee219bc3328c892e364064031890712324a3c371886f10aa50da59fc61523222cfa8eed84f060e4c1c21e82cf0f3654ec6ce4b3fb09e17845bf85cd1626046427f9537167e605c947851f122a1dcc59c889916512ce6b2d8b39235d4646332915d0d2e5f3c3ed92272ba2440e16b9824967f60543388ae08b8b1ba437589f0862f07cc95d4315a56a0eba048c091062a1bf4b8b4091ae320242176d5fd0a3e477402691d081230c54c358317012219b43c882ed167e18a431585c5232251447678f1330f21cd259fc7910cda4e048818681099643dc36193870532423a2e2c09105da0c5458187910cda18a431585c51d8e46442c9951901165a1a176c31505b32c0c3c8866d1f5a521416b8d19169a61c4bb64091862e0c54c358b49249a199437b87db2d120b6424e82ed22064774a28986101221b1c0338b3f18590bb6314862b30c10b66be7869b0bda0bb40cc859301160b62b44c3150cca1f6c37b93a92d12350416b9825093a5f3c34b8f310bda) (ReplayFast.packedGroup 6 0x636e89481470ce614fc24293f300a1636624e859322521a72c6bc3712c81245e1558916b1ab26c400889c8b1a720bc5178011144563467128e9f1a82443424e93df1f01633e30196d4b19b47ec2c54fef8a7e163a5a6c74f1fdd139643388631d4e13942028773059219b476a8e9b1c4a2d32c65c66d1a8163260b3807caa530ed41d78163213d3db620283af1d5f3db47579528977f2efca5c8310b18f29d453e874714f139fe73f8a66b18b288c2098a48b1871fd42098310b18318742d458bf8fea2192c5eca09199a28cac5dc61b0c895e4648f8bff00d249427c6c36f03ba3e340648abf05a215946f19790895f077c257877f0d5955760f889aaa1233334aae9090a387401c8e183b085db17d417658b982d2169ac5bc88110cd30960ea8c24b16b295450c8a2f137e2a729a7c8a3269d321e86c84e50fea287450d8777190d2bae2d585a702d22baa058c04d009e02c400581d0b16733bc9284df79bee54a443258a5906620d453c582f85aa60baa4bd53f00a14d3eba7881f1046412c38286ff06f20db44a7934f123f247c2d4534f95d633be034816917fe169a575d25101a6163c00685fd094d253e2c89351010e00342d494970b550e2e44a8ab8825f279c19a82bb060e1f9c16d8a01070a0e2c0d7845305c60b9c04a8097025e1b9c4a788a5153a1d3c9a78cee929f0f4437381af0fce27244c6894d314a253c5488a9d1dfe0f4c3a78a6519de19f42488aeab16329fc9228dacb15f21643b08dd289571fe42d984aab15b28bc54894212e4d62ae0e48050b15307d45ac58a78dfa1c0c5489165151162960d783d11a9e253c54e58a391464a9e42b92a710a9628637f8820b13f40c40568851313b409cc4dc49f0b29626611a823305620742c4bc66517c22aec2188b36b12b1f64246589382fe394ac48ca8d15ea2a4ac47c4b709ed204e0088812b11b0df405681851ca5622e0f982af046962265438a990dc64f12c43c06b00ce0abc11a8bd108e56216978934500a1620eb2b8a72b0e306e40f6823281b7003406d586b910222a4c26cad114a9608e42a853d0c9d605e2ae85690c995e7e3738bdaaefb02bcbb9c04b26415db60a3858ea62702bc1b18bfd28de0bfc3499312aebb49242c9528b815e0dec94580feae371f44812571991464b62ae8c5a9018e5742255c6d909555c3616482ff228202bc13c8050a93b1f64a4e4e7d83461f6473e87350a6e1cea276c4ed0fb200d42738f30adfb0f34b8156f79436333450156e7833e1f64c0986c50f2a1c847d58006adbb169c2d5862d0c5e023c01591cd0f3239f2a48c7970f2213329efc66720661a740e481c1247e14d40284c11808e439c0a18b968c57249c008862b153a2a545169431280e2a1c4898777163e294c60889e520330d0c55c4c118bc20614b7e86468c57249c2f585d10b9a24ec3154b3186863522315c62b1fb25812315c5eb002255647a48da70a661254ac38137011201a403592af0c562cc4bcf49278022249ca478c111536223449d8a50982300444938c11291d05360a7814d0619249e3008011292a249c54e8ccf1529249e493893b914e24ea493c6010022525480c949127be40643008011292a249c36b97891521249e3008011292a1844b6e87c32f1200445488a73124e3fb453256dd8c025e240088a2f163e29529efd0190c020044a4a93df29235e2454d53dfa032180400894952f12524280cc6010022525480c8a9d27ee436280cd0190cca1fa42f5935927be129471695ef02264232a69d8372dcd52460088ae6a03340649ef9490a0334064a48ca99145a294ca188913163d40662f0901905da581280cc6170c2617843008011292a4d642478de91c5a33ac80c96dd29222b84b7b87bf21b1524624a849f29224abc3d0885b04de09e41d795bd29a55bdeb6e8cd1292a333c5498b1f149d5b765738a9aadaf29044498a30ad670cec4f156a983921a625bcd1cd1ea62de2488c79912215a8e55e8a3aad431bbc61c56898df63fd2b43c43d10f524560048005000e2452b38c9ef06ae27520edd08114a505d615381db02ea1162b33c44310f552d6a5a8bf0acb338e454956498f3a21dab1ec66526f958be07a86a6ac2f1b7c40b54e782f2539a662c6ff1989581e24484caa67737e44f64321a6760c82ae8c005304524264848a2caa971e04aa555c9833a07faae3c0f5152a1b5c6e1556f94420cdc50555638ce225daaa8c26b04b1552e0f28552aa77102478c5537957607d4a9a9367168954d60fa92baaa6307d49aa4eab9d562892a7ac6ef0de227c2749c33d15712ce633881ef30252406749890113f92b8659c8ae114c153a63688b1e96731b8c59c4aab867a2aaaa52c6f70cca5dc25bcc98316f23e52a2ec66d0dfe4492a2dc7592b8e3dc2a1bc47508f64ad4978827b027e1002949c33d1031453e38096b28c4b21643128854a0cf11e407884749d7f07d49494ae384b23ed230ac03504610b668a7947a823b110c0fb82d1065902464cc8ffb1329004604885e10c2a2dfc16c8011110252bc324817d20ce516a008c61516fe00440448cea802350dc30a85e1012200447f682d916fe35cc571945d2ab2123ca52811d1d7d5176a1b861516fe00447f682d90bc22b8c6b9811d012255642478ebf00c2505c9c0861505b250dc2f0801116fe056432488a10122))) (q (q (ReplayFast.packedGroup 6 0xde441140298052055e8259114805343d49978011136615fc4878823103e0db438486ff223e4e9cba48d4d2331004e87a932f002226cc2bf889d19f6464c0038005001200a400991cd1ea632448cc87f7031a248c6ce8b5511f6260c41e82bd068a259cb2d8f1b10463c0cba4911500660b140ec87d70fca24bc48d40b5820a05c42058605016a055a0ecc34507761b6c15387c10cba1a8c18882bf03b218142cd43118ade1ee2162c6db19b506360038005001232448cc86db21ea4cbc3fb8cfb23262274014801303be063405b80b90176445461089832226101420788790ee60b14814865f20990b163fb86ac831b32448cc8cfb2326001c00280090db643d499782a7002226cc2bf890f0052004c0ef83390fee08341878311031a0b142079776992333ec8c98007000a002415390f5265e22740178f5321ee5294a898915120e1cfc6db83392726260cc0888231dfe4454ba4979f035240e447d92251b2232442b683b9125e0c0c8d7921d258a35fa6dbc009000e001401794a5120e3d4c8e689231b3a2d5447d8967130533ee67d92d113062e446db86ff274136de5c890f5265e46646db87030e0a0ba478297491f2a447cc3491149b6f46649688983000e001400489071b6e63747ca81af1a9e0f4448d90e3122936de0048007000a46645c890f5265e00444d9857f003247347a997490e1e12c463090e1222a376c88f4cfb9152207c87a932f25021fcc4548007000a0024487802f208a43c4963837f06d20e047ca911f222a02dc67d974930d24664a5290cb11f255644b98db699f71b340048007000a3bfc381919919f6241aac6c835319d4e867ca93938012001c002802f294a241c7a990f732094bf61b4917b88660caa48ccddb2229243e00280070012317c886932f121e5d2448c917b0b6644545a488a3115246bc8c98d7d223e002400380050032473407d80ad012a26fc4c14d7d8012001c00292fd059e35f24dfc7e5066226fa8bdc9191046317a48cd17b121e5d240048007000a443499785b3222a246448d85f51ff2162c0789373100124668bd8c5f121e5d2400280070012443499785b3222a3bc48c983831f2a0dec4c1802f12324664a528b4d120d24664c18c5f121e5d2400280070012443499785b3222a3bc48c98f951e06447c3fd91cd003263f440f89190d4212c40ef958d2fba444caee8405023e345448a94e50cce40cc34e84a522165f7c028517b921e5d240048007000a443499785b3222a317c44e9281103a001c004800530aa46643f888a9232645fc1bd8383223e260c8bd8f94921f317c0038009000a00bc00c9903121e207427c8d5b09462274c2a9392921f317c0048007000a3c6cba78eff120e3e548cc93a1235e567c4878c5f25a2641a487d90b222a4e848d7990318be3c6c0048007000a3bfcacf89072d26473401785ab265e46643fb974f1f2a0cbc8c98893121e5ec488f81df016e37e43b9978710f1243e0048007000a0e1448783071b39642ec818c5f1e364e848d78eff23325d3c7ca8009000e0014483837b320f45944c153a1b206317c0038009000a00bc00c91cd27423a6402398fb125e4abc8138b7b31fa0fe29d0cc5f30de00240038005103e473401785ab0c6217d49d0858ab207317c0048007000a25bc4ad8907320e640c38491931f2a36049c988a521e6006c4c1990587a22452c81c009000e001462f895b120e47347a98453320a3e54c81892316aa4bf44c18af132132d348d75907904a317ac82c009000e001400c87092f5d640e0048007000a317c4ad890712de466441287091f2a640ca8b9280b2072d2462f59019e4e2452c7fc1af041963f6055818101ed63ee02385f504f6439aadfc32f15713a662bd8e9898bf001c00280091f26317c4408889111e2254940891b2326443499785b5222a011c2fa818528c72dec9b9858a98bf001c0028009221a317a9cdc7bf228d317e7c98c5f265e56fc2da911528c64e6c4c154638012001c0029161015a17d42c891af094639dc483539b9f26317c48c8c4098bf001c0048005003247341978c5f23260d241aa8983222a02b407d4c5f800e0024002802f239a317c48185ab0012001c0028019239a4cbc2da8c612229317e19780070012001400c91cd06ae317c88a50f5800e518a674c63719d1246648c91990d9a001c0048005005e006436786d92cb64e6cba44919800e002400290f51232544e36690fb80120014003881f113a615287ac0051ea6001c8e68009005e1b3487a80192b7e13e437184a32cb543d676d86c697771f745da90f51776464a87ad3e921ea2b6c8cc50f58d9a0cbc0048007000a00648e68f532a26240c11990fb21ea260c19b92f51245544e0048007000a383c1a089832a26248a5ddc009000e00145da8bbb06a62de61a48b79124548663ae9218b1f34cf4bb558f784e608c2bcec565097a5e72c7ac5a70b56189c3118ec1239a320cb2958f39fde1642c78c169168f2d1c06a58ef911e285ac76c96b00da08b270dc5f31c3563ae163926ab1d316940b49770b1cf6114bb881690b5562e616382cb1906446cc5c524b8cca3c4c877d24b0d8d3c8655d84c703ea1bec33298132a6a3c84c1282d11bda43bcbde58e5912a28c2c71c6450c9a63860a08186a5ef0d041ab8a2f13ce0b1c97b58df86da38cac6ec8a92ea5) (ReplayFast.packedGroup 6 0x150c47d82c90016241c7a680511fee022493b490780960514876490387ca215c42c82c921ca09bc6e9486b8592047cb29844f1a5d21a643587c710d123ee16483e510ae21645ad8b970eca04eca5f81c12a1500be00282d5005e384a47cc61b2969154e52d873f14bd00be008824f087e0fa408f83b6800b0014003800900263e4c00c9281005e055c48d83c9232622542a943c98792596c0038009000a055c49f891a82af004c7c9890f02ad0f2600c9281079200bc0098f93121e1f7c40b401980263e4c444801880530934105401980263e4c487802900323e540098f93121e23e48c990f31c1e260a47cc0191f2a004c7c983530aa700647ca80131f26243c02f8c332cb62dc4ba4407780323e540098f930dbe243c0048007000a154c03b891b21e6260c1a6881680ef154c03b928100323e540098f930dbe243c44193e8805f00647ca80131f26473400480071ea600141a9802f23251ebe44c90e725ae215a351c7590cce3eea03bc07700263e4c487802900ee00647ca80131f261b7c48786a318ae464a351c009000a001c57880191f2a004c7c991cd0aa6226c83c8923086649ca03bc0191f2a004c7c986df121e473400480071ea6001435191930aa6205c017c32f068245ec491401980263e4c00c9193112a3d4c0038009000a00bc3d7965b0622466447c80131f26243c03b891b16e22b54ba443118df60c4247cc019232608240098f930012001c002833d16f11ebe0098f930fbe00648c9890f112a0f249f446a3802622547c942c5858a4a9a0ecc2690461006600c932f0012001c00281d926f6502a2b7c343102d07664878019265e0764ba480131f2635942a9c0131f26002400380050fba1f8448d90f3130507660098f93121e001c0048005005e47347a985ad1db64dec5ac919918261f743ef891b16e2596a00cc0131f26243c8e68f5300324a04870911f03b2260c19b8b510793004c7c98007001200140178f530d9a1b8c36b965b23320c4633286c683b3004c7c9890f21e646bc0abc88f177500660038009000a055c00c88f882af004c7c988890c060024003800500ee246c871891500263e4c07a8cce80ef004c7c9890f177500660098f93121e006449d8029977646ba00cc01311123e4a009c009000e001487a932f002601dc8cc801925022234442877d2326246c87189150cb600a4c6e974d2e9100a60038009000a004c00c9281111a464c7ca802905d2248a014c007000a002403b91990db6004c00c9281110a246c446919321c6640200cc0131102207c87a932f00ee46643fb8013000e001400491cd1ea61b340ab898300524bf488f80192e921c243818f95120e077c19981af031b08343d7855280333d4c8e6802925fa447c87a932f002226cc2bf80772332001c0028009003212c4bf1891880530024003800500ee004c44091931126246c0c68f03222a0764ba4831118ee00a43874311a1ea4cbc00889b30afe01dc8cc801311021e8c84b912a83b300240028007031a0c1c6ce88fb0026464c0ab898311021c2478d932d1f2906360038009000a004c8c988931236055c4c1801103b22bc40c642c595fa62ba0ecd193223e001c0048005002601dc87a932f002226cc2bf91991102243c47d844710f6180458591152096254c7ca418d8d9a43d499780772332004c4408007000a0024c51873d031a0fa457e8b97122a241c6d587751a0e2b3448187092e91063642c90e51ba6093471f4157802201dc0098881000e001400491cd05b65ec496891931126246cb8c92411c7e1e8c43c844719924894872885880ef01dc9408157232643ec37f8f9527264b444c141578012001c00280131126246c6ad815700ee4a040038009000a004c449891b0dfe3e549c98983302224ba0abc07716924a0203bc0070012001401794a50026217c446888530aa464c48d86ff1f2a00240038005120e43cc4c190e33209004e0038005001233ec8c980132502055c4c181d91236228c162890700ee33147ca805d122a38acb8c40778012001c00282c5120e076448d88a3239a055c4c197b1223e004c94091990efa01dc0c68902858b001c004800503b2246c009928119f6464c8e6815713065ec488f841321ea4cbcb8282c483b3004c9408cfb232647340ab89832f62447c20990f5265e1fcc0038005001200bc41f882b03b20c441e4924b171e46621e4c311239a055c4c197b1223e20fc0ec8f9500264a0487a932f0d9a1bdc381919907925d22188c83f03b23e54009928119f6464c00380050012241cb4990f11bf107660ab8983002633ec0048007000a00641bc97af0e0a1bfcacf4157a1ea4cbc009928119f6464c0048007000a00648e68157114646bc18881d9223e0aec4df8f91012a44541c180fa8623004c9408157114646bc41590f5265e1fcc67d9193000e001400491cd1ea6499c47d831108265f0a188c82b124644dc19690f11cc9055e87a932f00264a043f98cfb2326001c0028009239a3d4c0ab892321e2354c47d9137065a10145d2886510d623e4415860115fe246a0abccfb232643d499780132502104c0ab82c5974a26ca0abc005000e00240ab8cfb23263e5440f95dd30de6424483415783b2447c0ab8013250233ec8c9841321ea365499741d9802633ec1b68d7c802722740048007000a004c0148902831b)) (q (ReplayFast.packedGroup 6 0xa9c373820cb22b1324c2285a6b22720a4bbe8a19103e220468e8a54b22301a4035844cb21f1c246ad4ad995b24bd2c86d03d14e9552e3fc954ab217298c52d852914b9426e84d83b0b2130ed41d78163089d641e6f58856b20b18bc0024853a56a229442959038762578409d8050b2034c8c2c78f8126a302940304087810e4d42589cd7316260182c74c5b1278959561638363216a019c0b3820100f91e3612a9654883b1e3420e8b3a80ef10dc21a8076aa9f4cac03391d4a59f128c96741d9836e0764aa758e780da08c2c70c4bb092a13d2c67ca8514a22a4c4fe873f19ad62e600281f925861e5414f50ab8c3a42aac57c67103f23b2436258558cde131cc12d8e70b4d0eb60278249227e0eb2be1c5ab31d2169abd8d50514de278c2d98a60aeef5ddc4f1935314c2445c2ef5323a4924c8abd7c0052f3f18742d4978782b6191abbbd353222e5412bb8c58f24ea489aadac6990d2e0724ada575f8b12191a4cbcec9132e1e942b385a6a22f1994a048e25222d5d364f3877713c15d26a47947aae0b374c322912710aa14f43b545cb8b960012b49d33d0e66417c2868004acb7199437c9590ab3f09e40e65591b08a5dc2578c6fb15e1445ec5c9116aa271b8c53a4c5d8cda14dc9178c5ca97f32a442154b582d234aaa4bc42b075d52063c994718f2a00129a3c42b000936be88d86cb1b5e2f42935ca9b14de432c53d4223844611f28ffc051056258e28a8c6c530261e9289cc9e7068628ba88bc2cb28e13aee77288629b5f05ac6d74c4fa27250f440a4af18cca49aa3b7c8a702fa47fc23b445194ea267c53c4063a68e38f2030c06100c500b60168065045f15042a1858a82ef02dc865406586e23b4c9789496805b0dc43ec82cb059a00b4c12845100ca05dc24e85410ede621405682f3189d05de032802d08a235543b34065805a114416682cb0fb260941b880651aaa37ac117876b310a09e40568176845f150c49d41778ed60ac411b822f007207cc25d90030d8660543d280110a4101961b8849d0a8237ac3b5988504f202b4627402d858e0b241b886cd0e021bfc37d802d0a82404c03281771bd66214ac380ad0b12270c5fb8aeb110252fca5287df2a5a60dcaaf4177920e05da032c7010df61504253876722a231240bb86b9015a00e4b25402d8df61c0416682cb0fb200b402785370a86164c05682f3007224ec3b38af1312a51fc031c06500c60012578c6fb0ece0dc435d86b7045a0abc88b493b914e2fda016c6fb0e020b3416382c905960dc4978802d0ece37ac3b58af1310a0ac405680392c961aec35c98951d76520449d8520a903520445384749d771f64008889b0a423aec43b402da5e21bec37f87010d9a0b3416583710e7a05dc05780ad15ca014401c94310562592c0f986bb005a625428b8005296a162aa5fca9b14f628ac51f8a6f0c063382a5ac5d902fa4204239948f02d6169ca528a991b262a6aa52d50527d111460bb82f3059602bc57280ad014e19b41b89825189e114402882b1046e00e425d900318bb1c843614c4f8a8212540288039189d11463369125009e14dc88b848d20061b0401c823282ef19b4228912502ee49b41b8925d296e1dc20bbc45106e24974336875915ca01143af8dd318ba0c14b48970d059a2bc487c8593092a120cc3c86c70f26085c8d381770292119e0b1847288a30dc492e94a508ce52d49278ae5008a1d7c6e99433060a0524b86822308e6058c22854a58df60dc492e879503e6529492e866d0ebe374c36590130b25119e0be8371000a1e4ca5a8ae5008a119c62e81352d2234bc1668af10a2e301aa5ac6fb06e24974a52d6e90ee252162a08592a81704342ea53a1a56a10ac23c5393830a39b2997c60314f94cb64538b7b08ed2e6e5cd85190c46173409d87930cda396c4ab8ae52dd14bf641b883d14e6004453352db9476293451392c5a072277a93bca750dce27d2925ca870dce27fa890c8a122414906316862f0982453c00246158c2a521291cc269056548961b08f28a39b162c2c7849f015e01428ddc5d90b1546be3ee947aa3331ba4a3d5193902e16c42518a44a26f13345ff936a9abf357c0af511fb1c2191288aca4721f716d440b50f5832a07fa878c0b31705439605690e199ca070c9905097815a3fe2805c5ed22c13eee1af96411f2b374c5fd4f93906e20f452a801114913afe22184451d7e0012659c377006a1c1c0e38cb3227a5d7c63382cd092e60927a9d5351e4207d455d8b3702ce0ca426392da9db7004476d87350e6648e4027922e9db700443ad875d245e48e439d4c758bda31d2732c5ab0c3a320a728c023004a26dc4b04e2b86e60fbc23b4e0f8e0e2fb26dbc61b05b6227483f85a7103e208c93286b70dfe0e14231887c9b3b420444e91b91afb001430f91ba9a9b06bc3f3900a99f74a9c5cb85fb07d22162664c6f319b6394426e44e58c0643542724cc58e06256c2518f1b225e13f431f8f829923199c3ac8c5790aa1a5c5ddc53f185d2de64fd836d14512d6e3d587ad08b52bfe222800495fb21642fd8f4c93671f5c32995909247439c39a87370bf219cc28e491ba72a21e42b4887a923315042c548fb914623ea48ac06b089d21a63be8868921f10145d24907815e2b92481c58b0b1e15043d048fb87ca216447d85eb120523ee1f2885710b2) (q (ReplayFast.packedGroup 6 0x1f343e3887b10f215a43b996a7000a00bc14b80611c524aac42c8a831bd64abc367811f165215041db8bcf312938a689490ff023e0eca429c897231638a4216854310a5669ebb797dcb34b10fcc9255c1876a594c12c4ce3a5be668c44b8cfb19c65702046c2cf087a5a1c43c85692d4e1e8c93982971f6a0edc1f4808d023d668ec528a97107229facd0c8a319f5252e3eb865b129628f2ccfc2990409667605989b6b337228c8255999911a665e3fc8f6898571fe43508a0714323df4615599581da4992cc9c413111a1152cc8c06902fa187493255adab5a2a3abead7d514a5663ea5e8a8eb31b660c88fd8170aba447acc5d98333130574932598793d2561450742e1868e0b82c05d80b13cd66163aa9046b0fb66144ea987d139d6616cc2834b068e27bacc2ca0706a227a2cc1d26523ee061ab92c83914f94f7e3cb8799000944d6c5288629007200c324510d9ab61bdc3ac8c77182e225c886858b129e39cc47d93dea21b1bdc333849d123e023c88682d10346034c39c873500ce44d2b87d7252e1e281acc0c1ef16b10b3616382cd223643ba954c503255165fe52a87f3148d65f64978822b2f7273c8958a0ab2f328443fb8a0ab2ef259c5275025a04a282acbacdab0fad65ce2fc8b7a9de7001406284311de565c63e8857f14b227d4511902514ed65be539857f14fd5efe15d83332f7d65b65448a4314aa259c500596b93da0af44f459699492103451b409381260182ca7c7e70fad3dfe7bf8a0eaf8721e40b58876af5b5eb45025613886e11e2065c13b21fe0ec40d182588057032c01552dfa5be28f441e8a78ab330de417f4d0594d6180c53b415182a229d24d9d1df13665662586d1df2b32341458689e91dc627da682ca03144a34144f54bbb977621524e3c6fd09822b3c2b497c291c7227c4e34551911a335a11fc551047e239447180590c12584a76bc5ab0e2631a43878b831dae2a1c4518bc914ea2a2441a86b30b521804ca75967a6e6404aca7ca4b1a622e8c6c48a0f2e8228e276bc9dd1512653c5e48a75105e292c1a882a70b5263042d586010aca1aec00299670e7a417c51c94f31dad659e5258d3116aa2ccc507594f94960a9c541983727ad47de932804d028247dac81c5f515d6162ab49c43508f554462a191293205030607a89e90fc2653c775832f1dd20d3ccb488a713fe2284500801f13da659c4e682cf030a09a41dc83db256a0f746e492f9064a0304b49811f2a2238e44fd5511b2d60b3c74d9510b2d7184c10556938fc20edc0ce829304025dec33696930e7a23a2134c2cf08e665ac13483aeb2d70b3c9808324b2d327340c289e90fc203d4cb3847b08ee03d43f0996704e641c4980996910f22802cb4c0f50fc2659c00f977913d9659e21984271402007c4f659658ee63962ca7c9e9069e27347758ee9065e653c4448a00b29f0614440843308f6658c44789fe98c7318c840994eb2c710cc5d4908110f2187c1488004b2c33734226864700d215f2cafc2c727a143be87786c2b2bb258c4fe595b898e4df2cacc2a732af0d4422a59558ee62be2ca9c77d328d6546451994cb20f0fdcc83594f8c3e0012ca6d12715fa44a4b8c594b8f824092b1ec4c72c79652624d8050b28f22346a9594585960b3403047458f821efc3a2823b0e35650eca183f507ee2e5cca05943913264f2c9fc0a9327d65066e990e6b27f0d8417f593d90ae21643b28dd28147028c030593b8eca5aa2905c3b92415649630f9924b2730dec7e159378166432ac9ac37912b564ce1bc8e32b26362ac17e592f8ee62b32c96c47708fa0a3c159592b8dfe324ac92c6210009644e3e08accafb71bdcbed58278f8a1efc1ca57518f82609a16bc2d700c15bd62b2816900094d261b593489c07003c3388f149b3f290c33c8715103e2204ba899130cce0b6c34b84a51b3e2a74c9285eb1e92380c1e04d9f8cce1a640d499131402290c6cf89e710525bd452a4d9f94860f0c3f286670d3206a4c898d9f1401649e454917514a9644e521866731be28bcc9586970d32129424e81a9038a06ec0288061014a163c2ec85ff153a5d945a79913324d64ae40f8881148619e438a97518e7a5d44c94cccd1539649e19a89e6b24b199c34b86992e3e2544c91d10b0ac61cd2c36c2db151261b4c8f592185b6647ac36c2db151233c47d68c1705ae61b4030591f8cce3eb460b8f3105ae1274030591da2063cc2bf3d8130d8e3c54a2897e68eff48ac7d5465991463c0a2a4c6cf0efe15243d841e98ca619640f4491580d22452bcecb331491567e16483b49cc71b44a3d486b8e6a158c39c444b8f26398a06cc2c901b22c0c22540d997360b241299653075e10e414e8ec110d60c0c06c82fe9ceb1cd439d85370a39036603582c91f5a1f6c2d581cd2b3e19cc06c804f0a3a3b82435c2c92ca6094c1d784391d8210fc0338089026e2f24435444b8592112c17e82ff16ce0ebc1da81631cea0012225cb9b05920d8cc8e8b6704aa0c0c3ed867300c2543c04483b12f3a112c002579d80d25e74227591d875e0ed4c8481631d820014bcec62d0b5139d60448137023e188cb69925297370b2473a83d906ea2d9c17f83af292e0ed42138429000a022409b8ec1023e16ac5cd979cb2373e8c1d8591986ca2eaac8bd13f05ee63ca852c43921495db6055976c841b) (ReplayFast.packedGroup 6 0x2bca5b57458eb2029453e8b1b15325d14819592191426482d07c881291e64868df8c62af3b02ac2fb84a30b295d16538857f151e1b5c05585f70b2a128c53185b109625d140599286ae8b02ac2fb8595091e5d14c7e481b806a206aa3eca7d110a29fa58dcb1b0e0a67f48198f8d28fa324c4a798df123e17dcc59858ea8fb2c6c7c6870533fa02943ae90330eb61d6439e9a1d0bee68342c7890331be5c5c0a1878d248a5094cfd947d33f1578e50c8a112b1a282aabed86d33f151f6a3e8a0b1666291aa3ed47d0c065e74506547da74e578a87ed58d14e13e36382959a96372c6cd1287590eb640ccd079a1f324261ac3338d89331e199c3ad9033014a683cd0f8d89344a1d64c90986b248a67f43ae90fd341a688c7c650fd9bde51f4abe8603141a499c51b4f8d801617dc2c78f8d0b4e43f409e85590c8d688ed0f82d10cce1d6c81980a5341e36242fb9a250eb26484c3592450c0255f4d11858b0c3a186434a891f25860c740d3557d9bde5226431957d2911689e09f81350f1968961749a1eb44739cc3478824b2432204a128f1b343961aed0f9a0f33fa28643ac8a9d014a491439e986b16c25094c26586b8e7a1d640528a9d14324914c354d9f8e0664846cf5a21971e29dad0fcb1b18aa40cc3ad9a1d915217dcd0dc1831e3d31563ac9a0f0e7a0294cfe8c552e5a57b47578405206617dc3ae88cb1c326402af6d42528424914be097ff34365ffcd0e89eb2bda289ad0ecb3318562842bffd4212ffd686e7b0886498ab67f462a9032b08f611c54e5a19b366280abfdc77d08265fec4f54c558946256c62a8384b42f227c8dc9a15237a18bc00944d1801e1342d0ac89f237221dc43d8797086e004ad09c89f16c12c6e381959a81af2c6c06b5a1193fe29c44f2986914c5683ecfe90330eb622746ce9a031afa2d242fb8f1b070a0604cec4d7da37e11146be5a0d8bee6402d05ce8b13aa27bc19f8a1cb4130a9c76c5a07913a680c220843f1af968160e081a6b407227443d887934031e64c924e259c4a3a6c03059ff8c0628842098a46b3fb5df481959fb953a29c4547958d14f952fe1dc94beb3bf27d44ed8a492ecb45d452c56f988fa677c23b54398efa37da949d29314a53ee67dc8faf00c148ae54e948d0fea28b267aca9d291a1fcc5384c5ba24a316a626ccf515f601823bfd6f9153902963ac801133ea1cf43d0948f2eca50e43ae903333ea67ec3bf8061014a33aa3bfc75d0bda4eb43bf80052eca1d6481987a1000e3fb4915967f1026004460b819900725ec4a4782d133fa31341c482af260967f6a7a88108eff17b43bf57658eba67d4cfd96e78cce389474f80608223044403055efaeca3a74520522b800e1d742f6922aaaa706ecaa9522b8c223e0cbcd425184a2615a003d9ff0eba17b48198667275a48aca0599fd000d48ae3ae85ed275a67fc9158729000e07e42c586672bde1a54b7381a6b3ff1d742f699f5206667ec03080a50b1d67ee28d849d18e92d068c08a9a8f431d742f6990120661e845a099fa8f431d743ad87a119d567f69619856b3f71d742f685d50ba21c84300861127d633ac819813d0eba17b49d699f500221d6c3ac8f832ab257742be94510c9e3c4c44099f927fa37bc63d59f99b3e2862cfbce1f26962d0acfad03302261d742f685d50a3667ce60b82d785aa0b5acf8c1850c8d316e002879318b567becf58856b3db0c941468c62b3d7150c23b847502822dae13a80508dd703d43758b6ab3d333b49bb59e787de00b442b59e59386150c42b59e38fb20ca40d090b4b3c302a4a1959df851e15aaceec02d2d11676e1c18b48b3b31924327861f0af9675e9458050b38b3a34ce28c20b3ab02b4a5459d38192247ace8d35903b9673e7ec8c491c9a1ccace6cd63087a227443d88790c42187c8d359cb835e1f9c68759c99d0e671e3368d88a6171bf45a989c70187030c98559c586f645843218d28b143628435980c30b55670e68e89bf0bb23e1a88dc89d16b936be1b781dd157e132488d816b1b5e1f64aad511b99ea446a6d7cabf099207740b5955b166e0b441698daea65360acc0998452651332e66584310d8e5644994c323265167061f68472a237446c2d28decb37f05acc1558a78e124834c538a00b37b66e438750d1a1a229c2cdccce30ece5594cdc59bb95121f8c54e59b59aba66d465d59b9904a0e0c1bc9674b36f17843088c9316e63efacdac6010952169ac24ca9730922a226bcc7d91af26282740c6ff06da3a02b87d70f13a2280c1a38a1cb367281c2098a18b36344c4c95967599d655642f09674a1a7031c86949c7938e2f52740ce8118fe09c40e859af91522e52cd6c7d9059b0b2c16659ab85822e22cd4c36d212963fec208230b14319bc3388060b0df01346f59622ae4b131c74a4da39146368a955c14304ee0bec1fc402f805e00449fb8ce3914661ba017d2df3346214c44b802f165a338c95c99249c530e0cc504ce3a5be668c4298897005e2f3ecd28b2d90f62f5cb2484410009214e7589725152900becd192df112e33ec59699a315164b7c44b808d1452214c52788fb14262a0c5e789fb3146669c6f5802f088210fc0c38005302e4c6a5e7c2a703be1b6c19898fe965b668c96f8897011a20e453b8a230eea65f4cd0904b14ea2cb44fa402fa5be668c44b8a8b19c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3514ca1964914761be4332887b185e05743b28dd30c913516c928a3f112a226451e8a390dc61cfc6a28876983b3a4cc9292df31ca650451a8a3f14622264b338a392d4628ecb249a57130e0cbc19e89ed14360b1c32297050bf230740e1913aad4728e451f86e30fbe28c444a88992e6e2c7c50d5667b24a28c444c99432c9228ec37c97370cca21ec223815d0c9617ec2fc8b97185d59269428a049d274b7c51f8a31112a226474996672c92286c51d833d34ae650c72e8a049d274b7c51f8a31112a69644f696a31472696c2218e931435696e51f9a57067a0d2450d93091409695ed2b8a3ead4727b444a8899328628141a496a325724a1451d56a3940a1f8443a83172d45696696f8a3f146222541a99a59328628143f08c28b4b328c451f835334af225407a9444b2836394ca088990bea2dc431259419132186cca198fb2e09639696f8a3f01ea28c4ca09a5731ca650cd2c8a1b067a5112d2cca3f01ea28c493789d306aa5112d2bca33146228143f08349112a694e377947ab2834b7c51f8a3134a628143f08349146628d42d899411461694e96f8a3f146628d42d898e53286323c51c5941912a2052b9bd881324a2f5cb9b887aa5bf226496f8a391e3617d48738859319f2e5c3b19673827e676296fc5f5113219e4312981132f911266d184492087633c96f4da3948257bc0088ca8889317d46d18a431132112442a4da388923b942f295a3107628fa224d0e3089262dc5218ee52086368c51f5043889262dc41d8a4288931d6451c8449147e286cd29838b14611126b398ae50eb21cf44518afd02861124d018a4319d63b92224ca3120861122b39ca310ec2374c5728881111a22545218a3f34062bf4ca088752ce565060088ca9148248dc5028a3112461cf43ac8a392086225451f973f1476341cd2b89eca08700446548a41316e286c51c8afd077248dc502904313da650451f973f34af669ccbe594186622ae2491cafd00226504136931b12454ff61a48ab8907720dc444885f10763b949fe85eb21c6695c42d9a590cce516c9558ff8b4b317ac8718a3114721b8c7a4951934b6144c1a49a58b4b75464620851334b3588c5025a57a1c628c40528ae5147259fc4e99a5586aa2ae2d29c33d21c628c2d28c1f505a60cb2d27d9450605693669681dd03e23fa2d25d7171706186c44e85a7279e13a42c8864d02b64942d24cbbd348f00dc67eceff19fa130431c85a6b48b18b4317923cb48710cc1b28474b48307146e95a3f8fba1f8452090971409377e20b8dde882b1e1420a8864ade73a7452191d32de5530630085a52982218ad1ec6fb312e45dac67c011107562de44c97eb9afa46fc128d92510f503a63718a2481cf3fe4d1d87db2fd6023c0cc819f29aa217c2fa858b0c02184430c861d0b4a564477280192216320c36586cd04a203ac05580e701d21dccc148291045a62dc389849f09de4cb43278881319e48ec7ea58b7a822217c2fa8b97127e215475798b6afd73fe4d1d87db0bea162c00797471f021254241849930aa0bb42d39903255e228c30c861d01d602ac074885b0e26006402897eb03e609d41165a3b8cde19c4a87448b8d66122ad1cd0332b6968de4508e60b46b00b47fa5a3389826092d18cff90bea02ac7c08b97264646440505a2fa1322a4ad16c169267968ae2c78f81014138262be85591c1168a62d385a9099251d4a8780cd0b1e0f242f99249048a4ecad12c89710f11ad635a87da82eb0ce40ba44e58fe61392cbdd97b142160264159808b4471f9c6d4408d802202320c6c6cf031912ae19d84aaaa075064a8153c78fc64f1a5edd72d17b55e663f39798b43f1f9417159938662664a2a4c6530a91245e008891698f74fd463d5789a7ea5e22bc5c83f2f1542ee00890baaa37029ca8d44af8ff212bab7ec3452df934660b28d18b40b22446204fe591263f92b6dd9452db566f60088d0a80bb223402e593fb37a204a20ec837083943563f990d49b0f20c46c3579585a25e52c25c11530951d4636787509a43348416b554b859668121d6c2d507594da6163993e9c231fcc7084c118bea304293ec6cf2a954896008927ca14b0b3c8524efb858e4892673c79119cd0b4e9b480a68247004477d40a785a2048a030c0a700c1043e0878060822b045403040cf819e018204ec09d00c102860508060813f027c030411b82360182045c08b00c1023e047806081130224030412385a6018203fc07f00c100360068122823f003408f4125801a0492005c00b02456876005811eae8b002c09240d38016034a06ac00b01a92f6e4fc89df14ba2f6c52656dd86ae51eaa5bc9e513fe4d5c5315491a93651ea907c899223e41b28bec895157902a61a98355067a0d244ff89e5145a285c05496b89db703d48be459d8b3a483c58d80a520661d6c3ac86671ce6128c24e94b70fb65b74cf984cd29223b6aa5bc8ab100717dc2c7813d1005483e2ce8759151e2c6c54c9033241e17dc2c78f832efa02ac531941913ca16dc56d4edb9db618b49934edb814a1d6c333922f1db6068c39d520f9102523c8de968f1de916763ac8b1b153229c4ba289e5296e526cd078a2d016e1d642da80a514fa15fc07a9033241e18042ce520f8bee526c0c1920ea96f1d6458d9745151e40cc3ad8a71153227942da86d725122b6c4088a532832) (ReplayFast.packedGroup 6 0x17642c5848f10860ee433f81a9196d24a62b78b17335227b41748a31089217645028d73148224a449b8a351472162c37b86651f024d4c2529915304a029c7048d7d2f3e60ac973cf63065935ce5028d731e1124a658b82e9148215bcb6b8a05146211242ec892913422594104893714721bdc3328f812e2e290c3f984151bbe4b9c51b8fed1f72616451e877730b54b9e33285d90bba176c70887730f06359c56481fb117a0974c804d73962e0ba4518856f089245fc32c86f7148224dc51c4b178bb2286c58b88a3115229045188d73140a3e1e7c389be9ae715bc6b985d922c2692450d8b171152227452187f5110211242c5858f1d4e1804929907f25ce5e7a6b9c56f226227b450d8b17113a290c3fa88a91462220422485d9146a4c4c6628a3900ba28f475384e50c0228dc6b98ceb26773a840305313946a286c58b88a9146215bc89889ed067222745218881089228ccce289d3297200cc2d984e5146e36946754b17943615bc2ec8eff103e208c51986ff065e27b458b99c513a64b5c51a94b90b664b7e0198da50b1d4b5e822858b2efa057c91ec5391c112c5e2b7881f0dfe208c1978b5d1472176450291df23b61f9c58b858ea3af290cb9f970aa39f0f4451c513b8de6364278ed9450fb530d61a880330cca332478e91748427084c61a84dc9afb15bc05380cf01a219c40fd985f0d8a61643b9933d30b5200e4548efe8c5f1304a9e456f8c5e0ba42b78d7d1636199c4018d4d8e062fb2401c56f0c5e200c5188a3b113a290c6a689ed1afa199c58d8881146644ec51a91d7247a456c8e7523d83521a4c8bf917513a5475e89d8a35100628ec44e8a43110255648e7d58d146d44ee401862f2276674cce8513ba27615bc6be862f129e199c24e917b814e1f6a89dc56f1afa199c401889d148622043178a3b058e2ff498995dd146e5634c688a349d2702cc2d14d7d9476200c44e8a430efa228c6a689ed0db6616a401ca3b1a9a27b431786db1e06200c5218f79175e28f43ba985a975f35f4d0148038ade18bc40f95dd146e3c6c7818823174628ec6a689ed0db628c43be888d175e616c333958d146a253c252849d0d26247c40180511cbe0c7412580a7034d397e067891e9c1b033c9bf462f9a9a27b47068a3114360ce43178a3b0db6077c2b78cc5146667144d789d29c1b4114317ca3b1a9a27b450d8a050c5e290cbdf8a31120a274c19981df0ff215bc4548f1b1c1a28ca317c89d1a9a27b450d8a3b0db6077c3fc856f1e3628cc72f8f050c5e28d425896fb146228148898405340518be72f856f1e36217c50d8d4d1d2661ac8de93c1099a169c2d59a450c5e4a5c3cc95229d2728ec4f686db277e28f272fc56f1e3628cc6a689ed143628141998a3b03be1fe44e98e0db0d228d46ecc94f333a247a6a6cd4d1bb20dfc5188a3b14361fe42b7870508925c5c5218eaf171f22345c74dd99bb2220451d8d4d14361fe4224889d115250e45214dd99c1a15ba6a6d8df0add3076c7596b9227a2c9e33480608adf35342b78e5f1a9a22745938a310ade28e460e934f0c6e208c1bc8a04983b35342b7974f14662c9c50d8c1d13a628ec3fc8011146e28d4a5c857f177f12c46ec4b278ade619c6a6456f9a9a28e451d89ed0daa15bc7bc8a41177e28c41749045143628143fc8e93342e2c9c51e4bbf9a9a15bc7bc889d147218dc5df8ba3140938ae44e8d458c362e0c8e785a6977f28ec4f68a1b03be1fe42298d4d0ade2d241979717113a38ac3878d4523ae680c2028bbe9ef32274cbe456f9a9a227451c89ed1e0a60447818a31140a286c7bc8a410ade318a7bcd571339538ae6a68881103e28e4387856f148238acb6b4e938666077ca5c89b69a9b290c51d8df5148228ec3be8d4d1d263c26451997c9d2728ec32c8c1d2f6d353651c82e9208a28148ef8b77065e0dfc6a689ec9c57227c5e697532b2d35165188a3d0eea28e439f933a8adf225c2b790e3316e207c57e8a3114361c241dc89ed3396281496b912698c72274bee4c1d946228ec22499db14861fc4446877d183a290432c8df6983b28c4521888d148637d43f8877d31be3abc72c46a58ff21f4c352830e975f114c45185f51e06208c40f8f1b0b163fe434784a510ba050cad088f98afa01a42ad8f788c6f29046d189368adf004451b8899147a307449f8a390caa1cfc631912311f210d451d8a350d9e15fc2b78a3f1e0a21ec4e98601225628ccc6e89ed25a2688c502456f983a24fc51c8c63224628ec44c88f9086a019c0358a3d0e7e3a4c2b78a1b32c659148d38d35175e18dc42c84692eae45ea5d7d36f175e5eb269ac18506ce11ea2b7cc1d18c6448c51d889911f228d449f8a390d9e10d451e873f0caa15bc4e981851c56351450282af1a693a4e60e893f1472318c8918a3b113223e451a86cf086a28f439f86552d4a21f450d8291227635160c28e2b08f628141be8d35b44627b2631cc1d127e22646319925143635147498d35147e3c2451a92eb247a21da784c93f0ade274c0c288991e1148f60348a1b166e15742d38a35240644ee4e9856f8b6a28e43ef8a3b0d9e15ba69ac8991e0a21ec4e98c6d080a44ec69a8a34a27736545e68a049d2722646a28a3b324a01dc43d4d45b24a2f5c840923c983b226451892df147e63947499925183a15b42bc857b247a)) (q (ReplayFast.packedGroup 6 0x27dc05b87fb22563bfc75a8a5aa2575c9c5404bf18ee6209cd018081113a5c5c4119a130d9a0dfc51289f732f22a0445bcdab2099209e040978d141e2274202842d086a10cc21b91df324a28940028827302e159c0c285a713ba46c45344827810210d4c929a15085a006c0088a7505ca5e34507889d1b2e519c54394070786208cb2888b681035e34507889d149602045d78a83104e110cc928bf11b2e4a8c5434bf18102209c2218445000a6494bc6889d175e292c0088a7505ca605c2ae86450bb205040c3865928ce2a1ca0388931081209e040889d1e06277444e808134ba21ec5f899790c0229a4540912b14b6508c1b68826a84722740408baf2f163de45434fe5913a10f4ce6968710f22fc41b78621324a187c14b97ec81035e3444e8081150e5c5c7bc90870bea63ec655862507f25cfc0c080ab2fba193c2778594995717d444e90871ef2208c17688ada55e1654078982285cb00bc41e9a0708910b8e2fa862481035e34525801114ea20bca11929911260204b9f93e48103224cd2f801b2f1a4a645078a2506623f940088a75105e607c4bc8a810ff2254cd2e8db905ca0b8c6558081115969760089a5d14e969867438cccb4bf5e3494c801114ea20bcd0393e4b4bb15fc7158a68af1b22745d18823144a0de44fb9a5d2d5a681cbc68a80b4bb692c543904514962274411837913ee2e8c512919d0035696e81c801ab49760447bc571991f622748228ba312365c64c08992510ee662cb8291d30ec21e8a63ecc7d0af95fb616797ed24e54e8e9d189f0b4135bfc4e7833f140565e644e8250b1c361a451452b983be3702128d2b904a161467829a4aa3ef227441197170e1e5f748fb926506fe061ab7bc89d2e2e1bfc4f48823065e5ab400d99252572511e21a8443140e511cd048a02ad5b2274596cb2d30a2649279cc7092e2d2cae5058679140a20fc79c920d14225ab4cbc9717340e1c2488389e90d9e5bdc5039a1316555bde36795849e73281437e8eff2e2e220479c9559141a5bc458182d70b1618fcc7056f194323dec7084f3994321bf45c887e30cf2123c24a82d71606284c29589e925d266e4d0c8ba514193be6507874f1056519c1c890ad1e723be48ef96f7083622a4411832f17113ce6a338a0f0e9e42b442f920d13d21b9c50a96f11bba3ce47b395f4ade327a43738e8d1bba3ce463595f49df3283c3a796f1003533d6a33801b10be33d477c874f2de30ba48564ef990be3be4b785a5990be281ccbf801eb4af283c5fe8eb6ad9f292cb67801ab48b19bc0675a1f89522f92cedce8715a1674e5228ad114116746c2d92152ba1469630e91a4b39714fc66f594186c240bac82c953003563961b78363129d619ec929076b0bf028407d585b8c5a6412144c5dd051161669248f06b06b16d464f57b78b62205abd6c5650abe173271dc7f31c755e662ec8d7aaeaf330c06783230cde1b2ab9bc28f00095c2e4418d3aadf7189c3118004adaf0dacb6b56f38c3a0012061c5ab0b4e031c0619590adaf032456c92f5098e029a3a3c74d0e8e24e2b51c3eb25e2127cbae5667885e10c4002564991023082b09d92510f9568630c907eab2f565c0b09a1cab2f51d40b0811e991b2284646558382fa584a8edd1ab0649475e3808812a2371bec4094b498b6228d220bc609082e219a494c36d1ea518de0d49a1e8adf228c410401b8ade18dc37b8b49140a006c51889292e2e356c5218d7b148118de00d8a3116922814494856f0c6e1bfc88d8a411b465c5c68f8a42a39f1804567511b8ade18dc37f8d5a8c6f2d248ed89ed1472446c00d8a31169218dc502511ba236274c00d8a310ade45d48e98a3280372d24502856f23ae229400d8b95147a27b48e793130add475e2b791d726271bdc5c851d78ade66bc51c8b49140a29042b789ed262622148eb531396922814520874f0fca368c4948840a2372d2450289290ade446c1b78f031f8628e43f393131e0a2ddcb798a40a627281451c8a31114618da88dc56f16922814494911b1dfe60d44408a31262629046d18d1ca62715bc88d91d391463bfa88dc56f223622047788a312dae22349898a42a23715bc5a4892922363bc41c088a51f8629046d1946723a6210288dca31143615bcc9589ed16922814153911b1482228c5ae8a392b06290c02e9993147a0ee457e55838ade4c4eb9f98e4a2371124494856f2f3235ec51c911b14852d262b78b4932563fbec2999c496932d241ba93132dae3fba989c56f16920dd4518837913da17d47bc88a3224e290c5ae8a3d00ba28e27f7c56f16920dd47f78a1b14824c4c37b86652e2e290c75787f52872560c3ae90991479560e5a4856f14824c4c33286f7287252e434d84a52a475df402854b985f2072434a975ca8731a64ada81c9038268329cfc0330cca336c0ea8d670ee65f62989c4491252560c51c4171882205c422c4b498ade24a45a48fc3104628e44518a410fc65bca7f7c56f1afa15bc989836328de0b1c17f827712de44c47e181cd001e3fbc253528b86c625bc163992b1e0667548188e8d04ee4a2c694805108de228c9cf53c186c60b1c1928b5502ce48826b9c363058e07ec6b953138ade16446bec2c730fe1f6c33780609ae70c945aa8b1782ce0352494cb1712522e8c4518a410ade2ff437b8a390fc61d3c44086cd0892) (q (ReplayFast.packedGroup 6 0xdc0ae82d7299a124c02681832c99124ea33811f207e0ecc2bd8493077211a432784f70bb212a442494b282bb0ebc1db83dd023e687465e40f3830222740799a1510463bfc0ae887a88cb46ec5058447ae1227ca0aec4650af246ca079c18116c20a7420288f11c562274b8b88231dfe3ce419780f32e322b146cb8baf15fa111c9d383850772057432684f301ee02545864d97913a46ccb5393951e06483a562ccab01e75c5c3668f39113a3bfc4118b6103021dcc0408ac5340e468c2208dab0af2605c2b398e301e6308427b848f278e340a562c89d10460cbcb8b86cd1e723bfc0c08b611c56020400d8d97175e2b126cbc02f236646c45d1939496c3227443d4ac5904e5192478c181113a23c443d89b3853a532a478c181113a01a42bc981731c603b44114181913a36dc0c0904530222e8c4d988f10c362fc2478c181113a2e8c8228db7003602044788a1d158a0b945164ac5b4960602478c9b3030222744118379065e2e8cc0890451b6e006c040801116c2365cb9f88f11492291c527857f0caa2b143f18f7914a523c60c0981111e236e47c9cf7914e136e60c0981111e236e444e8db7174626cc8228bf10c023de45318eb513c936e60088f7914e215fc53e48f1913a36dc0c0981110460de4197801b11e2413c4f948f191e246744e648f1880e23c26cbc01b14d64b145264b6180360b04350865330ea101c6dc84070d422d824d9c181113a208c1bc832f2e2e1b345d19811208a36dc00d80810dfa26cc4138f93344a294c4ff8a2d080e365a7c9c89d1b6e06048228ba32e2e1b3441183790dfa60444d98081065e209c7c98f7914593e4e0c0889d1b6e4114b8b882306f21bf4c0889b3065e10147c94fdd8c6613bc2c54f9380360b046cb8db9939a40dc4f94d9780362d8616091049367227430d887d0b4e16a4274816731c5209e0088ca90fc6006c41384052b12680c491840711264f62491ca49143a291c527857f2959209e9d382e513de29347ee8a1c85cb1f8c8cb418196c2209c44e8db70302248c6cb82e514d6186c5c1887d02ce4e548fb42e5904e248c6cb818114ba2d84513801114ee22746db857f05ca669c5f889df0c023ad2172c011104e248c53b857f16c2289c3fd889d1b6e28446cb80810fce0b944d94d97904e0604b8b889d1b2e208a491c181113a208cb8b88271246365e1bf870e98df280c504902513d1248e491818114122d845018011141a209c44e8db72fba273c5f886010c36282c2bf8eb4924702040c0889d16c2365c4138db70022248ccd38bf10c02186c63787cf1ef236e4523893714e136e63e7857f14fa341e49b8a4898df4e9c3f38653003600446378a2305ca1f5a637c6530fce31bc44e8823065e101c6838a57206e275a683c7e70ca6341c97e8db89a0f0044ca7883d1d6a276a637cf931b7228725f8c87d272a662a491c1812e2e209c3874181913a36dc5f89a2526365f0c002843505c622744118f3916c22fc4d1297c32636001421a8385104e21dc30d93a7052a101419797170d9a365c6db801b0102004457e89230e7a2b9489481810286193c27980f70166036c637873b0ca244ac6839a231421341e6838a032572281a895c30d13d52fc679c9717113a208c19786cd16c2209c6db801b01020044a338bf1340621dc6ce9925288e59444fc89ff29e2194c654912aaca3367444e8db700225944b438ca9126e341c52656879a0e2a3ab28c89d10ee186c9d38d9d1b6e006c3a78a8f14a64ae45165447942e511c4f44bf1a8ce3ce4b8b86cd16c2365c41380811b56501c8dd96511b52285c505985117e159464fc89eb13f627cc30d94238b4e12a493151bb805e519c79c80810022508c8dd8597274e36aca338daca84728445068a030afe47828d8d4071b56519c8d84b61904e22740408baf16f200bc6d594672e2e208c5b086cd06da501c8d8d1b117e2285a8ddd06513e946c689597a7151544ae33e8d0729d624dc4f74d97913a36dc8ef8b791b2d36de43c99a510ed365e413889d175e3f9400d82bd142e5c5c4118b610d9a0db45f84cad90ee5914c924bf1940e441ccc34827913a5cfcb56801b104e1f1415e91df16c22de450394071959209eb9f802f010222745f88b6116f2209c509912b15292de698d97c32c8a0012413c827113a2fc45b0808116f25cfca3394071b2e0f445034d97ad5a006c4b38cadad5a006c8ca8a1697e3209c0408b792e7e280c1e88a2896f35cfc44e971710461bfc5bc89eb16c23c0c4f796ad003627a43f3873f1ef246544ff48278102209cb8b86ff13d25cfcb8b86ff13f6195400889f5060e00bc3f38d9713e61fec6d64827860e020444e882717e23004656973f2e12365e44e8eff10462e0c30d907f332a36da656d6ad0036282c5c1861b02ce365c83f8a17288e00125f8c209060e2fc4bd19a0906663c145034bf1904e1014b56801b2e7e020444e8bf11efe5c5c41186cd2e0e46c4a338a17206e19ec4e7848f070246748dd8caca3634c6c2fa92010c492fc6b56801b2e7e020444e8877324a44841e89976904f227443e9a252e2e208c366832f17e20204b9f96ad104e006a895c937149d41961e88a7897e35bdc50b4827a80e688c4bf9064810322740088a752f1a283c040882717e221f4300861b14d2208c7829a130afe0cbc1bf89dd144a) (ReplayFast.packedGroup 6 0x4f2490d94c90e8227ec54597bf149d14b6a10801b1e4a007cac54493987616a204dc6f719e23a344118ef101362f242d498c10b564dfc300861900b62ffc2668005001e124c29680f10b2114b678186f70d9a000c07b864f028a047c2fa924908c60914296873d18aa5fc4af68405076514b637b852c88c7118c00d452da84a5364bc493c8892715f429e804f1601026e41180ed0926180404d4493904603ac7818ef10dee33c40018493334250942968a111406285c50c882b185514b60018ef119e21bdc78180b3104603ac24999a1065e14b4c568a008a5b5094bda44938006006c7fc8463a8425094af78f252f82499c0d6ca111856280a001c89d01025c5c4118703000606b45c180ed030106b6040889d00063c0c610882307025c5c381870516ba06b4249852d08c61e0450892a30cc62a3a3c0c6cd0eea196c60c44638a5a006c0d68463005e020444e80031e06308441183812e2e1c1433c80111e82281c49187e5253a198e96092dd008d14b624981ad010222740018f0310460e04b8b87050e0619e42968f41148a27bc85e8a1c8a5b22746db87730102668424997170e0a1b345ae852d13f24cd4547452d8102124c0d6889d00063c0c5ae93a72e2e1c1438186cd2746124c040889d16ba118ccd097170e0605749da4493835a020444e80031e062d749d3846310460e04b8b87050e061b3452f89fb151628a425881df092655ec6db44939452641452741ad88c606b45364463810222740018f0310460e04b8b870316ba681cd018b1b0cce246c9fd8492835b020444e80031e062884b8b870513e62d749ad8a6a8303186c04dc5a7301e4992001c003113a208c008908108c66494296843f11c60a5c04d818308d20ebc07983b28137000c23199250a5a238c148843f0102684c44e8b5d0c364114b8b87050e0624fc6ce93b50c3e420401784792c9a0ee41ed83dd26e606040d6809b113a000c23199250a5a238c148964d26e610fc23c83dd07b6176400190450cc202020c0c003208a22740408b5d2e2e186c381893f1b3a4ed401781810bb21986c808d250b29118e6ce889d0102208c5ae887710f646cc23198168a5b02040019a13208a42046ce893f113a208cb8b87050e061b345ae80110c02186cc92861f276a10d443c87730a5a29ac52e89df144e65c475a452da3be00bc2298011035a196c63787e52876196ccb88acd1b8e3c8a0d6ca5f13f62784c70974a8137196c3a0809b18dd06065458a110e82026e3f2884880070204b8b8703113a2d740019a0734062ebc58d8667272a4fecc92998a80070204b8b8703113a2d74001861b013606045f896a73319060630d80812e2e1c0c44e91a50b4e660c2ac98e2813722749304003913a0204b8b87050e061b345ae8011000629ac53b8a8b149a27e42bf82a70136424cca1972311264b6c6db877327ad026e04097170e0a22745ae89f9149a0a9c4ef870314ba004453b89b9127a25f4411832f0d9a0d8c7f28a11003602d45ed81ad1ef22a3c3a088932fea44eca9d81730ef2422a001c0812e2e1c0c44e8b5d0ba60204b8b87050e065b8404097170d9a22745ae800314da5ad4153852d1f25000e00180812e2e1c0c366809b03024f6c7bc8a628a5b224c9eb41818006026cb8b86cd206905763a094c681370204b8b87030d9a22744118011130226f44a08a7914be278425880330b6661a451483631fca284c00d80b502ba2a5444987e5159a13cc26e8c970a5a026a0aed7170d9a2274c978b788007000c0ae865b1ef22a520aec003113a02045ae8f79151d000e44e808110465c5c38287030d9a2d74008800300363f946db877302ba2a2c526933513f1057632d8a2914be27ec536986913c1000e3e987c1005e0cbc0ae83632946060432d865d0cbe26044de894114f227ec5368a4f13c2284c15f80b51162000c47284f31b361d4c3aa8f01048113ce3c097388303528c3e08a6b12fa24f44dc8a77151628444ef8a4d13f20afc33086630e82224c05a8d9b116254ec3bc8ac882bb0e4401787d30fa21f243e0894b25b636f2040c89d030202040ae9045302213cc3ce879b324a662c43d462180a2492432285390b1513ce0ae889d10460de4b8b80810e1d05760408181113a05743ce879b32f2124ec92800508cb01a4cc4415d913a057443d889d10465c5c040818118c61c3c1bf998b00d2447a0aec89d10465c5c040862118c61c3c1bf815d0b1e162c90e937333b105760408181324a318c715889d10465c5c38782270f3200bc14b82910bb23de4a03876728ce4ed4924917904f903ce08f82d681030604040889d01e664943cc879d005e0574b8b8f390d9a119424982e32361124e232801b113a208c19797170d9a3ce40ae818101e664943ce8e2b010260445d188271ef25192232c39108ca05740c080f3324a0a5c43a8e2b010232ac2498b2b142d124e44e971730220b241d783e107c649247ee815e88cb02043f382db113a208c19797170d9a3ce40c080f3324a1e643ce8dab005e38ac0088493035e27e44f989f50fee15fc23287d71fca65aa249c7e70cfa1cf4a0392a710ae3bb400d44658fae56cc15d8a2882bb3c147bc8e2b030203ccc92879d34264e9c44e88232e2e1b347829753208a1e64017829705220a6c43a86210ee6020400894070ece05748f3846482bb)))) (q (q (ReplayFast.packedGroup 6 0x6304999889d1146000c5e49245011639347ec88a90a5a603450c452d8b16123c4519467110214b450789e9142e3be4295801b20be284a296c8a930fa63042c584831146519c4408003104e0e1441286b329aa48ac00d852d1999209e45488a311023d8c196840508722cdc14a8ff100361cdcd3043198cc60a842c7858b1fb2227445188a90006169c2d589230c321874026804b028600149288771094e337c00781d1104e209418c87da904f0254a3388810072207441386ff238a07c4116920d3016006cc7682910e6e501cc9482bd274a5f52413cfa30e1e3ea4767879530520ecca149407104e006a44ec663113a169c2d5861d11e20cec92898f291e322742d3861d0c320014a9e85ab103e1b3441182a10cc6000c174836d063a1c3c47885f30bee17d4a339245284a248c2c8848f19be3ea43b987952852501c75499d3298247bca0687b2924723d4692952491e3198c2c5858f243a193c9b98e08913b208c197881f0542198c001901511e20ba41b691a50e1e487426484c70d76499400280a70b4a0cb4202843900362274cb3858a913b17d4a128ff1113a1d3c41348f1903e0a8433189230906404cbc8804d0d6623c2296c52d29ad248e40f82a10cc6253c73986b3098e23c669288e581161f6a413cccd1df22862150c6630542207c41192d717460de42f9870f0676122e359995a8677169c2d5861d24a25654253859085435df433180390542169c2d586190c3a18d49ac80050b1e49441b182c717fa0cec38781fd2a2a68ec4d986ca867707c4984828f045a070c0dc80510932033a150c8a311024114331800305422ff44128b73065e0cec249848b0be6209c472913f01b123960018bfd11465f2ca108b731102411416d9a57300660249e44827af96006c75799ab1e49122e2c597910b1d0cee150882530aa1324ca2833b0b16163c25382f900c214e4c5797ae86776154ca285f3094e164459280608543198c01c881d104e4d642c8858b24920a848d2833b1afa1c3a19dc2c72a7e5a140f881ed28c10a862d480b32492228c001881d1102411401c925300d2019c245995b0e1e602c26698770386003c00d8207045a0a84be588e5153a295419d8ed891cb5f5419d8f16904f198c80984830be614e4ca288270c32122c3ed489d9dae27da413d77d208a16a4b8986468cc700a4610837b1846458455a80ad0c8618d42f992ff2026169a2e5c5cb143a27ac5138a2929925c522e5d4e32802104cbad95ba8aa35e54d2642218b962a72014c0291146208c4518ff90bea03c4327923d0b1500a62a8809b120a000ca1280290dfe48341108a9d14aa2a243a78ad10927000c33192448443026c0018551120a00a437f920d0442124cbe582bb28425094bea833108262e24186924501662f22249d1a503ba186466342218006154448280290dfe5094110998f1539088600d809b0006154448280290dfe48341c1904b284a519c41397cb234a032455f81dd0926016c30c822109160cac59b91ad2159209e00d82bd2bde50941838eaf0b965ee4bea45cb94aa0b9454440298aa2026c3878daf28ce000ca128029003657bc915889d0a5a29545448a19169a2802296d4670a5a3be2014c003284a154404d870f1b5e628474686cd104e00a441585cb1046124c063889d11ca292c4f78a070e9e06bc19988f11f92535499e83b91f5a131c6b0908f0d96184431e8ecf271a03fc1d981372b2d239641594d51ac2180467b489d944a28745698a028b97172c014c0030136154438798a11b5e209ca128a55151228641e6893730924914a6a86111792434c01498f88b97000c04d85510e1e62846d78827284a172ca0388e511e2227448d89e891e327bcc0c8a068b9736bca6a8fad098e169c2d5861d0b9603ac99e8ecf20be61e42c84827a84a2a745298a2d29aa131c2d386010c221f4692288f28aa3026c0018b911ab62094649917f0aa2209c54e956d0fa2600a413c00301362e446ad882522fe50946498551104e2394478942514aa28649dc83cd0fa26122478cc690a5223c45038a1113d21f4448dc05d142523c64139425113a5f544f787d1035e334c52748e59512283c5258a87113b20ac5684827a80e1f44a10920d2f965f043a793b9149627dcbdf8a808fa361543e4c66d29a91546a12946701ba006c91590ad0e9e2a244bd8a0f0a5b1fd400f409b800633c404d8b911ab6209440f917f284a14b4332982530aa132463e87c9248a1f4431a92490b52031c2a892968fa7282450389e9142e1bcc6cd47d19ab6000c412866530aa1f249229825099245fc5c88cf10b1e1f4405580a10c3a4c8c2a8c005232206fc0fc873d2b7a359c3b987d31412281c4f48a190de615423e9ceaf003642445298f1913fd1f462d480ed0c8d1f265e480eb19d514b66ad8b910006118c29686638c221784bcd452dae5a5084be0991f2792198caf694012b765fecbad409b99e23a3400186cd0dee026c44088a31152207424980b3019214b4aee873d18aa232cbc295ed2b2e4c8c2028eaf0f0309bc1d9452d8dee000ca1097c12bba49140d687e50a5a1e049e48a55145e199ccf983cd23b20aec24e87c88f03000c37b95dd248a06b4a1086790f023d044f78a1d03be0ccc4db47c98c6e1a723c0d4212f821f9429692451666347c33185d91f0267ca331d421300a) (ReplayFast.packedGroup 6 0x176c46382e9016228a45368d9d88462e9267bc88519ed24ce0018777190e1bdc10986ff140224ccc1b4d9791522f34d118a1892670f448228f7a8427321c37b8cc70006365ca2482131eb62952109cc870dee000cc1b8cc70dfe365ca12802f0ef21ddc3bd82131402603453f8221145e0a9c7bd8a43059235fc49985db079e0ce400189c9129a26346bf89330bba0ee445e9031159205c44f34d9780065094c1b9407005e2a5453c8a4f152e1f8c3c187851b26587c2ee85db0162231c53687f31bbd35f653a83d1141935d6b728a90990f538464380032dc935b648d8d1f8d0e1642663c6fd29c2331c67bc003152d331e37e94e10eea321e0018a90969b2a3c3ba8a9484272a741098c871699084eb728a910dee1bf437f86cd005e331c2ec80b104263c0c454980d1ef60b1cca083b93091084e4f38a6514e616cc50080332dca2a443b9802f05d22954c0682a706a23dec16383631ae6162c4bb8061091e126466f8212998f2a5cb728a910dee60dc6bf8a9c995755944124c979afa563a61dc2cf1d3630ea643c2e9291d318eb768a8e98ab2a849e187fd2e9130ee6c48faf1626046c85285d520760014a0b8d749857228c1624c198b4e16ac30e959497e31bdc7874b4f969e006a58acb152ca617442ea856100092c5608c8b1497b7599c002968d03e25a125ecc70118fd2dae06491a503ba4184560c61900092a962198367030a34d423b8273056641c4b2249b7969a52ba2e5cfa323850c362e5830d1f0250fa2e5c5a90b5615944db84a3093a129448f803926fe1bdccdf8aa50b1e4d44045805131820014a7f85ca954b1bdcc1e49b78b52162cc1e83198dee1c0c4a7430d861a164473988f52a1d0c362ec849d019e0c3418c89b7149d0c663828319005e3472186c83f061926de33c8f410e0a5d6a186c49d0946176400192490bee60f418685a68d13281c33389b714a200bc33586690cca19442c585911ce60284a878089212622043448aa50d3e1c14381937f30e92a963ec873d2252150c5cb805114a609bc1da90908d1326dc52886690cd61644050970f0112162c7398a070cce1f640d48689104a0e140e28dd314a6100c5a795c1003526de3328a4d0dae28743fe89b7140e0aec5528b610cca293433586690ca22f645ed858b0b2239cc04a80a12a1e4dfc56081d503be27bc5b581a905cd2dae38386150d3e150c5b54bdb8ffa26dc5038665149a19ac33484a3148a4dfc94b8c8113a926de4a5891b175e0cbc4db4bd9948e2d8450e8aa5232628745528b610cd619a42c880a121f62752560cb6113aa5c3c88a8a1d0ff22b044914baf935e07245d0859105fe1274ca249af860226bc1824b618fba1f7c3f08a531496252c5034b4d907e2cde0019424965b1d3c33e4b2b9c3e3b54c19811928e12c9e42f8ba50c063abcbb490d8961b1b642d8888927d21efcb6a4ac585ae50224dbca5114a6199452685910946291436e94af235d26be3ec98d93289252e4a5862f9ba60fd4317494b927a25065cb80af07ee164c34a849d349d24f6478858a923719ac59348f1894a588a317c5ff1ba62e5c0e4862f060623563ec99450eff127434e462f9ba607242ff8b970b121a74b5e8b268633280c50389e9010228540738a110c5e0c6450c888b20f10c663178319142e27a40408a1501ce2844501877f1422281c44c901d058a441a3bfca0303be281c3bf88d5270a283a46accfb20391dfe36f8881280918be18c89e9010228540738a110dbe280c3e0923b209a285c3b991070b3a199c39a89511f3655ac7b8431993d2020450a80e714221b7c503941b11225012073c081142a281c4f480e7142e5064448877e81cf18bc0408a15139e281c50180e7141640e45028319143268644458ba48633226459640e781ce2264975861b17b241b44d98b8281cf281c0408a15112a27a44e78a032f46286418c877311aa28542db8a09159e039c5a948d5986601e45048f9f141d18be0408a03140e5e8c4f48a0d0c5e280c4e780b7142a004450c8a07111635b43bf462f941a282c0408a1513d2280c50397a3139e23543178a0891ab281c50680111432222c99b4081870a02044f488d5141625bc7e180b091ab000c503896f143268644468ba5141a3f0c4b9891b141d227641a81ac810327a45018a11070a281cbd1889d141e545c0408a18913b28440ef89cf12b6282437089ae904f3f0c41188a328cd0c6642f9a19140e222c18c8b3a8eff281c03c8a0f14062c7c37a86b3a6a6282218cca0711161efc4158835142e28345038a0300f22c7c50786f511aa28220d6ca0710be22340d641d9837e19ac01c80d300d22ffc37b8fc30d320e1413a930503de0762186d24500720334067808f2e1e172c1868a9d14aa347450c430dab2e02cc9228319061a285a18ccc170631172e37b86651f864cccc20838503e614b60e28230863350845ff806b122a081ca718eaf0b961c1418c81c531ce0eca18cd50131ed0c36c238a2d05761fd418640b18cc60a8444e80b10c6a17cc2fb85a90b4e04c4806859081630a8444e88a31152220433180390006162c2c78fa30632120c253804d009e02c47378d252a1e2f242d4891f3182491430093330a5a1bfccd4945d03e6501c11890bf00da0ecc00d8c870efd14b62c583190906163c33182a1094e0134692950f123e)) (q (ReplayFast.packedGroup 6 0x3ce44678a191f3e0b2406c924519d65df4aac96d3093e1254028962700c20934ccf8675037a069a06cc2eb1522367c77688a311523ce450c8a011512220454e99bb14aa233c7cf82c90e9e1b543298d4f0cf606a4247884307720bf440e837b225e466c27c80d9166a1f6a7cfc74f232a006a776ceed14322f346cf8eed1432233cca682eb153a28045488ba3151229546a781a90e9e50946fc87731e4a233c41182c91d363e7c71282551daa667c0d34fe58592389476a8f931fbb058cd0e4f9f859219d4c8b806106053e4e1648e2504aa2be43c64eed85d62a446cf8eed1e72233c615996c9e732804544916515393bb66cf82db103e233c17590e3314e2a72175cd9f119e19b437e8d5b153a3bb479c82eb301a362474e4f3994022a2477681af0dfa356c54e8a2f1e720ccc5a74eed94022a2437386fd1ab62a74467866d14325cac5fe8a5504420a9c00d82c91c4a095477683e332aa44b26cfcd9f198a28626cfcd9f119d3de676c801a9e73233c37e8d5b145e3bfc4548f230cf261b2791ca55153a280454481af23093c4e39a87390ac61472224c0031dee491461584489e1f3b243d34eed875e54a4c8482990d893b5e1d7843b08720012767c06b00ce18c2751c85f060e281c5058a0d3432221c5d24dc5919e084c8c6870309a620a46e29425308e57fc54a87f51aed37163818829119e084c8c6802f110a371451495bb317d37163818829231a128c66287031b8a4a8c34492329b8b3314467802f26a606b26cbca23318a62fa54bd8c53441233e6cb8dc5152e2a2432a8213208a233c5de913114ca0a84c218a91159a29ca467c8cf153a29546e28a97136e2a2439f82133075365e6e288cf153a2a5c54486550e7e28649518a551152207c366882306fe365c50048cf952e3714544873f1d462864451881f0d9a1f9c2fa88ce9d47228c6108f089b8b37144518f1b0bea207c751865916c63fe42c5868f094a21740a188f902bd3a8e6e288a3103e1c145ae93c89b8b2a5c54e8dc514324a8c52a82e9115228bc40f8b5d0e0a5e045484dc5952e2a743a08213198a29948228a55136e64cc5008c878de6335a467c58b0fab123c751430da07a2a42109c1710006321c54b8ecf1dda295441f89b7254628644678171190e00bc3b98213061a000c54b877b0ef23b3c76b8eed14aa20fc4db92a3143237141608f0f0faa1f14539882506f6279c4e4894d131a1b0c25480b70ff61d0458288430bba176c1e788bd159218142d14dc582e2000c3b98213190e0c3454b8ecf1dae3bb452a883f2546286453987fb060e3712467c6650ce219bcc1b8061119e35fa787c01b0592000c6ef8a7e9b8b000c412837b13ce2dcc5008a731b8a075436286510cca19c433799bb00c233acc584eed84262e4276bc00302e2084c51782eb000605c45178ecf152e084c76b8bfd14313b5e00192a314a93b3e0b880030426356c54e4eb59d7e38f2754c09f012539ae3328ff49c771a6c0ca8f309c57018417f4dc594e628bc6f995f899ef1f64338866f00c2558a186c2131722084c41280030619238e2c799cb0b210c364718cf7190e084c3b9972502e22a74a12881f17aa02c43328f130d8a645463e8dc50b520c747158ceb0b1e492471d830d011e5dc4a1c4e3b8b22067c8c8977103b138ae18e950f24a206540ad975f18cd371631a861d26f6163c7b181f303f201841c24bd597aa36e65a98acf3476359e31a858e99ef084c6ad837b190e4c2c0b8802f0006286404d980c984b62bc00241738b6638ea0b8c213005e1ddc4718a9502e220941c0836f184a3d6c51489370fea05cc7ae4c2590be084c6118f7a82e705c410988291eb61ddca70885f0ee61994c9c8d6722fe3dec0ea9821145105c63bb885f11c62a541098b9102e605c4a17877702e605c44718a9519ee00bc735877704265384412836314521fd41bc89fb172256ec1978f5b10be5d344718a95198a60e4379939e82e7084ca708777104a0cbc5c88f5b10be238c54a87730f8a1f8c3f28f5d1ef619941b18d67184a28a20b8c21329c21ddc412832f17223d6c42f974d11c62a543c187851b720d8c1bc8a292b7627ec1538cf7240a11540b98171118e37142ed82c914f2377e3ed8ceb1b7b19bc33880609b73084c4128b911eb6217cba68f7b0eee238c54a83cd19ee53841098773005e2ccc9f2873d0cca04246b38699307208640d4917513f5238e6ad82138426238c42f8db91eb62294778974d198f238ca708cc7042636e47ad8ce312661bf4c1c87771b7a29b430185b305d229b44528ef1262136f647194e10dee1bf40584db991c61ddc47194e10dee1bf46de87f31b7136f6471888d29c2084c67189330dee1bf40588a6d0c0622b47ac801a915b228c41185f505da421c456997c998f084c67188e31266538437b86fd0afe331c6dcc0b114d9331e3bb88e292671ddc53c48e38006238a2a9ca5f13e2296c2a989331411300605080f692671954d1148e38426238c32c8f0891c7084c4518a2f152e35d437b98370caa1cfc37e8a650dfe280436680b10bea30045399a231ef667144f385b3016e4b7a109cc870dee5b8c64386f7280e1bfc66386cd042624cc54a89fb11c624144f048e399ee2a0c3f18a790ee600bc8228a13035e0d2c4bf801b11c62a5c3c287831f920f541e9884119ee) (q (ReplayFast.packedGroup 6 0x146c175501d8cce029480e8bec9cc720fc9228b231cc62a243838667014a2fb2731c83f248a2c8c74e830d15361f742f08f39275a4a048c98e63152219b43809124a3270c3454d832f238a28bca3583432be5461615880509a4f01449248bc0919f0c34a2a47a18fba349a186c0d9061a643c54e98dd14aa1e849748a2f06621f9416d88cf248a33ac04a98b4919f0c3406c88cf1f1a2a24c878a9d0e9e637452a87a1284a2b423d0c0d9061a2ef450c44498d2e1a6425281bb038a6834028430d8f4222a452a88a3153a0c34467844901b246145b98a19126e55f454451858f4222a452a88a3153a220418688cf089203643828a8933761d3c8c28a190e9e233c06c884305ca0ee452193bb05923a6c03095988f430c3453280d91046207c38286ff01622a44539996f09621e828c2c881114622a4c268a9c8f4303641c1836d13ce376c517430d861a2a248c287a1119d461606c85e1230644ac467518383760714c80430daab2178406c867933723f649d695211f563f5c009830d14e5245e8a18916a2f31c1460e51658a360b5a895c66722b5055e45091b902ad045e30d88a1022e44aa89dc8a10f2242f20abc8a1217a42043cb8156a25722848de911fa102001288ac1470aba192a869d0d313092b2e4c289451595434e4488968a17b21e443b8435324942b69a885929f73199c7dc5093910a5512847c8852117000c4e450719be6007a827c49511ea164281fce9b00c1259e16785e70bda5f7c12685c90a32259c1db503da0be001281bc589175d40d67b28de90ba92c4608c8b10a0632b3c5a9816901a5409621495070a26591a811c6972f9e1db280ec6f91025405e317900d815a164a7f8c0af172d2e9e251862f0b26246c0578b97174e21727f2c34928f517be289875f0bde55527e7c1470286502c28d80929f3f5454a8683269e73178408c951e9e4b3aec7088d830c02282c0ee8a029e4727d45068015146d3bb605085909c5f003c33a8f129b3f514ca8e4d9984ee050c0284d6982361754b408b14977f2efc4314d59b106054468286031a9f14a453e4d1b8fe2651a5dfc86533fe63125a7c57b094213f258eca1d1ec262fa580c6671ee21d644a8869732461ce24b3d0a5087600124a6c2d70fb512be37e89c6881f0b1cc0d9944873f163c2c580ab15ca460a175c917059753642f6412f815a2eba06cc8cf025e2a241108a9d05d622a452a80d914320f345008345073e0a9c4408667081e61ac1658951032a06642578f2533f2115440e8d68895f06648a187350ac61e9c14e8e2f202e387a207ca1915121bdcabe42cb873e003c467812f1512199c8ad869d094a0b2c12a8f1285970e7c17588a9025e2a2446786670d321bdc9f38f2481b30e7c17588a914aa233c0978a890cce03645328a010de6103c0e082cb0d3220746ac82fd028602b499189e7049600cc1a8954b08c7075466d439f85d6233c0978a890cce0e7c207977d28724c8c40e81c9175e1a7424e8060881f233c09799fd15110e7e467812f15120e7c819875d34190e7e0978a89073e103c23188cf025e2a2411082eb1152295450c839f153a0f3444084af129a491468d494d8bc20aac05044af895e33ac92244af91023472231c5d9093a1046050858e881f03640978a89073e198c53988cf04422a7417588a914aa286450083450cce29943798bf116021a745488def04d606a42588b4f1522280439a8d890ee63664517439f919e04bc54482eb1402199c06c8a6513ce0e7c34e81a9324d0e7e4f388cf025e2a241cf849d33e50e7e06c8a6505d622a4467812f1512088424e99f90dee577440e8a9108c6029c72f90b514e637bccb780b3177d0bae467812f1512088454e866701b2299450086f316ba2a44c35839f14e612c417582e91e062e8cc3e89e7143200cc2d98d8900363f3c58e42eb81b229940978a8916ba2a441cf8a73096237bc467986b0cce280437989c9129a263451781df05d6279cce290230cba197c4b38a551e4a5ffc2028411081e12bc3568ac90ee622c439987351daa01fc12684851601259e517896714c90bae5178a732e360baa4b3cef130d2279a1cfc12f15122d7454888cf01b228043318823065e259c5179421073e077c8228dd91431259e4118b5d31ca12747d78e5e873f2d7446786672126350479242eb94e640ac5174221914631da097c8cf140204bc54e88a31856438cca6801b14aa259c50c412f825e006c41f8679044204bc00d8a01208a0ba44828a192dfe25fa097c0d914ca2804379874f05d619e4467839f1b3e19b46a788cf107e19e4aac812f05923f947128e9b009a012c12a87711e2504be41f8679025e28626cfc0d90e1e5564058996f277203645fe99c52b61353e3b980d914ca2804379874f05d6353c50c90452b0a29526a7c83f0cf204bec0688a905d22414411812f145d0e7e24788cf01b21d3c3f1883f0cf202c4539830d1a9e0e7c6c68a90873f233c12a923901b202c433699cf1a8236243ed8793143228bc0ff83a5073e51440028f230d8e05f49b84d4f81b2233c33c80b114e60c347ec8a6530f61dcc81e8a910cda1e4c39c80050a821dc413a8d411b1228645178f23115205f49d0430d8cf22994129987b0ee61e5418642eb8fc620fc3e692451b1e556206cc2eb1522367c5448eed114622a454e99bb14aa) (ReplayFast.packedGroup 6 0x1cd439c98d50f2a14cc00a80051342179430b8d2122de4e72591cb2321c6269444a888d192b422c4e04b23848e2c8c4e08c95065e15ba64acb2313826544373867904120242591c6e70fbe1aec4d28b2328f60d5c1a0834d132226744cc99e107de3d32591c6bb114e269235dc3530715091e1048b23192a091c4e090e3114665444d2987d1e0647644cc4247992a2c8c19782470cda08241a9835706820d344d28991133a26641f794331d1e0b1c17e8ae51b922d9c35d87270d6e496a64ac9c5164600fc020805300aa015c01e8247127232544e0835306ae0d041a689a5132226744cc87e30e9e44ec4e4888310560b1c42183b93281325601f804100a6015402b803d048e24e4366807300ea000c186874f110a1eea591c03f0082014c02a8057007a091c49c86cd00e601d459189c1192a65444e2874f208a000ca1287ba992b082412386cd01212f264518afc973b1dcc3da4b2f81a24cf2591c03f0082014c02a8057007a091c49c86cd0fbe0e2c6ee89a5162344ec4e44aa1892a16424a3c66d098e1b2c2d39a2d0b551e9e2da82eb815a2642123c2eb0df21bdc4e086cd048e26641a687e116a226a44e085b1135a169c30d8ddd1391091e17586f713821be44d4866d0f4e091cbbb85b1135a350405691611ff2169c4d08baf0bb2271430d83730fba27245ce89a48f4f1bdc4e083570f4e2642123c24713811e9e17586f713820cbc1a98341134a267416396011b921c9c35c81fb03fa1aec002830105fe07241ec92f104ae143439b47278cda1b2c99e83288d7719b435c81fb03fa027c00285170e650bae35d86b704121be474689a90dee1b3425489c10cda0bac2db85b1132226b43ed84c708961c9c73e8199014a456a393c0a1252e3bb42c78ce90b510bae037807509bd091e6198881111e31dc4e2420b90ca218c0aa820b048e2b244d88e111359091e4ba8e1112e1082e305860714cd044689982a881470c3454d82eb0bc20aac05186670cda19d45448a910222279c65a85b50b1e29cca878bc88223028c33a82eb0bc20aac20840a381460bac2f0830d15361f74550811104162a24371947b28aa0cbc861966715f5082e0dd915a82232a8450c82eb061a2a6c3ee81110416279c1a7824728f5082e2f082eb21862a8405182ab061a2a6c3ee820b14e61c9c54486e328aa029cb33927a8e4f0bac088915a8417044455080a305d61784155830d15361f7410582478dc644ac544420b861a2a6ca2a8beb2c064e4c53241118bc20bac861820b1542286405182ab061a2a6cb8f8513165e4a049fd82af048e014408885d10c2229cc393967f13cd1c9e1a78d3a848f28641868a9b038a09dc5448ab928d60d3c85889e681470bac2f082ab041620fc1868a9b14021bc43938a19128e204c3d380a30e661cd42898519048e3d5c59192f718a9091e978824681470aacca2830d107e2a6c32886670cea4eb45448b2f25022c44a8c80a30a260144978957518eb06a464a4b1192ee0cbc62a47a7928e2a441868a9b041628043788727143217843ee87a70cce19d439590792a3251a451747a7928e0bac2f0830d15362804378872714324eb43d38291052e0aacca299bd0a264bc463a827d1d922c4263ac30d1536280437887271432251c17585e12a9a4eb4cde851325e21e9c1488297053a469c40982ab195e31d45448917162131d60d48947061a2a6c63a8a90995f4bc41868a9b2a9650745448051030656fcce04c758ca632524a3c2eb061a2a6c50086f10e4e28642f08946848f2cbc940824716212cbeaa3951e928f19b44a34b238e66144c978873505561a6448b81971623014405181112fc12a8617585e1128f0aac78e49178cce5aa2393c7dd1e651c96768947a8b9f0b1c8aa4467b28a0192175c2eb061a2a6c3ee873d2ba6173c23385d50a361c9478e44678416029441f84670ee2144c2a08c7488cf082c2e7830d1536029454495bf04ea0fac92e93ed02fa119a2e7c30d1536029454486e3107e082c52187dd14320f0c4a38a0128f65154197834f13ce061485b8a7331d229949c98035275a0314a078bdb165d082e1868a9b122e0294544820b059e0b24a358ab88417245c10586730cea1c94393811b2fa21752105c9170e7a0bac1868a9b0fba082c12984291c420eba105c9170b9e082ca8896471626144c2ea88f70235082e2e7842b2502146410589570e760e6c1d488cf8bda2c52105c519122e44442eb820b1646046a2e7c917014a0c3454d87dd04aa2c445a18caf250260cc2b48a911542398c2138a2f20f228042f085cf073a233c0dc8cb89cc7245caf0820a995f10ac9cc4b118e4214649a38ed4922f245c16a86752c5a450c812842b0a324a0248bcb11059617b416b811b122e58ac58a4b238a3658d4af091112d852c461ed90ba859719cc28d82cb05550bae6578a01162229941868a9b107e49145918e9d05d6029454486e90fba178479c93ad000a464ca3d4c0d86e23032657cb1114ca0c3454d883f248a2c8c74e82eb014a2a24374905d143256bc65789e696233a74591883f248a0c3454d87dd1cc6280480e8a891d9a417450c95af2dba279a175c2eb0ce619d408d8b11122e491c2f692b521752c46339867502361f643988513256a0ed2175d197204a0bac2898519256a2c4400242eba2860baa8cbc2d705aa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6401f80570082015401e8053118e082464883d1048e26d40cc86f71e621a543db89c511462eea3dbc5c1138208544d286f51621091e12385c1842a269437a899904121f8437888951fa9085637a89990b8227043f082150de23fec1758c288b8303943ec803f00ae010402a803d00a6005446387b7042622a403980750b811ede379880313511bd600a87b70dea2704c2989a904261bcc59145c18b821ed2591d6491ffd1bd607282c7133a0b244d0821500e601c437a89a5112a2fc237ac7b7002a1bd4440888f138a0fbc42b888106e60fbc5fb854305d61dac13a96368deb1edc1b986f501ca0b1c4ce82c9134200fc02b804100aa00f40298015118e391c4e283ef1646101420d89c91386226ccf74b2381ea01cc03a83ef1646215c39e87ba9647226c84c89c88f6f0394163899d0592268401f80570082015401e8053002a231c59188810f6e271445189c101ea34ec4d2889b1392106c84c4d3b81ca0b244d082c7133a2c8c440821500e601c45f8c40708b11ede5918881007e015c0208055007a014c00a88c700e601d45f882130e821eda5f8cb231102393a591c2151a7627045f889c50fba2c8a5f8cd3b138226440729945041239f42db8e6317e139f637a82150dd6206417589b49cc75ddc2fa87131cb712542c54e4f9382391e3ee86f5042a51ea37ac0e504121b3437a8bf09a7703943ec803f00ae010402a803d00a60054463820900e601d410985c10f6a1b343798bf1881e26a2410c4c71831170639e873f0e8226d44e286f718ad085607285c113320b1c4ce8339134a085482289c08b83039410a89c1068a269441088a50b822712410c0e5042a2704197803f00ae010402a803d00a600544638821133624e4109873f1a7508561a6834113320b1c4ce40e5807e015c0208055007a014c00a88c701ca06a4a0489390caa08544e0873f15d1085601f804100a6015402b803d281224e407281a917e21b9c10a4b11962226625f8c03f00ae010402a803d00a600544639409127201cc03a8bf10d9a084c710c73f0f6937261e6973c8e8f03d443142eb911e22543a389c481cb0bac4e080e513320d343f08dc9164627126e4c0e513320bac4e087e1069a1bc47fd8c29112a1d1e49f89a485d700fc02b804100aa00f40298015118e1d1c39e873f05d626d23a3c0150e8e2714109807300ea228c77f89a90de61ed269dc07300ea1b343da4747807e015c0208055007a014c00a88c70e8e423c039807504261eda2e0cb11134a0ccc1a585c096230f341a2973d110e422a3a3c05700aa014c020803d0e7a1d1c175c6651fbd039607289c105d6423c4e28b11134a3246446908a96230fbc98f42eb81ca091e4e08015007e015c0208055007a014c463821300e601d43db8fff0e7a1cfc3668f75136903965888247012a0bac037807106ae0392123cd3b13220d5c6488247192234ec4c8835716222ed269dcd3b134a0d4c44a830307725cf269dc37306012c46588832f06820d4c1ab899d134a264418087a71a4226b497989a8995f02cc5a94b11962232bc69d89a5015a1ff402b805500a6010401e803f2eee01e449c4d3b96221e9c4d68d211352130410480ad006e2b3c5a98e990c3a4f4c9284d218b6e0baa657ccaf111e2712657c7a7135a22544d283ef05fa0dcc1ae89910b6e17d44d4858b098240c424a952496232c44648c88f138a0c0c1f78b8d912a2692588c6f1235e091e4e2830307720fbcb9e89a4839f3a1c4204015802a27141048247039e2c445c68c912e5627043ee93e9138232bc4d48e8d0b6e2644674c373197306146944caf9382103c65789ad0f4e16d44c883732d4640ba657c66d30aa1304567947f2b2132465c681cf048e1bc4b9589c0971b091c00a81cf162227144d28b8d138231763ee835318512e361238b8d17e30cbc4124b8d839e000c4e489a5048e005458889c50cda5cf4b1283b9077a101420989a11c32454c7124b11938a26dc4408b8d1382220c58841cf802a2714039805700aa014c020803d00ea00fc0e789390e9e1b9c3dd8885162226da0e7c1cf002a27144cc87e5048e19b45f883b918ba1a64657826d0e7a029481986c51ede26c41ee882f136e210a5f8cbf118bb073c00a89c5048e19b4039807518ba1a643b987910e7a32e44e44c5d839e091c3368699014a317439d4bf1933200544e282470cda01cc0388caf0d8a2fc46484caf839e091c3368e4e97e319b4123983f039e08240ce81ff17e209343ff8caf0f261c8c8d3869f022a042cca44caf8cda1b0c6579033021e042c2628004995f1a7c39984830a66046c9174bf1833a516412b4b9d9c8e565a0e7c20900ae01540298041007a00fc5f88939039e065400a89c5048e19b403980750e9e1b9c5ce86c497e300544e2899900e601c45f88c91934a0f341a289b708b52fc64cc820912a232bc00a89c5048e19b40398075192227045f88e3b0e7a1b143b98791061a32e644287b6995f00544e28695192227048478015138a19b41048caf0022028c5778fb9129a26744d087f524cd32be33687350e721e4c8854c918fca0d34591c88f18512c063f08ddc802b2c8c4da866d048e1d6400a993b1f2a3dc4c9d87590d2e5c7c2998dd32c4500561048247164626d411089c101ea3244440866d0eb21a5c7b88999160225443f085bb1cb6) (ReplayFast.packedGroup 6 0x46e46e54e21939242f43b9908100e6015c02a8053008200f403a803f000a1e5c6e5ce21118d34ee69d8015132a372c4e28e370fc21f7c4cc89b50e0e071c251862f0d36391e48d85929c6f1b5c5e189a49b971b5c4d287dd178534ee0728d3b157936860728abc98a31c1c0e382fd0fb23144ca24d3b802a26543ee87e10fbe27144cc89b507de1c1c9c181c7094631fe48d869a98bf00d41be8185272634ac0b4816730b20ac4a734bc381c62c7c4ce421580e601d436b821495ab039456a4b8d81ca58923d3c10f00a10746055932282570df409540e381ca038c4cc87e10f4e20540e887a78f4e2e325ddc26f1205074600a8995177626b42da89910b6226a401a836b01c626643f080e528f61b345e189b903ea4d4c63f823304e207443388bf785a661725e1c7a7134a038c942899897771e9c4d280e301ca2eec4c885b71352485c8d28005178626841678439244a272444589992e7a37241dc89c532363fe25e1c7a7134a038c4cc80e507762254b9e4bbb8f4e26940728015132a03248d281dd0c3618644e48005111630f420296248f6f039440a47a78f6e1e9a425c18506ca1c1c9c980351ca646a40628b4f00a2050c0a29887000a15e476e99f08f6f1edc4d6884b002a26542da85b1132226a4bce870723524c8a3dbc0e313321f840728bc3138a1edc86d89c9110620523dbc05300aa00fc02b803d0082212c00a899506ca3d4c79b8bf70f6e2eea5fbc0e313321f840728433162227225e1c93f1097038c4cc80e500ae01540298041007a00fc49c884b0f6e2d4400a89950dd21b444d482d313711ede07180a717ee00544ca87b7063e4e4c4d485b116d626b23dbc0e3014e2fdc1688015132a1edc5e189ac97ef26442db89a9092a2f6e739904e978703240ee8e3720c23fa23dbc0a7002a26541b285b50b6226444d48185006a12544708e531ce649242f987b72d19212e01f804100a6015402b803d127200544ca83650f4e212c5dd89ad0b6a26440c28bc309bd2eee00a8995064e0c9457d80d103e23fa4a304b1191122af2425c4331392038c4cc87e101ca2fdc6ee47a781c626640728bf716a1137e0728ab881c72eec4c884df002a2654072806f00e2038c4da884b2d71038e4c884df01ca01bc03880e309be00544ca80e500ae01540298041007a00fc5e98c9f1e6d1aee1af87071839137e00a899501ca137c4c885b70b6a26a44d691a5242e00149848443080a599c4e489a51116589226fc2c7002a26543d38015132a0d7c2a840e59622137c4ce833706860cf44cc8991134a00544ca988d0d76272445080e5111e0bac4e283ef21c66794c8391fe81cb26a43778da1136a24fc07246bb802a2654c4689a90dde22245ed87770d7626f25edc889002a2654c4689a90dde3ffa26fcb11065e2f6c4c8834f06aa26644d284df058e00544ca805700aa014c020803d007e317c0fa9a3d048e24e44e48889191d317e5fb82c7002a265402b805500a6010401e803f1e6e317c4e488a1324210cc4638d3b33da690a69dc07507de27144478dca98bf01cc03a88890f71137e00a8995058e1dcc60f89c917ee137a60fc8a108665574b094bdb96222eec4cc83490fc226945ed8bf727d1137e3b98015132a01bc03a87770efa26f44dc81f50cda1b2c5f084a90e02137c4d44bf98cda07d43658e7122ee2bec60f80a697ef00544ca86ef0dc61b5c4d489b513722fc61699a3c97b70cbc5dd8999069226940c28bc39102222444789c9138a658c6464bbb802a2654591c2c721c92c461978015132a2c444d28355067a0d244c8899d13320b1c2a887a7935a1e9c8704b11865e00544ca8b11135a2c8c4d485b713222dac4ce8337133234848b0977d0be66212591c015132a2c8c4ce833706862664c46899096472c444d68015132a2c8c5dd8991006a31aa5ddc015132a0d3c4cc8bc308cd2c8e58889ad0ffa00544ca84b9234a2afc2d389910c320d3c62f966726122662588c32f002a26542cb85b50b6226444d4988d006a06149c9899901fe0cdc055899d018a2c445918bbb24922f6c2bc988e977700544ca80352726061407f80ab1622162a591cb112a1e07b459180511c3615ec74c84fd0e023aca591c2b12aad2c4624f849500a2543c15881ed2aad238672d80a68f6f00544ca805700aa014c020803d007e01446cc82b12d0a08dc6468bd903aa1c1c4e48f371bfa24e237ad6a332811aee87180e59a962712048c2cf25410056048805300aa00fc02b803d0082005479b80e513821b7c44485b88b830b1c1f793d0848f0b1c8c44091812227144e48247134a03944e08209114217041a08357133a2a944c845c181ca270444787dd00a6015401f8057007a010400a8abd1e6d091e07289c10122271444787dd00a6015401f8057007a010400a8bf91e6d02464e4805300aa00fc02b803d008203944e08091328624e412386bb1349091e4e480910bea270a048c05300aa00fc02b803d0082005479b80e513821b7c1048999069a091c1758090848f03944e087e1069a30a2072c05300aa00fc02b803d0082005479b86db048e0ba4822899d01ca2662123c00313922694648805300aa00fc02b803d008200544708f36842b1df43dc40e580a6015401f8057007a010400a8f3700e601bc199971c802b00542e089c1042a269437a899901ca)) (q (ReplayFast.packedGroup 6 0x64cc4ae40e381ca26343f88705104a637c07140e58e0a5c5a06cc023004e1fdc07289750afe11b406c86d7130915bed208f8481b303944ba857f0fee008c01380d9130a11b62d18603077f000c18640d9877e16c44b680d90fee009401386830d5625e43289232877f03941df4211804a009c36b93ca81cb00444c687f7004a009c2f0877d0d5a1b3c36c89791f0625b206cc7f7004a009c36685b901ca261438286cd0fee0094013800327960362072c6cd0fee009401385b908da16d44aa85b112da15bc4ae870709460394108456f8d421ff440989750afe008c013902d0d9a1fdc01280270ade16e6341897881f702b44e590e5006a0ddc0bd9945058e036c07d456f8b6a25542d8896d09b7128c55a446d8d421ff440983bf92ea15fcbba42118d421ff440989750afe008c1088707250e25b2108c7e10d421ff436687f712b21c441a684a3102e16d44aa979d04221a74175c66b0cd23bb2108c027206634544c040e58d9a06a40728ab512b903964ac802500420d3410840e3865e394203ac2c703ea38f41af8bd3235668ec17f4073995220f453e407184aa093408a810b0a220142037c06700d23b5cc844057a45e263a02ac179017e39b2029d32f14e101062368235046e07bc941403fb0b64aca01ec30d241a2ef4c854015807e00f4020805300aa015c0388f370ade27141df89b131aa00544d48fed05d500561df89b100e25564247801501ca26b40298055007e015c01e80411e6e01bc03a84b10b66136a00ac99101c6270484580e3138200544ca83830ade27140298055007e015c01e804100e23cdc07189c10a5201cc4da86d912b626a22b7c0e313820efc67189b080e701cc0298055007e015c01e804100e216e479b43bf81ca26b4039805300aa00fc02b803d008201c479b80e31382000cac689c881cb038c4e08015132a03949a789c481cb00544ca80e313820efc1bc8999065e03944d280731b910efe1df80e31382014c02a803f00ae00f402080711e6e00544ca8003114627244e28e3305d50efe07188231381039607189c12116038c4e0805300aa00fc02b803d008201c479b8015132a03944e28e5705d714a449c40e5802a265407180e5138101ce07189c1002a265403989c519222694072c37f16ed01ce071908f138101c6038888101ca038c4e08015132a2e5444689a480e3038c4e08015132a01c4898899880e300544ca80e3138201c4cd4899c80e300544ca80e313821bfc0388b91134901c60728073138a01c4209833117dd01ce07189c100e600544ca86ff0add01ce0728015132a038c4e0807300e20cbc1bf836d134a38dc4ce40e5992a038e01f804100a6015402b803d01c624e437180e4842b68dc2fd91fe81cb039444489c9112a2694440803f0082014c02a8057007a038c49c8215217a0a6c71040e5807e0104029805500ae00f407189390fbe34ea071c015132a038c07289bd0cce383c17540e580a6015401f8057007a01040728f370dae08540ea80f515e90bae00a899513520bac4cc81c700a6015401f8057007a01040728f370dae038c10a8ff50d3a087c2478d21077d0bae0298055007e015c01e804101ca1edc79b40e581c60bac0728015132a1994b4489990fc22684d2989a893430424071c0e30dde26a44d093531371038e07189990fc20bac69dc0e528f5268607189990f6f1f841758da081c70bac3fe8015132a015c02a8053008200f401f80e3134a0dc44d087b71a4226a4c4697771b423cda690c015132a071c69089ae934300544ca80e3134a0dc40e387dd135e3fc44e247b785d61eda071c21503aa038c4ce80e501ea34ec6e089a09a77372c4de875b1a75372e39e82eb002a265402b805500a6010401e8075007e34ec2a08d551e6e1b5c7734d3b802a265416481c719ca264417582151d864504057891b043e2e5c34d89c509461f744d485b724992f0e08985d095ab128c7394215842a0bac10a88811a7626a4072805700aa014c020803d007e24e43ef86e91112223c44a89c9138a269402385f5217a21545bd853d257e5edc97589ac89bf1e6c98d4215802a265402b805500a6010401e803f042a2b5437d84df12712e363388eec95ab34ec4d480e500ae01540298041007a00fc56a89390fbe466256ac215171a264400a899515aa34ec4d480e50ffa1994d189a352832694a5c6cd3b13522b5410a85b701ca00544ca8c151a92266436686e9005a39ac4da4ad59a7626a407289a515aa33644c84ad5842a372c4d680e3133a2e3420984071392268430d984f2565085669d89a900ae01540298041007a00fc79b86dd15aa16dc4c88215134a2f0c3ee87e1138a425c4cc42159a7626a456a85b71322014c02a803f00ae00f40208f371b9626b40c28e4f042a2722727c8a1030138de209845895ab014c02a803f00ae00f40208f371a762b544d44dcb9a7626a42d880e500ae01540298041007a00fc6e589390fbe20526e5cd3b135216c4072881501c6267400a89950f861f743f089c51332425c0e389911b9602dc48d80af250e2e5cb4489b89b9718bc2c984a5093a409cd274d3b9b9634ec4dc84df26a626d26e5c015132a34ec4dc888913924d544478895138a2694891911e9a7701cc02b805500a6010401e8075007e34ec44088891392225417586d7134a24e485e87731c42) (ReplayFast.packedGroup 6 0x2624372895d2efa00944b480d912fa17cc92492f11af225944bc8e690b6e25540c280ad1a5262147464965839240dc34e44dd81c6261402f90891311008607189850dde0084013858b22c2123c4aa85b709b91b9602f898901c626143ee86ef1bba1b260718985069a1b244ac45518aa200944b480d912fa22845c1861b33224c5c43e843500091b26012896901c6261419b834f12c22dac4aa455181b256844be405f80be00944b480d912fa229c2fa93530aa221743b19a1b172d154602f802512d20fc41f9932280bf00944b488a70bea154402f88548aa325e407186e31309017e2fa858b004a25a44bc90e313021cf432a80e3130a1f7c6c7402581c6261402f8961067a15444c480f5004a008c7288edb153e25742098965131a0f94023455181c6114c86980e3130a017c4b0833d01ea03644be802500460c3c15c9409157225e202fc0e3130a1b944aa805f06a60d244ac8b2312b9017e37289550d9225c42a8898d08a603644be80e3130a26444c490d3233e16c44b6935300be25640fa836b0e023afc169832493232264c7d85f5008e425c2c5976d203e0fe2372c551131a00444ba86c912e215fc071898501ea16d476246c98aa2263406c897d08a6038c4c2861b170616840ee90cd12da255483685b706aa26244db8bb48aa3038c4c2888b0d9225641a9855112e21b944aa899126ae25b24c8c0d9132225f2372d1a501b225f4071898501ea2afc49c80c9098e3d8c00280a71a5a0cb44ae84390fc2007c4b2455181c62614364895906a6265437280e3130a222c01189a112da3fb42a849a181c631644c2499581c62614364895906a6222c06c897d0b6225b44c8d35300bf038c4c2805f12f11b2606c897d01c6261436486fb13222554b6b8971132a16c49a9896c932b03644be86c90df626444aa836b183a257407190591309264636480e3130a222c1aa89950b6a038c4c28c15132225724cac0d912fa19940fa86fb302625c47a98f21063666fc2d446c981c626144bc86c912da1ba43ef888b01b225f44ca8bd31fca25724cac0e3130a1b244b686e90fbe222c4ca890d12a926560718985019224a65f589708d93038c4c287df01b225f40fa870105a61fec36484bf097624a44ca895506d63e7cb01899d8ce246aa4cac97101c6261444583551a6d24a63fd897101b225f416980e3130a222c5e992f512ba0dac4aa85b518291b2606c897d0e0207d4071898511161b1c66086c90cda19bc3b98981106624a4b079a509253038c4c2888b2c0669544aa47fb81b225f4375c70103ea2d4c26086eb16b11bb6260870106ca62a456c86eb99826912373c3651ea51b9637589788b43186c567446d9136679a061c7010982030a107c8a11549038e06c897d041e25b437e80e3172225a2071c46d12c203644be820f12da038c0128021000626342d0895d30a62ef4745895919b6331437389788b4325c43fd802518a511b606c897d041e25b437e8bfd12ba083c4b680d912fa000c8e9898d131220ac49b8d7b12f208462ec8f82841f038c4b880d912fa009401082110b662554482846d325625a44ac82a719b6083c1a2833903522574cea89608aa3432c4ba42118006263407189710042009c108860312ea556424784dd08db000c4c680d912fa1b3437286f31722356c4bc895912d2262433284490e7a11b2108c0e312e2000c4c687f30b41038e49489690aa225544ca895906a203644be82111dfe25b407189790dda00940108cda932b03644be82110dfe207a494c0d912fa08445ca895901b225f41088eff12da038c4bc86ed0aa225545e6895d069640022a8c0d912fa084477f896d01c625e46d78c2112c22574714895906661bb4800421181c625e406c897d0006228c454898d131225a43a7882b08da256437389370422257437e82a088db03644be913116662572108c82b01c625e40128021126e25746118bfd1d12336a071c0d912fa199437b80e30422271c494836912da25644b4846d11464694c2a982513124ca47b180a70de61b141968773267a366c3a0898088db03645ae897c84232584071832f04222574001898d0fea3942108c46d01c60dd44b4832f004a008cc6140e381b23f0c4be40d981c615444c280f501b21f043ee87e10fbe26244ae8979174e25b436e961a81b32614108898d01b225c436b899512aa26644b4899d134251ec1a190db12c1268644792eb1311267636b855101b225c4013843300ee25848de9263130126661aa917c932b08444c6855101b225c430d926f12c2265455e888f112a26247968968932b1b5c06c89710422263407a8551004a009c19e89691a2a1ab44c08773237a01dc43c49398c3207722a8c0e3130a154445089388aa315444c480e3130a226449cc21113191a0e3348d6a8aa3038c4c287dd0d06257444080d912e21544684893912f1264616380210046071c35d96b919ca25b404a89550b6e03822a8c969130a0cbc1aa8353067a25544ac855112c124e6341895d01c62614440947b0d9a1b744b687f7a4661ede25186ab92361642341c0e3130a1b5c07189850fc222043418fe512d11a0e34188a113191a0e0718985042303d410845b9893a029a071c02501c625e40018dfd1319039657c82552d31038e23680e312b21fc4012802701c911b6001898c81cb1df4b9740e381c6))) (q (q (ReplayFast.packedGroup 6 0x16fc45e80010a0d33a63f8886484ff1df43d9827f1961335613c827b014a556424e99452b0e0c0a238c5e11952147c2ab80690c8a191c238921c99531784a094c95823640d262dc66522b51dde1098776813f19a4335809e981f01ac1b29667181d2d061678c5b000900c665482c9002233546748e2d023600c489f83d9074612945a08c95073a0b24c8b8324992b50c488c83b927ee32440d386711929324617d858e968333a46548cd51c5a046c16493aa806332a46748cd51c5a046c79c80312a5e452a018cca919d23354716811b0062184caeb41a583723032018c031195233a466a8e2d02360b2479c87db034a452c2148613000900c66548ce919aa38b408d8d092be20044a0f860105923ce488c8d2100d6093c8a58f6d17a20a3c3ed915d1d22066c338943119220cbc1c68303102608c404a80311a6e2d0469d8d7b0da250126bdc9df0b6a29aa69dc9dd0b6a29a25a0c011168134de59f89e314de28ac070c0b701c134861648011214e6422684cca919aa4584b7d8ca919d23354716811b049e452c14784290c463ce45e882c91dae0b243ed8e91033619c41c68813046200e427398f499d332a42c58cd58bda17a42e383e126c260bc0304ca9859232a43ed4cc182662682654c4872ab132569f28c91a8622a645298a2d150e53a45474c5b88765dea62cca9314260cdc51440eb81d61642629c24d2765308e08c8067200e0ec4bbd8fcf08052fbe54d8a89270a2a423bbc77715252f0e24e99f31c592e5630985cd0aae191a5b4c2552cc52b5e54d8a2b29c22b5a2f7c3911eee0f941f38bef16d2220442881cb22362e547bb884f10a24abc2f78697206a126c08d4b69947e0f9450a8bef037627f45b48bef033636225d3c11b0ba92e560088a9b0cce1994334819b15262a34a15811b10661e1c5e585d096d328fc7bb82db172a2e9c4278b68974f17ac41f874d07822e9c5cb4b95945628fc7bb8881107e2e545f78bc300222a6c3ec86670cca19a43358a93151a046c41987871cce0ec25f7cf7710a2213c8ad86670cca19a43358813023640d434f4b9594560aec16d8209162e06a466a82db147e0824aea89511eee1d8c3b2884f172a072a5e1d15b28b62e5c4268ba7924e2f0a5cac2d5037e570c1da4b69a8321d34590c3e907ce4c8a3a6d5d528311d2e3a6874b11752c5e77489fd2d8e28aa56cc1c11e9d2b2e0f189b117c92b2617d82f7046d2a96505857f14192a861049a11248a0c344e08bf29397643452c489d913a28324e4ca81149627dcbdf8a0e938f27ccb8089e8938b29c44df8a0a93832214186460f93e6183c4fa958d13f126f65478c632bb252ca307c88513fd005600a8aca8043008400a860e89e7008400a84f29373005401092a8884b008400a8424847f008400a823e8f1f0054010878e8957005425541b3802a06ca0bac015004205d2459c01511650f5e00a83d6936f008400a8f008caf008432b49b580423a124d8c015205126b60108f729353008400a8f98934b00540108f0c934300547cb48b1804222c245ac021116922be01088ae932b008400a8ac89193008400a88c8918b005401088c49173008400a88b89183008400a88c080b3008400a8058917f005445f48bd802a22f245dc0151175263600a8b209313367c00d49078bd6588c4838f48930b27e429489f693031254030497d8dc22b324bcc5690c6117162e28f3513ed25d633e8a8892d3058cba2496192c206f492489692392011c96083e5204e4aaca42497186522c5c192496da49247324b4d4af12c3000c44081bd03823084a1299511ba6208c17a885d1bd61dac4aec53d02bd25662d9817692ab500c51f4929a7e20c923fdc73b0ac239d237ac7010cda316a039c0731b450e66ca283988dcb05e406380f88d93565c2d5459fa52e16a21ccc09f05fd0a2e1459238872732a442241299cee2a22041c393073204a4041455180be48d223ec82b31a5038e02f9206804f0614ca2837301c642f407c981705e2009a071cf5f2102036a06cc16b0c61017eca280ad1541009e450908108fa5cdc23b40259142186c32440238c325bca010c0e3130a00944b480210aa21b94011896106820d0c4ac988d12a9008e37286c90aa20084071898500be26243ee802512d203644be802312aa0d5c4ac8bf100c625e4a98942716d1008e37282c70d9200840718985004a25a407a8023004e4474cea994112e209dc80589750afe167a372c551065e0084012896901c6261406c897d12ba0d3419b834f12b225844aa8701006a0b4c5f881f522ee2674c4c46c98aa20cbc010802512d2038c4c280d912fa1b244b885b512aa0614372895d069a0cdc4ac89610e024e4c72982d303ea68ec8d595688dcb038c4c286c912e216d44aa8551004200944b480ad311a25641a08961058e1bd2364c551004200944b480e3130a1b244ae911d12aa0d5c1a189590ff625822a8c02101c6261406c897d0aa21b8c9a989788aa3038c4c2805f131213763ee888f28f500864b6802112ba038c4c2805f13121f74377888f09ba1b2449444dd81c6261402f91af131100864b68021004a25a406c897d005a256474684dd19d2255226ec0e3130a017c4c4888f26ad00864b680e3130a017c4c487dd111e1bbc494896d0aa22634372895d004225b42a8898d09ba0cbc071898500be) (ReplayFast.packedGroup 6 0x298c2c587fd28321f743ef8a870d22071c2a1912925ca28b440880ad16622792408c7dd0fbe2a1c3fe941927064a4a402c7dd020227fc0d18a630fbe2a1c3fe941916ca2044252849d328a20142db89e5025e02b4cea83731d860c0c5168a5320a62902402c7fd020250643ee81a314c627fc5b288050fba1f7c54387fd12825062408c1010fba068c53189ff16ca1f7c54387fd28321a446198811065e02b44d74b658fba1f7c54387fd2832072492491612a8125064d7832f1865201605694b68d2316dc55a89e483471f743ef8101150e1ff4a0c84ff09462d9434887f70d9a1c1c55a89e512821f743ef8a870ffa50643fb84a30df21674bc28b4d151e1a1453885912646068c13780612a960754ae3469196ca1f743ef8101150e128c3fe88050b225064a5780af2066246c3e0935324663e0c5478b4d0d221c1c2f993d313fe41345164b658fba1f7c0808a8709461ff4a0c8b651f8e2eb6057891b2d7601425b2c04f1387128c4b2d2490b1525062da8810901b1f6448d830282df071c3838f84820305bc5b88101129605ba135d609181504062fa880d10b61f840b785f5101a011c50c8101139e28241358b970ec61bbc4a08b61114e686a4a0c88924ad20363f08101139e2824135816f101a2e5c1f98a070dde225492b480d8fc24b044e7816f0ffa24fc50391c924b11986252804f009a1982080c5f502de68c42c5868f10b61f842fa816f0b1668c434784a51ff2304450c894101560144343810109fe4abc136873910192506440888b10ba2dec5b0480db47e1f847fc8c111ef628642dd87bd1e4909ae0b787e1045628242d88a0b101a201c13587e102de17d42c78c1114323e043e287bf014e24fc5019a19171109ae0b787e1045628242fa858b0b6e273ca689a3084571ff431791611f02162c2c797b12eee651425280af123601848138b9700a256d40e0871105fa38245b6822b2f3e09f492982431581068e25c8f10811f199ca8387330e72339c60b879720d6068c1e08dd304d63e6c24e8bff011e16aa49ed2ab0d39249e3178858920f226c5b2997310ad19163778a088b87199c399454f8946199c70786a28a4f12943b1854482df17d4293854f02de170c30088a70b1619142a08e0909c6169a2e1c7df2476270c54488890f7a170c5129433015e241a2e1c7df2476270c54488890f7a1efc43387df2476270c5448405083628e41648bad2bc2240a0b7c16f0a4e48ec3ef8a4b0b862a2444587bd2efa241e57297a48b8748ec48c9027008d05be91d854f22c2149c0b786010b1e162c8d285a7243a120c32384e31c9905be08085c30fbe292c0b7885911021f7c08086012476153c29385bb124e241c2c584950b1e385c03080af253e2b94028982f008e534a483c7df247645844ee83550ffa241a493c7df247645844ee83550ffa2f04483ca5b15c235220b7c7df24761f143df83b907ca05bc51c454fa47604042dd87df0ffa153c30081512a5a16fec7d88992e09153e2a7923b07ca1ff42df80472a5916fe91d83e510b222048b087df14d21f0c3de87bf13ba34ec5858a2510c6217cb758f5d338e2a022a7d23b0ffa16fca9689c30a4e153c91b9631320e23c62a0853d201a057a2a7c7fd0b7e153a45cc05f288516fe3ef8527247616fc45c8a83224e220451c87bd0f7e219c67094f32866289245cc7bd1a1916fe3ef923b0f7a02bc5728d0d1505149e91d8bfb0202216c1dc83ef0a4e170c3ef8a390f8a1efc96088b91511153e44c952c8a4f1f7c91d885b07de292c42a888117f628e43de90e728ad0e5633a873882df3aac1ca41018fc21f7c27f87c50f7e05bc293854f002217acaea85d5077204042df923b15122fec1f78a39117353cc1ca45bf8bd617343008855127a16fc25293588b7f004450c85eb10aa2204aea87bd27aa4abc7f0454f82de1f843ef8a0d14ea153c317858a8a9f05bc3f08a0d0a4e1f7c53a862f11e1149e0b787e10fbe149c2a78a0d14ea155631789408a9f1f743fe84ff0bd617342ea854f172e029409b89270b261a2c24e821a8a9f1f7c0088a8909fe17ac2e686010f7a153c3af97a48a9f48ec27f8ca1109e17ac7d585d50b9a1f743fe8613000a54844818907048a0b2476b89268a4f220429387e9194248ea293c7df11021f845068a750c5e1d8cb18416f8fba1ff453e8011291e1f743fe87df150e13fc293816f00222f743df8b3b014a2a54008944882df17842e685270fba1f7c54387fd283218042f0854f0aaa16fc45c80af123605ba45cc7fd00222f743ee87df150e50643de87bf0b26129424e8051328a3b4c88c88668b7f0be42c74555a83244ac01895208a9f149c30087fd00222f743ee87df150e50643de87bf039244ac62d944b10d9149e3fe801117ba1f743ef8a87283210142aa85270a9e16fca7794f906ba3b4c45c85e90bda07249e948b982de53f4785416f82de56d22dfc0311e724e1c3339507218600122a7c4050a9e17342f681c91c3a246c8ad454f880a53bca7c835d0b9a57f42f68f0b12c9149e293854e8aab0b2416394f88a9f00443ee87df150e029454a87fd17ba51249cd45278c025b0a13fca0d229a28da000c6d7000220cc3be87f10aaa218a12fc54f1b0900063f88ccf0dae09fc8a28155117223f44ca87dd10661df46c2980711d22104099825f0a4e)) (q (ReplayFast.packedGroup 6 0x199450a94190946129424e821b145634242c4908d0fb6440c025814326a228fc1e0885903320eec440815f32b934262c782b518f317d4a0c4b3981c20ad4a95893f28312b5e34b97cf0d362e5c6e9819921590b860309027060607342fa9270856b0ad4338866f00c23fe417042b585c21f6c56b82b505e63fe256bc2c7328a038427f85fd0932164cc4a80ad05e2131c4f18a6f008e2ce215ac7db058e651417080e1204e2b5c36384c7056a29ba56bc2e1204e03843ed82c714560b2451f87bd03aa2b5c182832f18f229bc16683711b82294263cc7db058e0b8462bc0e1056b17d48b0804712760ad256bc0e10fb60b1cca284ff05c2252c05680af13c6014456b8a6f058e17d4c7d8b399276089256bc4c7312a1254c8142e1a86219943ed8665328a1274be7869b05e65d7215ac9e3044b038454d8a2b0f8a3e44528415f83de003c2ff8b3116721b1410d940902be1e94c2093051d0600e20afc89b0f3a0ad401f95268203040456b889901c20404112815f05c21d6456b88810f7a2a6c3bb8c5714a259e4070822502be04041708ad70eb22a6c3bb8881172e17fc34587bf1b1228ac75298be98af04044538ad782be0b840808b970bfe2b5c2c74b7394a21ef454d91c90eee354a56bc5ff02862162345c6690cd61a2c85642e1844a057c08080e105c21b3462b86cd0cca215442b8a8d1ba61b6413b8f8514c10b8608085f501c208945b98a1502be04043668ad710b60ee495783df094a294434b869f0cd219ac0d48593012a028417089e295af057c08086cd09fe2b5c333971f1ee12b5e070822502be31e433286690cd6040442d8a3f11022dcc36687bf1a12164c34f950f255609dc44d84610396458c56b4d0981c208940af8c790cca2a3425186d914c131e6080885b02be1b3434c8697094a36647fc4b7382be252c0804225844a0402236c213317d057e08086cd01c2057c6ad952a82bf0404070822502be2a6c5708aa3120211b42fa9161008e226481383f72fed22e6337900282bf040411289010202089463c84ff1172409c1fb85fd212e2b8424f857b02be213c2a248b981c204041128c7916e629bc1128a510d9a1f145708aa300ea28ac45c8f9113c522e605688b898f304041128901114e0894cf38aa296e7038408082250d9a31e45708aa3159e2d4c0b4959134763fe2112c6cd1ab504063668101044a50c4a338b730fc63424a18946713ee3f141ba837b13ba31a436d8a813492000c690d0d10fc6292c51287c51f222a22686c41317113426a1894670d9a2ff262dc4c71e212f760568377038e26ba112c0e1044a0404a0d8bdd13fa316c3798a6098b71b343fb4bdd82020894a0d86cd0fee0404112941b17ba355424e8c5a98db40e451f4c5b844a0404a0d994528112f76070822514c21b645464225844a33c45ee913106f22ef48bc90c097bb089467881010fca273c72b8a070d9a1f143de8003061a2094c6f832f140668643308a0b17ba60f47d94bdd99e21b347c191830b1e00e450486d914221994c8a880923fa07ccc7f48098b524c5409846618f8a3e42112c1010fca1b3411287f713d21b6c9a98a10844b000c18686cd17222094197881f110204043f280e10f7e1984b968225094a19945fe94392972202437989ef13d6104c5ee8665183b5df4d1c48098f7e27c450f8a45054e104c4048ec3015e68e45eec777317d20267bc8a448cc31b3441286cd2e5a319c11282f90b2108964f486f3141104060708a9902022a3c11286db13fd08963668825103e2a3c330993319e2637c72b8a2d14a61b6453184a31f1a16442c58e7324663e8c09887d9044a01440e28f852fe209bc1da8a41080e4d642d4946c844b128c2a1853b044a3e12330c6cf150d04060708a990202519c898924a8203038454c86cd02022024003c4ff01c22a649a98a631cae294c7e199a9145a2d744408cf113ca19943df8bdd153a611c2248c1d14e22cc46f28ba511e612a453e803b0c023c4467580072ab232543308470983b038454c8e5716ba22047e1832f17ba66a4c238a9d145a1f143df8b888a5b09d42964bdd81c2000c54c4b3183de380a404c9ff0de6068e9a98a6282031b3489889ff0de61fdc53140e18fba04040d18a630dde0382403c0ad06c22eba402c35f18391afec5593d281c304043ee81a314c61f7c54387fd28322014440880710122cc44ff8bdd0d7e129462d8c6d012a02b44f2803301c229c46868d0881c31f7408089e501c228b2686ce09317534263fe948e98db163c62dd419093a6514252858924920724a4194ae8d7f2cc440488071102068c3ee81010ffa506435f8a710b222ad4a4794af332249445c146bf82021f743fe9419145a27fc0d18a630b22025405686bf13c92f76402888102021f743ef8a870ffa5064163948f295e0d7421999ed08ea0fac9788b65a4924c7257fc44315fd2cc63fe810128321f743ef8a8709fe20449248b31328a1f743ef8a870ffa5064a57931d00c92cc63ee87df1f022a1a408d419038e220402788110cd23c4424e869d04ea523ca57885f06e250dc636911121792046027941908ce52ba402c1010fba068c53187df150e1ff4a0c88051022129424e8467328a294c872890d13c925060f6968490231ff408094190fba1f7c5438805038e2044355869c902304043ee88050346) (q (ReplayFast.packedGroup 6 0x2a343e182ef0962652c4fe8bdd1bb6278a177c0e10a4e001c53782ef0bde001c29384d30b7d17be0708a8d020213fc0e38371135e02bc48d869d2066150c54984671e223d7c2548cbb15350bbe2f9852701c20bbc5498f5124910bbe29384d3000e0bbc2dfd2490b22246c38897ce85df071c070852714a2176427f894b1532492440885910e82246c34e912905de5c346c38a3e85df246c17787da8a4f03840038a8d0f7a123c25184a5093a162481b8a61065e149c7619581147e294478e85ef145616fc537937f01662a7a2f7c0e10cd629841b096b913c627f42f78e0d14dd17be0708007151a040425885b31b7516fe810895313c62f744fe4527893a651434687da824b029489540318bc20494a189419000e204c27f95210b9a406c018848b8cce68e2092c5eb09fe0384092952b19421734440860100222a6c0038a8d0f7a1efc5f9412589fe17ac2e686010baa03840088a9b000e204c54687bd0f7e252c3f488810916164c2528125147e149c3ac8fea8a4f1fa444085eb00222a6c3de874d27aa04e4528908d1aa6199c3c38a92824b17ac80d8124891717ac2ea9519026e04962f78b972ba9001e070848b000e0494a9594190d46149c41392c08a4f1a8c33080e10916001c092952b0df627f450a9419020213fc54d8777127e229452882a70f72335c2b6873d0a4e16fc42d48a5927e22048e48855104f304434785928d47122c0928c788cc303842458007024a54ac37d89fd142a506427f875918ee1a8c6738881094a2a6c2df85f5078116fe5bd92af14a23f0451f448b824a209c2458125000e1bdca3386ff09fe20742df87d90cc20e1445285f5115a1892452cafd058a5db457293f307f1198633094668b7f001c37b812528ce16fc330c36f125d16fe00386f7024a519c24586ff0dfa0e143ed8b250cde2e340508cdf0bfa163a245c0070dee0494a3388a51de265f212dc1b9297508961639940824b198484b812482bf0ddc9a2412582be001c070812514de122c2d593430cc2001c4a5815f01c2049453785f5044a163c2c5885b0a82404ca99898115d5089681385fd1782163cc8182f121450496070815f13c619842fa893b14a204945158c6d07ca315a092c0e102be001c2cb82252f621c044fe86610bea24ec528810109fe0b1c09283e517f6421c023873d11022a6c66b87730eee19b45a18e24844b096c2cb866102be001c07085bf05920f9411286b5156e49ac495c43d12562f7a112c6610bea057c33085bf07ca24ec07089e3008e08922dfc0e102be278c27f866112961f0c4b48a7b168e28ac58586010c0616fc54d4b478cc2165c2fa8125824a38f45e98167168d049616380070d6a049419687db16eb68ec2c742e180c2163a092c66109fe252c4b482c7000e1ad409282e1063633dc3ed42e1858e0b82092c2c721ae2f4c092832c92d317aca90425b81c2057c4f186611296001c05980b714560b1c35a8bd3065a0ca41ae8a5104b62dd4170816328e60492170c7db0ce219bc0308092824b058c4b48121024a01341704b7581c2057c4fe84ff0cc2252c5429629087a2a6c02e8a930cda372255bc5eb2c0a362458186710cde325212dc0e102be0d7452889fd0cc2252c5428b67052a096c1f28e79087a02bc54d8ab71ba659f402e8a92956f0924030866f1b11096e1638b030fb619c412d466181c2057c00394310df2298437d89fd0cc2278c01997771ade445c5158a6f067e02dc6d28baf0b1e16441c6853f093a1a4cac0466182be50c43328661025d057e00384ff0dee1bf437f815f156e671467b8b75192e1f6cca284c7312a126419d4b759046220467b87c321a2325c0019045061a30b4c2389e5145a298c3ed8d411bca16ccca284a9174a2c2cc4a8a7d0c0212646544ab796ea057e003881d06f665f41bd836306ea001c37e86f70f8a057c3f189dd144a292c05890d100063e44186415f800e1bdc37e80b106ea2cdc1bd89e5000e1bf453186f721a216cc1b18a2d0dfe0dd427f87c300060c34c23980316162e943368d4100a600eca90400782be363c0038ab7103e20945fe913111020dd41bd8e0f13ca3884d24840f1a421f6c008866d300538865168a63000602c4c0190d11bca19b475084a921dd383e7079a490161383e0018c2c9a431efc5168a5300060c3402988f2985b1f8c69089dc956f057c0038665104a19863ed994505de2ada003cd8f28ce199470786610fca001c616935328cd19866c7946726a6057c6c78e0f28ce199433098df22f65f9c24e8e3a8cc3057c6c78b91140e383c5058003061a519c3328a030cc2273c6788c2dafce30b43ed4e0f82be363c001830d1722519c33284ff0f8a1efc40f88252466316c6cf8881065e45ec0148eaf070a001c3f28b89140530b69a986651c7612746d1917b1859380e53e87e51419372ea2897ce9b931e4c39d4da380d6019cc304da193fe1f944f44d9f8cca316ca6a4d8f9ab6057a69bc9f70fce27a2684c84d1d062b9259cca0d0fce29d256bce8125d200e215aca250fce280a0afc0e10f7a0ad4a0c952b0cca2ce4528815f0d2e5f3c34d87630eb2374c56b85931b12366451f88591102304454d840d345d2b5e15a941901c254ac332815f2f9e374c34b8b97167213fc3ed859315ae02ac62d89e314de3044112415f81c22ce452882b52a56) (ReplayFast.packedGroup 6 0x1c01c97b3139a27e448e89ef13e20ad425589f2856b0204003823d060e00540a080392f660a344f7808f166e13fc3de87bf00060c341fd97cc847b005404780810282001c114823d177a0c043f189dd14b602c415a4301802a023c040823d177a001c114814113ca298c15082b5a0424342146d045002908f64ff87e313ed020604081410412023c00a800709fe1f143de828d056a08f44f28a53151e0cfc0ef8301194a29c2180c3070f7e685c1868c6307f662fca338b9b29f108f6146808104120c1c00a800709fe1f043f187e5047a292c5038667163635341809874847b1f943f182b5051a08241838141011e005400384ff0f7e08f4d0b830d072e0feca3396eb317e106c5cd801a87f7199c58d87330fb6342caa68c830ace16aa1cbc2291422199c58d83019d3e63446a0804b247d08f63f28015000e08f43f28209060e023c00a88a906023c6c5e6946686031f045e68c6e856b005415a8015011e2cdc440828d0412050400384ff179a2a3c59b8881060e519c3338b1b1e361ccc39c9a1112a2685c34e87db2a9a320c48f42b5910a0efa146c015042604043e0904d002a02040478007151e29343f2823da08a2842040c08f002a001c080845301022cdc109823d151e326c545423d8202020400a82130a4d02060478015000e020411487bf33320efa114ca810fc62a3a040c01508a6023c59b8141000e040427f87c10cce2c6c399877301024134547408188a6082418387e50102350468b801a8283023c00a8007028233c40f0822906de0e04001823d061908a600a8007011e050427f8229051a208c4ad81e119e2000c321809b061a4bfc11e93eb0b7e02843ed8d891e22133c0358567180e4ed410987e524361f4a11ec7bd0f7e08f2146c229000e0054047814103c233c43de87bf1f02163c050866b00060c348bd823d835a1f94be04229a58e00520f0c37b025d0506a33837b015a20940f0858f0b2214fc11492f102826212114d467015a0784bb7858f0b2214fc66f87db058e308444091730f7a000c150830d1ab257920a0c14104510786a33837b104a02b4387805f205e0c0413b975d01c30dec412849f09e2675a047c015000e023c07092cd03c2654411e800311463c0c186825d8f7e0ad40d687e7139108f600a999b03c33c2400a40e1811e00542fa88a3115a421cad1997d04f637ac610890507f10266610805f313d023e00a85f51146356cc9e92dd2b4502163009488806300c424e98e4806363949f58e5e802b0fec070828d2a5650640188a7b000e2a344a2810109fe1f040428a3f002a02642ff8dd3172e09740f0808e813303840428a3f006229ec00a8007151a251404c8a9303c21dd43a2408581c20a34a9583fb2832226467d401587f603841468a152a5650640188a7b000e2a3408084ff0f8228fc042889b14a208f44268015011f2a4c333854f0e6629843b9808f159a29ba11ec0e107f60a34a0c80851136294451f8a152a5600c453d8007151a026400a8a9281330384146952b28321d641e080e1051a54ac27f86672a0e1ce483587da810b038451f83fb051a2854a959419006229ec0038a8d18ee2a4c042801514a102164838b970bfe319200ac5030a0a03844a2810109fe1f143e187c10f7a1efc1dd8f9d072e10142058407081208f411d8717145626e400a86a70d52026404284a903aa02cc78880a706590786280850502021f043de8105136e040c4dc878903c10fee070828d2a5650641fd88810ade2e5c3b185ff23922dec42c456f910241f21fdc0e115360a34a958007151a040427f83fb13fa15bc53086610b86644c537868d01c227f4146952b000e2a3408084ff0f821ef482686a70d5228ac25481d51e222afc9f580a7019e42d4196845d071d1a360708a9b051a0fec4fe866128321a2e2fa885a8cc30384146952b2832001c5468101172e1d642ff8a930b1e3e049a88f2727d628aa1fdc0e115360a34a959419000e1ef4330868b172e1d641f483f329c20fea345c0e10cc22a6c146952b2832001c54684ff0f7a170c49f8ff914a2050c99183e7328e28fa2e1c7730f0e170c5494661851a50642fa80e10ade0a34a95941910b60f045cb868b127e3fe40558fa31f0239cc01c93510d1e2dcc51f82d71b120ed41278389033a4caa2b7c0e1051a54ac5b8941885f71c1c7c18ad5172e15ba177c0ad1ba621440af428d8d1a1984177943101c2001c5468a9b0bea43cc52886a309a61c2c7fc92290b165df401c874d10b60bdc17d8ac904660a34884474d8f7e150481380512d56666451546a381c20bbca1890f3000e2a3454d877d0d4619843de87bf14c21aac81395232d563a9443246ab8bea2f02351c2ef2862220496c85f5123258c2330c2ef286243cc07089fd05de50c40038a8d14a219843468a9b0d46216442d88810e7a1df485946a381c20bbca188007151a294454d83e5147e1ef4ca9468d8cc20bbca18804725822464813466185de17d4a1845ef8c5a4852293c7c120990bbe177858f05de246c7c08f1c85df001c29382ef0bde17cc33086ab0d3a1a6c97287108cc30bbc3fb8d6d1ad516fe334960333c50bbe29380e1000e28ac1778a610b7e17be0e492488b7f038454685bf13fa077c08087bd0b2202bc48d869d206662422dfc70702de071c34d912910190bbe0708a2b000e))))) (q (q (q (ReplayFast.packedGroup 6 0x288c19982bb0d8a2e243a28a7d0f1228341bc810914ea0c3451186c5126e2924454852914ee299c6ca89db105206141c086fd08ee3a3421597e28f1304243a68a750e8a29f41868529319629da3c3c10914ea29f43f186c51c151d363a68a0d0f0e41145244787821229d43a298c714fa0c341bc89f5110e084c6fc474d94f2042453a837907a227d23a2c37913ea042453a88fb18561c5e8328a0c8d8b0c34017924518563b92344c7831329170e1bc89f5021235f21bcc10914ea0de44ed904b325629dc00188a31a9e0c32047c58b011e163a1dfd87f15ad0de60848a7500060c341bc88a3115229f4524874f0a5229dc898874486f3000c18681092e9e208c1bf836d06f229245118a0d01620aec7c88a66844310847f34109844204244548a4882130efc34489f502121c5c53b86db0b85042622981090ee6084c3be866714ee1bdcc9c86c522fe28340ea8a23318a19863fa91128b87114c11085c310be042492288810e2e29dc33087f1231a0dbc52c866314ce12c435681d50e9a1014bbc99688e9b170c110885f0e2e29dc440924519d11c5e08485c310be4914229822111021bdc8bf8d968213276c34489f50442114c42f803702120a3452c803314ee1df42e192450fe2220443284051aa6006c1a886610db629f48ba8cdb03520754bbc881d02ba366c7038a788cc329dc3f88a9682131bdc332868908a6198434c81090e2d19867e186f70cca1a24110845311021cf43a68a23318a0e143fa8c1d0cc11d367e185c314fa0d8c3a2cb3314191a8e4a891ea8d13637c3448cf10072170c53e885f248a088444086a3141a44c4bd946a3b386288a344c5c314fa64d45068689144626fc04a8fc68d130db44ad45c3914608863fe86891492000c18682210fea104c5ae8a770d46170c5c746a380060c343448a4914fa221c9228b5d14ee665c110c6a314fa088453b86f71ab50886001830d0e8a299c51197ab13ea1a8c53e8f1b14b21bcc2588cbb044229e23a2ca2300061a8c53e8f1b061a1a245248f03221a084c3a2836311f6266c00d8d1b14ed1d165068a232f56000c1868689149222344fa87451f82006a3a2c6a3334229f2351ca232f5627d4001830d0d12292441f888716ba2e8c53b8e030fe205743518f228e2f06a4cef46a3987e29e2346c15d14f91a2600190451e363bc45068e4b13ea276c1a5931314ee0ba451181df061a1a2452c98691bb2299a344c7f10fea29dc8028a228cc3426453c45c394f600bc00182c51dca0c322dfd89505ad15be164907481e700449d983af1a3203ca0f3c8c911ba079a07bc17b017e03da2acc77d0db2644a2a7cb210781149e35f804f2645141656092528a073e9c25280648a030fbc49343fb8f7e666215ac5f511463fe42c5882301e24dcc78f422996ee0cbc842414197220e12080ca2d0fca280a047d8b3123d0206c8a81ef03e63fa400280cd0b5100561b181c9227e0bf2003c081011e050415a800728ce005408087bd00060a844de4141811e0204a338015000e08a415a81010fc6296c00182a12dd6644c86840879d4240fa040c081010e001c00a808f145a289c27f87bf00060c34442814114425b54ac686012d86288a0a0c081000e021c51380150282023c51682b50fca280c01c97b313d6000c186877d110a040427f83fb2992335c8228a1c810f4fac04342d185a225c2043c2b50282023c00a800709fe13c4043836306d2140c280866900062cdc28299fb2ab233acac385e1192914163f293e08a0314048bd45038cce2c6c8bd87331e22159c2674087802a637c0a08007002a209428080a722f6534485a8d6d010e347a280c669093a35ac9b544f18062637c1cb8669093a35ac4a74397814e033c85a42b5810205040478015056a28b49748037072e3c6c146c4a30e060a321cbc0150102023c15a8a2d25d20504003946706c60b1c5d183970fb642d4b6d84f1090e4d64b064397802a020404782b5145a519c5d182c706c64ba40a08007072e01f45aa816701aa5b4c7488dd1300617bc4944397811e020415a8a2d28ce0b1c9d542b5802a02040a0808f000e1f8c15a9467144a2ef41cb84f1858e0d8c3ed958f33c613c40309655244113c606a81a131910e5ea338bfd17460b1c1b18bbd0fc627743de96d30fb6563c66399e3015e0e5c24a849f279e19dc0288e9127de06841f0807d2d9e21cc186439781a2519c5fe87e313ba331c5d183630f7a162c00182e90c6a485c186960d000a5b3c21c8fa4856b1f9478d895b198a128c3818a0325de0a3627e863f0b1508f625184f909fa156459a9232810305040478015060e020411e94671b421c141468f1b2b36128c9198e571f0622041098e730b221a2404a813100063fb4c1e830d1c0616a470889c4851b08f40a080070f860a343f28a11139e282415a902b14150ad611e828d028200540479467010236843828307000e040427f894f093a247c18082b524a2163c1cb84a9307a169a1cbc7e51426498c508428d802a023c11e9467010236843828141000e040427f8a8f051a253c24e82b5152a508c00a828d060e001c11e8141129e247c18092510b1e023ca3380811b421c14c1e430199de247a15ac667163667ccb8f8698851b023c5318007151e05044f287c314e257646ed423d802a08f4662823d002a0a3404083070282) (ReplayFast.packedGroup 6 0x510426980b12bb22f92029c00300a664aca208c930d9a5dbc0188663137901f664487da80a700c4029836f1e0605d403e8319059e07e48da873d19550c66018946700065104440948c83f305d40298f0306de07e40ee8abf01923ca42b28329041b05ac5e841f98006075c547888114e2000cac68a9c80fb000c0298f0311020dbc0189173058e02b4cea8977032a34b403e8a71080a4a420bac0531e0622048bf86fd1b5e67140a6c03100062a7467a99c72851034e86581d680a7014c01880032ada2a72029c905145a3fbc50b82bb13fe0ccc0188a8729d6519c0018a9d0fea03745299847166e600c153948b0cda664c4a683cb041a11640ea814d128e29c483781748063000c54e87d1006229c43f9805314a607e437b866501a664e48bf8cf1142e5f9c51698471861034e0fc80530dee294c0188a710fa2298c4f285b301a600c40fc8fc300a6000c1b691312fc907e654783191636199c001805303f2611c5478a9d166e49a424985e119d65774155812519560be43ed844905ae5cc2249c053166e000c01899fa83f300c4547805300062a7453887f303f253bc2498b3731be49a4afb948c89272a3c18cca950fa200c4aec8a6300065f4c54e41f9951e014c0188a7100062a740fc81d7166e56320fcd5590bc2127461d93eb1929014e9898a8f00062a7401881d900a629c43f987d11cae27fc1748905154228b20ecd5dd1721034e61a89fe80631f4400180311cae27fc8228b9105d2198c50b83190dee28b4d04891f28822a3c0ef999c80631f44001866300621bdc382944101a6023cbe098050bee35b4c6840d380621bdc3e8866327d613c2018c8e527d6239459b87d10cc600c40018a2d308e07e42d485a701a601a40ad849318fa191c92497cf232207642c49131059a49d20fcc81f104a00e431a86190c3a023c002983f308207e4aa58385260a554a472c7d10cc600c440f893b0c6a163c7c088e492771f443318031104a16a449d836d06c66194067493b8b4e16a459b87d10cc600c40018a9d145a611c3fa849330aa0334a87933319d6163cc1f92450bee42644328a950ee640cc39a449380062a743fa87d118c6124c4324031904a1f445318003153a199c3328031152a2a3c04786d9307a5b423e8c7030fa23c6c25192330b224d64334866b2a1e16a249ac2eb24651f463e8828d8e06256c977828d103d1f463818b91145a000c54e8a53166e3fb402987d0925f147439b4929895252ca48ec2932b912466329904c920f10f476a44c5801e13149bb48a580ce1104bbd48518cd2121434b484da752199437b991c905304e4acb4827800e5d4238cc7c1000e1c6240dc2c90dfa1f6cc398dbd0b2120461b98ec6901b17acb3e81132036459458a47e9894a1fba3e9cef71dca290a3e2c4c31c091ef691d952a8e8b02ac3a2468b86ca0b4c0fa8d3889c717d40a1827b1232014206cc7870ffa036434584e315c251ea271c5f509c6162a277cab91511138e3c380d909c62b94055878889c712542a09087114e1e1c06c804701ea1ff46f587890ed6425c050827504f209bc27184ef288a51ec3668de7154619c410d8ae7003e18ae01a915e89df02842fa883f0ffa60bc16b929f0c563b5c30997ad172a17340779831102613ea271c04709de15e427187fd28f62a8c338981c8f132ae469d40d98bea220457e885d1bd61ff402385f5110221742c58541197e01448e4827501b2222453985b513cd03667308f0720ce156c06c47878bea1e1c440878910ba2e5c0558b712a091e2660885f50b16128c2528b7b0f1216c4539888b148d1e26522888b14c91e1e3fe8b712f625abcd18474d8bfa374c2f5824b1c5d1d161be98928e2f0dacb0183288b87176c2ee88bc8aeb1b8ca3d442b818a206a1bcc03506d60de4028919b092a09c40f6960330bd09c6119827104690de624f857509f90c3e1b58e528417000c0eb40e58cea03920ebc30d03ae10ac446947d149241141058bc90b8629e20ebc1d700360c343fa8a2306f2283438b8a7d16c60c3c1dd8a4886f30c343f98a670fe229dc3fa8a231b5e276c105837913ea411465b9a49149206a4bb2442b8e8a4114215474583ae0c341bc810916723c8a215c74513b6082c0eb801b061a0de44fa810914ea2924cb4835100ba29e45e4842a8e8b082c0eb830d06f227d40848a75120a292402e8a79179229f43f185291e463fbc53b442ba67229f2105c20b208a28342158a7d0e2f075c00d830d0212424c53a442b84160de44fa810914ea0fbc871871684170ee40eb801b061a0de44fa8a490416288c446896284170ee4105830f83ae0c34cb48a4906f227d432c82a7111a655c4ed420b94920c3453e88870f0d075e362810914ea1d1453e8789141a341c0eb83b906f227d40848a750f1228340d7874514fa22a41ed92770e9e3f24197834b0666276c5118091084e4c0469a41d78f1228343a28a7d0d8a042453a8937149222a40eb83691756109c5ce87fe83af1d1453e810914ea1b143c48a0d126e2924454830d0a5229dc511842b080a10843de8eff13b61d1453e8789141a0de44fa810914ea06bc186947d14460ccc15d87f50e9a14a453b866d0fc61b1449a80b1129a39fc23f830f05ce075c04a80970b2222c4ce7877304151ef64548185236d10ae3a28789141a0de44fa830d28fa)) (q (ReplayFast.packedGroup 6 0x241450e402983c200a47f799c50132000cbe5402983c228940568381005220743669095144e194c8b0859105de123c8d08a2c8e0b114c1c08029103a1c147e181268e0b28943828383145900a601488248e0b228c1c0438388fa24da1c0cc2114063bc450e881f0452049c23e86f705d724dc51241ff943a08a40018887145d00a61c189eb070228741bd8a031ab628b40148011145e11f449b8a252e821f9c00d40299ab628b423e8381143a0dec5018937144a5c5c01482eb1b8a5e74819402987060dec5018381143a356c516847d126e289408083cd1446049c3329717145e1c147c0881f110200a4bf38a211be6368c59381fe8e0b11f440f888120ad1abe7c0858f0b16028405584a50cd64232175cbed09460baa2e9c2c71605161e25290168b0b20f4a0d96c488b75824b38441593ea004450042a58f5a13cc0a7c455029e116a012c1850049027e04f9378824f049c11441738f32616a0b8d2af078269047b8415d838a3e12029c0530e6d042641f8003061a049c08497d5051a29140938003061a29343f888850fca042441f97d531be007c00d8c3f149e27bc36d84d30ba666d41864109824e28740b88a4d0576000c18687f110561f9416d883f110a5f547b0801f317e006c20287e70212057458d866702e667cc7c0849d0bee492434e824d29ca1cd4aa6811e82e7095470c8e6f1c5d05c60938a1d0576000c186882b0fca20fc44297d502e2293c3a0815d02121f9c848415d949e3d844428a4d125a05cc301815d148d05ce3f8882b1fd5057632d87f11056180430486070b4e1f5c25486af0b0a161c4c64127824e057454080032cc20c320aec41500060574093883f0e0a05cc15297ca82e70574001830d0fe2105444387e5003e006c4468003024e0c343f88415110e1f9400f801b02ba1c141678e9b1f5a21b441f9657113a2dfcc85870f041612c48bf81732fad21b6436830c913b0b3c16d883f214a5e642c780a126a2470c21d8005030e5fca446cfad059e3a6c001830d0fe2221c16d883f0c0221b4bcc858f1806470a436c0892f32163a382c003061a1fc444387e5003e006c16d80b1242e3eb438282cf234a583474d80052ab6546c8528fa30b1e4054c1e4705910e20ac41f97cb23b20aec686441580060c340938887105620fc20a92e933865f2a20ac003061a05740938887107e02c4b2b84152f96105cac6820a882f1784aac8ceb18764eda20ac0b100060a9615285e11f0d0a96186883f110e20ac6ac88f282bb049c001830d1d0e2cca093c12702ba05c63828b1b0cce11220aec003061a20ac443812731be508495195bb29c5049e001830d110e20ac3f282db02ba21b43f8801f00361f9c0848c3f02e2223495189fb054e1b6c15290470ea61fc420b878b1c22105443188c714da1804093858f03ba04c42d4488d80065e64186486d80060c344fc97410036057461f92a315150576001830d02ba27e4a0096fc8fcf1784aac8bc31f02457408d415d80060c34a109799061a221c3f2801f00363e0416b8f8713d6057460b8a288fa36054b0342a5854a6612384ca47144227cc1de90508d9f3b040669333305660fc1d946c582f6031407e4659870a2092278c01b061a33d483844a180063bfc9064205941629a449b8a468407080c102999f05363b52249cac730b5118e26497570b5d116657f887a879731446aa84a125e10db61e389a4856b357c29c88f884bb000c1868b7d0b4d08a6018825d06d9075e82286790006338c0eb90e3061a006c15a88a31ab602c42fa82e90d9a162c4118df3091e0dfc1e589cf141608a450143cb84261f9c223860307961954514822913c10f2e33c88370cf621b420d97a086db0ad47844319974a282a12ec003061a00c445191d31ab6208c38187090632037461083810cb209744e4897a84bb000c1868ce3113a09741b683cb143a545c52643cb80065084186888d003e006c61598a32c9e05d21b6c0032842338c362830d13de27ac4fc888d1ed10c66784803083f30f4454041759502618c4fc414d9bfa2a3a069c115076102de0f68b6880a71464002403180a627940188a8700062a740a68881284a0ba48228b91104628b450b94670d9a0cbc1bf82bb13fe53ac0fc8a71016e05d477f8a630b66034a0fcc003029a5094440882306fe27fc5c886cd05d228b40188a870162200c0baca8f18c624620a6c053006205d40a681f90dfe66a440f9855016240c45678b532a1e359a0fcc14d02ea014c018803719fa02c20a6c17500a627940188a8700062a7453881f913fe053440182e9208a298c5168a1728ce53acd0485b3016e0aec069c2e7012a33ac069414d806207e492589ff02ea014c4f28a5306a20c640a68d73058e0d8c4bb896f00c2298c9e0803308c50c660fc8003153a29c40ba80530062600cc23866d06da1bf45d28a7d063225ca1b6c66d00a629c44128385063335045168a5300a6696c4f241f994e205d402989e500061bfc89899a91722285c51698471b2905d6001944100622a1c54e8a8f02ea075c63191cb21fa000c54e8175248a318ca2084a91796169a0bac003153a00c40ba990b03f20c643b38cab2ada0d8ca14431980062a740188175321607e4aac8495091e33ac99d8d0283f3014c0018bbd31ba4ba43849847336e51b20bac031150e2a3c367800318c6) (q (ReplayFast.packedGroup 6 0x7c4ed88a7042a0f2c1b281830af600e44a1961307e229fa4a1c3650306013c15781f1127e47b41164183914e2dec9968475030646121f8c20b14f622241e58a0d069e15ec66c8a58803f229c10a820b14f60f2c50687e101ea0d9c0c28d3508ee4cb4cb183df07e215dc2bd853d0a6229fc51b8a591112007c157800525f64d2453c81f514ee469460d8a66842b082c53d83cb141a0854197842b066e0d341a78a7d144627d44ed88a70866109c2179667030a29fc3e9888d0fe2156c324488d914e17ec6e985f907e247fa3f8c20b14f622240c2888d0c951eb653b820b14f61eb44984215842a29fc10587f114f51eb637787ad2a2524ee3778c4088bf10a49a3430b957229d210ac405079628344508433085a10dc21a8a231b620014185893f21c636cc2808a7914ce29dc9ad877513ea08542bc89ca842b22846d98a670866288c20283cb141a117c6e985f91b2a0fc410a89da88bf10d4c9288a10c96117c42c430b9446082c53d83cb141a1f8407a8a7d0616075449bc20b14f6223c6148abd28f627d453b92bb2a251fc649b83cb141a1f845888a770fe22c0249bc20b14f60f2c50687e1125b082c53d95131bb9246687d89da91f3082c53d88118fba0d04a3d45c1868224c2280c8a1217a448484083ef8f3600121e5c3ef0a0229d41058a7b111e0d043ee85c114ee51ec1058a7b0de21bbc4fa8a5906e20f2a2e0c88f178d14061058a7b07de223c1a08ab887df29f41f78501008e29fa280c20b14f6222453e88f90b82288c2808a7507de082c53d88112032276a47cca7d0a0206a453a90e314f2082c4cf8a7a8a03229c28048f3959e2d4c2c7861d24a121b65da8341841629ec197842b0bd6292443689f506ae0d044ed8a23030a02b409799d5058e34a42e7827700f63a3497892491ba215ec730486d885617ac524820b14f621b4511834313b62396056932107d6057a436c42b058e23941058a7b0fba21b42f58a4900ca17cc46381a5065e06e4a5f82fc91cb10ac2f58a490e9e1d0453a850314f1231e5cc82e08bd7082c53d8353067a0d544fa85eb14451c167468c6a88571c14506417982f210aa382c20b14f60d3c4ed833714460d344fa834914920cbc5b5886d0e0a0614463888d1d9e22849b748c796d6299c4368185041629ec3ee88c714ee250c52c884b0e8a386c53a80510a520ac46468a7e918f2dac533820b14f607d4451889d14b1228e0c280350e021d1470d827100a122763778bea911b082c53d80f50c02649453f886310ce1dcc20289330efa2fe453b486d8416223c53d409f8e0e071c04f98eb1965213e4409612903b1c1cacd43e9875e0edc1f49596903720a41d7408d913262dc6db808d10f61e74c92480d841629ec1a487e115724a14a3d8a7514ee1fc637787ac8f6f29dc3d6d35314b11c1641f8eb10dc3648492246598022082c53d87dd112a30e4511947b06920d5450685eb9646276a272c20b14f6223c62e440f94ea0044544438385aa59a2180c32323550be639c87352a9a158c8d342ef8cd64b3a175d4af283251e4adb42e783761bec8f842cd93e627a43f99266854305a4bc341ff8b16163c24f935100a103de05080f682b73ce415582d702360edc81d82530009026616285eb05de0b5c6b4408f8cca68d45ee92e280676514712402985ce08a401480332a72289a014c4e5011e280c0198101000600a45108a2f145a289c08481d90131023e047904503fd023e0198003005228845178a272b1a082c67595dd0fce5df448d943919aa4c8a014c033000650845178101145a11f4513808f07061df40148d6d1a8237dc8228029820228b41c1803300520bac001815b13d6289c50f86e1145e253c4c4849d33e666d4514408f80520bac4128141006600a4175800302b60a84180891f1906023c2c484a5104a207c4408a2f144e0dd492481c924ea3b0c48b8eaf228a28a2150c825129e164417c8c7e82b700dc381895b09463cbc11e84f9070a12e43db937c820320fc114403382021bdc20780b1006504062078033059a01a401481011042187415098c12efa6514332943918fa056cd1c93232ee2191c2c497ce82030bac01481010cb1103e08081ff081d040616680331152200ccc84033859a01a417589eb005208a4001883f070600cc0be90451152200c5c892651406682408093130d9a05940b584f1144a1d3c0d78fc907723d5414583b2859b0b34272c22907072214173c003145d0b361668803143e0e0c50182290fca1394512874f0f5a123c3824097812e0b9a3d6c2eb13d61bccace47058006633451744e5a6260b321c1d045059b0bac014840f0066208405895a10dee19947e18005070a0b34bbe9439347252e4bb898af00c100ce2078a1f0452000c517847d143a00cc37b8a250706280c27295590bc233ac40d93b689cb139451040338052274451085b3000608a4517847d05d620941c2803309cb1394511403380520bac412838513d627440198a1d34165564675848f1b7a3322207c229000628bc23e802905d600dc37e8cfd12de28841c2840f09ca377c10543819b7a1f6a177c5eb101a213c15542eb85de1bfc114847d172244c450e8a0305d60bbc37f8229172207fc8988a03143a11f43328add08910bbe1148003107e5f2c72b99330212280a04cd58d144500a60148a030e0a) (ReplayFast.packedGroup 6 0x82c53d801f1492225440643f1a61202b4a548361328209dc192812f00f50066135825f14fe082c53d801f1492225400c83fd11320fc2240c2530cce1da2228c01f1492196427289f487fb29fc1058a7b003e292444a8b7907e321b453e43e98b622062135c20b14f6288c12f8a7f324a00641358a7d0fba18ca135c20b14f6007c524833d04be29fc44a845084bf08545338601041629ec12f826b14ee2c3452c83e90077082c53d87df00763e0c53a43e9841629ec1358a770dae082c53d801f14922254406947b061717ac506426b803e292409183e904be29f41058a7b112a0c2c3ef87e114ea28342aa8b710cca425cb448a59045609aa1f4c20b14f60cf41a98349144627d471e8a0c8617085418543cb873e0282185c20b14f6007c52488951572205453a87871ff1097e1058a7b003e292444a821514ce1f741a0889d12622af43db4215803e29241058a7b0046186c53f888b042a29f41a0820b14f61f744988c29157a0fc412f4299859e3b5c13fc829076d085600f8a49041629ec30d8a7f1116180407a83cb003e29241058a7b0c3629fc44580230246180407a821514460b3c13f832d07d2094c6678a7884ff0e44524820b14f607f41498a77250a09fa10ac391003e29241058a7b0c3629fc011812301ea104c10a81d50526444c13f421584be082c53d801f14920cf430d830b14fd048e00c8601003e2924202816b024601ac14c8295042a29fc31883fd0902288a185c30b1bb912061058a7b112a459c434893314ee19b47b58e74842b082c53d801f1492048c00c844314460cf424089f50856082c53d801f1492225418b821514ee29f436b86588903082c53d801f1492225419e84e514fa114610a842b871629d21fec01f1492082c53d888b01ea10e41e5cf59146d048e0b5801f324a3734091844e80f301e44fa412386160b3c1058a7b00320f2c09186f12a261b5c4fa953514ed0f2e00f8a49041629ec197834106a60d241aa8a7d13ea28344ed83e505fa06a40e381c31ba659b4228430b841629ec3ee87df0fc229f453a894b1419048e105894314f500662b48123053a05ac00c91108247007c524820b14f6048c53f861b324a1e7453b88950dae0c2c4088a7c8617082c53d801f14922254533821514ea082c53d898713ea1f7c36b8895101a28349848b1f1445085600f8a493286062e4068a0c8247007c524820b14f6222c3b9860101ea048c75d4171879a198415d818a8247007c524820b14f6222c3b9860101ea0f2c09182c5003e29241058a7b11161dcc30080f52269048e00f8a49041629ec437863514fe048c3e99245314a05c419e835306920d5451189f5141a276c16783e52cd905c64378123248a29fcc5287d30f7e22041058a7b28f630a436686ef2a2627d40b88a590eb2199c6ff412390de29fc44087730c02082c3a38a7a803f082c53d80f5003e1dcc0918601042a29fc44483c90616229c1e5d24310c50f262b4829d02d60f22185c20b14f6085453f8889003e048c2b486010ee603d41858ecf0f4a218c3e982c524890c2e185820b14f6085453f88890246007c1e58a0d0fc2008c14d829104be49e423d430b841629ec10a8a7f1112007c0918569079628343f0818502fa276c4bc91a7069e51ec12fc20b14f61bc437786d72a2627d452c8a770cca2d6210ac123003e082c53d83cb141a1f8430d992514ce1e7453b86d7042a246400f8123324a1e7453b879914f2196c1058a7b0dae0a4443a88a10ee6061469a847b14460df482689f4842b007c0919925052221d445083cb141a082c53d832f069e085423d4123879628341058a7b061629fc091842b066e29f45d48a2282471fc41858a7f1142007c1058a7b126e223c53e888d27be24b400f830b14fe1fc41058a7b126e223c53e888d27be29e449f8a7502460f2c5068ba9144629dc3b984530e7e082c53d86d701ea49f45f2904d04be1cfc36b87e10ea2329c6c284810a4a23f41fe88ed11fe0aa43da84d50ae524de1058a7b0fe229dc1e58e5d141924b683b9042911b438cb5347f18616140453f47e986ce0b3c7cf47adac3a3c4a185c30b0f5a29f2185c7f1041629ec44483cb141a229c446818513b60d3c2fa885d27aa0ee41ef8a37057a1fa4185488d8bea229c32447f1841629ec1e58a0d0f5a29f445387f1069a0d3c4fa89db111a3c1a3f8c7ad14fa082c53d83cb141a1f846ee951318e62e5a3d6c20b14f60f2c50687ad0dde1b5c3dbc7b72a251eb61a0820b160229ea3d3c29d0c7705ac2b48004842b06144ed401f841629ec10a8a7d114e18ec49f90bd14ea29fccd188891572085453e88a7003e0f2c506820b14f60cbc19b834d069e288c4fa89db16f206144468a7f26de1fc2185c20b061629ea31dc21521c629f2038c253049a01c4002850d245a1e9a10ac20b14f60f2c50687e10f5a082c53d8215079628343f0863b14fd007e1058a7b079628343f0801f14fa24b453f87ad841629ec4478341157a1eb2496c20b14f6007c53e8215079628343f0863b9142584c319c20b14f6223c1a08abd126e30a41f8ca7703e627d200fc215114e007c49f887d21c618cc31d90e720c6608c947401f94fe007c1e58a0d041629ec51183370fc224fc496401f914e082c53d83cb141a1f8400f89db069e0fc44fa86f116f2250e6ee8a7e87e3)))) (q (q (ReplayFast.packedGroup 6 0xe7413d8ae520660ebc1d980310fb20b24acb8fa300061cec02b89050b560c34a12866133660c621ceced5180a1cd489f92af256a1f643398089238502662c7809902c7150c29a87368133004c2c790ff01324b3495a83af02c60b5a04cc099129a496c0b1cc490b21026600980511c3a1f64336866725da000c22e4013802a02641d383a902c63a6c7d6811b0112043c1e486590b1e004c2ad8ae50bfa24544974013802a0f241d283c9002a02641d483a71d363eb408d8089021e058c32c87db0cda305c1ce801308c21cdc936805104f20c0c22e44618a3a442c29a8592879302641d38fad0fb619b474d811b0032305ca3a8089080a4b3422f842d08c20c3401883c93105118662288e2879322145d243a58006245204ccfad0c6600541e484611d3619cc1d280991bc6196439d84850912162c73985910b4e16ac49186352605026645684611d360e9433983c90132006400a8031105e145c39d87730cb2110459b830d1be62efa28bc03108c219cc1e4863301321014242851700260c342c58e730bb22cdc18cc0190632198641787e502123474bed8d331495004e220843f00251186456800308c1156e44b82c488c30f244a6866d33e618cc22ec36f00610f261e4855b08c2117441143c988be3a6c3398517074a1cec1e4855d1152268a2adc015005210b4966845f0c660b5ccf9894d076a19b41269321080a543c05086610ab649249ee46618b524834c058d95310518ce1648e9b0c660f6499d94de8c670b2474d80151f5a35046a1933b0126059c31986590cc209341cd90ec8cc3567c39b926d227d19669ef909e8c671cc4acf913f0a6a14cc2c94099802a004479c85cb089e026414a959f227e144c92345cb88be5e3c28c85e90bda175c95a824d07920ed43ec969a81333eb404c8031002217842ea851b33e62534336836f8212483200ac01506de178461d436f802a338c167863306d20dbc1b186590b9633aa32cc63306c600541b78f390872001432c8fa319d519662f0903a8c670054671863312b65b8c4124633802a0b3c3ed955930e62092318d77b2b2e18b6025813915c517fe0a38402802b000c00a45eb833a09fc71143bfb2560efa00ac01504510e0e33a83828b835da47f54573859e3a6c7d680ce840b0e740494015907e0c343fe82e9040a0054cd48b370ae6292cce489f70b820d8c7e285ff19ad170652599c9107e2cdc00c883515a2283a2b9c6f717fa66a4426401585d220fc18681090ae6637c1468b372e5a00545038f7d13d230fc153921b0f6500561b18015249264040e0931d22810056167804f002915ce1748109040a20fc1868019141e292c5408bfd110e5bac366857313ee335cb698e868ae72a0418692e901625634b2b44e5895e02c2102c5c1061a1394443867905d220fc00c88350a520814cd481271a0a37bc906987724923fac1678e9b05c206e405b42058e9e0c342e084e5110e19e4174883f0ffa15cc33c82e9192e006441a87fd040a17ac2ffd9c70eed17ae4438e108b83139416791a5061a221c33c82e9107e1ff43a780b125d2485caad803719fa15ce4c281271bf24834b69877689cb19e4174830d003215cc44097f9335213940588daf348d1396174830d09ca291a2b9c67905d220fc00c830d106a2e8c50381091dfe2cdc058820509cb65fc30184e48a4b5f1c7ee44e5859e2c0c6678a4e89ab006c51f4459861a2a6a228cdd303fd0f2e1e5858e889719d45af43fd86c20b1c813936932610fc631784a51c8d0f7e77d8aff019218b46214341815a510a185c6690efd063e21693808107063c041425f8cda07d4225966722ee437c05380d1267a3daa079c3df249e226c216918b10ae374c2fe85ff04de03ca115c3d905920c0c17f83710399082e0ac847883171d643a681c12c4612947cd40798272687200fd3750b4d006600c83fd1419006600f8a49041629ec44a8079003229641058a7b0dde2ae440c947b14ea1f741158a7c80f3007c524820b14f60d24185403b8d5a197c0f34019803229dc03c803b041629ec00f8a49112a2c24511403b841629ec3ee803a80f3006453b801f1492082c53d88950dae097c53a87df031601e49608a7f041629ec00f8a49112a0d02135d0af2709062e53a820b14f61b5c1f8818b0ec209aa0c5c3f114ea082c53d86d7031609ae53e852904d5062e924873d003e29240c58ae483ff396c0ff418b841629ec3ef889503161654215c48f1b19062e057818a87e3082c53d8a750fbe1d9c2fa910f041629ec00f8a49112a63ec53f8341901a0c2c588425f803229dc1058a7b0dae007c524889504be1cf44e187650eba29f453c800104d7114453f425f9386128c53b801f0416057412f826b0d3a1f6433586691a3e543c10a90b484d7007c524820b14f607249428a0c84bf05744fa84a3003e292492a8a7916e21a320aec70702b901e647c8a7c8033097c9a98a75003e29241058a7b112a006413580790bea23841058a7b003e292444a870103ea203450681231c7a0d7c4ce426b841629ec9a995130b8229f200cc20b14f6007c524801914fe09ac53e8341071509ae44c8bd708b1097e1058a7b003e2924511833d26a610aa10ac0a100c20e3a091ce5b05c1006610a8a670246082c53d825f14fe649413580190b6216d452c89db07fa283402f83f087fb) (ReplayFast.packedGroup 6 0x22a48ac814101320b6c009967500060c3402b803d028a3414114883f002600bc00a82132b5a04f20a2c01900ae08a404c810917221b34001830d007a004c00a8029028a15fc5368f2713e5051602b822901321f9400a8029057600f49d38013005e65d400c805704520264084814111521f9441f8003061a005401482bb007a4e9c009802f1e36183c55087d70c06196c5364141813208a402b89050211026604c8057000608a4186883f0282281c0a8814503c25f520a8c22901320504503883f00060c3402b99332fa9051604c814113aa281c02b8a4d007a291c001830d002a004c01489ef03be051400c857f20565ea452286d5198a292a0a2c2290132050441f8003061a015c3f397d48283000c1868057002600540149045142628445c892310d9a3c9c4f4413da74e218a080c1972aa1026e11196f8813302640018229110e0c3204cc7fd0132000c22c4099802a00a42098057002a00f49d38013005e538a01ec03d013222b459b4099807a015c0098099002a00a40018229061a5084c048eb6807b040404c80130062084c01e8057002a00a400180b117224114454830d09421b344c288b703f22a2a01ec09900ae4d3c01880030162134cc6e81090079026604c800f0cd2127409e81e119e23cc4381809a827b026424e86691ce616446a088f48133457404c950f0b1e17dc04c950f31e60144ad480992a1e164494b82d7002a04f4a688141104904f602b8013002a00a49a78e5700620424001921133660c34a1097d88133015c2d485ab0aca133478d808189464d6202bc00304520c3444281510cca005402b8081013203ae058896f10064c2c1c2409982a2199404c80130426000c186808100ae00bc00a802901d604f436686fd028a154a0a8c099002a00a4001830d0fea004c10988ad0102015c017815126a64c4c7e18b37070a026c5df41518132004c1098003061a08a40408057005e005401484e501d61b3437e8553110a051409ec9050279051600c8145139e2564505414580321fd44318e11088e054209ec099002a00a4001830d0fea004c10988ad005e2cdc5df40eb813200540148003061a1fd40098213005e207c5c88144813322b400180130bc255643f393a91eca32543b386130cde120c70a981c81030b240408ddf0031020600a802900060c343fa904511f62cdc009802f21b216ec30080150052000c18687f511f6411459b80130426015c7f78037005e2efc4328cfd104216a483f85a7080a5df40588ec12646199437b83e1075a1b3a02bd9af0dfe22b402b881f010236e425740818dfe64ac0098015007202c4410866501021124117852d0ed9015e37f881f002a004c017888100060c346f98213177e66c4009c05700263eb409e80eb05ae67cc4a68089022a19b439693df075e0264456924907b6387422e40999f5a04f40758098828b22045df40eb827a004c74d8673075603ac39c8485028a43fc7d04145827a3a6c1d5867301d61ce424282c902b61642075c13d1d360e841d582c900261cf40ff90ff0a862b94819805128ce09d4075814519d622a4105811e828b00c42ec8b3700060cc2075c013027a3a6c1d581ff21fe0b24075809511ea1624aac81448663364c18641ff8b163a6c1648499092a12740ff8ae50b1e025447a8331120a22040188fad01d6015c00a802900060c346f981451e722c4c9d680050c021e54bb143319d360b2447a80571046207c82580f10e1e1e4c40041ff827a0eac00981fe827b015c00983c9027a1c8c1d9827b2252162c24c805102c7050c2c7413d8026015c1e48e9b027a058c2c88499074e01420b1c01300ae0f2409e8e9b0592056e04a88f51d3603ac1658145915a000c1648015005205140b197a3066264ac0ad4163828a000c186890504520b2400a802922d63a8a0adccf124190516482822905920ae400a8029140e1f94084992b109a27bc525833319b904f60098057079219cc7d680eb0ee60054026977302860514055813d0766056c42d80d704a60064018882f1ce61254001830d1be6043c002816d0c0215f45c9864e821f15a42ae864681d7015c00980151f5a03ac0b1810f0791058e739804b009a125424e84832aee0cea075c39d1f5a015c00980eb00a263cc0b183a907930b5c680894c875303ac028849912c9058e0448e9b0ce614446c540eb873a3eb4009824d01d6162c2c78163074f1f6416b848529b103ae009839d074a00541d390070fb20b5ca6c98db091216ac2d38c1901d6348a1d3c013073a0e941ed83e707c23eb402b83a11d36305c3e4811527be11721d2c24d075e0ecc3ec82d729b22bbc24486c8873b015c009871f0e461c8446587db129a0ecc0ff9033073a16fc25c80b0873b125405841ff809643fc481405780ae07fc16b87d9049a0e743998ac30a2239cc028439d83fe0b5c1ce8483074a162a1cec0570e5207fc16b87d91e22625424a88ad339d0c664e28a4683ff004c76a8057049a3a6c3ed8c1706320ec41d282e10b1607fc66f88ad1cde0e744549372874b015c1269248873b11a423788228633015c126924900263b5474d80998112163a02bc0131daa015c04c87d92ed60b5a04cce9b02360eda02bc0131daa026402b81639d3602241db405780ae1f6416b873b090a162a02bc0990032004c00a80290bb243fc2c4816300a2)) (q (ReplayFast.packedGroup 6 0x475c0f8803506d61cecc4c954e8213146c7eb40ebaf1e175422f85130a360b5cb2340e7802257bc07385ed0b9617a462940e780060044af787bf15321754289851b05ae2c5495a913f14a644643148a1681bf146430985d68163000c300942b23ea4ffa018c0030b220bfc18184870336070c94b80cf071900be55a853f06823394914913f24bd00a60018b6114a1006e00d96b1140d006e1a48c1513a9004e0018a6f0bbe2c2a001c02f208a004c00189c10451004e073802f335e00bc96480b101d6037c269802f0026006c4f489f71a6e000c0eb84f08037037c269802f002604240eb81090026006c018897f0162282c01780130036000c1748905061a00a402489ce821303ac50780b1002608a441f9299000613c2058c0eb01be134c05840eb81ce4c4c01740e781d6039c06f84d3005e0764482897281d7039c06f84d3005e0764c9f8b9081cf039c0178003061a0ba49fa8003061a00bc45480df09a6004c00d88231de20ba4197894f0052477c48f841b1f61039e00c80df005e03ac001830d01ce282c55289050c0665ea073c003061a004c00d82bd005e3bc4174882300520cbc1bf841b220a271a06fc10901be04940738803005d049601780130036227c9688d812ea63c6c1978125141627cc534897f00620f449668a6c824b00bc968889f2ea63c6c77f9a1702ea049469b89f713f61cfc215802f113e5d4c9688f1b13ee684c0148f051dfe685c0ba87f90426207c3668e730b22687c4914125805e684c01492d1113e5d4c78d8eff342e05d46d58213103e1b3482640df80060c340848a57005e037c009801b04520ba482289050052477c50489d708360cd44428b88821300bc009801b0212000c17488a9120a411418680291046275c8ef841b2081042601788030006039e01780e706d2004c1ba837f00360c34114888528a503ae454802e81cf4b1c01740df8026006c3fe883d106e006400884588133004400c408bb28a385c25c8e6480af39942d3403d893a319a017c229107e2cdc009801b045220c4001830d005e00f4045805731be33c40148eaf23be5c3c5c4809880af00bc01e808b0026006c114883100060c3402b83bf212a64ac37f80291d5e0cbc40f87f5013202c42608bd50ee6097204cc229002655c441f8003061a006c5238a0b13b20c6494680df08ad022e114883f000644c45de99330162620a01ec02f002600f45de99330132004c00d8229107e000c186802f007a64cc89881092fa900f60178003061a004c01e8057077e3abc070992b19d61784cdc8fa312e6547c37a403d805e000c186801331be3abc07098df0052004c00d82291062000c18685e123060494236402f8452000c1868013003600f4073802f0fe6499c07597431426199c0938ceb0bc204947c087db0332022a093c003061a004c00d8109881a0382075c02f01ce00f407581e100060c342cb801300362734084882517fa0cbc8428028821308a441f8003061a1bdcaee860e81d7000c1868013003610340758bfd2bba0382075c013003608a41de8963005100be07580e7007a004c00d82291062000c186802f13e627a408497bb005104264f989e902a2049a017c013003608a407383bd00060c34206802f2e820a9c505866330fa1152075c03d028200f4009801b00060c3401482c103c2682c11480e7081a20c40758b8913e503ae009801b005208a468b80e7807a19e40178013003608a44188003061a291409e801901ce1f9450381e113aa03ac52381091d5e445c58e40eb8f86180c2ac85b301d504f64f7803d005e000c18682290026006caee813d148e65fc9338a0703c22ff44ea8049005104f6aee88252ab212942f08f8119d6004c33186111f7e5b9c23840e7805e291401e8013003608a44188003061a04f45238663021200a475787f5163a499c37b8665104260949be80e6821308a40a08a070212054637b81458cca61548bd4141858e2ff41b195a70fb504f633c80130036165c301857f34b207844ea85b32b1a03ae5858f4117fa00a201ec02f00060c341148013003602c401e8a47148a292c3f19a59338a27542d980eb0c0615fc5858029027a1014c9b8b9e827b000c5d2830c81d7004c04c8018807b00f401780b10026006c1148003061a10341de80eb00322e94b9940eb802600bc04ccceb0bc24edcaac403d805e0cbc412870f0162004c00d822900060c3401e8a4b0fc60264d2c40e1974a006201ec02f065e209438780b10452000c1868013003600f41668099b38a325cd05403d8026006c1148003061a103419788250e1e31a4058883f0ffa0ce41a882a7005233d494589dd13b244b43f991810eee180c20b8018805f08a441f8003061a004c01e802f01320cbc4b797d5130a0ce41a8802930160b1ccea9941015a497c13b80e10b29026601e8013003608a441f8003061a02644b797d5077a103467989848133000c009802f06c63abc014837b003608a418680eb01321c22075c013003600bc1b18029225e00f4114883f00060c3467e97d5233a261204cc099233a42144e64099a10a2752017c03d045220fc001830d0026006ca33957100ae25bc197802f09e203ac9778cfc80af08a441f800306dd00f6009801b045220c4001830d198a4d4c084828d035900be4f48dd7140d005620d8b888027026402b82290212) (q (ReplayFast.packedGroup 6 0x5764840806d0c29028e0018009003220bc9228053153201cc9ef84410e5e028c1d78fb520b60b24516887b142e0cdc07540a3800614440298009003220bc9228791151e2a6403992b5227e57a2029c009248a01cc07380a300a619cc054405380a6039c0048073248a0b5c84e992480a7002403980530146049c3398124824f1cd40388732824b039c029800900e649140448d671b6d042619e833714a62e2c50b40e78012039c43f924481cf000c0048073248a00644179307145a2a642168a53067a039c543887701d7000c4408019105e2ae454c40e78012028c333873300e6039c24299f281cf0024051866700e61cd47e680030012006441780eb14a62a64922807301ce4c1c51680a30cce1efc43e88810d2e1b3458f40eb81ce000c0048019105e491403980a30cce1ccc39a805300e264845168b8b142e10b454c887d031e22042c68a8e81cf002403992450146199c054c73504a66492051c009003220bc92280a30b3a14040048019105e028c2ce80a900062a6437781a28153000c0048019105e028c8198a9914a602a4a5780e58f7e51ea06dc2cf087a120406f40a380a6002403992452f8e028c21e93072192036c06f806704a6429431a8fb5023e09ec170840281b7002437040a38006002400c882f145a036c54c8913248a1efc43c88811142028a06fd92510fd036e0018009003220bc54c891300e649143df842d14a652bc58f40a3963e294a029c00900e6095433a844b00a61e3457c97c70012003c03982550cea39d45a192451daa10b4029878d003220bc2258537227e285c529855f080a241c51687c70b3a30c487b40538006002400c882f00e649144838a2d15323b542168a53067a2d0c00782550cea39d42af843f0aae1fec22587bf1fba04ecd13805301461674cf48c2913fd028e004852480a722043254009802257bc029811900120b5c08d82550cea028c39d876908962bdc28c845f2bae113a051c0112bde014c004811b04aa036c2e480a30729036e00895ef00a6046407285bb00120b5c08d80df01d6036c33a87cd275a001463a8ec881bf046408985e101bd039602980112bde002408d82d70232044c07380e501bf67d406f40e580a6039c00895ef0232036c004811b0cea0b5c08985bb0f9a03ac06f873d0e4217349a5856916563c3c0d48ae881bf19d4b1990c300a20014bc98ec881b7000c22c882b1531028e00180a5002257bc0298119291e1dcc004811b01ce44a4b74882b1c3209e40518659070607540fd8bee801303940018011001211642dd95ef00a6049407586e3153a1efc2e382ab291e028c3088a5514e6261c20a947b163e037cab38a2f04f65aaa004c82b00060044af78053024a2a640738913291e003c58980db0a3619cc08c87bf28f6037c197804f049a58d42b487a70012469cb1398570656483419b97ca81d72a1c415840e81cb146cb6140df802257bcbf480112bde014c08985c700a20aac2a0955880a7042400895ef05ae014c1da824d119d014e09380112bde05340728003002257bc09380531056053488c84591432037c2258151014a11f454486e31e79037e00895ef024e014c0a68e6f01be0b5c2f08b132f1e03ac852800502d605a461140ebaf1e2c4c008882b1432295416b87c708fa03ac0288143012602cc0b4800504a60edc2028ca281d700444158a1914aa1164126827b0e6a199c54486e33409037e008805310561164af780df2ace0f6c2f680ea81bf004409395ef07b20392029c003024e0044af782d71532056c529805306aa0d2419e89e5142e28b40a880df1d51014e001801102b6446409395ef00a603961f0913f07c6144c072814082b7049c00895ef029b0f6c95a851316860502029c127002257bc16b814d214a054406f80930286470cbcb839b0876014a06fc003002257bc0938151214a2a64b01802b019e27940028a712f1e16d406f41519686387c28c95d6829b294c50b83b9024e0044af782d70f7e611c516814d02a22d0c28c9721002257bc70f83831e722f420a8c0112bde0b5c3e390a1012505360018e6f142e2a640a18d9923863104028979701ca0e6c36682730e6a19b433396ef2a062a3c30a9168824f0044af782d7024e1464395872f0e420edc9fd8f390009049e2eb80112bde0b5c09399f7028317b45d3413d86aa279a093d007053a18ec2eb4109802257bc28d8b810baa17b4b1a85690ce60934a6c827b0766416c14e800881cf0044af785c901ce046c33981252722000c00895ef01ce046c09286730b92046454e87bf1532244c0848009053a541c2a191292c42589c6ee82cf2bcd042600180112bde039c08d81251532244c54386730b92044c3e687bf0ace257c247853f00a233fca6c40e78b920044af7811902262a7416a82550cea0e542a19129014a0144b108a8704f256e40ea8bd13066053206fc109002257bc06f811b0b922d0a06fc0df0006039c5298011291e57bc3df8a99000a4294484410980060044af78127024a0422093cb81002257bc09396350bd9049e2f688f70596093413d829d0765049608c81130a3619cccfa97df2a0e01448ab80048213523cc4440db80060044af7811b15320aac052948f12264f1400180112bde046c155948f014a2c4c28d867302322a640848a7101b648842d89161275a23dc53193b104a6) (ReplayFast.packedGroup 6 0x12cacb406d887a0b3c0088073049e01b2039d38f00f101b674f99252d4a4c1c12482cf002210f42f58d6300da03140768073000901b6c9296a500da4c1c0cb824901465a9c91280d48147000c1678011087a17ac6b1838f001e4c5c3cd832106221bec49584cb046217fc27582a080a710f4167801100a6028c98380cb00f2093cc9240cb80060b3c21e80cb065a075454c80f5152a039c9b681fd13fe2a3c36f8af481cf028c072d925260d032e21e82cf002218c421e82cf002201ac14c82450196570406bd4752b2e04ec7c040cb802210f403582990526358c12280a321920b3c6e880cb08060bdc5d040cb802210f40358299048a050c5d040a99f02580a051c053087a0b3c05180a901965dec14b83b681970044acb804b027237547da40a980061dcc54c843d059e0cb40ea91a70f36571c54740a380a610f4167801100f20674051832c80f30ebc03c83b681470b3c008843d0bd6358c0298249052e001491280d506ce0d840768073821e17fc0659a1d17bd014e21e82cf002201a4033805302d2058414c80c501a24c1cb0c8b4107620404440800f0bd6358c6e896a7221201cc67686fb1c7a08c426597f109ce1a7a039c003065e2a6453889e50b6a4c944ff4053887a0b3c1968053260e4cc40b2819d076d014e00182cf087a0cb40ea8a9901ea2a543b98053309607b46f689ff151e1b7c6e14053859e10f41968067001e19a4452810b2d4e1b0435c849d0d2e38fc1d7827b00a214dc78840098012214c00893f68013000c3e687c7001200649228073105e2a64029877327be1e442208a8f0dae039416790cf0006002400c882f248a01cc02993df0f22110405480a3150e035c0728a99059e2a3c3e780b302c203441d88a7101ce4a1c24b8a6281cf002400c882f248a01cc02993df0f22110405480a3150e167434e8009003220bc922807300a64f7c3c884410152028c543859d01ae03946b5800f04ee072c34b821d044e358a072c00301ae002400c882f248a014c3c8807327be110405480a3150e1674547879915321efc51680e501ce0b2469783af02160564126805109361a740e389ff056641e444084792935039e00480e681cb002407280e780a649149ef90810006002400c882f142e49140298791145a2a3c54c86d7295e3cf2072c00301ae002400c882f00e6014c92293df088202a40518a870f222a3c54c86d70ee61f3489f849b0a223e3cb1740d780120064417924500a61e4403993df088202a40518a870b3a1e6416b80e51c3e0ec406b80eb145a039c0b9887b02da350c049846f238503ae16b832d064e080410f82190d31039e0018009003220bc5388073248a014c9ef844101ca387c03f8791151e2a6436b814b0ee625243e687c70d521a9c0f181e51361035e0048073248a014c9ef844101ca387c05480bf019a00ac06b40e5801201cc16b924500a64f7c0b28161022a000c004924500a61e5c0398019105e1e449ef84410152028c543859d2286442c5478a990dae21ec440869d032a07041969414815319d433981150791028e33c8009003220bc92280530f222a3c03993df0882028c39197c701520ebc9c783b7225209ec0ac8051024e14f451680e701d6193a069c2d701a5028e05180a90249028e07280a30012491402993df2102000c0848009003220bc54c838b14a504260018009248a014c3c886790e1a01cc9ef8441003220bc0738a2d059e41cc0b0810881cf000c0738a9881cb000c33c8009003220bc92280530f222a3c54c86d70ee61f1c49440a98006002400c882f248a014c3c88a8f15324f7c03982c9142e4a140ed40a380124914039805327be110405182d70152386406940a98006028c072800900e60b5c00c882f248a014c3c88a8f27be110454c80a9024e28b4073c33d066e294c1ec8a168153028c072800900e60b5c00c882f248a014c3c88a8f0f2e4f7c0a080a902ca045408591430f5a442c29885ad01ce13d4aec40a981ca0024039924500a64f7c2208e1f00fe02a40b985ae8153000c0048019105e49140298791151e2a6436b93df02961dcc4a487c7015229c2072c003001201cc16b8019105e49140298791151e2a649ef938f02c2095408480bf019a2794c1a8a70815349f456540a38006002400c882f248a014c3c88a8f15321b5c03993df08821efc0518739015204941d1810901ca05a4a6e947a81cb000c004924500e6014c9ef8441003220bc54c814d02da03940be949a81cb000c0048019105e49140298791151e2a6436b80e4829b00249229a0100a505060048019105e49140298791151e01cc9ef8441145a049c0049245003220bc516805327be1e5c0b480eb2c3104260018009003220bc92280530f222a3c54c86d700e61dcc3e3832f021228b48e08d628213000c0848a98824b000c0048019105e49140298791151e01cc9ef844115320ec4721816102b2049c5168125065e0cf452988a108ed0496004924500a601cc9ef84410249049e001877304d62a62092c0eb10f5039e0018009003220bc33c924500a61e445478a990dae1dcc3e394b28153000c051867900120064417924500a61e445478a990dae1dcc03987c705920b3c2df80e7015252ca073c009248a014c0b985a68153000c33c8009248a014c3c88019105e123c6818799001e081c4b58a8f27be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29540088019088624442bf832b0c023a4a186c0a7092a0f22070c3891dd6281c1a789d507620e8c52381f1006a0ea419793192ace0c94202828f046a0c3407043c9903a0efe2c585f52fa90ec61d884a9075259ec36b80f51a2a293a1d8c3a92cf6293c36b80f51a2a0ea4b3d802915b60e247758a07069e275455f8a47149e0ea4b3d832f0762559c2cc8d5c876307c403580350022110c7d2832b064a580c3ec84951d32351a1d5ca07069e2754a4d899113250ea6503834f13aa3bac1c4832f026e29141d488810756264c656988107dd0eae19783891dd6281c1a789d5026e29141d481f5269a264a1d4c32f07123bac503834f13aa0e6c523802911390e6e06483a8826f00d409b420da4f608341cd41378e0204da1d4c1f525ea0cac3ec80a7098e3dac3d385ae874f175c00c413783ea0b4c5ec8271217e37ea052c0a507123bac5038355139e0e841d18a0b073a08640089925260e55c409b8a0711220e4e44e8a08826f2244502839305ca17647c18a0e814b0294006c3a1140e0d544e78389065e00449ef8445018a05ec9698327059e029c006813701f102963b983891dd6281c1aa89cf07420e8c505839d1122002407a956710ca218c6a98e11080a180450280192b96260c28c920d014a259c8a18b12874703240ee8abf004607c461e839b052a0a743ec80a709121cea1d0ca07073a22441aa89cf1dd603d41c4832f07420e8c0ee86010c36008cab39211238a3aea1d1c3a1220e0e8a1d0ca13140e0e74448967b00220e84ab343a39416281c1ce8891071200647088a1900a655c44488219160d0e8690d8000873b285c0c7834914a50e6e064836b06510e56334866b019d08560648c3c8007000c10a438f800616121c6c00318b10e260018aa6870f000c58b438580061ef20c8c00303210dfe00195b686f7000c4aa4375800647221b7c0031f6d0da60019a0e86c7000cbd8436180065dda1a0c00331210cee001944c8667000c57043318006240218cc0032a850c36001881285eb000cb5f42eb800650d2174c0031d490b860019478859b000ca5742cb8006504215bc00329290ace0018aae8557000ca1842998006523a149c00328550a36001949284ff000ca0f427380064d02135c003294109760018cd08463000ca22422980064f8a113c0032955088e00192a4843b000ca58421980065062109c00327f1082e0018fd083ff000c9e641f980060ada0f2c00315e5078600192b683b7000c8c741d980063fca0ebc003070d072e001838c835b000c1c741a3800622aa0d0c00313f9067600189448337000c528419980062a4a0cbc003071106560018a2a831f000c54c4175800629820b9c00314dd056e0018a1482a3000c4f1414d80061c420a0c003151904ee001870a8273000c542412780061c4a092c0030e1904760018aa2821301841708ead0b2103b6001933e81d71f44361402f805e4582073c0f5193103962da89e481af22448d740cb80064b8c51596b314a10206004884480e76494b52406d800651ecc48405380a610f4167801100da019c039832d023a0a4c0fe83af076e32f409c811e80e701b4035843d00220a6414b93070c36000c036801100d610f414c8297260e0a4c03986351142020454c82eb0196358a040c06d002201ac21e8299052e4c1c03986350526358c04080cb86c263c2040c06d002201ac21e8299052e4c1c03988a10c6a0b3c040944f2386163a040c00300da014c008806b087a0a6403982931ac60cbc4409431120251ea039c06700d610f41678011219249cc14b829880db0b3c008843d00da020485380728153244c051c00325350206bbd80a3103501b6029843d059e0044196806d03ea07b4bbd8d19197a18b408f4079950e049c547406d859e10f419687db0342080435e80e480d3000ca1882d880a710f4167806d065a01a47118fb50526014ca04820080a7000c03682cf087a0cb40348e231f6a0a4c71f810117be0c9c197805303ea0d7c839836b3232346434f94af01be0bac00285690ace16bc25197b1176901a6167843d00da0cb4034819d05260e8cbbd4069859e10f40368327065a01e413d876d0a8201a46f681f5010202a4633406980060b3c21e83b71a32035c03c873d0772014c00487db00d252bc4214069859e01e421e80e700da0c9c196916308d64be406580692fd9039e34287da81af000c03c827b0eda1504be282cf087a01b4193805328360bdc2c9407980da035c03c8081859e10f419686b903fa037a03cc00300da0b3c21e80d720e60edc19680111a321c4403c820100d60a6c9398081260d035e00182cf087a0edc09c83b900da0c9c197832d00a6035c9b681f506be0dacc8c8d192832100c06f94af000a15a42b385af02ba5ec40018bb52cb1035e167843d076e04e4036832d002201a406b8d1900f2047c8d392730112359c98340d7859e10f403683271bda1994054869880d310f4167801100d201ac03c82010f361994c22930681970b3c21e83b7065a004406b8079019601ac79d820081af0b3c68c83211631032e167843d065a469c30d930681530bd4351406d887a0b3c008806d04fe0eba036c2cf002210f403680a3052e432414980cb076237446b19307048a18d430d80a92612470c5d040a98152000c033922105c20e3a065c06d0022035a051d77b04b2) (ReplayFast.packedGroup 6 0x2941d880f3316e0e22052c15b01e6281c44a800d141e0e1450b874f086a0cbc1c48eeb014a47148f44435801a283c0ad80f3077f0e2c50343b181e6281c00683b102b60e2c50743b182b6003407983a10762226417143b181e6056c1c4808d0741036e36e97b6801b28440798a0702b622542788219001a0e8455e400d89e208640ad80f3140e2254508800d077d035e2d399f31f0212242dd9248801b035c50284f10432056c0798a07112a284406d800d1579035e2788a17065603cc503815b294617a450984350762035a21ac0f309e2285ca5185e91426056c1958a071872280cbf58a110132180430d86351416355c21a45e9942e08640ad8a07112a38e2278c899327a4b04240cb9702863fe221acf8314110efe1c48abc876303cc0ad8389122202921d4c6970d3a1c1c4a840f381e611a428083a881e703cc49f83be875303cc21a861b14160ec419583a927d2056a21ac0f306560ea40ad8ba908d210d450583b127d110d607999211752285c90d88a108d2441c1958099142620e40ad8c8b0f6217642b698ba81e710d4450815b0bd203cc27888d7096e06142409613302e00122f4c15b0656118421bc6ef0d6510d60ad8435086e48042f488d701e60cac23086ef0f361fb450445e9a40210d4c9285e9141206140ad86ef1c9e13c627880f302b612dcc92838711ae22841ce82b130b113c650580f309e2056c25b992511ae0ea490083930bd315e490140f38bd20ea40ad80f328f517a61d4815b0bd24bac234947a8bd348042f485ef141117a60ad84d30bd216dc4e781851c9d17a61d4881702b503ce04c8a0b0afe280c1d4846921c614045098a11107203cc8ef91e089e311a48718a130a02441c508893f1efe5c1c507846114160ea40ad80f511ae0e1c27892010cf62b3468a848f141212a401a857909ed13c61c3815b11ae06141978469114217a40c144b7870e228421a82af07390efe23088a10752056c21990db14160ec49f4881708d20cbc23e84f100e6420469a829b2eb10ec6450815b0b6a273c0c2820f07574dbc03943a9843224fc1c2439d865e389c46b4339b0b60344a2f42159556065419c81a081c319c40fd91da8023281c1a789d5075229341c48011148a0eac07084a909622afc52340e1802229141d48a4d0dae281c1a789d51dd60e24070806b073a291c10a83a315fe293c65d8a54873b0ea45268011148a1b5c0148bea81c31b5c4ea802907622fac5234011940e0d3c4ea8eeb07120ea419783ab01c200441ce8a470763008c0ee439d806a1b1400283bf09460ec41ce8a54876303d452686d7149664949cb83b0877f165c2bc84f709fa159c25b8eb30e0e0ec6525839d14aa4c1c23e8a312a8a294a1ceca4d17ce292a070c389140e0d3c4ea832f1dd600d436283ab075212a41ce84f71cf615e400283b101c20efa1cec3a9149a128c525848f140e0d3c4ea8eeb006a12a474c8389157e291c1d5802901ea189c2cc8d8d0e7a1d3c1ce85f52582216c52a92af1ec24a545184627875232d452643bf877e2952271c4e30f3d11ae1ae846a8c47199cc68436786ce4b02134c42704d1023e37d808e804f2284013430186360c02000c741000113163cd84c483670c5c0d9408d887a02322ddc04b2fbd002e2dd800a8bab16ecd0e411f8b76047a290c5bb0a4114762dd851c824316ec09040198baa00622e6c5cd003117462e880188237046c00c45158a2a00622f8c5f1003117262e48018821b043400c41138226006208cc1190031143e28780188c2f189c00c46158c2e0062309c6130031184630880188bcf179c00c45e58bca00622f1c5e3003117862f080188a33146400c460f8c46006228dc51b0031144e28980188bff224c41f800915a502063f283cd107e02022fcc66f001e131c87744e38ce2265a235c2c733d90a963d582a4856b162415a436789c6011a020c46b008109a61b38268878b0874a4f408b8596436202fc05f0115023e402808e86db0f141b64027858e009a2f6c04d343517ae1b38ef28bd317e4c1145df859637da2ebd5c7031d172e9d7818e8b8f0b34a5e45bfad2e04e22d9cae708b10c7e1658ea686030c7c1804001911e00022d6c691031d131603584c48b1b4d4c11e4465814e1c5a037d49700dd05ae0b58464836754d4cf44017802e06ca2c2c04f26c110be011946085ab10bc8f940b785aa02da2b4d6670fd1159633987c48abf1994cee455b8e023ad22acc7010d15154e3378f6a8a871fd48c3453f859e3b5a298c8a12b0514963328cf68a2f0d7cc3844f5a25267aa278c89932c513ae3808ebe89cf0dc4c4244e58df6625a265c66d224912be336985689435a3c14c439b86d60e6a04fc377013d01c612a8070893734ec09c44979af60502242c75d122d120630e91c688fb22645bc44718cd6552a237c671330103a6074819486d30da4166446d8cca5a22234d8ef02b511866f3815a88bb55bc0b944579226063a22ad4fb09a9113eb6584d488934d7c0a04447ad6e0662222d6c9033110feafd81748857536c09c4417a8d6116220ad5a50281100eab3845887df4b840cc43c995520652195cab102b5030606081a0861b125c73d40e187123bac503834f13aa07c401a832f237e244498c86391d2e029a008c3891dd6281c1a789d507620e8c52381f1075203d419780e1061a)) (q (ReplayFast.packedGroup 6 0x27211ac8a71ba6193a04dc23508f61c1c453976680ef0cbc1c380350712061407f8c6102ce34ac0618a270b1a01dc5ab84fb09ee162420b87070c32008cbb38bd1055e229c9b9809a80ef0e1c1c4832f0af615e40028077055e105c5e8809b846a08b43838d992ece229c04d4589806a67c42c484f68b1b0e1c01a832f0712061463081671a56030c51384b9097a169494b800517a201dc157966f082e08d40dd84e92ece229c326446982260062227c6db0dae068217dc5e11f050576044815d02de1f8401b8b710b1a0a64b57416f85b60d34060415da6a60a4c5b8829908d23e0a044cb711f0605bc227815d153a4d4c17d81ff011205bc10c844f08d208f40ae8a71151e27942da8c1282bb4d4c17d81ff011205bc22784690bb2002492487a102b911a60cc845902e6333c30185e088ab4fa41958c1515b6277a0b7c707094605bc55987d91236164c93a97c4889f4d4c04482fb047a0864052844f08aa11a4334935301120bec11e8497176919a6234845526a6022410c8abc88d34d4c17d80a50432026400481ff033205040b9865b0afe11a40298cf9032911a69a9808904e511569a982fb0112029410c823d089e11540a8833508d2014c1394455814a0d3cab089e100a61d0466684548ca305cc1a789d8847b1c1c9a98035047911a638384a3032a24d4ab0444f831e1c4c547408980120bec38382ef11020a641668449088a02647c1865b24663f1c2ec92490fb219a448d82b102ba022410c84690e7a09bc13d9a43076a113c69e8a7120aa28b217dc2fb0e0e48cc7e382ef0cd2543c2d486010d521c5c07a8651170635d238bc2ef1f8e1c1c91986692a1e2e0c22c465185f61c1c91986511f8e0bbc33495250952543c2d486010d523cfc5c18a908e272794388c34f15791aa6004885f29c20a4c14c88628c4f1cf435486270a16063c2fa92c108b21c443898b711ff246949f58f81085e549403584cc8e2705043bb819902e62dc4bbf81748e234b042fa885b0e225684387821a8e234d4c33286a10e2206840ed86fb30261a5a388c85b0412086e332821b1ade4fac7a3830a8e1f54d4c148f208e1b0184bbe847104864c8a34bc66515761beca2886968e17651c0cd4709aa2a5ef419347038b9a19ac42886fc8dff10441b146fd8236174237bce1102e51b8633784c709191b7e2f185e700a11b760fa90de8dab05d432d897c8d9f047c04446c9823218542e846c58c26191a360c5e517f51af619a8150891312247de46b3ab9e169a354c6a903321cf4285818f2582116415b82e906ea4262354c6270e7a142c0c786a38bea4c749ea469f9b5a05ca0e5c2ff0606071c0e5432188c60c82348c6650df619aca9a81f515761a5c3cd8483168a2bfc053802b06591a3629a85208d1707d48a84685856e0ba46bb466b8cd636fa341c669093a1a5a331cf450329198675c81728cb3199437d8e488b0f2e940b943fd8b0e0ff2325c2bb09aa014c0ca463b9eb2135231cd35b028118d66b78683072d18ce27f85cc8c2f019c080806e8c1f185c307800486970d2c0a846318b9a542400c462d9bd2369ca4385d08c5319c433780a089bf056c0ca838905763b8a240c67129a903ce16783e5328101e639e80a500f21ebca03861b122101e624080a530b6137c03c81dd09be501cc908369023a1d3c09c8a4b01e6277226fc73d0f5d01e6c2d8481014a0b1ca0382ab151e01e4993843314a6063c49c899913c901e6c2d8aff000a21fc06880788903120431484df15fd118e57f879b0926118a314c5e90901189e0cc873f027117a644c8250890312042f48665280d0c862498f3b10fe487c19080048bd335ac052450b8e820662240c5d3014903ce1aa91ae814b13c4079815b13d21bc427585e90a160034052866f113211f46db84808a1713c44f480f302b63bac27580a5001a281c3ce879b324a142c313889910f610144d9930d141618a44c38a0e8c53482cc9e462793d2056c37885e984323f52285c15b0976131c5048a0b0b6230ca278c00d01e6281c0ad84f10f3a1e6c002850b0d8217a41c4835526ce273a2f4c15b014a003428584bb1412131c50585b10dde13ac40c450b8a160034052866f01e6281c0ad86c703ea0e241c58a0f0bd208642fa8c111a2117a6079800d014a19bc28586c703ea0e240ad8a070716283c275843728f5142e00684f10f3a1e6c00284eb01e6281c0ad86cd0e021ae4504850b26ce24344e7450b801a1bec27580f303c913c6275800d014a19bc079815b09e21b2c36181b303ea1b341c2850a89e313ac00680a502b612ec2638a09141613c444c8219113913c60ad80a5001a12ec50484c7141613ac27886fb070a2272278c00d1b6e02943378be1090113ae0798a07112a056a240d7470fb50ec67439592814b056c0798a07112a0ec450780a509022824377821928f613ac9f44481a6a60032052c0f3001a0ec450780a50df622643328cfb327a373c2408c2e814b03cc50389e902b63bac1d88a0f112a02942698c2904324b0402385f51132633a052c15b13d203cc775800d140e225450480a518510ec60ad80f3140e22541d88ab909d700340798a0702b60cbc1c48eeb06aa029c6fd89cf09d60e6c90444358c36568458c984f00090ec60ad80f3140e225464740a5a6a60e12006c00d141e056c0798a070716) (ReplayFast.packedGroup 6 0xe1c197833709e203e40a4920d061b030c01a8185272634acb4a8169061a44a4b4696e8861b1c043248647008215ecb468770829301dc1c383890292061411ac8a70b121dac29e82348293438c1c4409d82261e340a4809d042f146c00c40f981f20e1c1c48185114e1624086cdd3114e08d42f6853d00a103e61978389070e01dc07a801d066e13c450c8a170012061407c810d1112451c4328d830c02101450286470a7a1dc495a968c821b44a4b7497d9080a5a3207cc389003a0cdc1c3807708c213c450c843f142e4834444877331d21174ad0858d2b4213c450c83850e7a364c2ec90ab000a07cc2a98e4d0b15026e01a8e531cda0b9ca8784bb061901de1c3809b00ee022421f407789a60e1c00e810d066e026c1c688d700ee0e24197818501f21d943b1857d046903e60c284f11432285cbc2800114221bec3329323056209eca1697cf08e607bc24e8bd102ce028407c409b821a235c04d9032821b0fcc27a829900120adc20b801d02b60cd40a88077070e0e241978185021a0014157864f08e6101410b464f89ea0fcc14c8219082e1cf4bfe818e842f21943b9877d062e0502086c3f3031e13d414c8219082e1cf4bfe8389070e007403b815b066a054427a8417056e0fcc14c818f0cd20614197968d021a40cc028838d2f8a14f472a8cce821b0e24197801d02b60cd40a88185070e01dc27a8417056e0fcc0048299031e19a423980672f0a0434011864f262a1b92086c173021a360c70884d50bce1b22086c77d02821bec3b981730cce043420d886109aa5da40698e95257612eca2882170d3504364338ba50c02179c08685d08cd31cf422f85fb999a13521f9c01d02b60cd40a88077070e0e241978b970ec60fcc33488a70bf658e415780050ede059c9c9857c8cd30e243b18387065e060a327c0c71cd913d61c4807705ea00740ad833502a20e1c19784f48c9b1e7418b44f5830a228423d84f5055e0014c928b4a8b1b14f42be4077803a0e1c1c48077014a0cdc19a81510c3e2284c2c8589856209ecb1c455797e6050203bc417003a0e1c1c4807711ae0cdc444893f142e086404d9033071a0224000843f14220e76ad0889d1415026e025957680ef0adc20b801d070e0e24197815b066a05440c2809b172e40cc14c818f071a1ddc8f1807700a25f142bb99f080ef0adc02782b100ee396204dc04b003a056c19a820702a101de202841b08e64ad426a40558a321cca00ec09b032a0e2400e888f127e28b200ec19511ae0e240c28055087e1bbc50187e1003a28bc5f58e4f08b900761ce8055087e0654377801d145a2cf43b9877d00ee289a25bc05102261742177c6fb2e4a4aec0f7859e80ef026c02a819514061f8446b838727d20c5c177401d832a0e241ce809b01ea007403b439d81360e2449f8195145a223c004840500aa10fc3778a030fc20e7425b93e889fb1b7c274c51909a3184c2e644b7832a235c1c48185013601541c3832f0792393c1038417009e5a3495a827b0cb231ea1cec19511ae0e240c28a2d111e101402a843f0dde026c50187e1070e0cbc3008beb08ba393c20b8207009e5a3495a827b04da286c32c8a2700020e347c4810f8c8e15f42ab810f0e6d081eabb932283d70f6c1ee93228137015421f819514061f8446b838707120cbc04d81eb082e0614103840508ee11cc45382af2f963594177c3c904e3008c9594207832a235c1c4818503d6105c444809b00aa10fc21586e914061f841c38271114e58e415882af1ba6081c9f44271832a07ac20b888900122fd43008195085628b43a781eb2f96105c444809b11ae03d4501838921320e34138860d08ba33346b08a1b0b4e16a494b84c908be3862138c19503d6105c44480091406015421f842b145a3e2c492838704120e24229888901ea21943c28bb7118a239c4ca874f0dd21f8408887bb0ae222f41ea884283d707ac516809b008d07ae0ca809b0856235c5018389065e20fc0c288a108ee10b40f583c31435098628985cc81370ee40ca842b14061f8404d838916f665cc0ca88d70712162c0c288a726e503f607e94b50c91081e1e480230c9107ae0ca8a030fc2026e0048a2d111e382a03bd099071901560ca88d7070e00d40ca8389065e061404d80ff00ee15ec0c18055145e22841ce84770562050c95a840080ab217c02a8195070e0e241978077013615ec0c18035030a03fc63081eb040e5f2c383830d046606eca874207806a31840c280ff0e0268ec36341eb870e00d41978389030a065404d857b01fe13a4138826080ab0e1c1c4832f032a01dc04d857b030615e401a8c61030a07ac00280c700aa13dc268820680ab0e1c01a838918c2065404d8579065e061403b857b030607ac00282ef0e0207bc27c849500a90bbe1c38035071231840ca809b065e061403b857b03060bbc0f5c03500ce07cc0f58d2b2f96162494b409b91ae01dc1c38035071231840c2832f096e105c04d84fd00ce0abc0f981eb1a5611ec5139297114e5d9c2c4c4b9061913f601a8c61030a13f40b480231a5513f601a818501fe162432688a709ee0bbe10382ef2f9513de0c28035018607bc25d80551a55026e01a8c610136289c380988b09f65bd445144b791ae0e2425b99252405026e01a818501fe026c15882352ece1c1c5a784fb046613f402881bb0906))) (q (q (ReplayFast.packedGroup 6 0x2fc0c7838905ea187c08380771e0e189c04c85d9071d041e1c480bf031e055c069401d81a602fc0c7838902ae02fc069801d071205d41c68103885a140477a8661028103e62168ef4803b034c05f8389003a44ec139401d817e03e409c818f02b613540698099001205d400e819d008a0bac0a086d90306189c3a987550e82199c08181070ee61cd411c9082820f13541e182bb03c6420c604824105060c2420c88d11f962652081c6d9020a040c08388bd117e13cc0f188b50cba12b43534183817e0cec0c740f9817e063c0ad954509a9034e05f818f043200740ad804500ee0e1c1c48417053203e43b987770efa050411081830856034cad0810d0543417c08740d382ea063c3a78173066a034c2fd42218666060e0e88659249103e614c82b7082e02fc004815b008a01dc00e8387071203e411086cd0666060c432818f0012106c210842309aa2f2c15041d18b1e19640e842a18bb206140ce83130e06177445e89950b16151c6388646844303e414c80bf031e00240ad82a11fc60adc20b85d900ee0e240c280bf031e0024022801d070e0cbc11088631b06180426a82df0ada191a16fc60106260674104845305de0b7a189c5d90bb63e048ae86fc85df17743d8823f0c4d0b7e45987b885430a6415b8417017e063c10c801d02b610ac3a787b1031e1d3c0048175033a15c40c1884307aa22f41108863136a21920c1c18f00123f8a07cc299017e063c10c8009030603e4699842a81f3105c15b82990012218c05f8417053215b40ad8219031e321426a80770712061402283870c02191c07c8271249103e605f818f043203e20c1c0bf003a056c10c818f082e0a6403b8389056e00240ba8045070e0cbc0c186cd0db20ccc07c8141031e321426a8009047e0aa41508862855306ec0f7838285431804301817330aa167a0c1cc8509aa082422988410c4e1d3c09c823f0442218c3048607030509c615883db049a5b0211fc667030a071422f823f07b65a3211fc1850dbe07a428992b5013a01420f4d507000a18542e641c58a3216ec27e418390821d5402c88eb05521ee207ccb050719034e82f866d08961ccc28c851b0a26117c00292b501a5031e3c2868880ab19b43c98054817f02fc21f801d066e031c50280b9142e08640c180f907720e1c278807707120cbc0c281c508e60abc0f4827108b907a61c3801d066e13c405c8219142e02fc21f8a19110622720e2ca1911060e7422f40bf803a0cdc0638a05070e060c07c83b900ee0e2419780350e02030c0c2939301360714695938b076625ac11981ef09ee02fc24a84f8838b00d406196951a55026e0c2809a818f00741c3833709e2286420d80b9142e220c0c180f90772011403b8389167a33843b98f7b0c02071406195a105de169c2d4810f098e031c94b82af2c764b0c9248fdb0e6d071603b801d066e0e240c282c1070e13c450c841b0172285c4418219030603d41978a0b113a10fc01a93931a5602cc0b4831303aa228a0d5c8a72c7221741588dd28307007419b838709e2060c05c920c830701dc0c1957916ca060e1c3801d066e13c450c88891efa03e41dc804507120ac40e2827d03060e3412691f883070e1c00e833709e2286450880010172285a07ecd2b02d2059c70d805118be0104b4640f981fa10ac1c280f9003a0cdc1c384f114320e247bd888921c600247058a16821f008cae840fd81f20e1c00e833709e2286407e86fb1ef903f607c801d066e0e1c2788a19008a01dc341866b01423df432c932081f3007419b804500ee0e1c1c480f90d9a203c40584610d0619ac35180a1142e03f42c740f9817208641c3801d066e13c450c8a17110601dc1c4832f030a03f407c843f006a4e4c7c1842b241a1d3c06187b11a5615b415040f9870e007407a83370172086450b84f11432220c07e800909a62f2c07c40fd89e2484c50c40f980ee0e240c280450c8e15b43d8874f243610ac1038f810b1e013c050824b021d02e602280770712061445385f50b164dcc9ea4045808a01de00e88d70d7a056a022c045047e105c03b80fd01f2056c215838707120cbc05c417f8356001205cc18502fe02e40c7828d2b42060c117877083574b0c2574183856209ec239845f021b424c26a40b98ec20432022c23f082e01dc07e80f9003a056c2158385070e0e240b982df008a22042c48185021901161c480f9047e105c00e8077070a10ac0ad80fd056e05cc16f804503062ec46f080b88307011411040b9871203e411f8417070e007403b83850856056c07e82b702e60b7c02283330576067439e832f132a02e43eb85810b0622c40d5867c8173082446488dd132a05cc0ce836f135a07a43af80b90306101418942df866605d40ce873d00120a640c783351f16364c42182df0cfe12446604335831e00240ce830d0bb617747c5884311760b7c33f83350cfa02e432b4335917a0cd43c287831b3a265219ace3109b2432a186c18f0012210211fc07701f20e2411f818f02ae1d9a11fc047046b08bc5bd40fd865e0e241c38077046a00d40c288a10b1205fc08b90e32dd203f211ac38701f201dc1c4832f02fe438c186828c82ff061411a876682931ddc1b7867b0f66333c6c1867d0e921c6c8a49133035608fa022c833106e20d40cc84d515ca01140bf85f1013903e603b801d0712) (ReplayFast.packedGroup 6 0x20643ef89dd0b6e296a05ec58b1ff202bc48d8f8126462e5cada84a5328a072411182fd1c12087cbcf870d0a0900a602e807b0052252c52591991489017605e808700b90c4e056989a810f0b1c0438ff885ef5df4b3e405d8bea458405e819b06260fd41fb8d27033602f4189819900720cd409c83e5204e0b1c0cd8ff925560bdc463822f0f5e1164116805d03410cd681383e50ec612941f8893d0b250c4e1898139008e11643bb833486b34d740d04337808e0b1c1af838d16da06e417f81ab2a16185c08f8336866b011c22c862703323fe4057858b091e209c29581a1071a0e245b64313808e11643bb86272e522dc40d08301990e05d205ec0bd0bea3fe4057967d204e0a3e75088c681d7339c3c880ea83173a6c99d8302817b02f414784590bea4b04023889930de23c4813403196a636f401840bd8c5e650c22c828f0782062c05e428f833206540cd82cb04b7104c84c4233858e06e4116412193ae0d545224093809a0b1c12d85930932033c6268093294e0482079c2c71bf64bd46de8701060101ee84b828f0bea3244079804d009e0cbc189807b08b6349c01c828f058e4314991803902760e1c11981f122110a3e2fa80f3009a01ec18982c7065e089417e967d03520fbc22d81c7051e0d544cf89dc851f267c52540f380f60c4c163832f204e089417f82fd015e01440e1845a80f70c4c163832f033601ec079815106a206841c6839d065e0c4c0cd807b01e605441a881a1071a0e0c163804d1a4e0cd4147946f06b21f6c23e8dbd070e0a44884435986ea01ea19ac04706e90a3e2fa8961118d03ce2fa99d5044a258405ec8c7204d01ee189819b07060b1c197828f01660e3ccea822504ee02f403d8328817b0e3c0568313044a675413b8dd307ee409c07980dd03360e0c14780b3058e0c1c16d820903720d642c988ef0932230c03f8093017a052c090809906690e3e0cd8313058e0cbc0a8835103420e341c7839da04e014405782fe871f0c4c0cd815106a206841c68dd307060a3c05982c7065e312c4634387807204ec11b438387fa05441a881a12d72071cb94891b015e3b2c813428f83360c4c147838303420d440a899d5015a089413b90271ba6626a1c1c32f06260a3c1c68dd3058e0e0c0578d268707627417f428f86260b1c147838303424394189828f070606841c68dd3058e0cbc01c838f06420e1c09d80af2e760c8a1c7c3130706068404c817502e60d8c2bf838f218e076a1c7c32f062600e416387db26324cac09d86b108f90b460f682d08707066c189835102a26754056822504ee4af2147c13903360c4c163832f070605cc14787db071e068429299e306a203240a8438f8bca0c4c163832f245200e41c783e5204e0e742c9825b1fb2126406785cd065207c4307439d858e4aac318822d0a1e01821c7c313058e1f6c19782ff0356121c2c5428f862605d40cd82c7065e0e1c05780ad02a200e41a881a1071a374c14783e51f763a4417e967d03563fdc30b811e871b0fd4b55428f83360c4c1c380ad02a20d440d080af058e0cbc14782fd2d560e260dc8323918e0142147c19b06260e1c056815106a2068422c82c7065e409c955828f045a01841918bd3065205040ea86d319623a6c0cc43238342116416380d106460c9498481d503b600143698cb10aca0662191c323298a1132116c1ed045a2bea147c2c70932231c62681ed045b0ca41168167051e11321c3c2c7065e51bc17f82771ba6163a1c1c45903360c4c2cb87f3066a180c865836301e618ea19ac4590272066c19785e5066a02bc056815106a2068419b863109fe45240cc967d0a26409a19bc0af0bca0f94b2086c110b206ac028853709324d642e643358bca163a189d0970195085610a8aad03350b763f080f50fae19f416e947a861307ec16843058b1e3e8c00c85d10a664d6217ac76b05bd0bbe5678edf0f3a490216fc0511ba6163c0a1885a850760a4a614239892a22e2110c5190b99078e057846d0df63554252849d00a201840f7852c83576514965806083071f6433a86731c5505feb8f8631060905a60e388d50a05059600c85cd02ca35c207ec3d900aa417c22f8005023234ba05fc41b188d01de28d86730e6501063388aec803b02fc0208459003a01dc1c38389065e06144508c5f33a20abcb4940b9903a0222020c0bf0172007403b838707120cbc42f8041051a030e3a280c30e0200d40c280fd27250106020838701120072020c18302d217640208601017e02e442f8077070e00741c4828d018605cc3019393271617420b4c0bf0172063c4428219030641242154041817e02e40c788850596002400e8077070e01040618556808302fc05c885f00ee0e1c00e803507120cbc0c293931a56059c0b4817f0bb22d2c323857b03060a3438080412d1a1d140284183803a20741c3417f803a01dc1c3832f071202fc05c818f110a0b2c004817f0e9e04e404d855682ff02fc05c818f110a08646c9414781860472022cd8309a900760228077070e0e2400e8185114e06accb99462820f0154289923f003217340b2817e82073d1426a40d3849a536422f85c92765007605f81750712034c083838d020601dc1c480bf003a061444080d3070e0cbc26a818308ee11ec9c482b1055e01444279925028e51dc30f855d2405060e069801d1102)) (q (ReplayFast.packedGroup 6 0x53847088651037907e63328d88816333ec2fa80870782216c0588113172d006611885f500523fe42c580ab091e00640fc8ae52cfa373c1fc826d051d07e6199838503f20c6ea3d8beb23b900662fa82310b163f647fc800b00520bb400c82fd066e34241cf831a866f5cd4a7081491c22291c9fe8a6885fb18a46c440198bea08c42c5800b059e3f647fc833700321854309800508720bdc9578499014207dcab442f790b62eec29f4231866600a41c294a4844f282c3288c40843f0b142fa8087046259f20f2c34900210526b788a0a828f0b3c0a3804f0a82164c7d18d252135051e167805104de0ed406ccfa30b1d02f61b188148017002c2fa83670b1d017608e947a801702f402e82b70bea00a406c858f0d56162c7c180ab092a0e1405082f703ca16cc113800b043e084c0ca814702910bde2fa858f0b16125405080ab0d56014419a8ae50cea092c39c873510d614743088acf0ba255349f6400b80ba17d406c858f017a162c24a80a101561aac113821f00160bf2113c05105ae4abc124806f075e184448a851f0b99036605e805d005203640cd819508b2056c1139353047a0504bdf81a0844f089c06c81390052056c0cd80bd00ba17d47fc8335012a13541dd84de844f036422c82e9056e089a06cc0bd01b22dc42d940d9817a0174014801d0bea2dc406c82f7066a17d40148ff91782162c0558051092a59f413b80a11b6a3104366811d0c560cc219ac2c51782342495842f7817a2dc4014801d077e283a06cc2b70bea036416fc07d043d03660148385017a00742fa8ff917824abc06c8814817b00a405e819b00ba0ba422c801d056e0654113833509aa0bdc01485f50782373c3ac86671f0220dc16f42f782b613541dd82bb070a4022113d099033102f602e85f5005202f42c7858b0156089cb3e8ae5066a373c1fc826d051e3e04333873910d614742be86110c8e590c2e8428f9fb2337c39c42278052007417b805d0bea089c7578029017a162c2c782b7051e1294821831f29c61804ad0857d300216a2113c5f500ba00a400e8305044d02f6014801d017a0bde50c893b14c902f62fa805d017a0bdc182883b005217d41e08dcf0eb2199c7c082df9ff20b7c050824b0e6a1dcc2ef43379fb6173219ac5f51f5a0f2a18dd143014102f602e82b7005217d417b80bd1432299453987e1113902f618280bd043d0c162c586af094a1a3c95842f780520a3e00e8227870a03a6199947a80bb089c15b80290bea03a40cd819505d2116414781731ff2017441a82f7053e135418f8f430c022b3c0a0428f82b60aec7c8815081d3089c01485f5051e3fe47c1805d1f460bf414f8eaf070a501423080e9023a32bcb3542fd80523e0c2c584950d560adc00e84ef106a0bc475782f78116473ca7142f1a55e0b5c17a901110b50a3e1138b7100520a3a14fcfa3053e050c1f38d2508a10a7eb3e878d00961142147c38504bb2cfca0286e3093500c62fa858b1ff23e8c0184227856e17d4014825d05d211641138ff900ba162c41a82f11f02129414f83c10cce1d6414782de85e3162c04a802902720bc442d83b909bd0bc61c38e4c829304e441a81990c4e0522113c029044d0a3e136873910d6147212ec5f5051e09742c580291ff200e40cb923d2f3e487492886470b56008c30c913705e21b34a7a91d5062d0bc600e94050fc24d94504429fa9c6022cad0860110110976014801d04b90a3e01483850666501212ec363037908c623481131fb24d642e841bd9766191440c41878062164a058c5d100624d62043c5f5255e0c14594901f1fa6006202ec5f51ff218447d185d08053017401485f5110248dc04390970f5e58c4c83895c810f0dd4014405d805217d44408335124d00a601490270bfa4584014825d00b901ee198855b0239017601483f707ea349c0588029204e17f419a81bd07ee0f9402e807b010e162c8d290430a72061c27786470c0208c20dec1bd0052097681385fd07ee22644ae87ae837b00a40de90270bfa0a3a10fc38d0b1d06f601483e520863abc81385fd066a017407a81bd29c616ca0dec0291ff20bc41c040b18052409c2fe833504b900a62fa82f7008e425c0148ff8806300646f485d0805302bc01483370d56014402e807b0bea2dc42c58123092a06f4277994505fa138c10f883500de0e3c8d296ab242e00140fb8243034e00c442d8275053e0c6c05885a8871f01ec02e802916e217d427780f511e63abca71406f849260bc03785d4843f17d42c586ab00a218441c6839d305e17347608c451b4d02f610f80bd148d0cde0148b710bea01ec02e8337071a03d403e84ee871b18c4316858a866f17d4057805d00f62fec2aa838f071a0cdc1988818873b0924c17806f0a7e58442ea85790d890e3603d805d0bea2fec2aa8029024602bc1c68d26871f126c3ef80d8871b003cca281bd049201bcc84806b2b7a04743c48818805317d401443898dc2131c29085610b4d0e1e241990280530bdc014423181ea08c47ac8f5b10c501f61c38388805300a4163885b00fa162a1c4ca4f21aa291a1c3c38714da45b451a4387974a4354a7643838a2a134212ec36300ba01ec1998818805300a402e807b10b61554199909706c6206210fc8350c06022a05eca6d04b62882014c02900ba01ec8b0858b091e02f4199825d163e) (q (ReplayFast.packedGroup 6 0x1b7407882f102c25202074c00b05560de40744385946a39c451042a18046169a026c00b04be19b4ce782a12f8e0a54117804d26b2162402842a1ab4219b482f82a10e6a008c118824d2eb90956c2a84cb05ae008c00285a9019a09549c7437980160c84155836b0e0202a42ba8379070a19b4d19800914d2180c018807d1a610e1600582ab0aea292c9518a8286f3002c15580a90aea0dac38080c313ba0de43369a3306510de607a8a832e1629a48f18ace86d7002c15582f886cf1b2402a903c86931b2437a4345934e291219bc41302e10cd628d873a8653002c155947b00621b3419980c386fa1d149c980350186622c062837900090c962548e9282db03340b643218016285c73b8a0e8147002c0514133826619f4297826713410c1688a87a28153002c05442fd80160cbc00e816f069e156416981f5029219c4337917708ca10144f289e72e9a2cf217cc33128f50bde00582bd0c950bd600487d683630f4c0d88fc885e301dc0538b0285db184456742e38016002452599db150d00260058008828b051438242df82a20d8c58542c582fa10c423d42b39e86135200ac83700290a8e8308d352ea90a7ea7a947a853b599c3844221acce3e7a041c8371e86150c78b82c10836020a08cc2210ba2046400242978b9a174402d94ce852b19b43e487db00af131c02b428f91ea164a11ad5f50181002e2fa800b114e421c11a8854850722246b28adb14ba212c22a409b86fa026a13acccf22921804319426d9112313a12dc8e10ab22dd45b74231ab422b3c404422d8c4e42a40cc4227ad4e2c6210fc2c706be2bc210dc5d50d9d085e19e8a2e841b06842278cd6828b1be40a241f7842a51ea0f0cabd185227e20e9c6111b120e542d441bf957a2a420dec9ed0746274a0dbc01107463baa0d6c6110b4d05ee0bd81ad0f2a008a0d6c17b165e2f120bdc66d09823ea40118ace82c71b3408e84c1184d0526336870103ea2fda0a3c19b068e0acc0ec815100fa06820a1c4c1159e11bc380861d004661542d5914f05ae51d40678297213e0eda09bd0d502e50496ba0815a81e3085c05340ef81ea0cf46e040eb84120532023c6650df654d4790829d0d1500a61ba8a4b15062a2412d8a24801700a40058881008e0b1457e80eb0bea63ec0b183f8808f011c075800b110200a42fa83670b2a128c17682e2808f002c44080ef19f600a407585f5008e63ec6e7967307f103be075800b110203bc09c81751a8a05cc078814103fe1b4c2588d15033103be09280eb001622046a2802909d6079408e899101dd049607580f1801622042fa80290bd22f3c31240ef86c62d42075c375001502c604a8ee28157199c3c8873519ce03ac80786fb21ee254448e830b014e1ad2050c6fb1661023620482a2810f0c842498463014e21fc26390cd0b5d0216052832f003a0d140ed8d6280bb146c11c404d8b4e16a42638481252d00661b58afa801700a42fa800b0032011c04698fb21ce2264c5b8dcf00a21dac0a1813f1f8e373ccec4019801617d400c8ff9234a162c0268abf127203242418005014e02840fb9569052a01745b8820726fe06fc0d3405d8016006402680c90bea162c55f8483014e469449c80051ff202840fb8329065e55a421c81dd041a00a41c2805d1ece0a4c043821280bb2ffc09386293055013600c8ff90bea162c00591a5005248740268b711f0248f40538647182e008c30c805d099a4faca92406f941216dc4e7405d8cca07f438781ad06520c942d28282809b00647fc800b234a487401485f50b160254026806f242e238424a8005010a0e1400880870262033c025805d098211bc33881d31985021e5a9805c80df00a400580191ff2469490e804d012a01bc042c19b02b604e40a884d5068e0af41dd8ee280df0ccc014838528f6004600883552cbd01367fc8fa30bea162c8d282cf00de362491e848719be191c02680231a4a04c44918439214a4b9c33b407d86d604da018c3851572126c40a40198bea002c00c88e104fe00a45b88ff90b160e1424a806f00621354109819b02b604e415e83bb00fa02ac050803506d6349c0db822c80fb056c04a8151068e3b8a018c0290016006403785f50b1612547fc8b7111c209fc03e8031015602846938085160659f4572867504964aac17c81a6810b00642fa827f00162dc4014806f05be01f620184ee806300a441d803100fa2c0c08e82270c065222018c83b1ff200a47d185f500621744581808480df17d42c58495093e3fe45b888e1255e216c04383350156028417e82f105ea0bdc037827904ea15e430985cd0c8e122407880ef09f65a2c09240878b16125424f829f1f460bc200cc029003211640cd827f001617d404380b109aa10340b98ba509aa103441b994710ce1ddc3be86010eb20f040a082210d2e086a058c19b09aa10340b985f51ff2162c7ec8ba50c61021e0b984590bea021c0fc8141060a5634058408782e611640ba8139010e3fe417e8efd0281021e0b9845904fe021cac686030282671c6678198810f17d4043821f10b637ac0a3401ba9ea4ef47ea85b10fc2282200cc019001617d40a4801b1f023fe4357858b014e028405586930d0e12940f09323034e090cab4844d02f6658200dc02906c6006c0de4149803217d4182800b003207e42fa80290162153c1b181492e6a) (ReplayFast.packedGroup 6 0x125e0c2837d2d1a081a069c3db01a6386437e4415882a212c24b44f98432078405284f7843251ec279c0b90d010a5e36484e90009074e2f08f8303a60a5a277c5e122ba68aa1d2c04b0eba0e9214bc5e1052d08fec929858813b0df40c2823f0eba40cc36f83dd013910ae2bf86030166168c27784a92a1e3a6408f95ea81e3178421584ef079613a407887732fde001220fc60d083e311a25ecc3f00a512be340947a869757d41a5815a878f07fc18643a1878e1774abf41b7803a06dc0f283a087cf00740b78b6b03c90f2625c84bd2cce55ca1a2c40721e2328a077c345079203bc1f34411897239121f7cba506f10f9e5a48a3287ab180c05f43838cca4fac3ed85b91e610bb621d90dc850f13dc0c7415380de2052010c2bd0836360c0a9828700410a5e308829682ab1d2c0aa88ba85bf1cf426f41b186ca1bb4169825b1bf605cc0d7c90f0bc1042e2ec82f080e302940ad8139031e01c42ff819a81e319cc2084071853201c206cc1730afe180c16f406980d2109c27984c32ae5025e06c83b280ff0b3c36481f103da0014bbd8383023501c622980a508b2056c09c818f00fe05cc0388627033206c43bb8ccf07e61ecc30683fd118a239c1e8811080e3029403f817308b2056c09c818f033a0aac146874f036203c414083e7034206bc7e483d500e2065400585db05d901c60c781390e9e0f9c0d081af1f920ee4336819d0556109c16787ff075e093414580712162054404b852307de01440859480812f1d3c7e483d5036222ec257867d012e195a257c74f13750f9e0c781390e9e06c40ce82ab1ce2065400585db0bba0bb645e80c79c220f9c06342818cda178436484e9095e0012078c0a5031e04e40ad810d08b101562f084e92cce015427191770dba474407841558bb60bc203fc453014a11640ad8139031e067403f8627033206c41468777199e42643d98e310c02152c0aa8281136a2b3c462817511ce1d0c08888bd035e0f547e4407f814a056c09c818f033a0aac27c81b1051a568427d845f009a06840d78fc90772386417882ed055617642ed85dd117636a432b807f30aa396c093404dab4213d412a80230e02169c35b804c89f711640ad810d031d0bb62f0861103020bb47ed44f9814a04e43a7818e89ef189c1f844af84a612bc28d894c89eb07cc3ca842904a641a2279c2cf32320b54bde400980121c62278c00917e50c36004869e85bb002416e400b80160c32144c00905110e8600583a081cf002407340538016014a277c0090b8113ae00585ac89c7002cbe34191801606421bfc00b06fd073e00481ce89bf002464544d980165762088c0090221134600590228043002401044cd8016497a265c00b1df112b60058b4c8943002cc05436980160da224ac00b2fa9124e00598e88923002cc41448980165732243c00b0bad1206005943688fb002cb2b446f8016172a234c00929c5119600498be88bb002c75e44578016115a22ac00b2f951146005920c8893002cbc243c580120f12222c00b0b8d10fe00584448873002c250442b8012242a166c00b0599108e005960a8117002404542ab80160aaa14cc00b05310a36005828c8843002ca4c441980164ed220bc00b280d09ce005827284d7002c1354413801653e2120c0090481102600493e48807002c9e2421980160862200c00b27110ffe004914687fb002489941538012054a1fcc0091fc50fde0048dc687eb00247c543f380122ec2021c00900850fc60048ad087df002c4c7431f80120c7a1f3c0091bc10f960048b3a87a7002c3b643cb8012218a1e0c00910c9068e00581a2877f002438e43bb80162a521dbc00b1459063e005818e8757002c529439f8016285a1cec00b13c90e3e0058a8e871b002c54e43878016298a1bcc00b14e10dae005840086cf002c1ff432980162a1a18ac009108d0bc6004884085c7002442142a180122122133c00b13fd04660058a40814b002c1558029014a2a1c83d8a8081d317840c081190a36144c12980e8830317842e640b1816216420b1d0b913cd029600580290556058c36880a5292103de21e944f2139029600580a50052058c155907a814b002c07b802902c61b4407a82ab014a060430d81170b4e2d34d0f4181801622843688a712f6e298c64f85b513ca06141d58c5e814b002c05288a113fe53ac0c0418d80160af415d8a41145a5fac0294181801603d41e88a952fd62ae451681df0319058e00582ab023a1124a3d40f7801600a462a40e985ae0c52072c0090eae210c133867c80d30b3c16a82a08063002c0344029801600a4018888f150d00c6005803100520a64061c00b22760b32018c029111e002c07280a50052220415580e9059a115c5a8803114c65edc2db8a7113ca06140c0403180161c042d080c3006103a60058a9501ca02941e889fe81cb002c14c802880630394538402980162ae401482ab006219b43c8836b28f62054366833302c6126c02086c30dea00d425d80f68063002c55c8029014a0aac1b5947b0666168419482e28053002c0148129153900a61b580e9005200c4051833306f228e4178836686f317841a443678152333419042f180120ccc2f0873d0f522cec1b394f304b6557a018ce77015100a607480a906d639dc051833305da03d4018832900fa00a20b0d00f21d1015602a966722ee))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc0a28a05175602442b4826903f64ad4b01849f0a1222e20a2c001065e00740a2874f07e62e9410c8c3705c6176c1b641458bc2238411086130af267c202dc00103ea39c4505805b0cca1bec2728abb17e2604c36e900f28a22824be780b30b62492486586310b25016e230805b017b124c504405b80020b4c8bb81af04b5015603f801d002a0a6400080f505fa05bc738805b030a044405e814500aa15fc3019181080a0f2c8bb86dd0ee60c94a4e41458666124c20b98bc817b00041838385212629a203fc07f053208640a2829e80ff01fc00a8299043202f40a2c00126a600a2095c6fb0cca07d45f884e515763c5486f900f21ae488430a83a681370e4c505407f80020054014809b0532086403f8a65113a29ca03fc001002a00a40c2809b02220a6410c812b028a0004014807f0bb2492416f865880ff054c332807e82a70aa4d1592490eba19620a2c0f534a6287c52b83d5146504ae0008029013617840509a2a82231bec3328e7103ea54d42728abb26923c54c098483290200142688401181d01fed15858b03a207bc0dd95b9094a0f4a00ac29900020054197801d00de05bc11a8a192172036c2658a0480df00043738b6b03ea56848d296670e1200146268afb0fb20abc263927f0b4e4a0c607863d08e9005614c8111002a0004014821902f2054a00ac11100fe00040148299043200549a9812a802b0004014821900de0004014866504321bec0a2817928f61bbcad0801518fa28cc0f5825514be1d048fd80012b42117c8558097307e00120bccacf09821874b2d4145805208649a99a53143d044614c81108257694c5324111800200a410c93532b42081c087829f055a0df437d81f3285903c60c293532b42081c0f58e8d08be043c025824500ce0ecc2ea811f28ea300206dc6e7028901fe00080290dce0a6410c806fa6a60a7a02dc34f0432194444e89d6804b67cc28d8c5a802b0aec00a4001843200041cf838f0dae01bc4408299031a026401283790afe016c0b780a500fe0edc1fb80db07760e1c333859d102e128c1d4869d0e6a21ac3cc8439324a03c42da839c81e30614b66985880ff000402d8267073e05bc0378299004a0de41c78219041e0e742da961680b700040128379071e086402d801d014a036c03f405b800200941bc806f071e1b5c1cf821906ca00d40c2839d069e43ea012c06f053200041c78117087e016c1db802526b6099a012c001071e016c00e806f053202941cf8025073a320403fc0b9070d016e000806f0532186c1cf8881086649bc43e839d069e02945c185a70ace44dc7c1805b1f8d01be000838f073e08640378711073901ce1e485a680df00041cf821900de05bc0f0406f80020e3c10c807300fe01bc1bc884b019322741c3407f800201cc1bc837d030a029400e807f114232349b782b1047d01fe1c783290dae03d410c838d09e24fa42cc8be680e700041c7821916d601be00e8abc8003223c000405b8bee04c201ac29911020da42198163191a4dbc23b82b1109e649402d4025804a186c901853b01723822000c4f9065e00740008a1102de0d3c4ef8185006a2a444509921086632340b1812b26de0ac4c92961300b70c141b54035800213e400e8a1102de0d3c4ef8b6b04320a0c00084f9003a28440b7834f13be2dac535832f01ea086408e8a8100b601bc01a889d14b900d65b58a6b030a4e4c01a830f0e8a05e4215406f884e0b3c5b5830708a617840c985e10d920e443a78a6b29c21ecc1f980f108d20ff4306842480b700045408a11212628ea000c05b001a114450c8001142613e40378a0b00e608d40c295e3001a11443338a190bc20bec2748a09029a31f472a8b0c80e7282c10c889d01722822037c05b001a28640008a1308a21b5c27c801d065e08649f4806f046a31ac0648e8d188a599c2f58f2b1f4a13b455f406f874602e4037405b8dae13e400e821902de0d3c02d807300fe04440b18a730afe06f40ee8a88837b1b5c329874f05b9058ec908052822303e40b1407f89f2007403982cf00b605bc000807f0222563460b8a6c822313e40b7805b00e601fc3be8e1108f901fe27c8069003901ce27c834f02de1b5c00e821900fe04440de807303bb279c539884b17d629920dec4f9003a01fc088816f037a01ce450843300e64204aae82af054506f65219545151104460b78b6b069e436c4f3407f80b613e41a7834d02de1b5c00e830701ea114c10c877d00fe06f49f483ff2b1a1e2c3048651146a212c20e8a57118a239c08884d703cd044613281110f7106f63be80010dae0c1c07a81bd07fe10743c586010c12169c25481e6837b06f451e407f8a52217c1a7834d003a0c1c4ee83e709f9016e27c801d00b605bc213832f0bc2077403f809083bb17840c9d1c5052d016e04c84f9069e05bc36b801d0432016c52189e7032629cc5f584fb2a8a103a0c9c61103b9016e04c84f9069a1b5c00e830701ea0864000877d00b613f427f85030c1a182c9f485990d5a1a9c59e82850325140e3be80f5079513fe0b7801d0ca229b40c2884b07fe18042f081810c8e13a4289857c89fb1df436b80f51bea124420183ff083a107c1f9859903cf1ab435381938326079a02dc16f003a18440d683c900b60602131c7550f66098c17144158a363c42141c415050513ee532823d13cd) (ReplayFast.packedGroup 6 0x1bcc908433006a49bc02c406f8002002c14980730696068404e8001001601cc1a581a1003a01a4149806e80e70a4c14c800108b200d40a0800b003a063c10c818500e605cc03f82132b1a09a41dc92b5017a142c474407f85260274039c29900160074000821916d601fa01ac0010282002c00e832f051a10ccc908199006a0d2c0d08afb00e605d409d80391d7262640b981f10107186c8d2946080e7002c00e8001051a00d41a581a1031e64840cc81390e9e0504329811d043201cc0ff8af503aa19ec4d5848f17b6029a039c61b00e500d6000818f001600741468141324206643ba88a1086604e43a7811d065e06141078d35006a38d203fd0b9042500961a581a08017002c2808024807710cc8bb4025801600040c7802503fe0bac219815724de00ec02cc8a10c3621f45c185a70ace44dc3d18fc7052243ac098403b8002063c0ad802503fe002c07c84d507860bac219861b02ae06643e5813907a202c42d381a1090655ca012c0010282002c04c815b04323d7c0b9857f004a058c0ca82bb00760fdc0cc404d87b63902012c00b000205040128f5f02e6056c0c7821909aa0f0c01d81991aa23ae404a8fc702e900ee000800b02ae063a012c001028204e408e8001001608640ad802509aa058c0ca8653013203e40b9857f0576086417a40258ca6026415e830d0c36045c2d395cf0331002e00582b7052600940fc800b052609fc15b802501b6199414c8001031e00ec285833a807756848d2800503fa599ca4089471f52029c19680cf0b4a62e411882ad264100960058293056e000422c815b031e04e43a7802109aa39c40d083310fd5008609c9093031d002e010800108b201fc0b9829900163842009d2493455002e02c800b00764d4c746800102ea008422c807f02e6180c2bf804d0cca1dcc3bb81f9004a065490c9249002668ac225878d20664e2cc7e407f800201640268021001600ec14c84590002063cad080f100fe07ac22f850b0332020c1838ccf0c0208c42d385a92642131c7609a2904920eca041d5a108be07ac000818f0432065416791a5000a07f4196810b0b1e3e0404b824f2a1d01fe61f80f1052901660268021001600ec14c800108b239c40ca805902e64d4c708877702a60362009c01302a101660008459053200ec005804d01060664667860100b239c4ad0807f046207ac2d4845f26423b043c08658810713d401180d680b31bec3b987772e4a309c020831709924ccc011845f02fa04540b6404d8042002c01d82990002116410c821309aa01340b986031c2202fc3b995350329013637d86650dce06546c18b850a850086000803b001611640108777009a066414c93530bc207e40ca8ccf0c0217442e681132dbe67c47d18593094a127495a805105ae1bf4124816f075d013614c800108b2086410984d51b0606543738bf102560614088402180760a04000802102e6002c01d829908b2086410984d50412107c7fe83f300b2230446f88d3009a020c0ca404daa6a13940fa812b26925202010c00b00760a64000845902b608642cb806d0426135437380210329002e01d82990002116403883330182002c3bb8e110796473c0b9400b8182000410c818f053201c419884590076056c19981b1032a04e484984d50e9e01340b9800b0bba176c0ce818f018e0fd445e40c18002063c14c84590076056c09c909309aa17841408275033102f62f186670eb6144c0e281e880db1844333806d009e16ec3ae851b0a32117c069406d8c221b7c13084b68077000422c81410efa0a3414c815b00da05cc01d809d0342113c05e80c10332057436a40c18002054401d845902821df414c80c102ea61a4ac6859b032a180421380e8818300040a0828d05321164ac682fa817b00040a081732b1a13ba04ec00102e600ec146845902821df414c80b902ea1b6404e81512b1a17842cd86010ba2044c7d18eb90b26066425280c100a102760a086d902e611643be809d1a26066204ed58d013900ee22c81410efa0a3414c82190426135410480b91b0605d436c84b1159a107c7fe83f3007501b6000828d02820a6422c821900de07ac06481a1089e051405e817903be01b20bcc001031e116414c828d028201bc0f58145017a066410c81952bbe07ac2c78fa30ffd02f63be8c3f017a065492483a502df1014232414580020504064844f03420a3403781eb08b21df414c82192172081c0ca81df08ca10141d2806c819301bc000828d08b205043be829902b6063c10c8069032a0aec03f81d301920664582865b1aba16f417a40c983d602f492480c18eba09c205ec58f1f023e8c16b878d076a4d44126932280ff07ac24b8405078101be000828d08b205043be82990432084c26a80b91b0606541e583c116d60d9430084050b4e3134261849d10121642012c3dd256a2be481984a51315005637d802508ba367a000c0010a02005202dda5314ad00a6450861b2b42169ccc88005168a5a0a00ac00104320a6400a839f00520cbc00e82fd02de01bc1c3889d06f100a6000802900b600541bc821900020a649a980c880b7005410c8001053200a40bc8055b4a60e1a00ac2990002086400a807f00aa286453982fd113a299202ac07f003a005414c80551416016c0008219017a4d4c1c940bd81821bc405e8a0f046a06144908001003a)) (q (ReplayFast.packedGroup 6 0x7641a381a102a20e6c009808508b200640374013801600040ad801103b2068400e800d03360d1c0a8818f09aa004ca9b806e8027002c0ad8001002207640d0801d001a066c1a38151073605cc35081db028e0b3422c827f081a3d646a98ba50c021dcc3bb816103010046005815b031e00040cd82cd07e20034005801308b20044332801500364d4c0c7873d0156142a00dc61b1ac2535200ac00d0022002c26a80010336056c1668015032a101c78c81a10df619949a9801b02e6082c05090391b8200940a8401b802200349a9800b0026116432686fb002a00045c195a1007e6154002819700720b9c06640158016004c22c8011097a0054366800d010e19949a9838303ea54d4a9b869100423c543c8827908921a54913828e802b002c00084d5059a004c22c8015003609ca010d3530cca1bec0fa803d1e29006e008800d26a6002c0c7800105c2066c166808d0026116435087150f2202aca9a873d03420a9c6cd8d91029e15343c74015810e0032009c013002219e4005885f0002066c0ad818f001a1a841668219032a0ba40b8401384320004005801510be004400c827f059a004c10940198016217c13f800d0cca1bec5f08773008e0004005870a802b217c000800b0336056c0c7800d0d420b3410c801b002a0b2c0ca82e9194602cc010800d16a60cca00ac00b0036003401a801503420064023c1f909a900d600683310dd60cca00dc85f001600040cd815b031e003435082cd0432006c165819500e2008633c83368037002c00880150342006400984d48033002c00081250335005600686650002217c0d195351e42011cc54816b2901004e0fc800c8023002c0c78001033601bc0ad400b801a000416682190026002c00e8eeb002201f41cd809a8017004c0068321086e002a009c01300020794052800d059a08649a980548027004c01083cd001a00040f280a50cca4d4c00a80190d9a1bbc8818a1f0d360aec31b4015802a00040f280a5001a4d4c0098665059a086402d881528f6006c1b180ef0d9a0284012c1d534560c44c098dcb2491005600081e5014a004c01083cd001a016400a8025006a502456282b900e50096012800103ca02940069353059a299437791ae80e7131424e8c5b0d1a1fba02cc025001a00040f280a526a6004c01080f500b2006436694f50dde193450f8a33007e101c0cb803918624caa02cca652d4228ba012c00103ca029400693530026008433c86a1059a086400c86ef066e287a00ac00103ca02940069353059a0054a7a91ae802700040f280a5001a4d4c0128665059a086400c86cd29ea2cc4a9a8abb0ace514440a97cf00260d8a005c0010015009600081e5014a0034166821926a60094a3d94f50dde3c842318a64804b00040f280a5001a4d4c00c94f52a6a3c843b995da804300040f280a5001a006437793531489006600081e50015003601282190042003400c82eb031e00040cd8141032a0aec04c805902e615fc2ff813905c2067416683f907e20a2439e850b0ea6199c45f88d900e60bd432f8d0f035206d4075869880e70094010818f0002066c00682cd010217fc108813880b30084012818f00020b84166821900b201cc01a837e80e700840068019004a0654000819b05d60d1426a405980420034012818f000201bc0cd40358c36035a00cc021001a009401a807300b20cbc00081d90342066c1a38151003210f416780f7064e037c06293de80330094010800d0002066c02c834702a200d40c784d503b206841728139047a01ccbf58667059a0fc4040873d0bb23e04d158019014e07b40dd887310e259940d38733094a092cb6f969f00a10166012814100b21b640ba844f0172047202cc05900e700840128001059a014c1394059804200940c780010336003402c84bd00df17fc09c405980420264012803502e6063c00082e103360034166821909aa02340378151057e02d4012803502e607fc0a0818f00020b840cd819d0042003404c82cd04320fe41f8808105121d4c02c88bd117612cc4ca88af096a197c353406f804a135438a80250432063c000819b028200d4010809902e6003415e82e502720b840ce82cd07f20fc404082890ea601642ec88bb096668ac4668189136e090201ac025031e00041708021059a08641bf861b170603444888faf085d009601080250019008600082cd052600d40a084590efa008401a845902821df414680010336056c14982cd1aa6135461f828680b32d6c152812d117900d600082cd04320094228832b006a06dc7758a0b01720c6a01ac02500020cac005402580020b3410c81e5004a078200cc0193455009600081e5014a0b3427b402185d20f02005c2cd043251ea000c0350a0200d4005801d00021164010817300b200941a581a109ca2fc409586dd06c664da02cc00108b200d4005801d02b6063c09c802506960684738810c804b008413f82990016007401a832f0002086406e8185004a084c134856901222eac95a81fb2c061264284866f30590096000802102e609fc14c8459006a002c00e830708a60824738835b09aa23bc1f98ffd083e2312010c03500160074000802101b61b9c012402180021164005801d006a0cbc0ad95a12cce1c24167802109a900d6005801d0002056c10c814100de0264c90819905ee196c1e3800b003a) (q (ReplayFast.packedGroup 6 0x19427385e700b5044e000802d00ba02c4233411188aa0d0c250405980025ae448d84a5045e0162087c3b706860e72086c001058e0a72085c26706ae0e72083c3ab067a0eda07fc001001a032c556802f156a651424185a70c020c7a07ac21714a903ce09e8a5481e30eac1a98266805f00bc00040ef8002178400a858b0b1e127c9f740e18fba529206ec9df0686289a054ca0106ae279a02fc9d30686286a014c05f0001003600680290152140416640bd80020dc457840a9853200a601480a906f202f41c385b1181502a605480dd0052003405e83870dde038440c408b800211b4016808a81c30004332836109d62e0cad0861b021e081c24e9297003e072412191e481bb00a4006838d017a0e1c05480dd082603841f7838d000219941c386ef01ea42641f283bb0ee635241ce95a1015a043c990875d2a91038637780e107d20de206ec001015200a405e8387001a087c13380011866201c1b040d180020b1c068825f024d033e000835f03ea2f4c1cd8553007208cc06740bd801a4d4c054c0a90053037410e80288117000410f846d1aaa2f742248541093a00e4028994503c609ec0e540298052022c3ee800d053e00045ee80bc81d75df400040e987720a82070c0012c7a06b206ec0010052022c3ee800d0abe53d40508361102d036e88b8000816b00047a88964814300041b9812e808f0004318851b267500a6045802906660282014c08b066602d43ee8029004e011a014c08b016a00a400640b581160ccc05a40d98caa04ca06bc0012a66162c08485f30711034e000802d058e018c16a80650f26013c286873721f2095ccea809481a30004336835d01c2332c5c38709019e1e4cb9240c381860a62064c0012efa004cad0837122c2162c01c923d215600140f9936280b70004ca2851b00b60fb40b2408b801a4d4c04540a1843a46ba045c0a1043a1f7417c800101160324068408b81161684006408b80020284064808b01ae08743ee80da8117032405085b301a60284064821d001a2b3c300808a81a70004050821d0fba034c06c80db81f60be206cc0a10192035e10e87dd04b9034e006866d014208743ee84c12d5e6092068c0a1043a1f7407d825c819b00041af81488193028410e87dd001a01d417c40c78e9e126a03ac00106be1c0407994bb00ea133464840c58ba60002050c00d0a02028205ec3611769028600080a105321f740069353005a0be2050c0bd01420a6400693531d0e0314063812905321f743c4826c818f000402f8381011b02342c740c580020b1c1ae8ed30fb635e4060c3eb1a4d02f614c87dd001a4d4c05e82f8817f00042608acf16a6485c74c80230c3a5df469395950a3a1e5477040bd8002003438080bd328a5df469384bb04723a5400983eb05621cbc13e40bd80021c041b8866d00ca3b4c2f9849f0af6231c009854503de5a7402040b5853246ba058c66d009e178c08340a7800249241898050811b176426f407d87720b8a01ec07500010036053803d071e02341c3807d073a003436b80b5071e13641c383790b6a02642bf80b11bb60eda058c001013215fcb6c8be8811b00f403e839d014e0de42da800d071e1b5c08c808d059a2062046c39d0b6a0e3c36b80f5011a0edc1608817055602e4bb08266811b00041c7824732420232053c03d00fa0e741c786d7001a02c41c380a7016b0b346a440b1807a01f41ce838f001a029c00083ab0c36385c5c185a72efa12e4693804f016202e47e384a3123601849878bad03ae0c74137847081630aac4cc40a7871e1b5c07a81170c360e3c2d384a9091101f601e838f0dae003405382cd00fa0de405883e9070d02c6000807d001a029c166808101f600c203ec00d00fa02ae000861b015a2e0c55a91610b4e4c8424185f3328a4a5c25390e524ea05348c8407d8002003430d803d014e0b3403e8e170002020487282ab04d5029e0508026814b00040c28373114210cc2358c8c8143038c000409d8c46000204dd1610001025e4ea82e513b90256000835f05a100f6447803c8127000445080350d7e02460278d26807b1f742578091235e1b3401e4027800202b41b98185004e03fc8728e8c8123047426e408d83aa12b4243408580024e0c0e38371061606aa040c4db000101fe403800080fb0f7c000407397ba0002023c363102d0036023800d071e11141c6400d80e61f740238375001a24c427981e0808f011c1c78299071a046403e8f43076d01f60068047071a01f414c838f00fe56341bc407f80020d7400893eb0c6901f60008047071e1b5c14c800d05f617841c391611a920e72010c14d004101c6333801a808f1f740238071152101ce14c87dd037d01c614c8abc80df129402786670eb6349c02c405b8002146c0bf4059800256d434e81c70299006600084a5093a1a4c00c4055800217843338ea109d200cc2678414808f0034498803f8d9a1a0401ec7f7000100d6000835d058e012c1f6965d2e5264b2012c0012d72246c6b5402180020b1c1ae8ed3227a1afc1cb85e31f0100760008371038e26bc057903302d1006e6b58000803365140309482802b048c00040138002070c0dc924906450046000835f234a0b1c16a8065004600142f980930b4e15dc26195c50355003614c811d0145002e16d800180020034350800b031e056c0cd8011003a) (ReplayFast.packedGroup 6 0x3c07d800b0fb619cc10493211706020676081888077065c103402781f6025c0088d890ae619cc0c1832704120812007c00d01f6009c0078457013e1bc40478266801f003c01d800c803b0fec588400f8556009c00782cd003a03c4a3d4027804e003407d81d906620204a7a4027804e1f7400782cd001a03ec0ec81f6825303ec33687910896085a04fc11d0d02027c094408f811e07f2110c0fb0fb500061c08000843f087c000407b80f6000207ec0fd0001007e00f80008317062c00041838306000210cd7290001078e31a8000835706ac00041cb83c6000203cc1cb0001002e00580788213042400040338066000210bce250001084e58780008423632c000420f918e000204fc09f0001082699d8000840f08ac00041fd95e200020d2c1a5000107ee56c800083e736f400041f1aa6600020f6c6bf0001057e0af800083d715bc00041e98b9e00020f3c6bb00010796123800083c359dc00041dd873200020edc46700010766872800083af303400041d1b2be00020e4c4850001071e4b68000838b246c00041c3844a00020e0cf93000106fe28b8000837b2e2c00041bbb35a00020dcc48b000101860308000836f675400041b5b28a00020d8cd79000106be2358000835b0eb4000402d805a00020d3c46d0001067e1b0800080cb01940004197b1ae000200bc00b002d064eb5c8000831b49d400041898b0a00020c2c31900010606bc1800082ff4474000417d80160f5a0bcd64b000105c6b20800082df3874000416dab5e00020b5d4bb000105a6761800082cb088c0004161a61200020aecbd30001056e71e800082a744fc000414f95be00020a4d1410001051e89e8000828b3b4c000413f9d42000209ec977000104ce7008000826335bc000412f9a5e0002096cd55000104965f4800082470d7400040af815e0002056c0ad000104861798000822f0b1c00041078606000207fc2ff000103ee164800081eb0f8400040e987c60002073c3d90001038e1f5800081c3072400040dd83820002060c1c3000102de0e38000816706e400040a586e2000204bc35f0001023e1bb800080eb0dcc000405f80020b2433382032f06389201dc001015a2ad410384a52b5100d600085e122c1009e00080ad33aa089413b9320803b000400682c921c9004600081b9016d003e00095af001b0004006832f0022007422d80cb01f600441668027001e0ccc2014027801a004400e8035001e04842db809713a5003e000800d00220074065845b065e00d4155800f004e0b4409185d9078900d600e8011001a0eac1aa839c804f000416385ef15fe2bec9848339064d0076000800d002203d40008bdd00020074006801101e9007600080ad21ca0074990858f0b226514c6d815e803b000408b800d0022041c74382ab015a4c842c7815f0bb203a2008c001001e00341978011003a3b442198027114211ac01a847507d64c8a013c001001e0044006801d1da210cc085832f004e1714450846b08f611d4447813f07d6352c01d8362804f00040078011001a00747688433065e2284235847b08ea04fc060401d8002003c071802680230004008800f001a017c0478bdd003a037408780890dae1f744478f5f2949017e007850105560044006811d024a0374087805f287a223c0528075001a043c6f88d4a814b3d7c0074075801e026400683430582039c4ec403b8c361882008c001001e003419782c700763b4c03280110d760162008c001058e0194027800d065e3b4c007807517d202cc01d8099002202941ce838f06f216d42bf902d1a4e1362052c0010022003c1638075001a0cbc769888f00020b1c01d811d00ca013c69380e08023003c008809880eb0294007c001001a003c03a845b01eb2ab4cea8225099a026a03ac001001a003c07a80cb065e01d407dc1c72d721aecb948423061602bc01c806112820d9a03ac001001a003c07a80cb05320aac0798e3d17a601d4c8889b30666033ca5240f381e612541aa84a081eb0004006800f022e041c5ee80ad01ea03ec872916126420cccca2859102be16fcc6d848f2342195422340f5801a003c08b80f5053203fa095c00133aa0894266858a82531b5c96a40858f2614644ab400f8002003c006832f010a3b441638ed30a4e0004007800d010a3b4408587dd006e02a414c832f06620324086830928d20184a52811980020b1c76980151a4e17cc1f593d309763a5c31f86412df10436ad0810c8193042cbeb835713090216007800d065e021474680b999720002042c0010102154474783eb014d018eb1f8d930742176c45e400f8002018c0428299001a0cbc0478125055650f4371800f294a015e0008125019249242f983eb2a7e015c233400f800200340318125021e0214047943d0e9e44e41558299065e00046c982e30bb20ee400a9691001e06aa031c001010a38f42188063058e2dbc10f8299001a0cbcad081251da6019406982d12442013c2f9950f1a4e1bfca5d83330352352c237405f80be0032042c119001a0cbc0928111017200e400081c7135e02bc991804f05620facb25806508ce02140cf8f812dde1204321968c824b2394000411980020464b9492f107da02e402c41198002003408b82c7065e3b4c032804f0be6349c09d80390a2e231a08bcb230001045600080ad00b70004016866d0162)))) (q (q (ReplayFast.packedGroup 6 0x1c414640118006050422c828d0122065400881990112027a008c003015a050422c877d05321bdc0018141051a199c05981a10122065422c877d05320a4c0468011004601d40a8833f000606840ef844f209a1ab425496150d4901d6073866700ea07ec0f081dd0a221042059c003014a0612048c003051a048c08b8145012207b2056c00305f60a3204fc1a1089e3c9a022c003008a0652046c0030566065203dd17100150166001800b00b2135203cc061000604e415587d50b2500fe00182e9056e0dd422c8079023600fa03cc00b02a6460430080f10df901be06b80df33961f6a034c00b000600340cc81390556073c06c81908057031411081f1005607cc33785e30bce046c0c4805080b30ec409c403d815a076404d9321036a1644c6d815e804f0dec17a400f9e4e0652006c0030339002e0c780038006002c22b86f1007a099a005c027001a000c005935329e9003600583310005002e01e80030666002c03d8027001a1f7400780c905de0b3412e400b8fba009c007800d0532002c0cf8133043e2cfa01ec00d016e009c0d3812d0a8205a400793530072072a005c00306660a643ee800f001600f412e80270286003201ec0030666009c366800d012e00f40b880e91a4d002e001800b066500fe07d9653025e2ee42e84027804e00fc0014027823a000a005c00d01f6065c05281451a4d000e005800d01f65024001401d81f65022001c00d0006002c00780fb004e007402987db00b2071403c40598016003407a8084804f009c1c7800d0006002c099826700b20eec02984ad0cb641341db4027801a000c00e80530fba01a40078026803b01a4001800b001e003407d8667011a007403c80af00de0144070804c803b03ec21e801c811b054c074806e80d3002c0068133000610b40f5828b037a039c04c88a10a6211e409a85d5023e01840b792492202014202cc42d01ce03ec333801d9c32085a001c059001e0074087800b0006067c14c8818803b000c00581f90019000e02c838d001e0e741c7809f07560d54001801d076d000e04f81a300b2003c1ce83ab06ea002c006808d01960374059800f001a03ec042804f01ea038408381c50006053415a84d0800703ec04280f501c2041c0e291a500d2013c90b85212b56104400140dd812e05c404240cb811a003c02c800b001a0bec0e98418811b023400540b3a5120de204fc05900160034099838d013e10840068133040602d404281810032072204fc0b30015016614c91af065e002c007800d01f603cc02c81fd1da2116c04f80bc80b346bc197800b001e003406e845b019602dc0f38193029202bc02c40dda35e037400540f380160374197800b001e003422d80b7029212942f1858a81bb0034197800f01f6039c09980ff1da207146c440bd81f602f40738123084e053c0f481d100d22eaca8a80dd0ad6543c12c84730766056408f40f18bc6143c2e640b3801a048c0a780692645023661f800c810b03ac9914069809e03840a440318cda004407d80fd052e544436f808508bd002e0058329001e0e7401883ab06aa0e2a018c0310a0200c4005800f05560a640788329001a02340eb8f4b077500c6006800b001e0e3c018816301f2043c05983788063003414c8069006103c6133810b185102ce0058329001e60d41ce40318016003c0858030804f0b34a02400b801a02cc005802711020874216825081bf00042c740c981ce03ec05281b10fb5031e04c80fb0cda04a43c8821709c63b540e084410ba902ce14c8026811f19b407d80b303de59a2013c08f0556003c0068027012a1c92013c08f0556003c013409581ce07442138b6703d5023e00582ab001e031c04a825d018e0aac007800d01f602940cb8145011d0256007800d01f6025c0ae815b012a10ec910806102d603fc0748012818f002c155800f001a031ca0280fb01ce02940d28065036203fc0308499098e123429a820e818f002c00680a981f6025c8e282ed2b420012051c0fb034a01942f1820e813f0844006408d8cda03ec0d2821680cf00b407e402b803607c40f9866f0236061a013c45b28f5002e01382cd001600ac006809901f6039c0de842d03d62d9c08380af051614c410d40278056002c007800d004e014c76891ae809b03ec0c5403b81f61f6c2c786730411009e005802b001e0aac013800d01f6039c2168e19009a07340c5402b80160a648d7800f019202a2013c45b05b10046214825303d5002e00582cd0076002c155800f001a00440299404802300ec00580270556003c006825d01f6025c008801b087a03dc339832701be00ac9ef403b8016009c0078375094212442da8d4a8017003407d80e7014a06940eb8145007606ac046800b013206f4216811f03d6019c080400b811a36ac00681d70352002c155809f110625d204fc00d014a03ec0a28197004e0aac007808f9a4e5292046c00d01f6039c05281a500763a6c0d5406981f601a2013c00b001a009c047808d059a003c006805305565012046c00d01f61f6c33982cd04120232047c0fb0fb6026407380a5034a05140de81830cee346408f4027801a03ec013837500d302940eb81450025009e155800f004e03cca3d4027801e003403481110145002e447800f0016031c201400b8e9e2a0474382ab001e0034013800b02222c44be4400b801a) (ReplayFast.packedGroup 6 0x1354010819b003246740ca4019800600140058019003600a43c88eef022e1354010819b077a003c0d0866d00fe085c0a880d51bda10140134029800a000c005800f034200840cd82a7003213540618087032a085476c40218016055c00cc00b0006135400781a100320654010919d033500860018459003206540108003000a006c0508151033e05dc012c0db02e500862f080470b1d0066005800309aa006422c819b081a0ef400781a1003601fc01381508033003c0128e8d000a048c00d80b90042043418480190169009600293530037001401280c7000a002c00184d5004a006c09c4025800a0844005800309aa04e40118005000600a422c80c3004a05cc1f9800302e611645d280030016003426a845902721d3c155806313510096001800b000a003c012812702721d3c19882ab018603442fc81bb2b42042417885d90b16123c91e867f215606a46124029800a000c01284d508b2031415b837b000a000c0078127005205cc06281950836068401a971102a100a6002800f03762c0a012c00b0006135409c8023000a000c01284d508b2030c01681950836161c002800f00522b3c5a9817f0c3a00dc47981c724a2063405f402d800a003c08b817b024605140168309006e04f408c8060805b06dc0e18277014d0096002805d036a2c0a007c0050cda003c3c880250df604b40d98041090600ca012c005001e031c00184d50016000c0028139001e006e89d8022801f0014007812d093a06d4a04400f800a0844002800309aa006c1558459001e030c0128195083601ec0cd80a5005a015c2c3402d80060014380801b08b2030c3368ba5346605ca012c005022e03340ae815b03ea025c0b3872729020094c88844d019e51440959222804b001406680d101a5006e00180050016006c22c80c30056019c15b82e932ca001400d80670056023c33685e1007e0a5c12983348037006c005800309aa04e40118005014a0454016805b007202c4057806503b601440908077056205e435c823680370aac00d800b000a003c06182f10bb20d2200dc00b0006006c0cd80110271006e002803102260012007c00b000a000c39e874f034e04e2002c0030036001401781a1011208a40018025028200140cc801b005e068404481750db2003c175861b0d6500be0018199001e18e40ca40058006003c002802f01da017c00d402f8006006c333807302a200bc0ba803b02e600340018141000a066c00784ab032900ee042804b013900be3839232804b000c002800f05d60b340a0845905d21df41e0401b8006009400d822909a6000c005800d02721d3c002819b001e0504166802503321dd408e82ab05d615240218e308037002c00181390e9e00140cd800f02820b3401281990eea37e40d0828d003603ec113802f0c362e0c9298ec103124c82012c003003603ec0a081390ca60474155800f032a001401281730076068401e81a902ca054c07a80e90be6349c04d817530d2054201ecb2d001500ee001800d004a05cc0a0800f032a00140cd803d02a200ec25581748077006c07d80eb1a4e004c07a818a804b000c146801b01f6003c01d8e9b027e2e0c9248209252e020200dc003001604e400280110335003e001802502ea050402681990cc2003c0228b83072a006a026c071001d01160058003028211643be800503360b3402284d5009a142c1068003001e011406e84d4809b30fc00740458006050422c877d0526001438540278006066c1669958804b000c0078117000a066c166814103ce068422782a7182e08b2007c00b000600141668141055604e408e874f0ca600940ba800f02e63ae40cc867d0352009c26a807d0099009e0058003000a008a007c00b0006001408e8139051a009400781a10e9e066c30d9225015613540a883bd1b360d44b818773080a21fa007c003051a003c04b8025027605d40a08139023a045c00281d9007206fc99581d5010607fc5f18172804b000c0028139051a0b3401284d500a610f4001800b02721d3c15582e305e20ee42ec8e1900290096001800b00470b940cd401185ca1352007c44302c100160018141001e00440cc8023000a009400181751ebe1982012c003032a06643ba865b01120684227904c800b000c01180110332003c0a08123086607940128175114200140a6814704020a6c43e861b0cc100164508123086606bc1628125022e0b5460f819315f600142b1950f0ace3c42012c00f0126008e00181410022066408e8025004e008c0d0402780064efc0ca4023801e2284052802301f6039c95698668047000c012800f0132008c0b9857f03fe0aac0a080110332196c01340258006003c01181ff023a00440f281d50681008e7af800e8023003c0ab800a801f000c0a0845905320a3400881750db2003c0ca8023033200940998f2703410096001819529ee1352011c003051a00440a0800f004605340e480848047000c0ca8459053204cc159400f8006003c0a084590efa0a6437b8003051a048c0088025029a051c0f140218246045c0a281b8801f000c0a0801102ea1b6422c8023033201140d0800f0006008c0cc801102ea05043308003051a004401080458006008c0cc845905320a3409984d50cc6086407180848047000c008828d00aa000c011828d00da000c0a084590efa0a6402240238006)) (q (ReplayFast.packedGroup 5 0x15fc1b782ab05ea008400780250006006c00585db0bba0054029819500020dbc199813905560b0c00880e5002e334a00ac0210016001400184d50272140401140018006003c0028021003e0cc4280819b00b203ec00a92490be603040008168802b00140f880148023000c00c8029033600446fc8138803f002c00c82ab05e217640134013804a003c00280210056186c00f806e8023003c00180050ee600a40cd80110d9a0cc4199804100b203ec3ed81f3002a03ac2f9801302d1004600780210016000c014819b0ee604e4016802f0416014c008402d8036002c00780210006009400687730052066c016802f02e61dec3bc813905560b946bf840909aa17742ed83b9079e03ec02988bb032a231430280bb0006002c00d802502e604e466981a904260d8c69f402f8016000c0108005027210d4008402d8006003c006800b004a006c01080050052066c3bd87790ee604e415582e51afe102426a85d90bba0ee41e780fb00a600540aa8671118a052c709806b097e327436590f502c900ae01085a1000900a601085010009009e007800300320dbc09c82ab09c1009604c8021801e000c00d802108b21ddc14c8685001e006c0018005004e008415b84590eee00a40508025053243546bb8ccf02e6101430080850b4e16a42638ec1035a68a2012c00f000a000c0a8802726a6022c0d0802108b2065426a80490049009e00780030036008422c877705321a14229802b0666000c00d800f001a002c0138139055600a422c8777053235fc20485dd0bb6098c0be402b80160014001801b004e13540108459005205b409c82991afe1764479813680530014015801d005100ae001801b0042065422c8299020500a6001800f0036008422c877705321a140018019001e009c26a829901460cc403440278006006c010819508b20a647a24021801e001400180190042066c014821f034211643bb829926a60c02010c00f000a009c01480bd004100a600780050006002c014819b005a056c202802108b21ddc015827f2fb100b60078003003604e422c877705320d62015c0a9000900a601080051ce20252013c00500560086010813100090086005800309aa04e401180270042000c00d8459053204da013c027001e0014001800b0032087c0d084590eee4d4c0ba86f30052366c0cd4029822e048c0a281ed009e0212013c00b000604e426a8023001e000c002800b003600641b784590eee0a64091802102e609fc077817506660fcc2f0803506121d0c84c89a911b620b403c847f0a0d008600281230219006e007800303310066007800b0006142a007c0050422000c005800f0342) (q (ReplayFast.packedGroup 2 0xb340028001003a000c00c801b09aa003c3e080070052066c00880090036002c00c83bd0ef21dec4ca8013062a0094005800d0b85004e00d801904760efa008c00b004a0ef4082840b304d003e00184d5001e00a40cd400f803246540054001801e002c15581cf0042003c001802500260054029820b02e6) (ReplayFast.packedGroup 0 0x52))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477964 : (runProg 6 (evenMask 217) (s2477964,get4 s2477964 0) p2477964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h56 h105 h106 h108 h112 h120 h122 h123 h125 h173
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have good : Claims4 f s2477964 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3058,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z4047,Z947,Z947⟩,Z1532,Z2382⟩,⟨⟨(R u1 Z370 1),Z3264,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4147,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1647 1),(R Z2565 u178 178)⟩,⟨⟨Z580,Z3696,Z580,Z580⟩,(R Z1319 u122 122),Z1860,Z2683⟩,⟨⟨(R u112 Z778 112),Z3969,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1420,(R u57 Z2078 57),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z4067,Z987,Z987⟩,Z1552,(R u112 Z2418 112)⟩,⟨⟨(R u106 Z451 106),(R u112 Z3300 112),(R u106 Z451 106),(R u106 Z451 106)⟩,Z1163,Z1731,Z2594⟩,⟨⟨(R Z630 u69 69),Z3907,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1362,(R Z1902 u69 69),Z2729⟩,⟨⟨(R u65 Z834 65),Z3987,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R Z2195 u171 171),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3179 u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4088,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1576,(R u112 Z2476 112)⟩,⟨⟨Z503,Z3376,Z503,Z503⟩,(R u57 Z1229 57),Z1780,Z2639⟩,⟨⟨(R u70 Z674 70),Z3929,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1384,(R u70 Z1950 70),(R u56 Z2755 56)⟩,⟨⟨Z880,Z4009,Z880,Z880⟩,Z1487,Z2280,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3231,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4110,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1617,(R u57 Z2505 57)⟩,⟨⟨(R Z551 u140 140),Z3517,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1290 u154 154),(R Z1825 u164 164),Z2657⟩,⟨⟨(R u71 Z723 71),Z3949,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u71 Z1999 71),Z2788⟩,⟨⟨Z911,Z4027,Z911,Z911⟩,Z1512,(R u112 (R u106 Z2356 106) 112),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3065,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4051,Z951,Z951⟩,Z1536,Z2398⟩,⟨⟨(R u65 Z399 65),(R u56 Z3269 56),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4152,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1679 65),Z2571⟩,⟨⟨(R Z602 u5 5),Z3757,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1327,Z1879,Z2693⟩,⟨⟨Z792,Z3975,Z792,Z792⟩,Z1424,(R u106 Z2161 106),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3104 u108 108) u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z993,Z4072,Z993,Z993⟩,Z1562,Z2422⟩,⟨⟨Z459,(R u112 Z3309 112),Z459,Z459⟩,Z1184,Z1746,(R Z2616 u179 179)⟩,⟨⟨(R u6 Z641 6),Z3911,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1372 u123 123),(R u6 Z1918 6),Z2736⟩,⟨⟨Z845,Z3991,Z845,Z845⟩,Z1468,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3183 u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z4093,Z1035,Z1035⟩,Z1582,(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z510,Z3385,Z510,Z510⟩,(R u121 Z1249 121),Z1789,(R Z2645 u123 123)⟩,⟨⟨Z682,Z3935,Z682,Z682⟩,Z1388,(R u7 Z1965 7),Z2760⟩,⟨⟨Z889,Z4013,Z889,Z889⟩,Z1492,Z2311,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3235 u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1625,(R u121 Z2522 121)⟩,⟨⟨Z555,Z3546,Z555,Z555⟩,(R Z1294 u154 154),Z1831,Z2661⟩,⟨⟨(R u71 Z730 71),Z3953,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,(R u71 Z2004 71),(R Z2801 u120 120)⟩,⟨⟨Z921,Z4032,Z921,Z921⟩,Z1517,(R u106 Z2360 106),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3073 u188 188),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z975 u148 148),Z4057,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1540,(R u112 Z2409 112)⟩,⟨⟨(R u65 Z411 65),Z3277,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1146 71),Z4157,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1705,Z2580⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R Z1347 u155 155),Z1884,(R Z2698 u120 120)⟩,⟨⟨(R u1 Z806 1),Z3979,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1428,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2843⟩⟩,⟨⟨⟨Z141,(R u57 Z3112 57),Z141,Z141⟩,⟨Z1000,Z4077,Z1000,Z1000⟩,Z1566,Z2434⟩,⟨⟨Z468,Z3319,Z468,Z468⟩,Z1200,Z1754,Z2621⟩,⟨⟨(R u6 Z651 6),Z3916,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1376,(R u70 Z1935 70),Z2745⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,(R Z1477 u125 125),Z2231,(R (R u56 Z2880 56) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3200,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4099,Z1043,Z1043⟩,Z1586,Z2488⟩,⟨⟨Z519,Z3422,Z519,Z519⟩,(R u121 Z1257 121),Z1798,Z2649⟩,⟨⟨(R u7 Z697 7),Z3941,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,(R u7 Z1973 7),(R u56 Z2766 56)⟩,⟨⟨Z896,Z4017,Z896,Z896⟩,Z1497,(R (R Z2325 u105 105) u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3246,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4130,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1632,(R u121 Z2529 121)⟩,⟨⟨Z565,Z3602,Z565,Z565⟩,Z1301,Z1841,(R u56 Z2665 56)⟩,⟨⟨Z745,Z3959,Z745,Z745⟩,Z1412,(R u56 Z2023 56),(R Z2805 u120 120)⟩,⟨⟨Z929,Z4036,Z929,Z929⟩,Z1522,Z2365,(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3077 u188 188),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z979,Z4062,Z979,Z979⟩,Z1546,(R u112 Z2413 112)⟩,⟨⟨Z427,(R u112 Z3293 112),Z427,Z427⟩,⟨(R u71 Z1153 71),Z4165,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u106 Z1724 106),(R Z2589 u122 122)⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,Z1351,Z1892,(R Z2721 u181 181)⟩,⟨⟨(R u65 Z826 65),Z3983,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1454 u157 157),Z2175,Z2847⟩⟩,⟨⟨⟨Z189,(R u57 Z3122 57),Z189,Z189⟩,⟨Z1004,Z4083,Z1004,Z1004⟩,Z1571,(R u112 Z2469 112)⟩,⟨⟨Z490,Z3328,Z490,Z490⟩,Z1216,Z1774,Z2627⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1380,(R u70 Z1944 70),(R Z2751 u125 125)⟩,⟨⟨Z873,Z4003,Z873,Z873⟩,Z1481,(R (R Z2249 u42 42) u48 48),(R (R u56 Z2884 56) u184 184)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4104,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1612 u160 160),(R u57 Z2497 57)⟩,⟨⟨Z525,Z3491,Z525,Z525⟩,Z1263,Z1810,(R u56 Z2653 56)⟩,⟨⟨(R u71 Z714 71),Z3945,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1399,(R u71 Z1991 71),Z2784⟩,⟨⟨Z902,Z4022,Z902,Z902⟩,Z1508,Z2329,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1637,Z2541⟩,⟨⟨(R Z576 u108 108),Z3663,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1309,(R Z1849 u108 108),Z2676⟩,⟨⟨Z771,Z3965,Z771,Z771⟩,Z1416,(R u112 Z2042 112),(R u56 Z2809 56)⟩,⟨⟨Z937,Z4042,Z937,Z937⟩,Z1528,(R u112 Z2369 112),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3059,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z948,Z4048,Z948,Z948⟩,Z1533,Z2394⟩,⟨⟨(R u1 Z379 1),Z3265,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4148,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1670 65),(R Z2567 u178 178)⟩,⟨⟨Z590,Z3727,Z590,Z590⟩,(R Z1320 u122 122),Z1866,Z2687⟩,⟨⟨(R u112 Z781 112),Z3970,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1421,(R u57 Z2080 57),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4068,Z990,Z990⟩,Z1553,Z2419⟩,⟨⟨Z453,(R u112 Z3302 112),Z453,Z453⟩,(R u56 Z1172 56),(R u106 Z1733 106),Z2607⟩,⟨⟨(R Z631 u69 69),Z3908,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1365,Z1905,Z2730⟩,⟨⟨(R u65 Z835 65),Z3988,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R Z2196 u171 171),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3180 u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z4089,Z1031,Z1031⟩,Z1578,(R u112 Z2477 112)⟩,⟨⟨Z504,Z3380,Z504,Z504⟩,(R u57 Z1231 57),Z1783,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1385,(R u70 Z1951 70),(R u56 Z2756 56)⟩,⟨⟨Z882,Z4010,Z882,Z882⟩,Z1488,Z2291,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3232 u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4111,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1619,(R u57 Z2506 57)⟩,⟨⟨(R Z552 u140 140),Z3519,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1291 u154 154),Z1826,(R u56 Z2658 56)⟩,⟨⟨(R u71 Z726 71),Z3950,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u71 Z2000 71),Z2796⟩,⟨⟨Z913,Z4029,Z913,Z913⟩,Z1513,(R u112 Z2357 112),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3067,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4053,Z952,Z952⟩,Z1537,Z2399⟩,⟨⟨(R u65 Z402 65),Z3271,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),Z4153,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1682 65),Z2573⟩,⟨⟨Z609,Z3823,Z609,Z609⟩,(R Z1344 u155 155),Z1880,(R Z2694 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3976,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1425,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3106 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z995,Z4074,Z995,Z995⟩,Z1563,Z2424⟩,⟨⟨(R u106 Z460 106),(R Z3312 u120 120),(R u106 Z460 106),(R u106 Z460 106)⟩,Z1190,Z1748,(R Z2618 u179 179)⟩,⟨⟨(R u6 Z642 6),Z3912,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1373 u123 123),(R u6 Z1920 6),Z2738⟩,⟨⟨Z854,Z3992,Z854,Z854⟩,Z1471,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u56 Z2861 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3184 u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4095,Z1037,Z1037⟩,Z1583,(R u112 Z2485 112)⟩,⟨⟨Z512,Z3386,Z512,Z512⟩,(R u121 Z1251 121),Z1794,(R Z2646 u123 123)⟩,⟨⟨Z686,Z3936,Z686,Z686⟩,Z1389,(R u7 Z1967 7),Z2761⟩,⟨⟨Z892,Z4014,Z892,Z892⟩,Z1493,Z2317,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3236 u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4126,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1626,(R u121 Z2523 121)⟩,⟨⟨Z556,Z3550,Z556,Z556⟩,(R Z1295 u154 154),Z1832,Z2662⟩,⟨⟨(R u71 Z732 71),Z3954,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,Z2005,(R Z2802 u120 120)⟩,⟨⟨Z925,Z4033,Z925,Z925⟩,Z1518,(R u106 Z2361 106),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3074 u188 188),Z35,Z35⟩,⟨(R Z976 u148 148),Z4058,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1541,(R u112 Z2410 112)⟩,⟨⟨(R Z417 u105 105),(R u56 Z3279 56),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1148 71),Z4159,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1720,Z2583⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,(R Z1348 u155 155),Z1886,(R Z2699 u120 120)⟩,⟨⟨(R u1 Z808 1),Z3980,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1450 u157 157),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2844⟩⟩,⟨⟨⟨Z161,(R u57 Z3116 57),Z161,Z161⟩,⟨Z1001,Z4078,Z1001,Z1001⟩,Z1567,(R u112 Z2463 112)⟩,⟨⟨Z474,Z3320,Z474,Z474⟩,(R Z1212 u120 120),Z1760,Z2623⟩,⟨⟨(R u6 Z653 6),Z3920,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1377,(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨Z866,Z3998,Z866,Z866⟩,(R Z1478 u125 125),Z2232,(R (R u56 Z2881 56) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3204,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4100,Z1045,Z1045⟩,Z1587,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3446,Z521,Z521⟩,(R u121 Z1258 121),Z1799,Z2650⟩,⟨⟨(R u7 Z704 7),Z3942,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1393,(R u7 Z1976 7),(R u56 Z2767 56)⟩,⟨⟨Z897,Z4018,Z897,Z897⟩,Z1499,(R Z2326 u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3247,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1634,(R u121 Z2531 121)⟩,⟨⟨Z570,Z3610,Z570,Z570⟩,Z1303,Z1844,(R u56 Z2666 56)⟩,⟨⟨Z751,Z3960,Z751,Z751⟩,Z1413,(R Z2033 u48 48),Z2806⟩,⟨⟨Z931,Z4038,Z931,Z931⟩,Z1523,(R u112 (R u106 Z2366 106) 112),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3078 u188 188),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,Z4063,Z980,Z980⟩,Z1547,(R u112 Z2414 112)⟩,⟨⟨Z433,Z3294,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4166,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1725,(R Z2591 u122 122)⟩,⟨⟨Z625,Z3904,Z625,Z625⟩,Z1354,Z1895,(R Z2722 u181 181)⟩,⟨⟨(R u65 Z828 65),Z3984,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,(R Z2191 u171 171),Z2849⟩⟩,⟨⟨⟨Z190,(R u57 Z3123 57),Z190,Z190⟩,⟨Z1013,Z4084,Z1013,Z1013⟩,Z1572,(R u112 Z2470 112)⟩,⟨⟨Z493,Z3372,Z493,Z493⟩,(R u57 Z1220 57),Z1775,Z2630⟩,⟨⟨(R u70 Z668 70),Z3926,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1381,(R u70 Z1946 70),(R Z2752 u125 125)⟩,⟨⟨Z875,Z4004,Z875,Z875⟩,Z1482,Z2276,(R (R u56 Z2885 56) u184 184)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3209 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4106,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1613 u160 160),(R u57 Z2499 57)⟩,⟨⟨Z526,Z3498,Z526,Z526⟩,Z1269,(R Z1821 u164 164),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z717 71),Z3946,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1400,(R u71 Z1993 71),Z2785⟩,⟨⟨Z903,Z4023,Z903,Z903⟩,Z1509,Z2337,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4137,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1638,(R Z2562 u178 178)⟩,⟨⟨(R Z577 u108 108),Z3668,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1312,(R Z1850 u108 108),Z2677⟩,⟨⟨(R u112 Z772 112),Z3966,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1417,(R u112 Z2048 112),(R u56 Z2810 56)⟩,⟨⟨Z939,Z4043,Z939,Z939⟩,Z1529,(R u112 Z2371 112),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3063,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,Z4049,Z949,Z949⟩,Z1534,Z2395⟩,⟨⟨(R Z391 u137 137),(R u56 Z3266 56),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u7 Z1127 7),Z4150,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1673 65),Z2568⟩,⟨⟨Z596,Z3746,Z596,Z596⟩,(R Z1321 u122 122),Z1869,Z2688⟩,⟨⟨(R u112 Z784 112),Z3973,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1422,(R u57 Z2081 57),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z991,Z4070,Z991,Z991⟩,Z1555,Z2420⟩,⟨⟨(R u106 Z454 106),Z3303,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u56 Z1178 56),(R u106 Z1736 106),Z2610⟩,⟨⟨(R Z632 u69 69),Z3909,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1370 u123 123),(R u6 Z1912 6),Z2732⟩,⟨⟨(R u65 Z837 65),Z3989,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,Z2214,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3181 u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1032,Z4090,Z1032,Z1032⟩,Z1579,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z506,Z3382,Z506,Z506⟩,(R u57 Z1232 57),Z1784,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3933,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1386,Z1952,(R u56 Z2757 56)⟩,⟨⟨Z884,Z4011,Z884,Z884⟩,Z1490,Z2304,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3233 u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4112,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1620,(R u121 Z2516 121)⟩,⟨⟨(R Z553 u140 140),Z3524,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1292 u154 154),Z1828,(R u56 Z2659 56)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,(R u71 Z2002 71),Z2797⟩,⟨⟨Z916,Z4030,Z916,Z916⟩,Z1514,(R u112 Z2358 112),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3068,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u148 148),Z4054,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1538,Z2401⟩,⟨⟨(R u65 Z405 65),(R u56 Z3273 56),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4155,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1687 u105 105),Z2577⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,(R Z1345 u155 155),Z1881,(R Z2695 u120 120)⟩,⟨⟨(R u1 Z800 1),Z3977,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1426,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3110 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4075,Z998,Z998⟩,Z1564,Z2425⟩,⟨⟨(R u106 Z463 106),Z3317,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1191,Z1749,(R Z2619 u179 179)⟩,⟨⟨(R u6 Z648 6),Z3913,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1374 u123 123),(R u6 Z1923 6),Z2739⟩,⟨⟨Z856,Z3995,Z856,Z856⟩,Z1475,(R (R Z2221 u108 108) u123 123),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3198,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4096,Z1039,Z1039⟩,Z1584,(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z513,Z3388,Z513,Z513⟩,(R u121 Z1252 121),Z1795,Z2647⟩,⟨⟨(R u7 Z691 7),Z3937,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,(R u7 Z1968 7),Z2762⟩,⟨⟨Z894,Z4015,Z894,Z894⟩,Z1494,(R (R Z2323 u105 105) u125 125),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3237 u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4127,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1628,(R u121 Z2525 121)⟩,⟨⟨Z559,Z3551,Z559,Z559⟩,Z1297,Z1835,Z2663⟩,⟨⟨Z735,Z3955,Z735,Z735⟩,Z1410,Z2011,(R Z2803 u120 120)⟩,⟨⟨Z926,Z4034,Z926,Z926⟩,Z1519,(R u106 Z2362 106),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3075 u188 188),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z977 u148 148),Z4060,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1543,(R u112 Z2411 112)⟩,⟨⟨Z421,(R u56 Z3282 56),Z421,Z421⟩,⟨(R u71 Z1150 71),Z4160,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u106 Z1721 106),Z2586⟩,⟨⟨Z618,Z3896,Z618,Z618⟩,Z1349,Z1889,Z2700⟩,⟨⟨(R u65 Z821 65),Z3981,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u157 157),(R (R (R u106 Z2169 106) u108 108) u122 122),Z2845⟩⟩,⟨⟨⟨Z187,(R u57 Z3117 57),Z187,Z187⟩,⟨Z1002,Z4080,Z1002,Z1002⟩,Z1569,(R u112 Z2464 112)⟩,⟨⟨Z481,Z3321,Z481,Z481⟩,(R Z1213 u120 120),Z1763,Z2624⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1378,(R u70 Z1940 70),(R Z2748 u125 125)⟩,⟨⟨Z868,Z4001,Z868,Z868⟩,(R Z1479 u125 125),Z2233,(R (R u56 Z2882 56) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3205 u122 122) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4101,Z1048,Z1048⟩,(R Z1609 u160 160),(R u57 Z2493 57)⟩,⟨⟨Z522,Z3472,Z522,Z522⟩,(R u121 Z1260 121),Z1800,Z2651⟩,⟨⟨(R u7 Z706 7),Z3943,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1394,(R u7 Z1978 7),(R u56 Z2768 56)⟩,⟨⟨Z898,Z4019,Z898,Z898⟩,Z1500,(R (R Z2327 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3257,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4133,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1635,(R u121 Z2532 121)⟩,⟨⟨Z574,Z3613,Z574,Z574⟩,Z1306,(R Z1846 u108 108),Z2667⟩,⟨⟨(R Z761 u48 48),Z3961,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1414,Z2038,(R u56 Z2807 56)⟩,⟨⟨Z933,Z4039,Z933,Z933⟩,Z1525,(R u112 (R u106 Z2367 106) 112),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3096,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,Z4064,Z981,Z981⟩,Z1549,(R u112 Z2415 112)⟩,⟨⟨Z448,(R u112 Z3296 112),Z448,Z448⟩,⟨(R u71 Z1156 71),Z4167,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u106 Z1727 106),(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3905,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1356,(R Z1900 u69 69),(R Z2725 u181 181)⟩,⟨⟨(R u65 Z830 65),Z3985,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,(R Z2193 u171 171),Z2850⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3124 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4085,Z1022,Z1022⟩,Z1573,(R u112 Z2471 112)⟩,⟨⟨Z495,Z3373,Z495,Z495⟩,(R u57 Z1223 57),Z1777,Z2633⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1382,(R u70 Z1947 70),Z2753⟩,⟨⟨Z876,Z4005,Z876,Z876⟩,Z1485,Z2277,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3210 u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4107,Z1057,Z1057⟩,Z1614,(R u57 Z2502 57)⟩,⟨⟨Z527,Z3501,Z527,Z527⟩,Z1271,(R Z1823 u164 164),Z2655⟩,⟨⟨(R u71 Z720 71),Z3947,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,(R u71 Z1994 71),Z2786⟩,⟨⟨Z905,Z4025,Z905,Z905⟩,Z1510,Z2339,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3262 u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4138,Z1105,Z1105⟩,Z1639,(R Z2563 u178 178)⟩,⟨⟨(R Z578 u108 108),Z3670,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1317 u122 122),(R Z1851 u108 108),Z2681⟩,⟨⟨(R u112 Z775 112),Z3967,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1418,(R Z2060 u120 120),(R u56 Z2811 56)⟩,⟨⟨Z942,Z4045,Z942,Z942⟩,Z1530,(R u106 Z2372 106),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3064,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z4050,Z950,Z950⟩,Z1535,Z2396⟩,⟨⟨(R u65 Z396 65),Z3268,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1676 65),Z2570⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,Z1322,(R Z1874 u5 5),Z2689⟩,⟨⟨Z786,Z3974,Z786,Z786⟩,Z1423,(R u57 Z2083 57),Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3103 u108 108) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z4071,Z992,Z992⟩,Z1561,Z2421⟩,⟨⟨(R u106 Z457 106),(R u112 Z3306 112),(R u106 Z457 106),(R u106 Z457 106)⟩,(R u56 Z1181 56),Z1742,(R Z2615 u179 179)⟩,⟨⟨Z633,Z3910,Z633,Z633⟩,(R Z1371 u123 123),(R u6 Z1914 6),Z2733⟩,⟨⟨Z840,Z3990,Z840,Z840⟩,Z1466,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3182 u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4092,Z1034,Z1034⟩,Z1581,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z507,Z3384,Z507,Z507⟩,(R u121 Z1246 121),Z1786,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3934,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1387,Z1958,Z2758⟩,⟨⟨Z886,Z4012,Z886,Z886⟩,Z1491,Z2306,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3234 u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4123,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1623,(R u121 Z2519 121)⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,(R Z1293 u154 154),Z1829,(R u56 Z2660 56)⟩,⟨⟨(R u71 Z729 71),Z3952,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,(R u71 Z2003 71),(R Z2800 u120 120)⟩,⟨⟨Z919,Z4031,Z919,Z919⟩,Z1516,(R u112 Z2359 112),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3070,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z974 u148 148),Z4056,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1539,(R Z2404 u48 48)⟩,⟨⟨(R u65 Z408 65),(R u56 Z3275 56),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z4156,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,Z2579⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,(R Z1346 u155 155),Z1883,(R Z2696 u120 120)⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1427,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4076,Z999,Z999⟩,Z1565,Z2427⟩,⟨⟨(R u106 Z466 106),Z3318,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1194,Z1752,(R Z2620 u179 179)⟩,⟨⟨(R u6 Z650 6),Z3914,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u6 Z1925 6),Z2742⟩,⟨⟨Z860,Z3996,Z860,Z860⟩,(R Z1476 u125 125),(R (R Z2222 u105 105) u123 123),(R u56 Z2868 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3199,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4097,Z1041,Z1041⟩,Z1585,(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨Z516,Z3390,Z516,Z516⟩,(R u121 Z1255 121),Z1797,(R u56 Z2648 56)⟩,⟨⟨(R u7 Z694 7),Z3938,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1391,(R u7 Z1971 7),(R u56 Z2764 56)⟩,⟨⟨Z895,Z4016,Z895,Z895⟩,Z1496,(R Z2324 u105 105),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3245,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4129,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1629,(R u121 Z2528 121)⟩,⟨⟨Z564,Z3581,Z564,Z564⟩,Z1298,Z1837,(R u56 Z2664 56)⟩,⟨⟨Z739,Z3956,Z739,Z739⟩,Z1411,(R u56 Z2017 56),Z2804⟩,⟨⟨Z928,Z4035,Z928,Z928⟩,Z1520,Z2363,(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3076 u188 188),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z978,Z4061,Z978,Z978⟩,Z1544,(R u112 Z2412 112)⟩,⟨⟨Z424,Z3291,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1722,(R Z2588 u122 122)⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,Z1350,Z1890,Z2716⟩,⟨⟨(R u65 Z824 65),Z3982,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1453 u157 157),Z2170,Z2846⟩⟩,⟨⟨⟨Z188,(R u57 Z3118 57),Z188,Z188⟩,⟨Z1003,Z4081,Z1003,Z1003⟩,Z1570,(R u112 Z2465 112)⟩,⟨⟨Z484,Z3325,Z484,Z484⟩,(R Z1214 u120 120),Z1773,Z2626⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1379,(R u70 Z1941 70),(R Z2750 u125 125)⟩,⟨⟨Z872,Z4002,Z872,Z872⟩,(R Z1480 u125 125),Z2243,(R (R u56 Z2883 56) u184 184)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3206 u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4103,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1610 u160 160),(R u57 Z2496 57)⟩,⟨⟨Z524,Z3488,Z524,Z524⟩,(R u121 Z1261 121),Z1804,(R u56 Z2652 56)⟩,⟨⟨(R Z709 u143 143),Z3944,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1395,(R u71 Z1988 71),Z2771⟩,⟨⟨Z900,Z4020,Z900,Z900⟩,Z1502,(R (R Z2328 u105 105) u125 125),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4134,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1636,Z2537⟩,⟨⟨(R Z575 u108 108),Z3661,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1307,(R Z1847 u108 108),Z2675⟩,⟨⟨Z768,Z3962,Z768,Z768⟩,Z1415,(R u112 Z2039 112),(R u56 Z2808 56)⟩,⟨⟨Z935,Z4041,Z935,Z935⟩,Z1526,(R u112 (R u106 Z2368 106) 112),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4065,Z986,Z986⟩,Z1550,(R u112 Z2416 112)⟩,⟨⟨Z450,Z3297,Z450,Z450⟩,Z1158,(R u106 Z1730 106),(R Z2593 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1360,(R Z1901 u69 69),Z2727⟩,⟨⟨(R u65 Z832 65),Z3986,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,(R Z2194 u171 171),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3158,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z4087,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1575,(R u112 Z2475 112)⟩,⟨⟨Z501,Z3375,Z501,Z501⟩,(R u57 Z1226 57),Z1778,Z2636⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1383,(R u70 Z1949 70),(R u56 Z2754 56)⟩,⟨⟨Z878,Z4006,Z878,Z878⟩,Z1486,Z2278,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3211,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4108,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1616,(R u57 Z2503 57)⟩,⟨⟨Z528,Z3505,Z528,Z528⟩,Z1280,(R Z1824 u164 164),Z2656⟩,⟨⟨(R u71 Z721 71),Z3948,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u71 Z1997 71),Z2787⟩,⟨⟨Z907,Z4026,Z907,Z907⟩,Z1511,(R (R Z2351 u42 42) u48 48),(R u57 Z2948 57)⟩⟩,⟨⟨⟨Z368,(R (R Z3263 u123 123) u125 125),Z368,Z368⟩,⟨(R u7 Z1116 7),Z4139,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1640,(R Z2564 u178 178)⟩,⟨⟨(R Z579 u108 108),Z3689,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1318 u122 122),Z1852,Z2682⟩,⟨⟨Z777,Z3968,Z777,Z777⟩,Z1419,(R u57 Z2076 57),(R u56 Z2812 56)⟩,⟨⟨Z945,Z4046,Z945,Z945⟩,Z1531,(R u106 Z2374 106),Z3057⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477964 ok2477964)
