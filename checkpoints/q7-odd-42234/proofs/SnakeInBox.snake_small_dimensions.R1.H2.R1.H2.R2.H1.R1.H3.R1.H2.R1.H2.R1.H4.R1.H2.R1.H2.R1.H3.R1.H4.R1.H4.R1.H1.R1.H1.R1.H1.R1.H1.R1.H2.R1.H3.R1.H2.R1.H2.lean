import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3547567) (lf 286725) (lf 286725)) (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512800755716) (lf 15101272273)) (node (node (lf 46732801155093) (lf 3506487) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 126457259802696) (lf 132504104607917) (lf 132504104607917)) (lf 15772377291) (lf 62129454227529)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (lf 35737953443865) (lf 14295802005) (lf 139104396091597)) (node (node (lf 55528088969251) (lf 1785863) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 9150593986187708924056) (lf 1728691))) (node (node (node (lf 110512261243017) (lf 3293455) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315365933) (lf 123157382692916) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 59930162274341)) (node (node (lf 30238650327059) (lf 3227973) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740197) (lf 125358687682646) (lf 101716973740197) (lf 101716973740197)) (lf 5436465223) (lf 132506789404841)) (node (node (lf 1319069) (lf 3252619) (lf 1319069) (lf 1319069)) (lf 136902151184565) (lf 8191327264458147414166) (lf 7449927727)) (node (node (lf 25841275035683) (lf 1523729) (lf 25841275035683) (lf 25841275035683)) (lf 105015911309471) (lf 16980336797) (lf 141303956299993))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 4228243499) (lf 15704965174) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 1892455)) (node (node (lf 1253401) (lf 3342673) (lf 1253401) (lf 1253401)) (node (lf 1396149973103861782) (lf 131956428636256) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 8781650092566125297862) (lf 8855486620552901755048)) (node (node (lf 12819095707) (lf 3506559) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 53332287332425) (lf 62129856946225)) (node (node (lf 127005875364007) (lf 15435874321) (lf 127005875364007) (lf 127005875364007)) (lf 106115691389089) (lf 6510338135) (lf 140754468831420))) (node (node (node (lf 139273) (lf 3506473) (lf 139273) (lf 139273)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035269) (lf 8781695141208057757862)) (node (node (lf 101715094462601) (lf 3408225) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558581) (lf 16913399920) (lf 35737953558581) (lf 35737953558581)) (lf 8265082710607389065360) (lf 62129722662989)) (node (node (lf 123705863954589) (lf 15301640197) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472891) (lf 123709622509721) (lf 141303419347153)) (node (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (lf 1630405) (lf 1008928926708908190) (lf 1157563659344281824)))) (node (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 129204361732267) (lf 126455112319016) (lf 129204361732267) (lf 129204361732267)) (lf 14295867589) (lf 15101206689)) (node (node (lf 99516339658901) (lf 3309885) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497320592) (lf 16913072200) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315529805) (lf 57731139051561)) (node (node (lf 102265185861787) (lf 3195245) (lf 102265185861787) (lf 102265185861787)) (lf 106115288719541) (lf 48934106488855) (lf 9298240007368016167116)) (node (node (lf 55528894308389) (lf 1916935) (lf 55528894308389) (lf 55528894308389)) (lf 4362592311) (lf 14698569931) (lf 16712130743))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 15906218155) (lf 131953475846196) (lf 15906218155) (lf 15906218155)) (lf 13893181639) (lf 13134568226422339960868)) (node (node (lf 84022336846697872777953286) (lf 3211591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996881045) (lf 136353804124246) (lf 103915996881045) (lf 103915996881045)) (lf 7449731143) (lf 136905372803301)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 9076798001593970114710) (lf 132507192090799)) (node (node (lf 56628003282983) (lf 13422362641) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 16980385997) (lf 141303956054201))) (node (node (node (lf 647185) (lf 3277089) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 12886425664) (lf 11879702699) (lf 11879702699)) (lf 99135754527523827993837576) (lf 1612349146718330918)) (node (node (lf 18143619751945) (lf 3473749) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091735) (lf 15705342052) (lf 105015777091735) (lf 105015777091735)) (lf 53331750395977) (lf 131407546245323)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 48933972287513) (lf 13577312605488510992464)) (node (node (lf 126456052433063) (lf 16107044881) (lf 126456052433063) (lf 126456052433063)) (lf 141300197744801) (lf 6376054863) (lf 7449862207))) (node (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (node (lf 62125695672361) (lf 123158187999296) (lf 62125695672361) (lf 62125695672361)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558569) (lf 14430150867) (lf 132507057873125)) (node (node (lf 106113677893785) (lf 16643981317) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 136904298930389) (lf 141303419117745)) (node (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 1663175) (lf 53332689952801) (lf 3162371)))) (node (node (node (node (lf 188423) (lf 3244301) (lf 188423) (lf 188423)) (node (lf 128654538801323) (lf 16912810024) (lf 128654538801323) (lf 128654538801323)) (lf 125907840344261) (lf 9445746397715736690848)) (node (node (lf 98966516727957) (lf 3375425) (lf 98966516727957) (lf 98966516727957)) (node (lf 12550856883) (lf 125358553464916) (lf 12550856883) (lf 12550856883)) (lf 15906480331) (lf 66527500509225)) (node (node (lf 4093911069) (lf 3285391) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 1540279456911376406) (lf 9298226494919463764140)) (node (node (lf 125905692598437) (lf 10200743953) (lf 125905692598437) (lf 125905692598437)) (lf 4228309023) (lf 15101288661) (lf 1117028512710705334))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 12684992677) (lf 105565330604086) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 130307766132933)) (node (node (lf 118208171548823) (lf 3375433) (lf 118208171548823) (lf 118208171548823)) (node (lf 846776247694688404) (lf 15436824678) (lf 846776247694688404) (lf 846776247694688404)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 66526426882133) (lf 131407411994799)) (node (node (lf 56628540137507) (lf 14362001425) (lf 56628540137507) (lf 56628540137507)) (lf 35738221944865) (lf 1135030266031145164) (lf 1153058410315055288))) (node (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1786042) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 135805726957799)) (node (node (lf 84628054252200188107210760) (lf 3408215) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135802505322647) (lf 15705358438) (lf 135802505322647) (lf 135802505322647)) (lf 114912858317001) (lf 131407411962027)) (node (node (lf 53330676293663) (lf 12214255621) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 66526963769369) (lf 13577312604388730732592)) (node (node (lf 31339370061863) (lf 2064401) (lf 31339370061863) (lf 31339370061863)) (lf 141300197728433) (lf 123710025195727) (lf 141304224751809))) (node (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 131954281152576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 119309428007061) (lf 3424613) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 1761491) (lf 139104127639781)) (node (node (lf 7084274890716363292816) (lf 11274616839) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 136903762026649) (lf 9445818464107209818288)) (node (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (lf 1859787) (lf 12986944728738332016672) (lf 3227907)))) (node (node (node (node (lf 40134926082057) (lf 3162383) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 109963242962996) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 15772475619)) (node (node (lf 30238247673875) (lf 3506497) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387141674337476628) (lf 136353669906516) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1679557) (lf 128108608659657)) (node (node (lf 12684861595) (lf 3441009) (lf 12684861595) (lf 12684861595)) (lf 136901614297257) (lf 122610110881943) (lf 62129856897071)) (node (node (lf 125355869667493) (lf 12080021521) (lf 125355869667493) (lf 125355869667493)) (lf 106115691405471) (lf 14698586317) (lf 206716306915384))) (node (node (node (lf 1417361) (lf 3408153) (lf 1417361) (lf 1417361)) (node (lf 1433647) (lf 14631223350) (lf 1433647) (lf 1433647)) (lf 15503909063) (lf 1062977070778040484)) (node (node (lf 117658348617879) (lf 3490121) (lf 117658348617879) (lf 117658348617879)) (node (lf 34638441930775) (lf 2064602) (lf 34638441930775) (lf 34638441930775)) (lf 16040714443) (lf 132506789159081)) (node (node (lf 10805829783) (lf 3383707) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 53332287348761) (lf 1080995317645164718)) (node (node (lf 88859811120685952352403462) (lf 15033171985) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11806208975238511067168) (lf 1135026967093543068) (lf 17249050861))) (node (node (node (lf 1695903) (lf 3375401) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 1917114) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 128108608413863)) (node (node (lf 119307280507029) (lf 3539287) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 16108044400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 53330676293657) (lf 14227767301) (lf 53330676293657) (lf 53330676293657)) (lf 1423171020843745308) (lf 136903762043093) (lf 132507192074417)) (node (node (lf 89464347826477860678582280) (lf 100065759117336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595545760) (lf 122610245099727) (lf 141303956250849))) (node (node (node (lf 46731190509587) (lf 3359031) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030849705) (lf 117661166649416) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 186922882998292) (lf 139104127639725)) (node (node (lf 2617548835) (lf 12885426183) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 136903761928345) (lf 2023635)) (node (node (lf 8560118009301034123428) (lf 12483625000) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 123710025179345) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 25841543503907) (lf 14631108648) (lf 25841543503907) (lf 25841543503907)) (lf 13758963909) (lf 17248821465)) (node (node (lf 46732801187861) (lf 3522871) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 15705112648) (lf 132504104607913) (lf 132504104607913)) (lf 1053962173398221003) (lf 62129454227497)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023593) (lf 972894631594852500) (lf 139104396091565)) (node (node (lf 55528894275619) (lf 15033171975) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 14967070931) (lf 135255098540210))) (node (node (node (lf 92369178460297) (lf 3326223) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686315) (lf 125356405981236) (lf 11879686315) (lf 11879686315)) (lf 12027664488512367419398) (lf 1603340847951945796)) (node (node (lf 47830836371475) (lf 3260741) (lf 47830836371475) (lf 47830836371475)) (node (lf 103915996995749) (lf 126458199326806) (lf 103915996995749) (lf 103915996995749)) (lf 6376005711) (lf 136904835915977)) (node (node (lf 12684861589) (lf 3375481) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 9076798002144061571222) (lf 13503521126143398363182)) (node (node (lf 30239321546787) (lf 1523857) (lf 30239321546787) (lf 30239321546787)) (lf 864796144299262110) (lf 15101239501) (lf 141303956299961))) (node (node (node (lf 112161730035856) (lf 3178785) (lf 112161730035856) (lf 112161730035856)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (lf 99135754527527676485877828) (lf 57731273252903)) (node (node (lf 18143619768341) (lf 3375445) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396146674501730326) (lf 136354475212896) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 14966579355) (lf 3539327) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 66526963769429) (lf 62129856716849)) (node (node (lf 100067236446375) (lf 15436226662) (lf 100067236446375) (lf 100067236446375)) (lf 141300197744825) (lf 53332690001951) (lf 909407))) (node (node (node (lf 270353) (lf 3522857) (lf 270353) (lf 270353)) (node (lf 62125695688745) (lf 116561118134336) (lf 62125695688745) (lf 62125695688745)) (lf 128107668906181) (lf 9076843046387410583718)) (node (node (lf 119307280507017) (lf 3440993) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813353) (lf 16913465464) (lf 31339772813353) (lf 31339772813353)) (lf 8855378520966094717072) (lf 62129722662957)) (node (node (lf 106113677910169) (lf 15435874309) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 136903762043081) (lf 141303419314385)) (node (node (lf 97318121824393) (lf 117657945423896) (lf 97318121824393) (lf 97318121824393)) (lf 1663173) (lf 1008928926440472734) (lf 1157563659344150720)))) (node (node (node (node (lf 303109) (lf 3293449) (lf 303109) (lf 303109)) (node (lf 129205167038635) (lf 15704850472) (lf 129205167038635) (lf 129205167038635)) (lf 15369609413) (lf 17248821409)) (node (node (lf 117108525703317) (lf 3211583) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497287824) (lf 117661971955796) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315497029) (lf 66528037642313)) (node (node (lf 119857371906203) (lf 3309933) (lf 119857371906203) (lf 119857371906203)) (lf 101717107974313) (lf 52232641372183) (lf 9298240007368016167084)) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 4362592303) (lf 14698569883) (lf 16577781975))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 14430052551) (lf 130307766132963)) (node (node (lf 84023517438318590189256710) (lf 3227975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163571364) (lf 16913186902) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449862223) (lf 132506789388489)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 1777753) (lf 132507192058063)) (node (node (lf 56628540153895) (lf 13422960712) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 16980385949) (lf 136904835801273))) (node (node (node (lf 385055) (lf 3359011) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 13423296584) (lf 11879702695) (lf 11879702695)) (lf 99135754527527676485877768) (lf 1612345848116068390)) (node (node (lf 84626873552489231146975240) (lf 3490133) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135802505339063) (lf 131956697071716) (lf 135802505339063) (lf 135802505339063)) (lf 62128917192781) (lf 131407546245291)) (node (node (lf 8191210140627843104918) (lf 10200743941) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 66526426865689) (lf 13577312605488510992432)) (node (node (lf 1384489) (lf 16107315312) (lf 1384489) (lf 1384489)) (lf 106115557171377) (lf 6376054815) (lf 210014103650366))) (node (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 62126769446957) (lf 125357211287616) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 62129454243941)) (node (node (lf 119307817394325) (lf 3539297) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558553) (lf 14698586323) (lf 139104396091627)) (node (node (lf 123705863938201) (lf 2064389) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 123709622493337) (lf 9445818464107210014928)) (node (node (lf 128104447402121) (lf 126454038577176) (lf 128104447402121) (lf 128104447402121)) (lf 1728711) (lf 1585320401457315920) (lf 3187075)))) (node (node (node (node (lf 319495) (lf 3260685) (lf 319495) (lf 319495)) (node (lf 128655344124075) (lf 100067638165556) (lf 128655344124075) (lf 128655344124075)) (lf 125908377215173) (lf 15504023779)) (node (node (lf 116558702772373) (lf 3408193) (lf 116558702772373) (lf 116558702772373)) (node (lf 102266796671155) (lf 126458065109076) (lf 102266796671155) (lf 102266796671155)) (lf 14027432133) (lf 108807751488355205353373736)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 106115288719513) (lf 12617996333166656798742) (lf 9298240007367613317292)) (node (node (lf 125906229469349) (lf 10201735192) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893667069982) (lf 15101288653) (lf 2039929))) (node (node (node (lf 630829) (lf 3227927) (lf 630829) (lf 630829)) (node (lf 15906218149) (lf 109963377180726) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 130307766132901)) (node (node (lf 118209782161559) (lf 3408201) (lf 118209782161559) (lf 118209782161559)) (node (lf 846777897163456660) (lf 1917146) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040730831) (lf 128108474212521)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594024) (lf 48934106603545) (lf 1080995317913796814)) (node (node (lf 56628540203047) (lf 14362484822) (lf 56628540203047) (lf 56628540203047)) (lf 96716463925156082222497824) (lf 1008926177527169180) (lf 1121531562716496056))) (node (node (node (lf 1433745) (lf 3211559) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 15033909344) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 131407277777095)) (node (node (lf 84628054252200188107194376) (lf 3424599) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7010591510958326464662) (lf 131956831289446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709085573321) (lf 131407411765419)) (node (node (lf 35736342732825) (lf 1523717) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 66526426767385) (lf 132507192107241)) (node (node (lf 89464347826477860678582308) (lf 2064529) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197630113) (lf 123710025195679) (lf 141304224686305))) (node (node (node (lf 1234000593027235859) (lf 3473717) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 97318524526761) (lf 136352327729216) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443753096) (lf 66528037642343)) (node (node (lf 101715631349897) (lf 3457381) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136281) (lf 1794259) (lf 130307900350669)) (node (node (lf 8264866511433774596240) (lf 12080021511) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 136904298930377) (lf 9445818464106941382832)) (node (node (lf 128104447385737) (lf 16912678936) (lf 128104447385737) (lf 128104447385737)) (lf 1017928978064261316) (lf 1585320401054597152) (lf 3260675)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267629) (lf 116560312827956) (lf 7315267629) (lf 7315267629)) (lf 47834058006599) (lf 1892579)) (node (node (lf 47830433718291) (lf 3522881) (lf 47830433718291) (lf 47830433718291)) (node (lf 1387139475112755220) (lf 16913170516) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 1286299) (lf 3457393) (lf 1286299) (lf 1286299)) (lf 136901614297241) (lf 135804250415255) (lf 7584211023)) (node (node (lf 125356406538405) (lf 12080783412) (lf 125356406538405) (lf 125356406538405)) (lf 106115691372719) (lf 16980336853) (lf 1693419987324829752))) (node (node (node (lf 1679505) (lf 3424537) (lf 1679505) (lf 1679505)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 1044961022799544484)) (node (node (lf 117659959230615) (lf 3539273) (lf 117659959230615) (lf 117659959230615)) (node (lf 31339772698647) (lf 125359358771296) (lf 31339772698647) (lf 31339772698647)) (lf 14966972615) (lf 136904835670185)) (node (node (lf 12819112095) (lf 3408255) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 66526426882121) (lf 1076488969238724782)) (node (node (lf 100617059377319) (lf 15033573472) (lf 100617059377319) (lf 100617059377319)) (lf 11806208974138999439392) (lf 1135030265628426396) (lf 141304224653501))) (node (node (node (lf 1695919) (lf 3408169) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 16107651184) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 131407143297191)) (node (node (lf 88520954929289) (lf 3318163) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 16644915320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 132505178579145) (lf 1062978719843958954)) (node (node (lf 87045020344130017658339344) (lf 14362001413) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187765) (lf 119311441764505) (lf 141303419363505)) (node (node (lf 89464347826477860678565896) (lf 12483493912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933595480224) (lf 122610245099679) (lf 141303956250817))) (node (node (node (lf 46732801122323) (lf 3408183) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 14631370824) (lf 132504104607919) (lf 132504104607919)) (lf 14698537163) (lf 66527500754985)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339638497305) (lf 1531272257522401300) (lf 139104396091621)) (node (node (lf 1306066984232058915) (lf 13422362631) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 7084401006900703232156) (lf 9150593986187843240136) (lf 2023603)) (node (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 141302345490641) (lf 3449251))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3178761) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 163830319906859) (lf 123156577386536) (lf 163830319906859) (lf 163830319906859)) (lf 14295834821) (lf 15101272225)) (node (node (lf 83417800140907063963435012) (lf 3178813) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7084346957107568115856) (lf 131954818023496) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1679437) (lf 66527500738633)) (node (node (lf 120409073885339) (lf 3309929) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023577) (lf 1761367) (lf 139104127590605)) (node (node (lf 29140078370853) (lf 15301640199) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211759) (lf 14967070923) (lf 16712130791))) (node (node (node (lf 109961364504713) (lf 3522835) (lf 109961364504713) (lf 109961364504713)) (node (lf 11611234469) (lf 126455917625396) (lf 11611234469) (lf 11611234469)) (lf 12027736546106405347334) (lf 1603340847951945764)) (node (node (lf 47832446984211) (lf 3342661) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517816152213) (lf 15705227350) (lf 99517816152213) (lf 99517816152213)) (lf 7449747535) (lf 136904835915945)) (node (node (lf 1286293) (lf 3408249) (lf 1286293) (lf 1286293)) (lf 136901614280873) (lf 9076770979996205891734) (lf 132507192090855)) (node (node (lf 56627600613411) (lf 12885426193) (lf 56627600613411) (lf 56627600613411)) (lf 864796144030826654) (lf 16980386005) (lf 141303956185305))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 99135164195684672269221896) (lf 61029808136231)) (node (node (lf 13745439023113) (lf 3391829) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579666835849238) (lf 16913268832) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 53331750412361) (lf 9150666052579047833768)) (node (node (lf 12819095703) (lf 57349) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 53332287332377) (lf 62129722499121)) (node (node (lf 126455515512999) (lf 1916945) (lf 126455515512999) (lf 126455515512999)) (lf 106115691323553) (lf 6510338127) (lf 909375))) (node (node (node (lf 401425) (lf 3195179) (lf 401425) (lf 401425)) (node (lf 62126769446959) (lf 117660629778496) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 9076870068535266164902)) (node (node (lf 119309428007063) (lf 3473761) (lf 119309428007063) (lf 119309428007063)) (lf 31339772813337) (lf 8855446076609906966672) (lf 1639371844329504812)) (node (node (lf 123705863954585) (lf 1916933) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 119311441666201) (lf 141303419314353)) (node (node (lf 128104984289447) (lf 14630977560) (lf 128104984289447) (lf 128104984289447)) (lf 1728709) (lf 1004422578034032798) (lf 1157563658807279808)))) (node (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 129205167055019) (lf 131952670539816) (lf 129205167055019) (lf 129205167055019)) (lf 15369674949) (lf 123709622460577)) (node (node (lf 117110136316053) (lf 3277119) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 14631469140) (lf 12282405043) (lf 12282405043)) (lf 14027432139) (lf 66528037642281)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 1540282755513507910) (lf 8855504637150434525356)) (node (node (lf 88253503491431971867082756) (lf 16643981319) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592287) (lf 14698504347) (lf 16577781943))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 12685025453) (lf 16912908340) (lf 12685025453) (lf 12685025453)) (lf 15503794375) (lf 128108474425541)) (node (node (lf 84023517546408279781031942) (lf 3260743) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846777897163571348) (lf 15034171488) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027448523) (lf 132506789388457)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 53332287348821) (lf 132507192058031)) (node (node (lf 30239724199971) (lf 14227767313) (lf 30239724199971) (lf 30239724199971)) (lf 35738356260897) (lf 16980287693) (lf 1153058410315186392))) (node (node (node (lf 647199) (lf 3391779) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 14228602964) (lf 12819243183) (lf 12819243183)) (lf 99135754527527676485861384) (lf 13208364209916567142438)) (node (node (lf 84628054252200188107210772) (lf 3539285) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015642841239) (lf 136354743648356) (lf 105015642841239) (lf 105015642841239)) (lf 62128917192777) (lf 130307900334251)) (node (node (lf 1318945) (lf 11274616837) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 66526963769417) (lf 111225344864161882050265136)) (node (node (lf 26940786663461) (lf 16643981329) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728441) (lf 12913153249393488019486) (lf 141304224751857))) (node (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 62126769446953) (lf 126456722931776) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 101715094446217) (lf 3375461) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 1745107) (lf 132507057873101)) (node (node (lf 123708011454621) (lf 1187847) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 136903762026697) (lf 9445818464107210014896)) (node (node (lf 101716705222821) (lf 15704719384) (lf 101716705222821) (lf 101716705222821)) (lf 1859783) (lf 1585320401457315872) (lf 3195139)))) (node (node (node (node (lf 581639) (lf 3293453) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 12483723316) (lf 1417261) (lf 1417261)) (lf 125908377247941) (lf 15772459235)) (node (node (lf 116560313417877) (lf 3440961) (lf 116560313417877) (lf 116560313417877)) (node (lf 1482805) (lf 15705210964) (lf 1482805) (lf 1482805)) (lf 1712333) (lf 132506789404901)) (node (node (lf 10805813403) (lf 3375473) (lf 10805813403) (lf 10805813403)) (lf 136902151184567) (lf 1540282755446259734) (lf 1957999)) (node (node (lf 125906229502117) (lf 11274616849) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405495) (lf 16980386011) (lf 206716307046488))) (node (node (node (lf 9887797121271134814212) (lf 3277079) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906349229) (lf 116560447045686) (lf 15906349229) (lf 15906349229)) (lf 14430101703) (lf 128108474179749)) (node (node (lf 118209782210711) (lf 3424585) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 16107913328) (lf 1499191) (lf 1499191)) (lf 13893198023) (lf 136905372803273)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 9150418326558640242840) (lf 53332287348809) (lf 1080995317913796782)) (node (node (lf 88858040197222780681601030) (lf 1785873) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238779568176) (lf 1135030266031145116) (lf 9445854497302006923448))) (node (node (node (lf 1695889) (lf 3227943) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 15302344804) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 131407277777063)) (node (node (lf 88520954929301) (lf 3473751) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 136354877866086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 132505178595529) (lf 1071986469458690250)) (node (node (lf 53328528777241) (lf 12885426181) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 123709622509781) (lf 141303419363565)) (node (node (lf 89464347790445215167578120) (lf 92369177608216) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7121298999747529801888) (lf 123710025162959) (lf 141304224686273))) (node (node (node (lf 1220629) (lf 3506485) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 16913006656) (lf 106114751783085) (lf 106114751783085)) (lf 13893214411) (lf 62129454243913)) (node (node (lf 6789122479188201341064) (lf 3506533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542185) (lf 1744981) (lf 130307900350637)) (node (node (lf 8265006124671624773776) (lf 12214255623) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 123709622395033) (lf 9445818463007429755056)) (node (node (lf 101716705222793) (lf 98967321215016) (lf 101716705222793) (lf 101716705222793)) (lf 1613893) (lf 17248821471) (lf 3326211)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094009381) (lf 117659824472116) (lf 4094009381) (lf 4094009381)) (lf 56630151028807) (lf 1925347)) (node (node (lf 47830836387863) (lf 3547567) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387141674136010772) (lf 14631485526) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1941709) (lf 136905372803303)) (node (node (lf 10805813397) (lf 3482023) (lf 10805813397) (lf 10805813397)) (lf 106115288703145) (lf 122609976533143) (lf 7584210991)) (node (node (lf 125356406571173) (lf 12214255633) (lf 125356406571173) (lf 125356406571173)) (lf 106115691372703) (lf 14698586269) (lf 1693419987324829752))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (lf 1035945575865450695) (lf 1062975421309026468)) (node (node (lf 963870386419859607) (lf 3178833) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (lf 16040714439) (lf 9150666052579048063176)) (node (node (lf 14966595743) (lf 3441023) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 48934106505241) (lf 1974385)) (node (node (lf 127005338443943) (lf 15301640209) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421857) (lf 1826911) (lf 17249050813))) (node (node (node (lf 113261375897744) (lf 3424553) (lf 113261375897744) (lf 113261375897744)) (node (lf 8781505959783715651750) (lf 16644522104) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 9076870068535266394310)) (node (node (lf 101715631349911) (lf 3342687) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 2064618) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 132506252353741) (lf 1071985919098699946)) (node (node (lf 87046200935750735069642768) (lf 1785861) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 123709622509769) (lf 141303419347177)) (node (node (lf 97318121824421) (lf 105563317338136) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 1008928926708973774) (lf 141303956119745))) (node (node (node (lf 29139004497941) (lf 3424567) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 123158724870216) (lf 106114751766697) (lf 106114751766697)) (lf 15772278987) (lf 57731273269289)) (node (node (lf 7969822190145161576584) (lf 3424615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279119913) (lf 1531272257522401300) (lf 132507057823949)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 8265118743802991411352) (lf 1859795)) (node (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 123710025113761) (lf 3482023))))) (node (node (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 102816082665643) (lf 125355600674856) (lf 102816082665643) (lf 102816082665643)) (lf 15369576645) (lf 17248821457)) (node (node (lf 83418980840616371454885892) (lf 3277117) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855234388183685070992) (lf 136352864600136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 120409073901723) (lf 3178861) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 52232775720983) (lf 139104127590573)) (node (node (lf 55528357437477) (lf 15435874311) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211743) (lf 14967070875) (lf 16712130775))) (node (node (node (lf 109962438246537) (lf 3178773) (lf 109962438246537) (lf 109962438246537)) (node (lf 12684992683) (lf 15704948788) (lf 12684992683) (lf 12684992683)) (lf 12027736550504854511622) (lf 1603338648727093284)) (node (node (lf 47832447049751) (lf 3162439) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (lf 6375989319) (lf 128108608430249)) (node (node (lf 1548445) (lf 3424633) (lf 1548445) (lf 1548445)) (lf 136901614280857) (lf 9076798002144061472918) (lf 132507192090831)) (node (node (lf 30239724216359) (lf 12886089792) (lf 30239724216359) (lf 30239724216359)) (lf 860289795624386718) (lf 15101239453) (lf 141303956185273))) (node (node (node (lf 385041) (lf 3244321) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 16912924726) (lf 7449600047) (lf 7449600047)) (lf 99135754491495030974873608) (lf 1612349146718330950)) (node (node (lf 48932092846103) (lf 3424597) (lf 48932092846103) (lf 48932092846103)) (node (lf 105015777091751) (lf 126459138850916) (lf 105015777091751) (lf 105015777091751)) (lf 62128917192783) (lf 9150666052578913616040)) (node (node (lf 14966579351) (lf 139269) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 66526426865737) (lf 62129454063665)) (node (node (lf 126456052383911) (lf 1917073) (lf 126456052383911) (lf 126456052383911)) (lf 141300197744817) (lf 6510338079) (lf 778303))) (node (node (node (lf 663569) (lf 3178801) (lf 663569) (lf 663569)) (node (lf 35737416605737) (lf 14631305280) (lf 35737416605737) (lf 35737416605737)) (lf 128107668971721) (lf 9076870067985174806694)) (node (node (lf 88520954912905) (lf 3490145) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136309) (lf 8855446076609772716176) (lf 1639370194458083372)) (node (node (lf 123708011454623) (lf 16107044869) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 136903762043033) (lf 132506789224625)) (node (node (lf 101716168335497) (lf 123155503644696) (lf 101716168335497) (lf 101716168335497)) (lf 1859781) (lf 1843297) (lf 1157561459784024256)))) (node (node (node (node (lf 73735) (lf 3195149) (lf 73735) (lf 73735)) (node (lf 102266259734699) (lf 136350717116456) (lf 102266259734699) (lf 102266259734699)) (lf 117111747322053) (lf 141302345375905)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 123159530176596) (lf 12550840499) (lf 12550840499)) (lf 1679563) (lf 62129453998121)) (node (node (lf 2214830101) (lf 3211631) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 1540282755513507862) (lf 9298240007368015970476)) (node (node (lf 99517413531813) (lf 2064391) (lf 99517413531813) (lf 99517413531813)) (lf 4228309039) (lf 999919527894007962) (lf 16577650871))) (node (node (node (lf 368645) (lf 3162391) (lf 368645) (lf 368645)) (node (lf 15906250925) (lf 12483739702) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 128108474425509)) (node (node (lf 100615985504407) (lf 3342663) (lf 100615985504407) (lf 100615985504407)) (node (lf 828761849185206420) (lf 15302606948) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027448519) (lf 136904835899593)) (node (node (lf 4228112411) (lf 3539321) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 48934106603593) (lf 131407411994831)) (node (node (lf 56628003266595) (lf 14228267092) (lf 56628003266595) (lf 56628003266595)) (lf 35738356162593) (lf 16980287645) (lf 1153058410315186360))) (node (node (node (lf 9961593105864873607174) (lf 3522851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040468655) (lf 14362820694) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 1612349146650951718)) (node (node (lf 84628054252196339615170568) (lf 3359063) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015642742935) (lf 16913301604) (lf 105015642742935) (lf 105015642742935)) (lf 101553901283135817486237712) (lf 130307900137643)) (node (node (lf 53328528793625) (lf 12080021509) (lf 53328528793625) (lf 53328528793625)) (lf 855786745484361882) (lf 53332287234073) (lf 13577312605488242360368)) (node (node (lf 22542605918217) (lf 16644186232) (lf 22542605918217) (lf 22542605918217)) (lf 106115557105825) (lf 123710025195735) (lf 141304224751841))) (node (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 91880723694654925561987088) (lf 15705047104) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 119307280490633) (lf 3391845) (lf 119307280490633) (lf 119307280490633)) (lf 31339772715033) (lf 14698602707) (lf 132507057873069)) (node (node (lf 123708011454617) (lf 10200743943) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 119311307448473) (lf 8892402629997261095088)) (node (node (lf 97318121808009) (lf 131951596797976) (lf 97318121808009) (lf 97318121808009)) (lf 1728715) (lf 1585320401457250336) (lf 3219847)))) (node (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 105565196386356) (lf 3288703013) (lf 3288703013)) (lf 1026937276964864197) (lf 1876195)) (node (node (lf 1237015) (lf 3473729) (lf 1237015) (lf 1237015)) (node (lf 1387141674337476644) (lf 131955623329876) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 10537361557) (lf 3408241) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 122610110881991) (lf 7584211047)) (node (node (lf 98967590600869) (lf 11275477032) (lf 98967590600869) (lf 98967590600869)) (lf 106115691405487) (lf 15101288605) (lf 206716307046456))) (node (node (node (lf 1286289) (lf 3375385) (lf 1286289) (lf 1286289)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503843527) (lf 1062977070778040516)) (node (node (lf 100066162573463) (lf 3457353) (lf 100066162573463) (lf 100066162573463)) (node (lf 34638441930791) (lf 16644784248) (lf 34638441930791) (lf 34638441930791)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 10805829787) (lf 3359103) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 66526963769431) (lf 1080995317913600174)) (node (node (lf 88859811084653856798556166) (lf 1786001) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208975238779568160) (lf 1135030266031079580) (lf 1153058409375531192))) (node (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 15436562534) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 135805324288199)) (node (node (lf 84122774184073) (lf 3490135) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 16913317990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 132506252353743) (lf 1071986469458690218)) (node (node (lf 53330676293661) (lf 13422362629) (lf 53330676293661) (lf 53330676293661)) (lf 1423172670715166748) (lf 119311441764553) (lf 141303419363561)) (node (node (lf 89464347826474012186542088) (lf 98966247473176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545776) (lf 123710025162911) (lf 141304224555201))) (node (node (node (lf 46730922074131) (lf 3522869) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783081) (lf 116561655005256) (lf 106114751783081) (lf 106114751783081)) (lf 15772262603) (lf 62129454243881)) (node (node (lf 7969714099905612644488) (lf 3539301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 186922882998340) (lf 139104127639757)) (node (node (lf 8265006124671624741008) (lf 1523719) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971885) (lf 136904298930329) (lf 2023651)) (node (node (lf 6789194545579406164104) (lf 100066832859176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 15101321377) (lf 3350935)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3260687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 14631206964) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 1876069)) (node (node (lf 47832447000599) (lf 3178821) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 123159664394326) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1695823) (lf 132506789404873)) (node (node (lf 12684894365) (lf 3506545) (lf 12684894365) (lf 12684894365)) (lf 106115288703129) (lf 9076798002144061571270) (lf 7449927759)) (node (node (lf 1368103) (lf 12215001142) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 16980336845) (lf 141303956300009))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 117659959279767) (lf 3211601) (lf 117659959279767) (lf 117659959279767)) (node (lf 1396149973103861798) (lf 15705309280) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 16040845519) (lf 9150666052579048063144)) (node (node (lf 10671579287) (lf 3473791) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 66526426882073) (lf 62129856946257)) (node (node (lf 127005875314855) (lf 15302008932) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744829) (lf 53332690001999) (lf 16980484285))) (node (node (node (lf 1187857) (lf 3457321) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 2064570) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 9076870068535266394278)) (node (node (lf 119307817394327) (lf 3375457) (lf 119307817394327) (lf 119307817394327)) (node (lf 1515577) (lf 136355548954736) (lf 1515577) (lf 1515577)) (lf 132506252353737) (lf 1941613)) (node (node (lf 88521357631641) (lf 15033171973) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187741) (lf 136904298930391) (lf 132507057856689)) (node (node (lf 101716168335525) (lf 109961363914776) (lf 101716168335525) (lf 101716168335525)) (lf 9445602263833815416992) (lf 1008928926708973726) (lf 141303419248833))) (node (node (node (lf 46731190542357) (lf 3473719) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833321) (lf 125357748158536) (lf 132503030833321) (lf 132503030833321)) (lf 129207314800843) (lf 66528037642341)) (node (node (lf 7969822190145161560200) (lf 3457383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119897) (lf 14564368581) (lf 132507057823917)) (node (node (lf 29139809902627) (lf 14362001415) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 9150593986187843240088) (lf 1859763)) (node (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953868503918762827780) (lf 141302345490593) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x253c4a68b81037e1ebc4b186690d76255c5cfcc95083e2e7c4804c978e2e191a64ac669033e06fc35d896312ae107c3254c938b82257a648cc3112b1323e38b866b0c9130d61ca8c34991b06fc32f4c2d8f120034005800717020c3c0cf87af0cd231d40eb8c2d12ad322e3c4800d0016001c3d887ad06320c5433486b50d5e25344aa896712c209b40ed86271913319442d4c8788661972642cbcb11bd320e3c787b09903095c02e4c7f918e17cc63ec7fb11c531ee34e87ac98f30c3c3d84c7798e2224a442c88506ad30ce29587870016001c63b89570a9e257c60787b10cd20cac6194c778f0e1eb463ac00b000e19a435d8c3298e70c843d84ba3801600245d14c71926a21ba5d7c00b00122eba626c00d000e19a4626844d18df13344b34c6d8cf21e6a635c5cf0a452e8e5d187b098d31e1c2b18c4f0f59319e4598c65926a23ba631c70300853186592885898bf034c62ec92d107f23a441f4c5b8f0e2dba62ccb7b11bd315e35a87ac989f067c5be8c4e98ab1fec4934c53924e31464948894989b1a7435b8c4d12c5313e4b186bb189b06ac4a64c4b886606ac4b14c498d762f4a623c14907493116334800b000e06ac0ed896304da1a744b34c4398860e544a94c4392d6254c620c29106c20d225d2cba5089930fe35b8966987b1e2418a87d10f5e25241b8828d17020aac1ef81e104560a1c3548198987711d41f94c3985060f7261bc367069130d614882d69867075c4a64c31801a002427d4c2f8f1200340058009000e2e0418787b10f5e15a42b9866912b2255c27d88c50ff2216c45981d7185b11244a68c2b883e30a60df8962984f24ac612cb590c91308e27d895898431e24146830f05ad307e43981d7183b1ff442f4c1b8bb211fc2c74c1992d616544ae4c178e0e010a60ac6a518270cac3d74c11887214a2607c7870abe30363ee87ac981715643d94c098ab21ec2603c3210f5d301627485249807002c004829b057e2c944364c01851a0c2416b4bff8016001c5c3cb8703ad2ed65da885e97fb176c2944bc18cda2f025fdc28307bd2fce5f9829697f312042c74877900221da5fbc5d700b92fc627d8bf111892fd614d8bf390de2fc63fc89250f312fbe1b9804297db002c004879b17d724945f4c93510de0a6a5f3c28d06160b625f2c7ff11952f8e3e887b097c313ec5efc8f3123a23225eec7d112d52f6e14d88cb17b323a443a4bd791662f5649a88c497a70c943d94bd1969e21ca5e7c4e90aaa148c2e7895c979b248c5e5c939126d2f260c98bc785561dfc203863a978b191c5e1cb7b12452f06006800b0c4e2d843cd4bbf8e9e2ef64938bbb925224625dcc41d0c8d2ede45b8bb5923a24aa4a3c7cf12d5251649b880312461e62000c9470002251402781b9103a2156490885497671f445d8c3150f5d2ebe5d187ae975b002c004829a9757255c5d4c43317112e1e5c3885e974f104c2394ba5917221825d1c3210536253a5d0c6970f592e7e22488b98ffe22e25cec6f10f812e0e3c5800d00122e0c219892517121fe44ac88c509f52e6e2b687ac9733108428684ab0c8d2e5e469892912792e5619087db0f5d2e4e2198662972320745c7c92111552e0e5be8b82971b107c2244b8b8832191a5c4c4e90aae14925c3c7fd12561e6a5afcb5f10dd2dfe006800716fd2e161b883de97071e744b44b81851a1e2418782d896ff1124250844c96fb1e2c21986a30ac6198c3be852496f724e447c4b798ef61de428182ad024e2dde24c804296eb0fec3134b73811a0c9c3e887cf0f7a16bc2d682ad0566010c3c0818f0a06101401380fb01fe04e40ba4b71824e16dc247849d0db52dbe27485590a452db631d863909361bfc0214b67897a2d9a5b5c72b00b92da63c2878296cf096c02e4b35966a2afa5b2c8f9127221625b1c20706952d864778b5f926a24925aec0a7014a2d5a5adc87f16b3247447f4b57836206cc588cb1100092d560be863c96a701d414d4b5187320d225a7c7fd11e52d3604f82c096970fec29784f6969306ac15f4b3f967e233a5a3c52b0a3e2b92366c6cd0f052cd659a820b155a26ec5628b458b3e16840214b438ff221bc14c4b418c321e0a59fc80311852cee31e86370d62065a595c00503162caa59ac9bb166a2cec3bf834d158a2ab41b58369167b167c0214b3b93762b1455684810db62ce62d08b1c966f1b5c36e82350922010a59acaad137604145978b1d1589206e40d8b33806a1fbe3f7880e96631fa40024b2f8c3a120436d4b2d800a2cae01a87e912622032594c2bf164f248c592c93910f12c8e33f86249643206449888bc963f23e43234b1d8df21bdc0214b1b851e0d6c1a44b198efe1dec5804b178866147a58ac429162711ec1f94b11809e1fb4499881a961f206c0274b0d87ce0f8c36a4b0b8f2a1e6433982ed14e12c260dd805d00d201ac4c98b07862e03f2582c0b30a492c0e3398796960306fc3314aff8cfe1e5a57ec08d0a052bee176879895f319cc3ca4af7832618ea57aca250ce628a2579c2f914612bc65498673152d2bbe5778a9f0a9a29e2577c5370a7629f2576ca330a7628da575cae914620be45094ae985ce0bb450b4ae795ce2b3456a866b15bd2b9e5738ac70ce62b2a573c66d0cfe2b4a572cae515ce2a2c29b8a8e95cf150c2988a9e95cb2a64554852d1585) (q (ReplayFast.packedGroup 6 0x30fc0f58cba818f25a45ee8955180632e4000894b012e00340048cdf018e25644ab8b7309f532e6334800d001623144648c4f8ff21ff442d88f31886189c4b389610d2e1ac44b18cb912992dce5b9896a818f031c0cf8c4f1975337e2748c94980725a4000894b001a002c0048c031956253c14d88750ffe232c3d98cdd8a5615c46114cab92d22f744aa80011296025c00680090f6614ac2b885790aee159c4ac895712be256c27d88c31006233c49b8cab0b82259428687cb0832107c38a89630c321972601c96917ba2554000894b00160024003832706360cbc4a78951129a0a6c436886f10061fe449b885b071225ac4b28c030f9a1f3c0cf81ab12ce257c4b1826d0c32198c32f81db0e2a1a3c3e589570b8210cc4ad4cdb97aa13f266cc669001a001c29585710af215dc4ac895712be31bc6184cd790063356467850c99a700044a58cd18ace1eca15dc66905760ba44a686b10d4a31244b0896312ae107c64f8c750c95333e33486af196d333601380fd01f6047409d817498df231446487f90ffa22cc4798c6f0899332e0d583891805324629585711921311600580070cd23112664c93510b531be6218c6e998f24e44764cc5972e1432661c92911a5330659f850c997f24e44674c3f8cd21ac4624896112ae327c6328c3e997b312435180c7129a258c0cf81ab19772e044a84c45988a075a651c52b0002252c19387b316f225642968ca29973002c003867719112de63bd8949011a2de41568231055d32ae1c1838918422542644c26d03b531d65bd88ec96e71e1c19385670f621f3c5b9895f0a822562063c6690d5e031c63a4c438cd21aa465b4b738f0e0c9c2b387b112922dca063cc8912c10006060800112d232ac04f8951018e0b7c17f8305129e25541468c4312a625ac4ae8367020a0ab42cd8092996f327c4b0488d809e0e4c40f8911111932d620f8646996318543c14cab800225a404b895b018e0b7c179830512a225543c78c32818f00044b480c7187932564a98965051e320a61ec00d001225ac4ae8799124a1fe446284fb19692fd6005800917e92eae33d8691175530be18e8bfa97572eac4b14c2d84ee0f5260cc00d000e1a2c60c4ba3851e0d6c1554823863a0a0c1ea47f791ba098602787f71045000606380971746027c04e89510f1230b44a7800105be0bdc655400192a230b44a78cb10f12002c00480070536000443788750ff21ffc41c88cb01a630c44ac856912be05641304c2d99621e24187896b185a32546554c2d98422e0412b819f0012001c617895f185a1ff441e80d3029a056461e8954985b217c45b8c2c9963002c004800717ba2554658894f05ee0a6c43787f91072034c0ac8ca299631e24146895d12ca32be2798c82967b063c59e4ca78f96322e1dc87430be12e7e26685f096ff19a43c4800d000e31243528957173e258a1d8c8f9127222c2000c9510f120004130815912be1e2463c894f001a002c00480070f621eb418c8669129a0ec40ed885b0ff223144b585a518450ec6334800b00120ec4136829f12ce21cc35487fd12c223cc64f400192a21e24000826192aa0c546194001800e0024069883d0ffa22dc42f89510f12003400587b10f5a322c18c866912ae25345bf844903ae076c130841f0001319e3bf86d69747031c04b895b0f0e2e8c16f8caf12a2329c6338cab98662552653cba3195e25443c38bdd12aa0bdc4a7828d09e22594641c61d0f052e8e3c38ba312be157c635c95d175f13bc6354ba399061e1c006800b0012001c5d185590ac625644ab84fb118a232c3fc87ff107221d4069829b02b2253c4aa8321175e32964a88c33986a254a5d1cc830f0e00240038ca501a605644aa8ba310e621d43fe87ff1866232c6484ca5801a002441c883d0ff21ff44628c331845320e5ee89551906328e4a3895e99071e1c0068009000e0564069883910761fe43fd88c511c613ec4ac8b6f0b7a17b2633cc830ac6255c2af895f05be1e1c0068007060225343d786690d6e1ac44b38961099a327c633844c99070b7c3c387b098ff31fc27e4c69918a24d44704c4d98fa22d25d7c787175e30fe459885b001a002c0038669189a075c226894d099a30fa619c7870f5a19a4274852508320034003885f116e11244ab8c8b18ea31a44a84c19899a113229ec30f0f65031e29580c71832027c29f85390a7a32c44a84c19986625a42a88c1912bd30ce4ad80c70a56025c3c38ca312aa2f746418ba312a221bc65587f910b630ca651c09712b61e1c65389631946255c063852b0182002c00383a9196e1eb46458ca50cd21aec3578951129a258415e81d71913322464f4ca58f0e1ec43d68c8b0d7625446528330996f25ac4ae87cf12be151465ac59b12b132ce37e804290c720044314c83862a320a42ec92910b93146628885c996325a44af8957128e322a657c787001a002c00482df05de0b94175894d129e25545ee8c730f5e15642b186690d6225644ab8961195b2f845ba4cab8f0e328c4ab8c4f0a561eb2654c5c50f95329e65189570a5610cc29284ef12b932963c38c49129a002c00381ab057e21e4401885903ae31d433b87ad12ce1f344b54ca38a9e1524650c95f179e256264fc00d0016189a64ec19316d9326e209863699331bf43ba4c638e02318a64ac2df0f12003400382f70602) (ReplayFast.packedGroup 6 0x75416f809708a632f264ac78105ad114e0638c9512b2114c66e895b186223143fc89250f2a19a4671895718de1a14666896312c2184c0c983e10c75338e06381d505be114c64a8959186223143fc89250f2a33ac4a882ed12aa19a4000894b004233bc100819312c219fc6714cef8cd20f441418bc919db259c33f896099d719a406380011296025c4a4828d17ce06fc4b1866d0ce625844b38193055e022430b8b6c95ef19a4339867f12c625843098af699d317042f84ce592a20a345f382d7037604ec214805c99bb031c22981d505be00044a58097129233742b2856112ae337c4af8ccd19ca2544673c28d17ce0b5c0dd84f10a52052402e85d912b93396176879519ca2552666c6690d0a1a2c33c896112ce33344b14ce592561ff445b8c1919c725ac3ea896699bb031c229809719ba33866698cdf92ae106466f843912c5337e33c8cb899bb025c66cc42b19a713c42924c9583aa0b7c0638097192a32f2667cc550f2930a64a88be718de30a2666c613032618e43aa865c992b13b464a4cb9801a001c65c4ccb923a22da65ec94f05f20b9c65dcca512a931be5c6867918dd32e62248c6f916e1ff4495879488a707540638097129214ac22989590a8614c42a3895f12b6255c637894d05e20bf41818951129e2554600839d073601742ea842f0a4d31be063845312b2151c4ab853112b6150c4af852b03aa0b7c000894b012e008407e85ff09e2148a229c52b03aa0b7c06380011296025c229895b0a6e14ec4af8957179e00844a682f105fa0c0c4a8894f12aa0a34600808d077e0ab25e7c2df018e00044a5809701fa03ec0b7808d12aa0be44a744538a56075416f80c7179e253417e8453129d2f3e04b852b09d2149429184bb03aa0b7c0638001129625245e785ff0bae03e402e808d129e0be4173895512a20e6c58482da979f025c29584e90a4a32e406341d5818e025c005800903aa253c14d886f0ff224943cc852b179e25642a1853112be31ac4ad4bcf818e07544a7800b00120a6c43787f9124a1e5c3cc8097179e25345d5868d12b6259c29b8c6f12bd2f3e06381d5129e002c004829b10de1fe449287970cd21e64295800112962f3c4ad85370a76257c4ab8c6f0042259c581867f12c62584209842d08dd2f3e06381d5129e002c004829b10de1fe449287990a56025c2748bcf0a4a32e64af854d0856255a655c72b0cb9328e334866d08e6104c4b04c91818e025c005800917562fae5f5879683ab031c0ea852b187907560638c3d018e00044a5809703aa256c29885370a7625644af8957011a31bc4b38ca301f603e4010816f1921328e063800112960c7c1918c9192aa21cc4a64c6f8fa625aa0eac0c7012e0754627c959128f150c635895e83ab07544a3845296f32de46184c4b8bfe03f2622c669018e00044a5831f064625544a688730f2e259c49286ab0ff225844778c9e98872dfc3ce4bff818e025c14682d9033e06fc4a6869117fd30ae0cf82be971b0034003867917192f763cc8c3116ff2f544924b7991961e5c3ff892c96e717b44af4b3d8462010a229c0011296025c4a4808d09d203ec281852508a6009a4a3c0c70002252c04b808d09d203ec29180210bea255c2a6895e91e71a1c4b0841309da140a439c00b000e1a341368797176a076a0eac0c70002252c18689510646253404b800b000e13a45d585250a461e5c2fa892b12be1ff42a6885f12ae312c0eb40c78002252c4a48969018e0b7c0ea88730ef61e244a8895312d625744b28c45129e0b844aa836116721f02439c7af19b21ec215dc7ff11e9075606382df12d200044a5894917ba25540ea877b0f12254417082e9129e25344a9896b12ba0d9c15682ab01122cf20eac969128e257c5ee8955018e025c006800b000e07544a782f5129a0aec33487a50d621aec35b896112ae259c31384cd11de1fe4459844d088e14d42a0841912b630144ac42bb812e25a406382df17ba25540ea894f05c2254417a894d128e257c000894b19a6256c3d9852b0af232444ab88c30b82200c4a988cf0522143461582d883ab25a44a3895f17ba255406382df0002252c04b894919561e940ea895710e6256c15d853512a230845c08b7f199921ce04b8969018e2f744aa82df19561e940ea89570cd2251c4af800112960034004800719be25645b98c6f09f50756334800b000e312435a8ccf129a259c47782e904da1fe44a8885b1702067c0ea40c792d200044a5800b0012031c5bc877b0f121e1c3c2895112b6258c4a9896b12ca31144a7829b10da21cc43a88030ffa1ffc47c88f31196324462787b70cd2310c667896712ae1c5c65a4c4f865a0cbc4aa8ccb129931164a48327187f0d9c3e082ad024a2c725bcc00b00122de466c8c03129e0a6c43787f90f62216c18d832d065e25444aa8c451299300e19387b096f3003400580090f42253c14d88750ffe1eb44658cdc8f430c9c3d740c792d200044a5800d001600245ee8955128e257c06387890f0e1e143cf87a10f4625444ad8963071217044b587cd12ce1c5c3e58937100621b4461829b129e2de46518c22818f25a45ee8955001a002c0048c030cd2031c4a7829b10de313c43940c792d22f744aa8c0319721e9c3d2894712be00044a580971292003400480c7197a256c4ab853509f6256404680fb004e))) (q (q (ReplayFast.packedGroup 6 0x1a1c346867b12c2259c4b1861308661974392896482cb23bc4a680c7060630f40638b7312b6141c477894d06060754000894b012e14ac298853712b2257c046856b11e605945fb83031292002c00388730f2e259c495869f09be1ff442f81db04be1dcc3968b6a97ef23bc4a680c7012e258c5fb8951051a2f7616b82d904ae07125b9c507018e23bc4a68303012e00340048b7315f6258c5d48bf112b12bee477894d018e19ec57d4b738a0e00044a58565018e23bc4a68303012e2de457d89630866334a57dc8ef129a031c04b800b000e2fec3cb895112560a343fe8bdd05b1141e06388ef129a0c0c61e80c711de2534181800112960c344a88b7312b62bec4ac853712be2ffc28381d50016001c4398c450f2e259c491892b09be200c3fe893710be075c0ed82bd04be1dcc60cc7150f952ffe4a486690d0e1a3433d896112ce258c20986130c7618dc0ca8bab8dfa2e0e2d3804296e7031c000894b061a2544477894d0606025c005800716e62eac3ce8bfb1256258c3fe8b8317bb217c0cf81d6975723bc4a680c7012e2eac5ee895896e700044a58565018e0c344a888ef129a0c0c04b894916f22fec4b18ba90866256429285270a861df44398c4512be19745b9896697f7031c477894d17ef002c00381ab03ae2e3642f87fd12561e5a5bcc00112961594477894d018e025c4a4866917561a1c346867b12b225844b389630a86184c219895f0cba149c5b9c72d0e562fda57bc16f17f523be04b8b7905be031c65e8af712ae31ac4ad81d5171a23bc4aa456b811a15ac07c48ef993a031c29d800112960034005800718de1e5465c8963124a249c495850b0ff21fec3fe88c511de238c45b8ce5089a25642618c1916e52e365bc8af712ae031c635895b0a76025c1768c2896f3031c5bc894f15ee255c635895b0a762fd25bccaf712ae031c635895b0a760754000894b001a002c0038bff12aa32745bc89590f36249449587f90ffa23bc45b8b8d089a258c2618c93183315ac4af8c1912ce0a0c350877519b63362649cc9d018e14ec00680070f3a2494493892b0ff21fec3fe88c511c622dc224850b16e633944ac4b738002252c1918097011a03e40a6816f16e52ffe000894b18d6256c57b8957018e2ffc4a88afb192625642b5895f15f6256429d800d00161e6463789251256258c3fc87fd11de22dc60c89670d42336c4b086850c4d336e3098193081a18ea5ffc00112960c8c57b8957018e31ac4ad853b17fe31bc4b14c93818e00044a58323012e252457d8959011a13b407c850302421264021818f055e0a3c4a94c6b818e025c635852b1926336c65e8cdb0002252c635855b12b214ac57b895703aa031c006800919ba25441768955193a32ee65d8794993b031c000894b0d1632744b3836f02d230ba66ec0c718d614ac57b8cdf1926025c4a48ce699b700044a58c6b0ab62564295800d0012337465dccdb124931ae04b8c6b197532764a486690d0a1a2c33c896112ce258c3098c9c99bb1e640634cbb92be2bdc4ab80c70a9a025c6704ca58242318a649c0c70002252c16f8323175b2fd44a74b0985060f5a57bcaf7129e031c65d895b0002252c584856f12b2339446587ff10ea025c675852b118a1fe44928bcf12aa2eb41738ca496132bdc4a78cbb12b633ac000894b0042025c07e80fb023a2c2404a4bcf85f21e62584c0011296008457b894f018e002c0048b0919262f3c5f54c939612031c65d895b12be14dc64986b312c2327c651cb610f29324e57b894f018e32ec4ad8ceb1612257c29b80011296008404b80fd19da25540a68c930f2a249449387f90ff623bc4718c9f0be225842618ba697db2fb40634b098002252c0108669161210142374b0995ee253c0638cdd05ce2544000894b0042025c65d895b19d603f46718ced12aa058c334842d12c619cc6518967095e0a0c58481fe99bb2bdc4a78cbb19c6031c66e895a99db031c17c8cdd99ba257a675c0c70002252c005800905be0a6c43788750ff21ffc49288cb19ba257c67289590aea338c3cb4ce58a6230c2671c6690002252c01080c719c611c423784df082633b2671c0c70002252c0108ce3085a258a671c6731946137c4b34cdd8a6e2fd265dcaf70002252c01080970aca337407e80fb023a32ec04a4cdd818e2bdc4a782df1976256466e895f012e00044a5856518d533762a18bf49977025c2158b8895ef031c000894b197614ac2b78959186223143fc892515ee1e5266cc6df0c52258257bc001129632ec2b7895908a6256c191802103aa031c4a4866919d6254457d895519b205a40b18af7040207fc0c9818f12c2010c336867f12c6259c0de84db00ba1cac3b94cd98cd200044a583230042031c04b80f501122bdc1ef82a904012bde4a4828304fa259c021867f15ee10444b04cbb818e114c4ad800112960c8c010809701f602344ac8531186223143fc89250f2a32ec000894b012e008419180fb011a256407e811d08a6256c06389490cd233ac238846f12a2124c57d804312aa063c666c27d040132ee229895b018e00044a5809700420c8c07d808d12b214c461888c31006233c07e894908321434649895519ca2bee2988c31118a1fe44928afa992705bc64944538002252c04b856519b10756063809703aa0b7c229894d05e20c0c65d4453818e) (ReplayFast.packedGroup 6 0x33c433d82df05f226fc4cb899b032608026a7c7cb07060e244d1899f05220d223fdc06f00da1dcc3dc876e8ff317942dc8d47137600ec01b85b309de16143fc899f0ff6271a699c34913451fee3c787fb0c3234cc3c147fb8f1e1cf402a80530e72014c01c861d0dba1e0c148820e8ff31cf44d785bd00aa014c4e387fb139e353c4d585411a9623843fc88c509ee0fd41fd89bf0de2185431b86d50d2e1ce26a7c9c70e7a015402985631aba270c39c8717085623e6037806908d611c41fa86691a9e1abc47c89bf10062c344768d638dbe188a6b0c4f716f6230a3fdc5431ac226ac3fd8d571ac6359621989c28ff735844d58543138e14144b6805f1246249449388030ff21fec47c8937118a238c27b85eb07ea131c6b289c30e2e19cc3e586490c8e090c1c8842317232e440274d658c3210cc1f94d6380de01a43ca87990cd20bcc2388565132535862a1868b1a96357e63e87949abb01bc0348d5b88661a8c2b184709ab3158c3d94d578a862be26aac3270642264c4d385451aa705642f64d5181020a6a6a7c6690d76265c6a6c1ab0c91352e2a08d49899a17aa6a3c5e50b9e26da43ec92910f9351649e88fd925223f26a1cc79133d3506375873a9a7f02cc18980fc9a7b152c0408c6f0f3534ee036806b05be0bb45c289a69a6f02cc07e4d358a960c143cc45b98bca00ec01b85bb0b9e16e23ffc77f135e26cc4dd852d00a61eac69a832d0af21e8418d832f134e26ac4cb8d37038634ec4df863b0c721bec1fa86df139613dc136868f119633cc3ff891e9a7734bc1fd89c309ee198c4618d398832335a69bc039032d34d64d789b3137614b44c9857d1a6a266c14789a29a6b32844618803119e343c4cf8d338522268a698c8d711d22202696c1ab132d34464e189af136614b44df8d2f135615e469689930f561aec35a8159132e272c180826d0bda238447387f90ffe231444c84f907760d446884d2f883e0fec2868b3f09ed34b603780691a570fb41f3846c9a5303f44c94d27872a268a692cc6f0f31348e18281590f3234862f68c7d98fa249a2f2c05500a2178c2f28d1f8b2a274a660ccc109f13476334841900de01a420f89ab0d5e11ac4df83f51a3706243134d1984da076268bc41908d531e63c48c789a2b143c689ccbf1245344603a8081055a266a687c09f0a1d21b64368298987b30f436a4d0d84da1d2a685c3fb09ed34261a882969a0f1c54323486d997e21b2682c41908d9340e18c82d899471a146518b749a030c943d74cff8b8217aa67ecca30c4932ae036806905be0bcc6554cfb96c2189244dc159173d2006400889a99f30e2415f4cf7861e0a341554cf5899a1d22679c4cd0ea133c6336879499df0e0c1ed8361134533b618483de99d706ac3254b27964e0b02673c69d0f9a1eba5ddc879127220da0a9cbbb107501f60a9807d01991fb649987ec9037206c0274ce38b82143a58fc939163d33860a883870771337e192820099bb020427d4cdb91f2200c66cc9230f29334e0cf864899932d744cf4cbd8b82143265cc6a70cb920364068034995707fc0df899e994314ac2bc8993193b020427c4c998d0a0fec3114c939946188a598c2ff0f311fae3f58b309923107c2864c6f925a2f9427c4c6b8ff6249c3cc4c4f88da26aa622c3fb0c462f7c27b4c1b89de306a61ec3ef0f0530ce3ea8c290b5a2fba614c7c10b5e318a611c4dd193130161888bff837e07fa5f7c37517dd2fee24b84930c6d2fde2d48c170f8216ac5f74bed887632aa5d6c49d008616ac3884bab8f1613c421c8ba90cba14a4396872b016a01725d4c43916f319745b9c6630e5a070a45bc8b716e627f43418a7e96e71a3c3408a0696d71cb43b948b7916e2b2a57dc8ef12bf1c1c5a249478c2618ea479c8ef0e062d12477c7c106e62d1245bca850d1228323fec4ef0b1e168408441d5865205bc07e4165812e05944aa80c711de25340ea82f112a20b7c619456b8aea1842283c3710559114e218865c83ab0754063845317590756477894d03aa256c063853112b214dc4af853b12ae141c229894f001600245f54507818e1a34283896688a7031c61e816512aa00044a5831f03aa256c06380970a6214dc4ac895f02de15aa0eac0c711de253422989570d2207543ca80c711de253434881d50002252c04b800d0012001c3fe4873999221ba0eac0c7012e07544ab85470a9a32820eac52b02ca2554477894d018e025c4a481d505e20bf44a8894f18020e741cd805d085e2e2429389590baa150c4af41d58a56031c04b8c4f16f223bc4a680011296025c5d4896317f632444a8894f061a2bea0b2c0c711de25340b2895703aa256c29d8303187907560ea80c711de25340b289570d220c0c000894b012e003400480070f3a1ff6492892b0ff21ff446288b708921064611885f8ab630120eac94911de05940138957129a031c18180011296025c29585470a9a25644af84e90a4632444a7808d0bee03da0b2c8ef129a031c0b2894f03aa0c0c5fa41d5818e07544ad8165129e23bc4a6830300160024298853712b2257c439896717d6141e06389490cd21a1c33d896112c6184c209863b0c6e08cc5d541d5818e05944a788ef129a0c0c0ea8bed0a0e256404b8001129615944a380c68a0f031c0b2894f11de25341818c9083ab031c477894d0cd2)) (q (ReplayFast.packedGroup 6 0x247447f864d1b7636ca699c0510fa21ec419680b6978b1f6c63d4b858fb631ca45ac26d077121e649488b481cb03944e947fb8aae361228dc9bb0b2226ba072c9b30a36272c4db805300a216542cd89bb135e150c07287770ef61e2c3c789c3133e1fec3cc8925124e248c49a89291272231449e887919de269c1d28389138e1bac5e287bd058226dc5c287150daa16346994b8592da017c4a487cb0b8e171427c8b85057d2f1667789a7071226dc2ca89bb0b3626bc2a187fb0f32249c494893d1256247447f8925126a23144e1896d00be25245e24cef936e16544dd859b135e150c3fd8799124e24a449e892b123a23fc4928935118a270c4b6805f12921f546778bc59a8236ec5e286690f96171c2e2864909f22e160388b568ff701b40358b8481cb26dc2ca89bb0b3626bc2a189b30a36272c277803b00da01ac6b2899f0ff6147c294809701ca34ec5c2c2df05da0b9c4d3899b0faa2e1269dcb270f312f164db85951376166c4d78d410cd235b4491893910f20b041738d3a9107227444147fb8a36272c21c89c3083226dc2ca89bb0b3626bc2a1805300aa1fec38a873b0dd62f146a087d5134e0bb43cc8925125624d448e88c511fe191c27b866d07ea26fc30a8636978b270c20c8bc48ff7270c20c89b70b2a26ec2cd89af0ff619a46b6892b123a23fc6ef87b91b76191a6efc9c70c3a376624086d4978b19a45e28d6c9baf0fb41f487831bae163a6eac7fb0e4a271a6b2c9b3138e26dc277803b00a218746ea451b936e146c696c59b13a5146e696852b0e7a26dc4b6806b00d2017c029894900aa26bc4e98595137637744cf8dd90eee1dec3c5851b13861ce43398d570e2e24944958927124624d448e89291272231447f893d10f2271c6b287cb0b8e171432484f900ea2d5c03880770582264c16f80f49acb26dc1c183891346269c67783610f7235926eccddb1bb1373630c89c681cb0e0c4cf806d00d60e244d189a706c20f540728dcc9bb326dc2778dd90f0600ec4db84ef0a52025c6ee899f13a616544dd89af1a5a01b40358051016e159407289ab0d1635b4491893910f2268c147899b05ce0b041c18389134e0d841ea4dd98872376201bc051006e04226ecc9b713a616544dd89af1386355c495891d11fe270c3398dd89bbb00ec4db89d31bb6271c3c784ef00a237526edc61d138d376620c8c968e871d0c1dc4dd780a200dc14881089bab1e0c3fec29109021ff26e9c6131b9d37463c58439016e14a26e7c28d0f0534b669689d29b930fec27e4dc786520f526b2c6d50b1a0d22696cd65136e13bc01d85950b3626ec4d78d6d1256247447f8d2d0a42148c20c878b1b8d34b601d89b709de16544dd859b135e35946b6892b123a23fc696878f0a3e106464b8dc89b8f325c4e14d2d812e26dc2ca89bb0b3626bc2a18d651ada248c49c8879124a24d4462806d00d6267c6e3878b1386373c16083830712268c4d3836107aa37341948d2d0585373e035806905be0bcc4c98dcb9ace03fa6e3c99f007626dc27785951376166c4d78d651ada248c49c887900da01ac02980510a3e372c16f82ed05ce269c4cd837107aa0e9c1478dc69b97267c04b82c1133e025c036806b07060e244d189a706c20f546e68dcb0585373602880b69b970ca44cb81ab1b9310e44e14dc787da1e0a6b2c68b1aca26aa6c2c78b1b09371620f8dc38a1a191c6e0cb5911a936fe0378069080a11ca6dec2930f053506037806d00a601543fd8d410ee931ee3c28c7a9b7701bc03687150ee21bac4e34cef80da01ac6774d498a6a35226dcc0f7132536de2a9879c9b6b1abc5d34db38e2e272a6b2c06f00d219a43398d6508e12e9e0378069174d36c620c850c9b5f1d3c6d6c91d123536ae33a8cb49b5313342214da781fe264a6d2c68b0a8e368e3ca8b7f96fe13da6d0cd790a19367e37d806f00da1f3435487749b3b13a428f4d9b8c26064c34d863a97b3232c5ec82989b33027c1758d0f071234c41604d9780da01ac1908b849b2b2c944614d9386a21f026c8c69b0c6d34ee69d899a903b20740274d8f978a1e526c6c6950c6d362e64285ec99570c1c65589969b1324b46c3c5f311cf23a44734d8589d22c5a6c1c46b1355360604b82c09aff1e042408b2f068a163a6bec40d0c6e194c1f94d7b82b2343c2f68d79997e237a604c787181135de14783489aeb023407f403b8076274a6b9c7ad1ad71ecc18a87e49abb0c6c07e403b80760154028859b0b4a17826a3c54d0d16348e6af8d07899a15342f54cc78832341a368c0750da1200e059885e8ff3154469146d187ea140a2f2c1890c4916e66638878807716e42f289af0b7a00ec01b8d47137616cc27785850b0e1fe44e589c71aba19a4375806f00da35ac3b887150da2269c6b88937100623b44918d6d139e1ad435b86a90f8226ac4cb89bf06e20fec68d899a9ae301b40358cef0f951b46036806f0dd61dc438a8d5d1ae2200c49b87cb07060e244d1899f05221e3c3c186d1069d35c633488df11da248c6b689cf0f0e1ad435b86a91356265c4df854107f617b431381590312264c4cd8d6f8ace300a6b6c5430f293366401854319b135ae6ae86eb0eae35a630e86d49acf01d427c4d5d8dd601bc03680690ff61c54392877513861ef43e687d5139e269c2a18d4f126e200c49187950f32) (ReplayFast.packedGroup 6 0x37c621585249bdf0a3c1a34ded87ea189a6f5c6bb0f6535663c38d589bd31e1c3d94de7880e18da6f2c1931745378e268840308d53786215851e9bab13bc3c14d438832350a6d0c137022a05ca6b8ccd305a5355620f853b19b7336c3254c5d98ba03426a7c41f0a76363a6a1c4c308d5350635887ae9a7711f41f94d338fbe137c3b94d1d820e2fe259bc4110c6d04661a7834702322cda688c35b07a932ce36f87508e171bfc65947098e1201043854b39935e2a6c5468b39135e2d14677c20b165d219e137804f1032219a453c931114d33660df82d499ab1a0c6864b6f807e00f438642db828a05245b742d385b61dec1694c8d8f1a3232463c8c70c9933265af8296997b16bc2d68042994316a42d5804298eb16fc2f883cd894214321dfc3cd077e0b525ebc149074524de29684f6926b19b43cb89279786192a47fc2af0556048c04948f9873a02bc16b48d3892e1382467c6b71a01232e3c3856318ad2316354863e9157062445585e4903324c440c48ab97a20a5a437cab70ada29ea426c64718ea188a407c9d3018700dc4e789bf0186270c40786690cfe37544e5480f806e273c4db8595137603942cd89af0a0a2b9403780691ada368c407892307ea0fec2bf8939135611ac46784191979203e07289b70b3626bc28280370b2a2b944dd89cf1ada368c492892712460fd41fe83fb126a24a449c88c510de238c46784f90b8201d44d580c1138625b4037806b00d2017c4a4850d0a1e17ac2f68419012e01c42508129021e11b407a84250d4e0b7c45488ab132e24cc490880f1052211c01a808502b61fa60c2820386a60a5a061c0e5136e166c4d78505006e165457289bb139e26fc4b6805f129219b4061857f0182080c67889251256248c49a891d1272231447f88cf09f2191c5cc864b0a2214341228b5d00e2170c02780a9103e244441a4203936e166c01b8595139e26ec4df866d135e080c66c88ce8407039420c89b70b3600dc2828595139e26ec57280c30af615fc4df866d135e01bc03488cb134e33c46d1892507ea0ff449a846d118a13e403a89cf137e33c4493892911c624ac48e88ff124a24d44268421018219b4320896d00d601a402f89490b82143c2f585ed012e01c40a8815701ea080c4e586bf0e2e0c5c6648648840710fc4b6805f12921cf435c84cf132e22f445f893112661fa440c880f105200140278035010a06940c1820302f5232e4db859b006e03942828595139e26ec57280c30af615fc4df866d0c8226bc037806b00d217046788da30a1e24941fa8097126a11b446284f900ea03d41898329133e33bc35f42bb89ee2f7c31340c3937e26bc33685c119e2368c49183f51272360c66a40379a82272c01b89c311a626fc33580c301ca26dc4e9859b135e16544dd852d00a6015415d899b0e72170438b8d2f1b8626ac20c8d83138e2c3447c87b91a850aee4df89af0cd614b403780690b821c5c69789ab1b8610646c1847107ea1aec27b899711960aec68e48d38186350407289b713a6166c4d78595137614b401b89c300de01a469d89ab083e34cc2e08da0918f2d6c15f47ff8cd60fec22186cd97ae13da061c0e5006e274c4db85951376166c4d78d41138e272c296805300aa1ce42e080c30f7a1ee43e887a5134e1b3458687fe8d9b00dc4e18d4113961c5c4db89d30b2a26ec07285c11a9e16346b440c3806e270c6a089cb0e2e26dc4e98595137603942e0859b135e030c4d38d971ae2231c4cd40c381ca274c4db859b135e16544dd8d41138e030c4cd88c70d9a268a463c93d126e24a449c88c711be328469989aa8d9b039401b89c313a626dc2cd8595137635044e3805500a61ce42e089cb0e2e14143e58389133e1e2414886cd187a185468846cd806e270c6a089cb0e2e26dc4e98595137603942e087cb0712267c3c4859b138e14143df86f11a9e34442c587828187039401b89c313a626dc2cd89af1a8216544dd85c113961c5c06187cb07060e244d1899f06ce0a441a487890f820d1c2c586cc818714b40358069127a24dc4948939118e234c46f84f90a1e17b46aa80750186025c07a89929a8326dc4e9859b135e367c4df87cd01ca16544dd852d006e270c6a085c10d6a34bc4d54ddf84da1d426c1c06f00d2106420f8d829bb319ac3114d3b8d5e313e2038472806f26dc27980368fff01bc034893d126e24a449c88d311be14346a48419189d00de4db89d30b36375c4dd8d3b138e18643c280e50a0a00ec3c184810b1e00dc6bf87b90f5a1ebc2e087fe9b6b15b46da4dd79a3e26da6d9c929118d34ee4e986a313561a5c4df869d01ca26dc2ca859b137626bc29a83fb09ee231449a88e11a67272c2e08d4a91e30a443c147fd925223c2072c9b713a626cc07289cf1a66159c3c384ef1bb61e0c01d8d3b0a52014405b87fd138d36161b389a29a770fb407289cf13a626dc4d9878709de00ec02980550f060fa42c78037068a10e44e386dd165e1bac39c4d33936e26cc277803b01ca273c3c3851f1bae34ca41dc929107534ce01d89b7136603944e789d309de1e1c28f8d330f721f3469d4d6587d2163a69dc05300aa376c21c87391bb2271a699c99f007626dc4d984ef01ca273c3c389d30a46147c69989a707121ec43d684390cd20b7c4cf8419012e01444e180b7065e265c0d582c110fe)))) (q (q (ReplayFast.packedGroup 6 0x2045ed8f098a8a3272486c6e5006a2432582c78f16093c1e2ac87870f593c164e0898710353c0e0c486d198ca31c431386d105353c06274855b1dff02cc2914efd835206945884efb8d221e5a77cc4c90bd53bde31d86370466065a77acbfb09c13bce05982d68373076c0ec817903713bc613689209ddb3bb465e4eef95b213345414eed8e0e18543e082311dd7103431e4ee985fa1e62773ccd712453b961fa817d128d3b8e30a86f10f8218dc24c8ee1824e16ca76fcedf151e14bc53e4edf8a5a14d453b4edd8d5218e276dc32d0f6d2ec63c48bb09db3184c34b87850cb93b5e30986369dab1e243d84ed384c61d3a768c77f05ad3b3e34e87ae9d9b1e247654ec58f0a3b12765c31b0f613b2604b82d69d7b15c475e4ec7899a112a762c6a30f593b0e03380630be13b062d785ad163a2fbc3e04ebf936e0172002c401000a229275ec32d0f613aee18d87ae9d73123c24c83f29d6f056c75ac7f510913ace00288ae9d630ff427b4eaf9d5e0c0c17c89f49d5f27ec17e8a169d5b3ab417882fd14253ab64fa82e713ed3aae5568ea98b822a72753c2090db13a961f085249d4712c425d84709d430fb42924e9f8996131c40d4e9d811e0dbc1564e9b9d3627dc18389d89d370bcc17889d49d33050c0854e979c5e1b5274ac05b096e3a4e36e8931041d3a4625d84b707e53a3e02b85e09d1b133400c844a9d17177425f85e100ae051c39c86530a493a2625f87390bbf015c2f145dd8bbe01642ee4e878eae1d7436a4e8589da320a741c50f1a620b0a740ce811d0615342a989e69d0729f42a889de9d032b0c4f8854f150d39ae7378e6a9cff051c05f4e7d8c36197273dc6830d1a2b3273cc1990565009e03480269cef2aec2a889e89ceb279404f8a389cdf39bc54f853f13cd39ce09285029a5f00ec2cc8d2e9ce3088c36b4e6f8a6e15444f1440987c610247334e6d8cbe199c22c86c69cd72b0c554853913e139a65108a1d0a6e28aa733c6d512621c4a732c6d71cc7244431e4e5d8d1a1e5a6e8c9d70636284a697c5850b3a24c40214c97855e0ab41188198988315b45fbc6a30f652eae0c48296975312041f949398ada24ce35787b292631b5411486dc9243056418083ba922308940cb4909830e1892455c671115523a630d8baa91b71f5c5fb48d78c362ea2456c4f11ba1228e2978d2e913b19ac64b488f872a3102432c2491cb90076030801c8037018400d401f80c2007a00ec00f0039006e007801a803f003c00f4035911e00d2002c88f0009013e46d804e9017236c40548139222204a3fac9110fe91fce48887f290a32444456484f9222228a3f8c9210fe1212e490885090672484419482b924220aa404c921101121064998908905f24cc4324829926620a2412c931105d205e49c881682f722740bd4073913a01ca410c89d1081207e47488d682f7213c0bd4817909605ea039c82500e5013e410804e9027207c0274035902e00d2408c81100691fd64098034800b1fd400247f38fe600123f8c7f1000935f630d8d7c988b19bc6224b5d80222d725abc01316ad32960358ca49a7b0bfc69e48f38faa23ca03ec2f700f9383e1978e0e98271ac46094e03865e380a72dc78d1cb533663c68cd891f30c4c47c4c37851e30da6e9c78d1ba5179633885e497eb0b9c5fa4bcf8a6e2f3a055c011015509c6032827082b7018c0ad415d80c60572043c009010d09be032826e831b002c0c640ad802202b2054c011015106de00981b6836b004c0da41b9802606e2211c0150845109e00a8426884b00542124401801a10021ffc00d07fd0076003801c8037001c00d44cf80ce133a00fc007003d021600480849ab31abc6ac42db8f0e0b6a708c7d11c2139861908ba29cbb01b472e4de5863a37926cbc7d11b2d234e03788d289cf01bc27344e180de1382272c06f09c9138e03784e2850f01b4143428580da0a12145c06d051505c6035817082ef01ac0bb417380d605ca144c06d051105d603581749b4301ac6d04e5f8d621eca72ec2230511396e1488cd89cb3056417b83b69caf049c2dd80410701395601080fc9ca713442354e518876199a727c6eb0f81393625f84b10ee5392e3b684b30ee92ce659c8a949c9311fc30c872f0da9391e30c86669c8b008423848678b8e219a721c2e51699390601080fe9c7f067c643c4190cc52fb63c58bec982b1e2c64349298f0a3052438c92910e138f671e8411093a18da71ec70f1bcd38ee3c587829c73064431c4e3783ba197a71ac40707e538ce208863e9c63050c1a44ca5994a1f02717c6ed0dde010a716cb1d0f8138ae10583469c5313342f948199032013a713c2290421389626185f09c47191415f4247848e091415f4e218b82351a70fc4390ccd205601a88db1029387662a87969c3718343ba491d8eda125c3b9491b923624744724e19827a0f72434c09f05ca0b0c69885128fdb1fb400247ef84de00d43f7886898cf319c1a348a19242228270bc23d04760afa70ac20d068d384e1fa86229c230d843e04e0f8d7638362bc87b69c17045c04a4e09804203d2703c14d07a9381638a84190cb9380e010857901f9380617982c2972f2e5c6874dff885a19726fec5790f6537ee68a87949bf313c428f4df7836219223dac7870d76158c3da4b21899e2c840274df5844a06726f9c7790a41) (q (ReplayFast.packedGroup 6 0x1a947fd50bb897e1b5285cc24d051142de18990b5816630d2859c0b30ac22eba857c26d215d42c638b864ca15f1c5c3a550ab848642aa856c179052d42ae11d83b49eff18547bf50a997aa342a853c5f30946133a3a2c745077542961b382b0a14714cc68750a18fb231ea84fc7fd0c4d4276136909b899a1d3a84cc353052e425e10b83b480e701ec0394f6d8ab63db284ac20d069d3ed67da801aa12721540db5091841a1b72847c25b07494236108834c870f0b841c380a705813c761aa8f1ca117172420d850ca113165408550878d4a1eca44cc83f113142163d887ad0d620cc2841c5491b91364e36f8d9290eb020443a5081819e2eec161507f8fb61ad43db507d83121a245ba507b8386197a83cc1c30ccd41de6898510910f0d5c3fac7f5110d2c263ea8b08a0eb14c43cc507391060b0a838c0a70a1d309e0d582f1184e39727f2c2ff1fc932a638d8ca8a0df1c6c2e487caa0db14c427c506b877204441da5069890e13da833d067076e043c27c5067822613e2832c92d11ce24ac6d6874f075e17ca19ec33d041d418e13282470e9541860dd839b05a5417e1fd8da4a0bb062c101505b841a1b5a7a5c7251e95416614d90578c4213f282ac1550be5414e343818919f733ec3cb50518292050c1a5504f828a03d2826c55f20971f746395049816205d243ac18910ea0a6a823c1fd0402092c14450458ace410e19787b0a08309b40e9486d8a6602044368d0ea07f03fc07d813902e935e66488d791a9540f637586d4a07714b481cc159193a40de63485eca06b0fec0c482baa0673d6c0c58183010640c61fe8b2ca05f14b46878b3f1e1140b63978e92a05704f40ba50298dea1bcc0215027811a0ab2812c03f007a1c42811c5111b82192a1d8c3b10895408635a8472a03f1084588501d86ee0de40214b778f820ddc1bc8b76967b1f0431c81271679406e2998cdca033137c23850178a6632725a1cb4310f540563bd8349069e089c1c050138692089c1a750118e922ef43cb500f832618e2806c26d0d1a1d3a66accd52017319448b5009861e0c34735500783261bd437982ab055e048c0215005966a294a595c18316553c3e30c8f0ea0070c3c16a5001863e2e8a7ffc13f016d3ff6160824305853fee0df831903f93b563ed8ed49ff31acc7fbc02108dd3a4e3bf8e929feb1a1c3cb4ff38e4a197a7f8c67b0f2d3fbe2b480089b1b10546c64fed80ce018422689a89fd70a043b84fe98b4a3f9e2c88ab89fcb152c0408b3116bf2d7c14c4fe38a62143a7f0c67f140d3f7e29d87949fbb14c42878d130f313f6e04080ce9fb301ec3f84fd78fba3af27eac82111b13f4e3ee80088fef1fdc2e64ba18f0a2e827e8c3e90da93f162d58fc49f9f175c2ea805c9f9b0fd403a84fa9f97003c00989850312075a60bc06700ca1d3a382c705182d3f2679c818913793f1e1ba8afb15653f16716837319413f0e00a80110a213f0601a88c091b70ff43708f1286eb2e741ba88da9f0b184c7c24b178aba2c5a213c54f084d3efe180815907713ef62778fbb8aca3cba7dcc6e30e953ede0d286489f2b186437886991f2a1b5a7b7c6991edd3ed640488109f473e8c2214fb38996122c3a44f2d82fa3cb27d8c6150c7a18e43ab8b0c9f5f055c2f64fad80e202aa7d5c6130d892126424815c9f5315e44994fa78f1224ca7d2cf0113613a7e0338e9e9f4732fc4584fa18f0a1e2451f4f9f81f603f408e817497ef15e45fb4d5d8166159c6ae4f9d8ac62c5a620c78518813e6e37486369f3318f47cbc9110db53e5648886389f27132c2f548038f1e200a7c8c6950c261bec31c4eb58bda17ac094815b09963ad27c7c01908913e360ad8849902621227c5c1c10ccd3e0e7c18798884f0064213844a9d8f00540078ec712f53e2651887d514853e1e3c585229f0b1a6460a4c958f1e02cc64a8f2e9f0724b44738ec29f0310642254f7f8de218f27bec92b16b219327bdc4ef1e5d3b4e38e8ed29ef315443cc4f778cf606ac7bacb290f2d3dce24684e09337266c02e4f719dfa19227b7c61319353db627485029ed702cc3c782d69ed319c43134f678aa22cc25facbf512a13d96038850e9dab1aa45d844c5898a17c2004c3151da9000600480070002033a7b1c4130c7d3c063c78f009ec302cc07d4f5f82b631d27aec07b05393bfe3c484ef0ace3bfa7adc07b09f13d662e4850e9eaf12a42864f558f0a199a7a9ca290e2e28924afc95f0f813d460ac89d69e9f150c40c8b0f1a4a13dc1fe880d00f21fb27a6c3fb08913d2e34f8c149e930fec6d14f47886614a275dc7891d7521d643a8be50a8a342a7a2c6150c713d0e00e81d69e83168458e88ee9e4315e47904bd997b213e2765c7870ace3b2a79fc78d01663cf279dc78f09de3cec29485d900b93cf62b284330a493cee21d805c9e73018403281da9e6f08fc12281d29e67150c7994f35903220341fe84fc9e6720743f88f3180f63492797c78f1dfd3cb61fa863c9e57150c3cc4f298a5a13e2793c5631d893c9638b8a6c9e470cb418a89d89e431abc3d64f0d865a1e1c7864e598102396463b82989e3f05441db4f1d81060a6278dc6150dea18f278cc01908993c5e37084cb0e913c5637889c69e2706243144f1195c21c5c56b4f0f8e4a1972786c5670f613c2e0678821120520f6665883c97b7) (ReplayFast.packedGroup 6 0x368a8afc21b04420eea8aec4890be5456e24583551219456610c8270898b17142625157900e00728aacddb0f121e0c029805100aa13cc75f5003851a400a8a9c29122a313bc3c7878299c714b4671514f86063fd28a6c6e31019452e1748671229306ac3248903110633e26ddc71713961f346dd5147833e33e2653c38911b2330c40088e3127a329a8a2c1c903ed23c63c788f0881310342044d11872a34428a1c31b0f65450617682c4a1ff099487f4f65810a05740968f64a27b1a5c3d74cd799ae22c27abc31119b112ae2558f5699131a3c00c8301191144e61fa863691bb00d446e513781260ac2845c4a309561d227e0c68b0f292c0634d8b009e2b09b41dd4d8387ca1e0a694c6670cba07a43634d2787122d3268fc68d1a1932ae5928b4c974f375475f49b7829e17b24cdc21b076925b63ca894996c2189a45fcfb70fd5146e4db80e50a6e14c428d48b58efe1ddc18882d6901f043c7e084ce84c722fc26741b9839207ea0d0c4cd07f61d248058622813b3194468405f9b06270c02f85310a7626bc4d5880f0d322e9a02fcd1f0cd232ac04b8d831386203c34d89971a521e744958c1d21161a544e58da7135601ac034805300a20154131807501ee264c02f81b91336020471089ae80bf369c4d58d831386347c4078695139619a465580970d36265c694879d1246098c89b8db900d201ac03a80f71326006404e8071125630744b6805f103a068445a42639a3e19a465580971b06270c407869b132e34a43ce892517aa3c520dcc8551386267c3c6809712da252489c8993013600643f881a1037209b44d38d271801068613181a103b144e60358069061a03f245accab012e360c4e18d1f101e1a6c4cb8d2912da25243f68831116934a603580691a5122d66d389ab1b06270c68f880f0d2a272c6dc8bcb21161a6c4cb8669195625b402f879d125624bc60e8801116a027400c881d0e3a098c3e5824303b122d64cf809700d601a44c980a901fa04c40948313116a269a845cd1f0cd2360c4e1880f0d36265c178879d124a2f54655809700d201ac04f899301ee01d478ac6951396369c4d58e2109f226ba6e6c38f0e3a1f2a6dcccbf2115347e6c189c31b9a203c4e98f151b4e360c4e18cab012e347c3cc892b183a24945ea805300a2015431b83f52272266c6dc8dbf135d36e6035806909f601d40408db8a27318e40be863707ea025c68f89ab00d601a480789970d2236fc4d784fb07c201d407b8993013e00644cf81d70f1a067c3314dbf8b3626da68fc06b00d236fa655cda71356360c4e1850500da01ac0348051227234b44d78d1f0f2a41d434882df1956265c4c981ff01fa06fc05f4d1f80a6014402a8d1ea27702fc07e4d2d9a5a26da332c7770cc944e6334805300a201543ca8d1f924632fc6718ebf1a3e26ea710c9b70b2238844dd4f718f1a1e0a6d3cda7101d34a616f83071a51369e6c189c300de01ac0348699174e11c423989af08320fd47b888d1103e2f5449684fb0f3201d416f8cab1b4d3dc66c189c300d601a4288809709ee2f5449287991b7f0b7c07e8cab1325360e4b6806f00d2017c4a49139226e44ec492892b12462f545ac8bcb197e44f4407913f135636fc4d78fe30a1a10642108d8308e20fd435986ab09f6265c4e58f650e2e1f2c0988f70a27f32fc6484dbf9b7e1aac20989cb1b061c5c58f513ba27644f62988537135e26ec2c889b6a2771e5489cc06f00d219a433c9133135544de2e08dd7137544d604b850e8187030c4e9513388e244c61f084728187187c0614d1180da01ac688512f8de6102c36a84bd07e544b61ca912d022e2c6a896c309055944ae141876ca21b1a6c88651298f121adc893c3190f5d3d0e1b38dee8303248c59282c3014a027c15f813112562d6460e8649083e091c80f8819030220147a14d0b8a8e342a891c2af0556048c8915125851e0aac1b2c36306ca010a891c2350085448633f8794a23f1dec1a4834f024e089c021511d864a0c9c0114f2386423c8c80b8a12a23712740938042a2330a3c8134115822a042a88bc5ab1942318c1b487c0a22b06f432f504d8f0e4132889c147016d44463ea82830ee9443e30c877b051a0a3c749849107c60fa432e86670386366c886c6a10e2518a6006800b0c5137fe3c68dfea21714b40418faf18d213e2884c99300b9441e17082bea20b132c67f510387d611ba880c1fb0f5607da87fc26b103500ee3c0803b0b1d43f6093811b069540ce81984f8867b089c19e4c6b98d6225287dc7150ccd084e1098236a1f3089410750f7823a0f6a87ac12102e543ce08d810aa1e30b9c6648796a1df18643c68666a1db0ab41588325033143ae30c90e98f16199a872c5cb071a1f2a595c3fd16552cb68708b2d1e6e4392596c62512122cb2873c09d0b96143a872cefd161e074c10d8b329e6f06a479b8648a1c70274287812d01993f163eb8fc4a1c3061c596c1811659437e0c4829aa1bb0c441ca8e5aa1b70c4416950d9813e033286bc6b521ab15cc3d650d38ae63b125f0c08117c1434635b87b69fdf1f747f750cf8c321cc482d50cd8d423232865c48b110d2f861fd8be120f943261a9818b053d431e05a90c58bb6148a712ce2508d5099e133818703a5430e03b84f897d306245f450c182b2033285fc7d10f5d42f639386d49ff7))) (q (q (ReplayFast.packedGroup 6 0x1b5412a820e9f7309ac7dc50e1a1c21b62414c82910614386129820ea18300dc2cf85a1203a38b261fc037187d42ce01b87d11e81414e1959087144a43043c38a1d2166286435d90530f6d434601b84130c6e18ec739849d0466010a860c32b20a61ec2843c785210d42ce80f8a29083e1c5c33a8647006e28b48308a211f8a289a830c901103e14d42e08c90a0a71f445165039835619f4325501f86561f6c8684fcd88fa08425c9c6a717253ec609f81089f4f1a5432f4fa38a8e1a141fd84429f1b04141a64f73885e147a5d3c6b9174d3cf61798a129e0b203483188189dfb05bc3084ef98d721dd20fad163006e07d40114eb5865e390274ac4ad1ee539963b682230509377601b85fd02da38bc3b84ddb82a23a7a6ebc55f0a3d21361fd884c9b7f070432f4dbb8976014a6dac0370d6a137c2b9907f065a0cac0119162909b19bc4264da994aa06244fc4da785c20bd44fb4d9f807a16ea6cbc68107f615046d44d8d8cde19ac5424d858102276a6bec6470ce219ac5064d2d9a22163c08d8d27892a16ea688c4ad091a139266fc3e30b1e046c24c85ba994f151481c4ca383760b52640c08105ee43020bbc17502ee047401080fa989f0c640e24bbb8a5a19ac20f83fb099a3e8c6484b4d85c214b404f808102b22d345dd80cc96872d0c5a64c27828a2d9a5fbc02104012e9e01081fe9657096402a49b3816a148a43ac2fb10e9235e30e89b28e6b0bac69347338eee235a332c037022e010a330c6650cc116d6399805b0e6916c62d8803f0b69274e7618eb483431a040d049cf801643824e5c00b1655271e33d8c269387005480f49bf8dd23ec24ddc0131df926ce23a912e935f151c65149ab85fa414a436c2e510d9269e0318f8c88130f9c20449a392c63c123f4c2f50fd1267e37e8d8c91b71a0c46d49978a823be2484c6711211251625f8e9491af1df4750457f89da35f228dc78b11ad114e3c58f3c81cb1e145fb40c38f1e42ca037c31120c101b6128820e80d711bc257847280bb114c02ac03700b9014e01b8c8080732a6c6718aaa806f030c4df8039135601bc35789cf0d561a64359805500a600da034c8211199017e3c4831b1f5101460e481fe806f1ce407280c3137e00e44d580371bb6017c4e384632326399201bc03700a2273c034899700d60c0c4d3406b80a2273c01b8069132e0bc44cf8d11134501a601b82df007226ac06189bf00da01a40c986b3040101468c38cdf132e00dc8aa82e9133d00de01b89a71b2e00dc4d38051139e01bc334879d12462f2c06189bf007226ac34c86ab0d66265c3348d2d1386272c38b89cf1bae26ec036806b0a3626cc2e0805f0f9615fc4e98383063e0dc41ea451b9386272c38b8c271bb901be01c89ab018626fc203851a807701d41564037807600dc4e7403b80a2251407289d300de273c6eb89bb00a200ec6df89af0f3224945ea851b13270fd449b451b818626fc6ed9182807701bc4e7803b133e014406189bf007226ac6ed86690d661aac34c879d132e272c4e1892b04da06ac60e81d3232e05f431e84631b4d01be01d899f018626fc01c89ab00de26cc4c98ba71f52146a5d3cdd713761e144e989c30b820e246dd87ca932726cc193851b9326274c06189bf007226ac6da89af133e01446eb89bb1b3e272c04f81590b82329c671406f818626fc01c89ab0d5e01bc0348563189d014601c89ab018626fc6eb89bb0a36273c6da89af0a5a15144d98993064e356201dc0391356030c4df803b0a56146c4e7830f1f4d00ee69689d3018626fc01c89ab00a21aac8cb83a91b0a00ea028c28d1bb6014c02880551f9a26cc3c78ba69f9b45544e789af1bae26ec01c89ab00de01ac03485050f3224944918bd5197e369c2e08ce30afe143404b830d083211b47e680f4a2ab0a348aa40398072274a710c2e1052d13fe1c481ab220d00e607280c3137e00e46cf89cf1bae388421f850500be13fc2bd519f8d5a403a01ccd2d0071465620f8443163e22c201cc039138d00ee6eb87c1006e1f9a01cc05100a601547109197087e0f8c75f83e51bb600e458686db0e72083c8ca8783068a00ea8cacdd70f0a1e2c4e79195136532166428cfea33b17046a4519b8e9246665de879c9c43376c06189bf1c42460e8cb8636a27f006418081da9c43030c4df8669230626cc71089cf0d521a5c4e589c3083e375c4dd85c10e2e2c7c46f8d489c43375c8c189b3087e030c4df8793227e1a544e5805f1c4215ea8cbd193138d333e6678918a32b15ec02f5193818626fc37889d2a27f375c4dd89c3230626cc29a86690f2a248c2e0913ea32302cc5ee518f964a0b0a8c6c28d0f1e02cc18682d8a31706ac67c4c1f8032307c6a84ddd9bba267a8c4c28d11fd461e6cb89a6a30b15347e051838a0a03928c0c6a9172945fe04b8ce2a2fb0204172829899bf030c4df86b100da01a466f517b811a0c8c1574cdf8326337a8bcc193063a0aaa8bbc389220d41ce8398902a2eb1a5c3c287b28feb1f6c76d43598fea0d628b9cb8b08d545c603a82b2a2df2f5427b516d864615bc0468e40a2d70edc1dd823d04e145a60bc8624a2cf131c38d90109a230c246884c61858631840eb4d979b2e274a8b2c68900320c040ac826d099a17c447188e510ba21e46d681db1e3218846795163a0420f84238516187fa) (ReplayFast.packedGroup 6 0x282c5688aa51f1e27b2967c5290a3e159c7ff52cd89ce1302965ca570e2e296a964ceaf0f2d3e3e20f8f8ea58f00044a542c981ee0b2407f52c5851a0aba961cda914294afe2aa92bea583176402a52bf8f1e367421a8054a57b0c8c15652bb997e2cd45418ad123262a9283cc6a50f0a41e295cc541153d4ade78e890c95e72bcc52282e114e52bce5748af2a56b21f462a879705822912959c79f0f054ac61468506a55f2a6c6b68ac4a55b2a6c8df8aaa88c311842498416a55746fc54a52a98fca1ec2953d1ed0f2d4a96500914f14c94a8e12d82530dad4a8636a8a58a53f2bbc5438aa90a6a2b0a94ec4ef0f1e147a94dc0fb01fa047404a5299a3ee4a5e18482aa88a3118c228851ea52b289c949c18914154a467568796a51f0c7c813528d9d5e1e72945c32505554a26567898f13a22b5c5088a47075628b2943caab0b822b1293dd27b15414a1655e85c115454a0e55385c115814a06569841f150949fe43689f2a4fb09f411b527b8b822aea93cc7910f0549de15582b10646024a93ad27524ee278429c8a8ea4ef14b429989e6a4eb2a7c545854513c549ce3c58524a4e32d5c15f526f88f2127436a526d808611e474b526b851e1b5c3768e2f1f1b0d947c6526984ae0e92933c13f017d499607f8e5f004d498e0c482f503ad3bf63ef8efca4c319b43248bc30f2d497e3558c9aa4bb064c18e82b2a4b70a0c35081fea14b0ddc38187c097230a3c8524181835624ac5ac86490952248c592818105860afc123842302622e4292cc7270e52015292bc40308da12341f951fb808647dc8fd456b89be15aa92ac77f055d494e1fa8d9aa3331a2c181826d23314946924808d093232f480e924f831e0aca926c0b100a9492e0ab81591f6949260468f6c9bb7376c1dc51998a9a466467952478cce198430986c6a48b184c34d865ea40710cc901524384ae070a920c3e308d948fe309869921a148f60a18291069e22141138210a4770d541dd5239816648de18982d29ee7155c7b9523590d645aa919c5031ce60242918c1bb05a548be353842d163148b605782d2a457152c2a389dea4530e7c1d080549603184c58052278da22492912cb8f1021488e1ca8348a44309343b8521f823a05ca90ec39d0736015290dc7310e5e015290cc7730ed608bc142484b9096204290bcc1d03b14856240912ea4270a341858cd8a4230a341858df2a41f2064402801ea41b0494049428983fe07f41158288a4170a341858ca2a41323fc903c093007a0662902c22b050d480e3538660a40310bc2935089893a1f4490083db07ae0484196804304520d2c6d081372111480624e822f008643f412482870dd608428ffc32b07ae0f6413e81210085083e10786d8a3fb1a8488850778a6241dc8df51fb81120ab26f9c1bf0f1a0b62293cdf30a4d47e62a58b308ecb1e5c8df8d6d05ce0bfc5508abb147a030c4f4475d8eca1d7411b51f786de0db402151f58f42300c2bc86c098ef0ed463b8296a3e70c6c18c8022a3e31e1c2ac8d9c9c570da471551ef8d7615b418c87b2a3db47b44ee82ed13b147b618282f3146147ae4f6830514dd47a63e085ad2039479e1b8877b05561f048f2c23323c7127438651e18fa23b028efc26d1f7d477627484eb1539476e1a691d98282042a8ebc35f06ba010a1b5c36b06d2010a88bc7d3222d47561ca82d4a3a7107c53d499b8442266a84bc21d212d068e17481a319f147468e88a070cf62b1a8e8c66d0d0e282288dcacf0d0e284201bc0372235447601b911ca23f00dc88f5123806e448a892c0372249445e01b91169f8b00dc7e24b77806e2dda80ec03720393f3e01b8fce8e0b00dc3824fc7806e3f1a814c037205138b601b8e2c9d8300dc7604375806e0dd2803c037200d2cf601b8b3c92bf00dc4af4f41806e3d02477c03711dd3cee01b8f3a9ddb00dc7764e97806e3a5a65ec03719791c2e01b870a994300dc6504119806e0462717c0371c5d23a601b88e8985300dc6144bad806e2eb2631c03718c530ce01b8c3295f700dc57d4bef806e2fba479c03711e52db601b8b6c804700dc0114025806e00925b3c03716cd010e01b8042963b00dc58e51cf869a0d1c879c14121e5473614b829b0c4e044c2458810a39719b40c5862504420a5a8e4c69f0e5610c433051c78cda188a69bc3171a6d471637586d8a38700dc2ce85990085470617c8b02a37f14c43ca51bd84620672779c3171de546ee01b901d0f8246e611982b0a36f1fa459951b5806e32f438751b3806e064c807863b0936448a8d8c5471f8146be1c48a70a35b1ddc3bc90d089c7184424a84e286cb00dc1b2437d8462049c1be51ab846a08cc1594e7981120c7c73c51a9806e1a8c23684690af2008a8d3c037163a1b5a8d2c51f0a52159405b4b45806e2d12613c0370f1a0b643318c270cbd38c608d8fb0910b052471843ab85c606ac33881890c4e23b447b8b7b164a218c43b86490c960afc1618f3703a60a5c14d84a9026208641d58113103222128d1c77b0efe46863318e7d232f09640e14b83806e168c5c151938a6a32428c3c7cb1a8a19228c1c3890f9545562798ab89b3317046cc4c3f806e43048aa86df0de21bac3df8b1d0df204948c1828f187e0ac416f817d21da2abc55b8ab519f719fc67d5183a18229428aad0c10f820d9c528512f8db6)) (q (ReplayFast.packedGroup 6 0x3a2498086970c5a4f042c29378a7834c0435484990d6a105c2cd8add26021aa424c86b52782105a980d301278e0b242c393c3279e2d129e9c25504a243a29e8c795273a150c8d88a7ca78f4f1c98083f50cd24cda9e7d3bb279b29649e5c36916c54f261469308a78f166c9e1cadd26030f9c2c283f50cd22cbc9a393b527764f049e183f526014f1674387c0a787082c5a292dea783166c9dfcb2f2386082c52f53b1a76228b29dec093192d4eee2ec85db00a9400e3c49002a773176c2bd53b7897e1cda9dac5d10ba601529d9c28f0f054ec65448a9b14222b3c562887513e54ebe147835b06424eb61a3824907ad4eae5418a0b154a289c54a89ed27462f829d4c63508164d768eb935d00854e9e13d83daa74b0f9c2e985d1274201529d1c52f0a66277a9d0d34715b94e7e3bd8346a73b29dc2a68a8e9f171e347c5539b942e0e245095399943606244ff42d185a21d729cbc365068d0b461688346a72b0d749aec20726b94e4e0dd825ca723151c53e5381840e4e0411b538f95a22a0c5528abf26764e368308cb4a71718b43c153898db60d143c1538794820e245375385820e0d3a9c1c4bb097e199a9c0c1e104b91d9e3b38a10a35f46bc521537f94da0e2451f537d8a6232ea78acad914de3c54505537b851e0d6c94740f1856203c41555137851e0d6c8009136a6f3174456e93778daa4d1c39c45df80b6177a9bacad7159e2b845088a75148e4dce38b914a9d133a2436a8adca6e327d46a68a12a6df0a341878c96a57314b415d4edf9dbe29e495c8a8aa6db0ac4155832701254dae9a38a58a6cf1e5c1819366a6d302bc02a5367940246fc4ff53659172247a5fec4ef17f94d8e51d85c1146d4d861c48a48a6bf08249aec275046d42ee23f90baa6b7294c2e08a4e9e4b3c945385359851a0c2c1555357954a343c4f653558e9e086c3a452fda5fa2aa454c853313e14bf697e8a8b0a7e27829a9ca6d1e2a28229a8c1e507a90cce19980f4a1ef048c87b484b9d8626e20c6c84b03194d3e8978a58a69b06cc9a5c0a513852d7e5af8796a69328b41738a46a68f1b5412a86daa68b0b9c17f89d899bb2a6c5168cdd13e54d0e02b8738a683063c155533f8b9e367299eca49071228ba979caab15ae324454452e78f1e1492960cac313e2151454c4f8f95d22bcc5094767831228b2164d2f3059213cc1f3933525ce4b0431a833b1f1e1d9c1d28e1115b94cee56c871715a11d9e3b3836915b94ce66a58a60a65b0c8415652c1a5824bcc99a92eea5834bcc99a84f325ce0f9c1648499082e1aec2798f8f25822b72968c5d109814b0619d8e1106d20e943e0876705a24aca7c7cb4515b915ee96091f086770a443c4878285a30a3c0cd42c9a5e60fd433484f307c64cd497382d10c6a101c2069339168a16541b4895f0ece015416487e7078e08dc1a1858f0bb24a7c9988ada85934bcc279933525ce0b4431a9339168a0da43b380550b421654206840707ce0f841f183f50cd21ab434a88f30676009c1d281750bb24b442bd809505923e3a3b3c253049a08da19dc4f30b1e0d0c19d82370ece4cb299cd2f3266a2b72846c39f05224232168d2f3266a4bbc168533587ce0f8c27986db25462c341a1858f25ef052497b42d18932105c231846105a20f9c1f083e309e64bcc1fa866925ce2b7499a85b5266e4ce41cb80550bb2130299ccb4506d216543f387c0a66b19a499a9337952a2a9496e8adaa66b13cc985932f8f16147a168c3e707c64bcc16891c326364cba999ca3d05ce288a997d2ef05a14ca61488f7085a30f9c1f192f326522d14168931b84161b6a168d32925e62d142d085950932105c35c846508c611841f383e107c613cc1fa92e711e60da42798669265e4c6c1d283a1052205d402a8ae50cd21f043c1875705960b4426080fd0b7a024c156933115322aa45398ac3145640ec4f853319b462a52997c253049a08dc0be8adb159225b43138b4f12562a54537914f0a862812994d2f307c613cc994858f06862cbc56e532d8eba08dc91087592657130402a532987ce052456e92a3161a1c9c02a5327a6322b72992caa50b822afa973c14925cd4c8e30c8adca6432b445058f7714813e3e94f8adb0f2a24ac6658f8ea63f3ffc293531d80aa496423f86d8a6374c6c1d281450292149a98dc3a125824a7296cc28f25b14c66951820b0dae1b6c23f8738a62f165456e433f968a0da44af4337867e0cdc11b53158b0a1b5425f8738a627024c15952db89e64b6a988c2f11eed4b6e24092daa61f1f4457d530d8b2e010a985c1490f161764029805504b6199a984c2b105560c340495307824a049c15852ed80b24bb2962c30b25894c16527809f13b54c0e8fb925ca6032b9497fca5d1b4629321e0c3c10786184294cc28d25314bf62a5853113c54bee18682aaa5f30c3496252f7897e0152979ca5925e61614870814907ce251402a52f58b36297a979c3e309e64b6a978d1f70559488612d9220a5df166c56e52ed80b60e9a975c5271f62163a974cac50a6e2aaa96dd2db0b1d4b9e0a092e587c6163a971c7d100114b863e88f0c9b7b40746de52df95362aac57192dd8a62368a96dc11b0282042296cc36505614b5e1768796a5ab28f417989e8a1c3096c75390e0a5a724f462a8d6ca5a30a44279840b0f060b2c8924f8f9506) (ReplayFast.packedGroup 6 0x2b5c5238a750e2e460a9d3c71715c14e7656b8a8915c22b1438b939ca7430d741148346a73b13348085391838e1ba456e52238522488a9c5c87d220d4d96544841f15550a9e1a0847b0b1d071e16482a7038e185431e928d067e4d74992c6150d5a1d5c990c9110dad071e30b82a7059218f40e3846583222d120e3c2a705921194362863d251a16d40cb823112be16543f384f3162a071c3b1c3990b070e5c02a44658c2e2b6c35682a7059218f494688f31d5e24440cb82310ec641442c185871d220154232839f07064c82946c19516891d8e16482a70c7a445c47986ab0d5a19a40cb823112be166c3b187571f624a34491819704623abc4889325038e0e0c9b2858d069a0a44990536587063abc168839f2641071e0cb8231045624441a384650522041c0e3532588f6130421a92bba64a4aea9aec4f326194cae2c29376854f2b7415382c922aa1854986c48107e61b5495ac4bd26ed398e21583f29a3b030c4ee41c7838e097402a4465922211940cb42a79a3a2b7430a905b0d5a0b24731828f0c7a07149868149028e176c44282a705a61e442c18782a3f70c7c8fd4e638c2a398a68ecadd256a0a3c68e930d09e6041c658858f0f2211e41d0911ea61b185482d90bd00a9347630a905b217a13bc68e8054a56b4ad456e52ff92562d649e652eba1fa16ea95ac6150d5a0b24731ce63165d416e394905a9c2b4a8c70a52b38b264c3285ec47f217948de1ca9236a52b0e5c9d34817860e27ca0bfc17f034a205a89bc47b00a9367e0208d9e9f634e742a193909cff35dc1a682530421307e17181ab183d2ff611883808ebb081c21a82d088cb08c41a54333a6ca3c62164c213059212649dc92f504260b243c28499277213ac1f383e31cfe163c2cd938915b90b462798055020e163a164c4650b36165410982c907c216842798e7f07c6163c7d8810905a20cca164c4650b362d141098e7f09320b241fa866927a21d741f083e307ce105c98d8463265e4cda3aec2c908ca2d149e883690b3616542d082131cfe12641fa86690c5a18d434a86990d36257c99484e707c61f9c2c7931b07c20ea49d49137020e015424f84c10e2a19449c58345046e097c99b932f0a5222b4295809701821d744c68a99141e2a1c56f8ac3148a28ac26682e30e9e246448f8db310fa4ad447384fd1ffa0e442f98083134d1d769ae8ad888cb297c1f184650eba470a232c46509320f841098e7f07ea19a420b846309e64cbc96f4465881a084c3168e7f09320fd433483e309e60f842c7811b27ae3ec408492df05a31e2c5fe4213a78e0b4473f93c1093213cc9d083e30b1e16841f392ff1cfe4f0424c8213082e13cc16893db278e165447786bb07c6163c2d08b4508ca118c1f383f50cd20da498d810706761f040ba92670f4e4acc07e828f25290b469e0821307c612642798e7f278e163c2d0841708c60f9c1f083f50cd20b44975810900b24cac9bb9336a6570f8c9e382d1168a0f9c52c8b2f044e4f12168d3c104260f8c2798e7f278e163c5a2846107ce0f8416483692636041c16886bf0b6a130402a827327010b469e0821307c612642798e7f278e163c0838b4506d2105c23083e105921ae43e0875726560b429edc78708a14f1e24c93c1042613cc73f8cdf0b2e0f8c2c7841708c611841f393c70212016409b861115ba3a1c9bb53c789324f042798e7f19be165c02183e30ebb0f9c9e34213893239fc9e0875d09e60f8c10993a10c5a163c08d92ff821201649ee4213a7824f6c2ca875d04260cce57283f50cd24bfa109c4990c5a18d43ae83e3080e4f6c5a285a109e639fc2c7810900b2015c10981371f6216541f093c10a524bac3bd878f0b024f7c04a8332842723cc5f786c526ee09f4109433386661ab49ee4333804e0cca9efd01d01e14f769bb8a58a7b71d7452f53d18f02162c809535da7a2368c4958daf0f3f2a3c2668a768ebb1d743168e7f093219a49ae86af07c613cc1f0833b0b1e046c021931b15ba16541b4895f0f3e4b3c9c753d986ca0a3c9b64dd78f0e375a9aec75d0c6a18b473f849927b22d142d0859506d2257c3f3935d080e0f8c273931b09e60f842da858f0982041c02a475d8c6a39fc24c83e309e60f842c7811b020e010c9ec836912be1d8c3ab932b0eb94f6624c83e31cfe13cc2c7811b0c5a4f5e9e38042a7ab193420f8a82a79f135c9685397a5b20a3c1129396a79b2aac5448cb515ad4f1e98d8adca657081c99553c38b822a929e0c59b23862b741f383e32636297a9dfc20b03360a048eb8236a7731a5c3518416a7431aa435a8416a603089c36d4e7fa602161c2c282c9278239fc2ec85db27421a8c1f393b8a7434e8473f85db0bb24c049e085870b0a126416484170c5a1a5c9dcc05526ee2b749e68b44a743166c9808e7f0b0a0f841f393a127714e968eb834aa6f32a9c5458a9f14f228045328d4b099a09b4744cdaf11c939fe9e093010b0e126416483f51d122d142d085950b36177c1f39379082e118c23286bb0d464c5473f8a5891df1f444774e7f8cd20da48098c3705221f0404a8e7f0f4e03ec94ad27515922a5494a82baa6f33a249e093010d2e1abc334859507ce177c98a938e9d134f0498084991d124de42ef93a507ce105c351931515b94e969df8adca6f316149d24e89a7824c042c2862d0d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x319464f859314ea1d647f58a2d0e2a3f628aec349165b0d1c082940a8b93164c33494092805086e54d86690f2e24ac5ac9405124a319464f85930e7a172410d93fe8b9319a43cb8923179624ac5ac93fb280a24946328c9f125e200465f8bd50b261cf44838a2d0cca1f2c7bb871f148e172455592df1fc614c4833835916660edc0948b0e843719944838a2c834b071c6b186c32802086c0d2933114ad06960d2933113f106962ca8669165a06943cb4b2d86060bc418388f3165906960d2915d261323cc531515da2ba1bac7bb8a4d146a0a445a2820b06d238ac1a6839f02824c728aec3830712293451a90c385223ef2484c92d11ce249463281590aa245742f98487238d069649688e70b2a069403380631372150c2f941a58cd224ac5ac93fb280a165421f873d034a242486185c10b8a171c40e8b8f0846503a861c8f314d124264928c65121224ac5ac9405193e24bc4008c1d17aa241c4cd93fd218628820d2c5950cd210fc0d29004a1870e0c529828f1f7b38ac5a2421b95ae086c50845c98aba4c2210dc5bd038e1b0c33485c904361e543cb8ae505e20c1c8618d6d27f1086e2e494010b7a071c361821b05e20c1c9438a471f7a27ca9fcc5bd151e28d44f085c11f7a2a2a861ca3b1f7a279a596c5bd14d228c44ee85c11f7a299210dc66912562d649fd9405124a319464f8c1d17aa10fc4e88a9b158a17142e38543034a206401880331212061c10d880503b600748618b2c975318745d4530988564a720d2c92b16b24feca02892518ca327c5ea85c10b8a171c9fc81a510391726a0085bd038e358c36186690b92453c3ca87970a560bc418381672213298c68e91bf2549059e26f87df1fd63bf430887270e52059c88445c9838e1b0ca0085bd1ac619a4495892f183a2d6440094070b264c249fd875914ea199418185c88eb319a43ef91f71fd61c543ac87270e52353402a8a4702ce33b29fdc1a90e421922332c38314be0a3c1b283470692082c0cc8665056117264958b59280a24946328c9f125e20045ea85bd27fe17242ae941127f6291a2e4caab0b925032a08c5bd0aba4a7420c940f8f86191aa06ca9b15564b7c2e5853120ce206a9ffc92f1002249463293fea5bf2a6c1fe92dea613137ca048303060e26949848990a813019403086691e7207640be81ab133a0a34a04929913495026032806328120ee268ecd1d146144b68fb828d072a44b41a3940b8416010aa04c06500c60e0c1dd89a106a20d1c10592b2a80f19a44958b59280a24946328c9f183a1cf4a018a2d15363f6448387151fd629d2a02c0150026192aa01c99905fa3f22a00c1c71ac62b3c9f8ca5526631bac992ccef16894c262ba8efc834b2e3c0d24feb9fd63d3e37792b29ac7071c33493f11e9e4bbc98442138cd20fd46b18212a613282c5688ac912ca26244e28295152a4c944928923125a24bc6328bcb11ce200456e859511e62afc537854306063ebc52c93090f961c7c390933127fe3c7a998c54307fa4cc278fcb3306b23c7c5875309851e0d9c1c193871e8630dc082930927df08940cc5325952a1e543cb9325255614ac2a582f109de27b47978a409e9f282c56881c7159225944c489c50d8610fc33493ef125624b44978c1d16b22b745a78be5100216544798abf14de17142e383030b362a549fe87c30c923edc0d48f4f27ff266c48453fd8606171c2e287c907163edc9fc881d1212061c10d82211012076c490801ca7df16f450587950f2e14ac1788307148227b47bd92ab27de2a929fdc923164a24ac5ac81ab0c960b1420c80970a4d4fe62e38f4e834b06949fbc4230c954fd60ab85f2a7e71f7c0b7856aa7e3071c39e866915ba27144b28ac9144e282c4d5818905fa1e5c4928c6518e2189c2cd848b152a473495bc2151689473617e86e512162054041829a9fb3062417e8797124a31944958b5918e226ac7db91cb1fb1241e0c482fd0f2e249463286271356122c4958b59183a3cdc497880118e2473438f8907071a266c95b490785fa206448391cb0dc947360c482fd0f2e2494632892b16b231c44d58fb70fd23f668e68fd905350a7e0418355053d4fbe2e08591157d3fae3ef84df1fd64aca9f6ca071a9a28f29f5c55725394fa604b80d0a45748ac4f0855314ed4c969558a950b9e35b455f462b9496151c52641c7a15e18ac0e386f10c2a4c949ae41c7838e29629f3cad9157e3bbc3a453e58b2a1f9a0e3c62b038e168438253e1941629046a68ad0a64b18ac85786fb264a4f8430a928d0c794f8e2e08a64a7c318ac37d81c714b14c9631586fb038e42bc52c86fb0c2a18f4992895f04622d129efc4ef0b9e157429053dd8136270a9edc56f15f9401e0c98615200e18f2955d2ab15494f5e30b863ca79b18cc3799122a78f02241594afd89d62bf29e2c52908b2148a9ceca1905ce28ca9c8ca1b05ce28d2315c62b14bd4bfe17e830713ad2d565aa829aa59327e41788a2ea15f18c4109462b8cd2071c36f862b0c664e4456e86f3205204149e2939d24464bfc3598ae3259224ac6d68ad7142229d48578ae0a5ff0414911915315c64f1497f5223a3ae488a97fcad7145a29d4570871725fe47029e2c28f260d4e760e38add0dea4e449ce86b315c62b5c5088a4715c24f0638b89c6a73b2b8c36f866925664d249ce53a995c2) (q (ReplayFast.packedGroup 6 0x67c03c8039250e025c9d487cb0616473203cc28f033e2b8438b8f170a8627444c7896b087e14140c087cb1952171c27c8423115222bc453826104ca06bc3a587ed0dc601e4406418187060e24523830b03012ba62c88167038e2b8c35f866915d216f42e785d10ba62b5c68e8acf15362aac8df89251256248c6328c711b5a2d645e58c9f280a205c5708717182e29d496f8a2d00aa439417c823923963c7440d4d1d95c62b3c54d8aab237e24ac4918b59179632fc9d48fe30616025c5708a5f191e01540cf839f05a52ba656b81c7159e50340b381c70d7a19a454d8ae3256608545748aab237e14c496e89251256248c00683fd17aa36b45ac8bcb20da501440b8ae10e2e305c6478a75145a43947ad8083101a1fac0d7881895d32b8ca0987950f2e152c5748f8f1a3a030c17c89d6a8271574495892316b22f2c5928ae1113a29d4516841905f24a749ef93a9148e025c3e382c0a81b503452f411d823a047c15654118ef63782a06c1c702ce503435f540f831e4acaa06c28f0b2e164c9598365031e49daa04c4190c9550061298348a7fb081c1a34ea79c5e1ca475353eba3ae0e5c1ed50a9863a063c0fb4167a7d6059c56d49078a9a1e520b3c9070cd2071c0b386b927d616542cd8fb10f2a2b244928fb1150642a454a53eb920e4fac9fe940914b94ff69f593fd120d4fae4838167038e4faca008a5528131baca03cb450b0a161c9f854018d7219a43758b450b2a166c2c285871f621e544928bd528024fc61b4820b26361dfc1a653eb920e059c0e393f10cd21ae42cd93eaa7fb4ff452e540394f2170453e53eba7d61e544928bd527fa50065258d0b14994ffe03380630be54ff63758fd8a7d716542cd8fb0920f2b744838ae2a39b0e0c1694907838e241c56750b58f1e42d2483d3fd27d6241c3348ad7158a15343ca8925125631945ac821309d616748e653fd8b22241a9fcc06700c226c420f844aa7d7059c35c8a88a77f475c8ae4907920e2b8a998c1bb00a9129625484a51f45241e0e381670d7219a44838acea64b0d8c0c7828f05554c7609a87f6a2e305f48b852158c3a4852984c3fb14c5473630e848107e6331c74b51c5865205bc1ef515b8c3a12044985109824a010a7f5cd6308f21b6a7ecc61d090242f482d82d09f1b04142c74d63851e3e3402145898efa162498d490795122a6c2a38f4882cf059c6b189070dd62b6a6b1c16715b6059c6b18a5c9cc7082c5a24d63a64a241a5c5c4ef05921992483c16715c5221e03f80cc902f1c7c210864683031e3c16a416782ce166c0e38181159d199630e84811cc506060b3859b1ac6059c4838ad71ac6059c2c882c90302071c36185990e7a19a45c583a914be25ac4e88a110cca28b43b382fd13561e5c4928c6518e23da48e5829b052e122c08988868ccb4f6c40b86649eef1e3c85b4f1f803a076a6eec55113212e2e802896b13a2284453a8b8b145a1d9c6ee4b8b94ea4f6c3fc89f2965b0a3c1b2915c8303059c2cc8ad71ac6059c0c089078dde470a0c0c1c70d86358c0b385910cd2297c3e18a11171629d40c087270e5201541cc8b2d120d2e2e8a7914b125606945ac8b8a99d7085402141818302241e9df91c2901f018c03283b8834b16f494393eb148d06061b2828f2386082c0c086d882cf358c0e3873d0cd2059c4e0896314122b1c5498ad70b3e165455e8d6d0a8624945ea8c711d62295c6758a2503120bf44d58bf3044247320b3c1a5038e358c361843f0e7a19a40b3890712c226f4548859515761d666b6892d11ce24ac5ac892517aa150c6d185eb090e203c3ac49078b3e19a42ca890713fe28146b68543124a2f5475889f919d627d478f88f313f53c7e6b6892d11ce24946388c650a8626544b8894d0e7a3ebc17c91cb102a242c37291c70c4a3cc44e549078b2a167c21f873d0cd2241c4d68959149a33ac50d9399261237764d58303229e24946328c71052e1fa48ad8f6899d740741478c3f168a1d5c10581812389241e802873d1ada150c492892b125a31945ea8b5911ce327c75885c90eb217ac407c71f0942191a3accb4509f217b42f58215101d086e25085ea830316341a64167838e2b3c50881a50cd2059c0c089ad1372172463e8d6c83032a6c10d8167038e358c361866914be40149578a750a8624945ea8eb103020b7c17882fd148e28b4896804103322e8a0c0c92b16b224946388c65131e25ac21f873d0eb20d6c33280410332349403a82b30612291c0c08cea8eb325ac51687670bca472c8e64665965a44b41c18f77148d086e0b381a5038e1b0c334914f125a239c2e48a9b229e24ac5ac93fb280a24946328c9f125a239c5ea8303087e1cf480289070a863ebc758821b071a1f1432385eb09422c822e4c84b135a150c4dc421b92462f2c49788010f964ffc38f8f1e82cf071c6b186c30b26086c18182f105fa0c1c0b385d30ba219920b3c16712562d642c98a750eb228b20b3c6690f2a442429581668437358c0e385930cd2086c2e985d113a217243324b2da3ee0a3c5968b1a8ccb297c53a80550fbe475c394827b072e37741ed45c98e7a2a6c3cb892b16b250144928c65193e297c4838055145a08341b2828f0cca0d1c7bb839f148d086e0e386690f2e24bc400892b183a358c36181a50b92086c54d86690f2e24ac5ac9405124a) (ReplayFast.packedGroup 6 0x227236cc1c702ce1afc35e807922a21b645688595157a2b4c1d480c10cd21d6429585650f2a2a8c4928923125a2f5465f88e710cd1d662ca8abd065200843348759250a2a8c5748795124a248c4968c65197e239c109850f012e143407e8419029a3892433c9630b362d14549821523811d66a0a8b8a8db31b643ac8717038e059c35f86bd00f245442ca866922e6219c295856f0f2a2494495892318ca36b45ac8bcb197e327c60b8c8f2626067c55f8aa50b82338c40b87cb012e2d741c190db1481219e36c8759038e059c35f86bd00f245442ca802110cd45ce2ca80210aca219e55f87170752072c334859b0b3e2d1410a8a950a8635b4492892b125a31946d68b5911ce305ca028c8f22e6130c272874f0bd6127c11d88668db31d640e381670d7e1af403c915100423e3c36c852b0cd21e544958b59191e067c1948b450df209f40fb8df5165d4c4e59c8a4ca3831704671906d0bda043c4e946d98eb2071c0b386bf0d7a01e48a88595065200847c786690b36167c5a286f904fa0b245908ae50f2a24944958c6516b2323c8b9819f1a2213940fb84b31bea1b62590c1c702ce060435e4759838e059c35f86bd00f245447c78ad912ce27242ca86690eb22c8429585650f2a4a0c553892b124637ec58f842116b2025c52d8649033e2d7491b8a4296431d642ca8ac1065200843348b210dee2c740b480ff01fa022c08b8097152e35b4492892b124631945ac8cbf0426191c6718419154e11ac60d84e4964319a41648ac10b36167c5a28a9704fa35b44958b590c92191c0cf841903ee11ac6fa8d1109ca12cc36c47598b2a2b044b389c9087e19a4590856f0aca2a5c941875896431c8438f859515820ca4010898b139210fc334859b168a2a5c37c85431ada0b244928923125a2f5465f88e71642025c6718181154d2c8607d80fd00ea053427e85ed0be60ff42e38b20a2a34c4c56d9151262601e42cf836b14b145469898ad1038e059c35f86bd1f1e4c4c56c807922a21f9c3e086df267600845a28215144e29bc8e082f9124624b49f2926119f62f2c473852b0aca004c0059419957e2a942e08cff21ca3ebc3e5941787163a7aa0ac5a11639504e118822d03ed50362e09182a7cb1c5c3348925125631946d68b590e92130c8b9c6690e2e084c8b94d438e2e18944768c6516f6245c3238d430e914c4e03c8b450df24c4c9edc227165d4c7653682f914494c4e0b380790b2a1f9c2d08e2ca5d31be44328273234e1b6c25c87389f1f01e40e381670d7e3e3c94e92e89f1f3e3c0b38079038e1af435f92e923762b6a974c1671f1e01e456d92dfa7ca43027c7c079038e059c35e86bf1f1e4a7401092af863a0dc42cf8b45031e09f485492990392095c12883d70f7208da94ec31d06e2166c5a285a1239b063c98951bb804243041b8859f168a1ee40c7827d21524d7c94c81c8a2a3165403c416b8aea0c8c044816b1c813e3e03c85950b3601e40b387e721823e3c52c9005051e27b454a91eb0aa2167c5a28d2500ea46ea7c7c07902ce1f9c86081c70d7e0c8c2cf8b45031e449452c4f61a2a219961f6929c8a43063c02144a7a356470a03cc1c7159e129c03c8167038e2b8c35f86690a422b8433292e90f292ba655e8537154519964918bcb12562d6456b8ac5250e2aac38b8c8f0a6e345457487ca8a43059c25381c715c61af433485210cca1e54562855113e514860e381670d7e1af45718079094e14843348565145a3d843cb82e7148e3dec05985d90bb601bc02a4f61838e059c35e866589de1992290c31d1ec2148452f4f6189de19a49578665924a3194109866515b9347620292488a434c948e144a7838e2b3c56b807902ce071c57186bd0d7e19a42538f610f2a1e5c29085912559148629089f30a9634727b0cae10e2e2494495892318ca2d645e58cbf0426323c3e58add03022aac5748fe31a3b164454d4ae98706067c04b82bd21b6291a253c59102ce01e40e38ae30d7e19a454d84a70f2a1e5c956854b13e614860618a4705ce148451644a782ce2a6c5708079038e2b8c35e86bf124a24ac4918bd516b22c9444e8c8f0832129c2908a2d15d22aac68e901713e53476194816f0aea008407f807520d92ba62de89d1131e179c282855d27be4a7404b8a47034a06cc98e4521863a297ca078ba2835f37d40fb41a585ce0b0203cc167038e2b8c35e86bf15d201e45678ad70cd22b844b5898f13a229d45628717035e28b417c91c1124a24ac491892d18ca31c46d68b5917962c9447382131e2e227420c8add239606943e5838d071614845558537102e20647d7880c8a4313ac33241a58b7a4a1c0d287c70aae360429341af958a29d433485210f2a1e5c96b852b0aa214dc16f8a47035e27ca290cae1158a29d4492892b124631945ac8bcb0426227452f93db083227cc56e85210b7a1fe2290c28f09d6470c020932506c6082c596830b069a050405b93a9250e155c29041af955602340108f6080f3071c56781c702ce1afc35e8ae315d201e456b866915364abc492892b124631946388dad16b22f2c1098ae1158a1c5c78b8a75145a0be44e8898f12d62b7478e91cb101a06049438aab0f96205c872838b10310606277866480f32b5c567866915362b8453a92af158a1c5c492892b12462f546d68b59179632fc44e8c8f14be))) (q (q (ReplayFast.packedGroup 6 0x2d0e04082e516853ad62bc8eb4a93b1f6c80f828308be1dd2a4dc577292d52662bb83270f6d450e3c4857722853e5e30a86e90c6e18e41f18f96a92f0cbc3db54958ef21ddc2c792b307c61bfc31b5493a9020bac4eb54918dbe1d22a47c3e3291b4d1c87c86daa9170cbc3d75489864e3ea2a43ce9f0be5521630b8636a2c70cbc7d441718f121eca079c7d90ae61edc07981709db71f742bb8eda8ad71e2418787ae83eb181c89940f38fb2137c2b580f322c505c63ec84df0c220484959817100b2015c0fa87750ee61bbc39d5483850608048de819d07be08cc70d460d850607fc0e4825904ae1dcc30683dca9030b8417289dca8ff2b5c2b385790ffd51f608b8092a8f70cbc3d954798102420aa3bcaab250e29d481d89f2a8eb28545278a4d14a629244ed94738b8240eaa38d46728e216eaa33c49d28cd51c6093812107bd51ae71785bb28cf12543ba545f86de04943b252f3a50e4bca6c2ca5f0b363612a2dc59f168a407411987c09b0b297c2ca8a5f00f2361485792af0f0e50e43d2895f168a08c478d8a58a55f4c3c35486b10d5e19a452d8a570e2e293c4fc8a4b14a6292420f84cd04da473658f89150e9d3bfe52c86f1288938c64af859f2039361652f8595239a297c03c8eff0f0e38c435d86b728722d1429587ab0f4a159c6c28a5a9c633bfc27780790f0e38c4957543394aa27e45178a4914ae4f169b98a5aa55f01e477f8787239a50e42b394669dff01e43348eff0d761adc52b8a5b232a295277fceff14be01e495786b5278a295c52c90b328b54f16a2f8ad2a55f4abc52b4eff94be165403c93c506321aeca198789239a297ca358eff287214ac3d28b451b0b29546c28a56a8df0fec266808102b231fa6c2ca4d14a60094525871707f6068436f87c12826067c64788fb17aa13f46c28a14a8db2d142d0859f063223bc5f7827d1a2e0f7c1ce8172a8d7295403c93c50d7650cc52b8669232b3b7c38b89d328d6292c1fd84cd232a293aa35ca7d1ac22a7a4e9ca7715162a3c83089d2a78b50cc39e82b5239a01e452f86690d8210fc9e2859528d14f163c484ef1c634f142b18e30a8d3295452b945d949a29648598a1512a6268452789f92586294c524871704da0bd429685c1168a4ae481d910b042a0ff44088809106600740ed885b10b22f545e58cbf1eb643940548ce29d9b15e4766543380f250cc35b8a5aa867295c03c945f28ba01e477f91cd2866519e52a8a15149a27e45258a5310ea276aa2fc079255e517635a8a5aa55f297c2ca92af14a950d61fd82baa55f293c5268a4b286a294a8e6ca5f00f219a42ca945f255e1aec8e6946714ad4abea2e8a56a3cf0c94a2b88ef0fa24a7495791e7168a300c07791aaa8cf1c5c5278a4b271a294a8e6c079064a297c3c394390b3e16845a28567203a4732a32c5c11775518e38b8a6114ca4e3453451f5a8ae23bc3e883210b42479c5a291f5012646aaa2ed45d14b151063e79440a8c32a545528ce3157d517e03c8a5f28ae296aa2ec07914be515c8598a5b287a516e52a89f9145e4dcc52454599576281451d937314d1515e3e690a51689515617182fb13b1514e5ad8e42a8a32b3c5448aab274e3582a27c2570391513638b8acaa89737d41048865228951262c7893102124d0e02c9342a7f34fe44f95447893a1c4a6a1cacf0ece350a1d8c3b10c8d511630a935ca88723f465a8a8a9ac30fec2978d61196951062b98c788fff2b14555852d15c22a2420f84cd0ffd50fe2bb8ecca87b1e24a1dc4f3286d03f60b7857701fa44ec0a283d8995b0fec15682ab00ea05f4656543989de38c42915437851a320aa1ac5c1114550ce3c3855f09de2ebc718c51f07d238c2621c531188641b2a18c2e3145538c6718858ea85f064411b542d96f622420e3c083038d50ae9378e66a853296c4fc8d0d1491509e55f815913d94b160c992c4a84b29bc1768a40a84728ec51a8a131e122762a10c4bd09720fcaa0fc1911e3518be3bf862f0555507623f8930a83704ec0a280fca5e30c74978541584fa0f529fcca9b1556405c51653138c2a42f296fce2f217947064e093f9135139de53f8ac719222a825d4ca57149e324452549d395262a2c65a8a7693970ca41ee47658ef60ab236cc77b01124af235ec4f3175116264e9850e838f01ec4e541678252057203cc1c70b122b242c481c702ce1afc03c8acd0b2a2aec33486bd1cee1e544928bd50db227a4511859b1e122a4236cd0c1253a1f9a35ec589038e059c35e8079159a165455d8acb0db2288c96f83a901822584334859b168a2a4410a86f90eca150c1648925124624b45ea8cbf11ce47040c08aa0a5bf1f9c52a91bba82a2ba236cc079038e059c35e86bf23764b7a2c4c6d90b122b6a7c7cbd51e11162603c94150b112c8631289cb0c4516262c486d98cd201e47c786d91642166c5a286f926252c8659086d91f1e01e4334859b2627289c4f68d3d152939be2a8854b151d2c8636c8f8f00f219a42cd8b450b2a2c847378795124a2f549898cef200a285478489daa7cb344427284b30da92c861648b20a2e740148a8ca1513b63c245264e25810613e2574c59f06d61f0236cc6d915d22b6a68bcb450f7209f41eb4b8b84a20722574c6d900f250542c44867927a1f2a2c4c16700f20b2452e8b450b12187498647599a2e) (ReplayFast.packedGroup 6 0x430a907c15901023e3c2f688391902034c099920ea9cb36cc7844f1594160bd478a54e384ca1d2a811c0150022004c81154e1945a133c3c98bd7158a1f945558ad7153629d44b5898f13a24e9c5678ae1250e14b4335910b0ffe370c7dc842110e2330c47e8039191e025c5ae819f148e1e241488ecd26960b644f9876705be3542a3dc5790d7651eaa6fc48105a1537624086dc9f7314b43358dc30842238c48c893d220a485487288191f722032a6dcd9f288d133e3c98bd7099e532e3e6859f0b420dac63187c0a69b187496f4c4f8f120a4416b8c4f05b9133e5168aab158a2b5c54d8a75159e4a1c26794db148d133e4e8898f12d61cf426748bd85c221f46618387220e0b049a6850c899f0b841c4852d1146532c471893d0bd64c4c90a87cb0e3e206445e84cf20d2230c5929270a99736cc43e8cc31eb60e1c883850d0366532aa6dc789250e2b14555947711460c6c54486b51bf9071e0e382969f1b11fc7c692dea9b3015c083858f1cae367c1a684810421535e2b986af0f6d534e1f19376a9a315cc4994bd797ae29728fac193232b08040fe824b03913e6e30a8f9a97af46545eb8a1514be479e98790b323ce47d25ebca57172e46545278a15149a294ca6994d114b6177c5eb8717200630840cf809719c623545ac8c8f0c92297c52a866929ab512c52c54d3949e2934529852d149226844a98b970b7a28bca688a5b0e2e0e243e5893d198623f46718d0f175214344ed842129922d744fc86770c915346a2b8a5ea99f02243828de6a99b1b7c3b65195a32a2972a65c1b1138548c618b9230a98b0cac35d87b6a32b4654a60c59514bd52e63d687b70f120cc287bc7dd1db605bc1968577255e1adc013913b01fe015404a827b073643daa31c32b28c6407a9edc279298138663ed832b050639342f181491c31234e3b988d30ed9465652b919514be42cc52c534b8f125312957c32d0af241fa8cad4b90b7a0a549ed8a4f14be296c5268a53149214b4a65934b056a46549579469a78a29628caca5314b6293452f8a4f0b7a29548ca8bbb0cd65324a34534b8e2e26844a98a2f07120b848c1893d10fa330c1c382bf058214340d981b12695532e5298a4d0b7a292465389da9d273a4c52c54c98af2008435d8ea30bc6051c09e8e02a98f0cbc6a054c58d76449aa54c6a92951522e3e686b72915530e7ad8b20892f125c27254c18d6e1db2a5fc27d03222fdaa5ec411008552ee2cb90289c8b15d426f8e44a9732e5c52e54a79d62520c7128b32a9071b8ca36c18b0c4940ce2989032a75b16549d651658a9e4592925c063249548f60a4923c8f7f1efc7084e7986de39e29f8c6f927e132d63378cb4a59f10e496752518646494299fc73d267d42963e990a5194149c616080a7014a49c2782c6291e09162629685889ac31a046b05033801a40ca6dec36b1b79518e3ef9482a7f719aca314e5985ee39629d6c7d128d935e62a08d788c071654a5341f58c0607d268bc0371a2d49961cb93ac9cff0a3c73f524b800e492a91ec057247942267d492648f7f1efc8444e79807a39e2882c52d22093c8e18a8f22a75f0e5c9d74b1589e62c529cbc67127f54c2e0209396a59f186c9854f3b8f0e4b3a5f0c54917c132062a28c809b3314e46cc4eed83823cea771ceed1dc550463c094109d4f00f475354b78a5e3242854c27d21514cfe320933a8aab155499f4b178f162c5a7b9c4e91ee5524e336879aa36b12748da4ef38f1e3bca5c9c78b17253f1e3eb8fc6a5630ea4a494af3852a2bca8f7c30925612c063c68b009f9b1e248f7499f80b63f321bac613133d04de3eb8374822b04dc08a4037846a00da5fbc32917ed10067d98400a96b1d3ca59c5e9077151d6041906ca873018c03283ba9e8b1bc47a253138b8605442f650ab8e3242ac324521587161c843e54d858dd24c4a5cbca5f27b629642ca8b971b0a43043dc92149b0b361452f93db14b216545cb878721663784a1c93c50a56159c52a8a5b149a294c52489db142a51bc525544982b202041fd8c7ea42b13bc30e8481242a1684a244de189de1e1c6f04b97a7b6297c52c8b971b0a4f1452d8a57232b29546c69194a78b18543788637291e18e25cbca5914be36149e290c1172e0c9c2bc87b3168a1ef43dc877b055651761128b2e972f297c52c93c521664f6c93a8a5b28ba295c5298a4f1492276c51787170b822e5c8c1545da87a29629e2ca5f14b242cc9ed8d85278a185437886370c7210440be93e528ea11942bc8a5b12221b5c38a83e108e2005c02f8a53149e29244fc8a2f0b8209b48c18bcb14ae285417a867710b2076a9e2c43f14be296485993db1b0a52cc2328a5514b6295c52489f90cd64f14a2e54b394be2964a3ad0b328e951cea398a14a8971854378928d0c71119619785790f661ddca2586f108ca18e2a25c32f0af21ecc3c487770042383c859859f168a1ee49f2944b08e652c61f186daa95f28844eb8a13295b027c67154ab93d627644f4866b16ba19226f0c5631bc133463c38cd0a7b7297c9ed8a58a94b1854a5253db8dd61f343e093db168952a63e686172949529e2cf85a1168a318c3e0822d09c31dd472584e0a94b167c37d8b3c96b72d6c32654a38cfa2842a50d4a10cfa19d450654a1950a19dc4fe549f832608040fe82770391510e38b86752885)) (q (ReplayFast.packedGroup 6 0x242c373417b8a5a439490a8f5b138504be097893d23061f2c56494e7147904be550852d137a2584563887d198639dc28686bb084253ac51e878906321ecc2bc903b13d1031e87f88010771027645284cf013a29b45328a6912aa25e44d28a711e4a19ac2e0852d018e27ec0c488db11c6246449e91050f9608f4371812f010638942f688cd02220a72097c1890a5a17046e1842116662054406888906ae04bc58793970352090447d890302f631c47ae87ea825f04c40978ce311aa23645ac8073117d08f6296866b0bca1d243a588ed11ea08f41348cbf17ca338c71281311d3d236e335852d0b82370c21087fd1b66330c47e948311b6529c7128ce3272e3edc4088b0f01461fc2063c09d14ca29b42678a710cd62294534852d1e4a17046e1842127f626944aa94e10f262f5c0e580c711c6246449e91050f9629bc1c1846513ba02040aa894b0e961b8c40a888906ae21b48618a30929708f44a587ee82ab05542f6494b8cd6062ca41821911ee0a7643b829c818f26944aa8cc311fa338c647809716ba067c3228a30813b2294267809d12b626c44bf8aa3153e2a9c3358717018e1d16266854103421b843a288ab91c624643a783af0b8e17149fa90fe875f24f448c88e3075e17c23a2c54107f605c66d984f6818f133c04e8aa715461c5c3358a9f114a53843c98bd702e2225448c893d018e2a9450082f504da452c3a78a3705223ef41c194b30f95031e53c8745018e49d23a2ca9f14f205c449e88ab0b8a072c48c88e3112a2a9c551871712fe26c44a5815706aa17cc2618d0313c60bdc3a289969a071aec01085792265252e54f85c50b8e2a9c551866b0e2e3c5c4bf89b112b643fc3a7874b0bd21b8ca0c8e9f08ca0e2c4f182f7077122ae54f80c7053f329c4f14171954e2a8c33589b112b61ff442e8871290605c450082f5031209b446d81db053e2ccc4038d51003905c65518aa711fa323c0cf8a790d7605c4010832f03fa07fc1158b4482e32a7ca7289e2818f1194552409d914a133ca70809d018e258c4c38abd0a5a17048858171141209b434188ab1bfa238c48c894b220a33cc38e871b1a0537f61fd8189213d22ae504868304da062417a85c1221614b44e0898712c622ac44a88e3220a252c38e871b1a06189447688f511ee32fc5f2883f10c621dc0ed8dfd003a020487190c91e6937f650482f51382261c4b18805100e2064599815106a64d4a681c6e30e7e268c5bac1510be1252e49e89190d0609b42e090e50f961d3c686838b0dc63a7a455c68304da062417a87fd10ba21c446d90df03b6020400e91b7100d05c655e85c1221614b44c38963039605c4266868100f6238c48c893d220a17c40a883af0e3a1c6c4d1826b0dc633ca1d7c7cb075e1d3a03dc3fb0ffa36cc43c901b09f6113403d801b100a1fac0c18b7482e32af42e08a8115a2119481d89ea818f1e4c5eb8b35013a19ac452879317ae14b481180c71156170438b910b177605c4471884b1f7122ae6188bdf193d05c633587fd10ba327c0b8899505ea3f220b8c8fd191e067c6618ce3012e21f4335852d0b821c5c6e1842129d605c4a7289f713aa1e24148831b05b105c617a826d031219ac29687fd1b66217443890df294e076c0409156818f229404e866b0a5a408c3c98bd7018e05c447185c10e2e442c5dd884b12ae3ee20b8c52d0cd61ff443c8cc311fa327c8e08b9902e2338c6478097033e2d743228a3282e3107c6cb40c7914a0274335852d2046133ca70879302e2238c45584650b821c5c885884b1f72031c48d894a932f0bdc335874b04ca483a48dc52d19023f5428748ab923219ac2969023267e305c2e0910b12ca3ee20b8c66b0f262f5c3fe8cc3193e05c423285c119c61c5c04b8cc30a5a19ac47e8b990c92067c32288ab1d86246c60b48ab91fa5394a5546458f120a446814171a67e17044e28cc30a5a143c47e866b0c922e643fe8c9f0d7653945ae8a4113da1e2418c8dfc813b2294a7084cf0f262f5c569928302e228340c486710c8a52dc04e8b748c8b0bd45609283221614b44e4896715a6265c44a88e3127a2b644e987cb0c8a266c486848919fd1916338818905ea14b42f288ab11da23d447b8353197e2f9443188770a1a3ac46a886451666455c93149978ce20bd429689c912ce36cc42e887110fa330c47e8eb121be338c40b8081012e53ac8db89ef1486201c18d87890522007416c819f24c505c626788a515824a0c885852d15a627244b381cb02e2238c56c8f3725023634542850d07f6265c46888d518ca2f54665862316ea406c224821f1f693cde2679283158253842328d5313dd119635d846493a70e0c86191ae82e314b44e4896710fa330c8c9850d150a539421086bb13de53ac197857902e2290a452c4cf29c21e4c5eb8a8b152625644d6897d151e298c5488a970cd6170438b89d3087e53b44ff939905ea09b466a86e3114a225448c893d0e9e439490a8e9f02ae48ea452c71719aa1b8c370826d05ea19ac3fe885d11fa189c79b881707fe227c4528819006a0e341aa8c7699ab33542f254ed952e1c5c2e0866b14c626b44ac86bb152a53a449e883b10fa23f440b8c8f033e53ac51a878905220c643d982d505b214ac2bc839f012e278414482f702b2005c06854eb87120b8493854e9a3061f2c51a94e78706) (ReplayFast.packedGroup 6 0x485488283af221625ac508898f13e6131c87f8e9f06a624820bdc001000a24f4097809d0f262f5c0bd940d0a5a238c44a86430cee237c4a6897113aa17043a34643927a246447184cf0b8240ec49e89d90f960a444f683831f79133e60b852d0c3e030446f82f51a1a09b42e090e5242a44143a7910b098e408c027881912161b9c01787e910e6061200fc38504ca0ee2000c001000a24f404e879317ae17043e58a270712185411e8a1280030274002893d0f262f5c000801f0cea05ec04d8a4715ba1e24148824189e632c20bdd4a925061f2c4e98ad8803f0004002893d11c62254097809d0f262f5c0bd824102b20bdc04081cb0a5a187c3c990171186233465f88211f8631d487180d300c2007c402880b10322414349826508cb0e2c1dc417b813a001449e940d0f262f5c14e94a919ba1e24148805f117d00060978001015314b42e08dc4800304bc04e81cb000a24f4471879317ae0004060817b11862dec65f852d1f8602a20bdc79317ae0274097800511c624f4000852d0b82439490a8ec31b86408c210881d114205ec49b44018f120a4416a429d948e017c544417b800a246404e861f07ea10040bd8ad9150a119457040a9a81a170467190e50a1a3b0c90a8421009e204c3248857106a06d400180a881374a1c8c14001839614b4120808105ee056414e88c3119a2dec65f882110ee3f0c0008c8101a6026c00f88050fd619240bc8d50853b405c120c5c10f9627b41c48615047a27620bdd4a9018b23d456e4005825e02743c98bd71b6621f466188fd000a031412089fb0cee05ec53842418cd229a46698a690a5a298412091630af20cbc3bc877b29921704671850d012e106445e8e03295253640bb424194d227742e090a314621e2414884f3196229ba062ca690a5a26944aa8a170b82338c8c9850d14c2106406289fb1f6e405c4ee805f14620b8c05381ab014a0afc1c789c2818b29843578097018a277445e817ba95229d2062c097013e133c5184005998604bc04e879317ae090439e817b144214b42e08ce32326143404b8a1908321abc002867713ea22f444f94ae800b330c51085c1232628644a7897313321cf447e861f0c8627d400289d700be4dc2002c8fd1f6e09b42968cc30b821434210919319c621746d981590602026c873829d137600140ec80c509f5190e6618a210b82464c50c86af0a5a143420c8ce3012e23f445e84cf295d05ee3c98bd7166a090432286750cee04bc661887d1b66027430f852d1862190c4ca85c10a1a1084a7588df202e05ea321c12f198614b412086450cea19a439e809d0f262f5c45286430b82338c2868097083222f45198789052222fe2798cb1150522f619780210af2380c7fc847102ee104402c84e4914b04bc3228db3013a1e4c5eb8643202e276444fc6170479190e29682e1198621f42e08cf90c861432322c6450fe71e4c59a8bd68c8b04bc1208cc3013a1914669861f114a05ec45e87f2830b2014406801d030a076a3f9c8fd11be3edc13682f5198614b47e18db31862217430f84f71eb6252c44f87eb0fe600b40a88805106a007405481d91eb226ea45ec52d1b6630c447e887d05c237dc8c58995117922966d9901682f736cc2968c31132227542e0817a8c8b04bc6618cd30f262f5c04e812f17ca23f466188a50f120a4402f84f31962338c9ea80970c89229604e812f04821cf42968db318621e4c5eb8be5114a22fc66eca3308ca290245ec5c1071222f245fc8fd1bee330c2968fc31b6630c430f84f71eb6227c03188be97cb36cc80b8be499a71704a5b4be59b6614b461888fd198621f44c885c119c6143404b842129d6133c4ec491f883e3a3244fc7eb113e001420084cb1b0e247a4cbc3f50891252e30f80051f6e37dc46fc9fd00be27da45fc8fd198621f41c3864917322d5a322c19f0c89090604e88df0f262f5c59a812f198621f46d9809d0a5a30c412088bf114923d63548f9a848304bc2968db3013a0904a54901713dd09066d98ae119ba1aa412048df945252a451648bfa952272494191930a1a2a14210805f29d6290a452ccc310fa274494392f30a1a017c21094eb148d09061fa8f9b15b904be04e879317ae2a4c0978241127a1c5c5318a8f114a2a6a120c09d152604bc38b809d025e298c54d8241152619dc4ff944314ee1cf446f88bf24e9237e3c98bd7151e2a4c33b89ff114a250c400894111ce510c53b85c10e7a286c4be89590e8e278445fc46515291d1e17b81590be21d1c1dd83b906a60d541c69416914b1704a748a94853b132c74485ec848302743c98bd7152604bca218a771536298c14e8240899f334c3224241a4ea090214ec8fd10fa2a4c50d89ad12b2017c51a881729d5090654785c114c627840ac85ed152a237c5e594e8847b13cc19d412f952e52a454d409d8f262f5c267809d133225cc4a78a25143a286c5108a17144628a4335852d1ea617046e1812f11c63ebc7dc412f884214b4335894f1332330c47e8ce3191e025c0cf8b5d14261e24148864505b227d46e893971f6e439c9ee409d899e53843c98bd7114a02745638961130a26f45508a6b157649eca268acb0a5a442c0978a070cee05ec49e83af21ca485495b8e9e82f709b433b910b0a5a36cc4388cc311fa14347db817b127e25046d688e70e9644143f488150353)))) (q (q (ReplayFast.packedGroup 6 0x2f5c01c823d0a5a0c84147835b11e6191456787f315111916190828f06b60ab473092af28fa0d3432293ee8fe719bc65644cf800200e44798add000200e447984cf15ad191647987db05061adc1959470899f00e400088f315361e4c5eb8b350072133c11e800111e614b43ed8a2d159e4a1c34992af15124bcc1fd866f11a24a246e28c6505061adc38a94cd0c45133e3c9817b17ad00e601c80010f262f5c8f38ad70c8a133c56e4645800200e48f3823d15360c843c98bd7051e0d6c1568e61159e4a1c5708a47274e19ac3ff87f30c8a4fbc508834703560e0c8c347f3a8fa27cc58d90a30706330c43344cf851e133a349ca47205e27ca0c2d1ff0f7d00e601c8185157e061454a80010f262f5c4778b45045e0614349832b0f7e0e0c19685c10a5a334c49e8db319864d5c79146938a5a1f441b083d707be0e0c0a685c11b16334a0c2c001216600e611e8a9b158a00043c98bd715ae28b4567896b250e27444c78ae1274e2eec5448039148e40bc4f9832d030a2844322c6bb15362414a6487b31a061de469640398f120e5418a8c350802025c0cf80391b82323a11ec0010f262f5c11e8e61032a191435491810eee1a4c40586fd081618da322c001261e1e4c5eb823d1cc20654190828f06b60ab456e835f221108f6000823d261e2b7435486151b0a23d43748f970fb61aa4141949d1dea1dd211ec001261e2b74000930f15360004987823d15ad0d7e27987f284d30cb47d4423d80024c3c562852d0f262f5c0bd8a47274e2b844c789d1250e25ac5168185142208f43bd902f1af227cc8b18a88830b14b417181ab0cee3a0c3248dc51b86027c05388fb1202240c5ac842117aa239c431893f1c4a44146e68819030a09a4406423d80024c3c943879317ae1ac411e90290de60d7c8ae83830f9624f409281211b66330c9fc8eb525e508f630a8639032245543f991d70086457470a81050732015423f90bb0b1d000611e8001154909060c9928a800308f4000879317ae2aaca2b82410c3a22f211ec001047a515c46f8adc847b237c56e88df0c8a1e4c5eb8001051e0d9c11e83ed12422534083810526da4fbc0cc8f43008208cc1c187c1152a2cec5f283a513a6016c2728c4f1385334e2e089ba989f44743d487a715a211c4a50938e97cb191446f89210f262f5c000828f047a2a543bb830f17ba4dbc04b8075167613e44618cbf28c12cee2968abe92431e4c5eb88a5000108f63c98bd700020d9c46f8645051e248411e8a95129a04149b693ef03323d0c11983830f82274c2c5852d051e1e0c3d189c3992e01d42e089c293a72af4a2c8ac0938713e44618bcb13774cec3e5494d851e39fc1a68041007a4fbc9ec49218f262f5c452c367051e229494548df80021e4c5eb828f11be1ddc65748df929a1e4c5eb800111be258c14784cf28ae19146578481124201646cf82d103320a142de8885260e0d9493684990e2a1af420c843d0d6a51ac3d18c9700ea26ec5498a63152228d48a589fe937733042968abd14d22aec51d914b140925363c98bd70002237c4b1828f099e25324b1c729041a49aa4a6c4810002237ca2b879317ae0a3c490805905a216f4442836524de126438a86bd083210f4a64927512971434661893d013729d404d8a46924301541d292df007e2cb246fc61d0c8a237a482d47f159d237e3c98bd700020a3c45e890512420aac158832728fa0d3410588de92430d8c46f49058f262f5c147890503324fbc119823126320d1a482c18f11bf511c45fc4f309024c349a3931519bd22f61478367218222f415587a3195d22f614788a5033208cc98c8e2a914b063c5a248a18dfa2cda439c03d032a2db2405c3650086041473f46458c8a1e4c5eb8001053a2b72322c79317ae0004322869391ea1ba424c933516591916000879317ae0a3c30a87f1053a133c3228779148e1fcc5968383101621cc16f8b350d26298c54b89ff13c2477c655889090e70d941479125055a0654884480b864e1faa3f9c6150de611e446b93768fe31ac419291b28fd70a3c1b29125055a065404480428d2714b43f28ad714ea4e9c943809b127a330c85192f313e61abc1938e0c8c8b455465846438de6358a267c789195d0a7614783670b424a349b642418c2a1bc4946809d8c7a0b2431c400180022aac000809d0f262f5ca548aa5035b1854378833f0f7a2d14105931b263204be2c6834a800b19d484d4001813a04bc0008a2514da1e4c5eb800515ae1c54a54933b0c2a1bc473186d6800b2af456b94a915a600142e0910b0a5a27044c38963281a0e24170893d1282250c438887d11ce20041c391070582441484c80a5102209040d687f08483258c4c38e9f0bd5001651f8fa10522090456840018f262f5c04e8001000a1c549d38add11ea1ba458640058e2a52a499d86150de21b5436b83e304162cea000c12f013a000453a8a690a5a52a453885c114de001453086751b89001637886150d5e379a000c7f3000a24f43c98bd7000250345138a1302f71e24054c291195d000604e8001025e05ec14e94a301510a7621f94a9294202a20bdc12f0002001449e809d0f262f5c0bd940d127a0a743218a110cee133a321c5c10f962b745708a4713e60e0c30a86e920b6246c04b8c4e899f24f448c88e3099e246460b852d127a238c44a85c121ca) (q (ReplayFast.packedGroup 6 0x1f940d68a5896770c9c6684921876204bc5cb85bd13d6292c4a088e714b6294c6a58a4c8fe70ec40978b970b7a00043c384ef0fe6158c35d8c4913a6296c4f5893d107621f447e8b3b14aa248416f87b2967704bc1d880010fe6158c3c38c4913a61aec8428b3b0fc924865268a57113a1064292809712424d841604b3b94b2185446f49eba5964cf43e549d38d7622961978cd08fe722943f949c38d620c948fa48a5825e29640978a53025e270c5cb81cb076216f45268a5514b6295c6c688a51491270e35893c4914b1c5c5258a55145e15041fd84cd23060ebc0d0894110f21b8437188e7089a492c2f843b187621fce0978a5e8e8f254c4bb89f913b619dc1368d0d23be05642a281550e9e457c1c68e9e8ccb292c84e89f8876304bc52c812f149200043c383b10ac604bc5cb851909de17643a3943714b6295452b87f30dbe187433247f38e2e285466a89f88e8f1854378866589024dda28cc3191bd50ec60978b970b7a00041d885190d82199418d8cd08ccb295452d8a531492292c4fc916513b51466000812f172e176c2ec87870632199428c933105b20b4c3bf83a304a6096ca6e46658632000409783b1172e1e1c27793bb0f661994a1d8a5514b6292452690050cd2254c4bb89a114ae292c50a89db0e2e150417b80810fe5199605992310a4a094c12d83e907da1b721d8cb97035b176430a86f1265504be09781ad15b90ccea508ad314121a3c540429d863235020d6c12f00020a740d6852b0ace158c99d83b10cca2a5456489d3116e0ccc53746658002158c2b3852b0e8e16f4482894111ce21921d8c12f053a00040d685630ace14ac2da8665152a2cec45b800109de4cec5688787076229bc99d8abf06672b6454189ed14163bbc1fd833321390ec645b8a6b15762b2c50389e914fe00640ac8301099a42741d88919083220ec9f4852890cb29bc55f94271dde17c23a3c0010ac6159c29584ef0b3e16845a2886506d6024c20c874690cb4cec5648a6f15a236343238c59157e509c77785f28e8f159c2b180250f0e3cec29480b700ae05141a5930b1bea21940e491008ccb1e1c27788f10632257c1f693bb0f0e0c644af84ef11e2158c29480b500aa0fc4200c4c10b3e139a0d6c12f053a00043c384ef035a100445f85bd0bb602dc29284190cca2b2499d8905127a23f44524665a676241449e8941128636cc47e88e7100219945e9874715262a4444e8a968e8f4cec3a389c3113a2b045148f0913dd270e55e89eb1e1228923a3cac712c226145358abb1596288c4f486470a8a1d1a332c6690c8e2b42200c1ad053a04bc00084ef11e2270c33287330a3a00049dd85d9004613bc4788787167610045dd87a715d2125c1f3846a97770f9c2374401873e0a443d984010cd2067c1288f43068e0d44537933b15a2289ca138649285a3c5259dc5bd14de2b2455f8ad9150627b48b28a0a8ccb13bc33288f09387000414887870632257c9dd8f6092bf0a441cf8ca2835b04bc14e8001035a21c44a6ca6f15924cec5208ad12296282a452cd7d15a106b6452812f00021e1c82185b509de06b43bf83ed0a3e4eec5a285870f7a081c1a6433785c20b020d6c001065e334435d81ad0cd21e1c82184ef0f0625342de85db27760cdc36f895e866f0cbc2d08b450b0e02540ba93cb04e60cdc0f980fe92bf4cec482893f1b5a4f9a4a6c4ef0a3e148c1f48435016201542cf8b451b7a1ee42c7827306824e0214ec617053924ce04090809243284c5188a3b19022762482d38713750a760978a95000213bc478829d025e2414490856312664eec2de8b450b0e4f2c1c189c292671e1c277859f1b7a257c3d28ef707c6163c1f08f3a9243241400084ef11e21e1c14e812f124216f49dd8b450b0e4f2c4a68383066224cc4e1c9bb1282239c55f8ad91a962a0a4a6c5a10e0a25343578407290925364828027000213bc3c3829d11e224849dd85bd025e167c2d08b451b7a161c04a902b040e0d2c84480f707060b7c04b8b35137624f44a0887d11ce0b045218d4b146524863c384ef0a3e148c45f83e107d202c477b858f0b3e16846de8e0b02ea257c3d39088920b1ac446fc5a1168a1c1471c48bf89de147c29183e91ffe163a097c0010f0e04bc3dac28f195d04be09787b5153522f612781fe91570e7c1444645846a0e0228bc49b082d04be09780010c8a145c5678a7515ae28b45708a11274e335436f861d117d21c6148878701660c6c5ee45178a2e46ea322c12f00021e1c32287b5158a1f945678a7515ae28b44b589d1131e2b844f9866b274e020417b85450fe62a24433c5630fff1aec3d647f3899a068437088ab1b6621c482c47b5a376000428bc61d0f0e13bc28b87828e8b1e1c0544645865e19143f28acf14ea2b5c4b589d1131e2b843da866b274e2a243a28ac48c8b159c3c39043195e145e3dc94071afd06b62b3878709de02cc7509152825f06b454d81ad0fca000430a915309de1e1c1af8a7515ae2b145708481274e16ec082858f183616f4097937727523c84a6386df127e52845088dad1a1904be5168a750f0e42144f9852b0ac602040ac8a89099a31fc1fa851707e500e6097931a800300e40008aab21662a92267c3df073243d211ed3ef068d00e6000803911e62b5c000803911e62a6c000803911e62b1426780010f26) (ReplayFast.packedGroup 6 0x58480a86050f59227e12687728c13316400091170c12174c2e8805515ba1ba430a905a8c13227c62c86a900021f646c68dbd00b60e946e086090b26165c959870b1a06392c1988223045a4e7c3d74dc18d521f642cb92b30e1609fc7254dbd800231646c6889f1b7a37042c985971a064aca6e0c6090d52445c3ec833100aa52e43d787770ef65254082870b16da2ff448883470c024882304c0270d52445c3ec857729321eb43bb877b292a04149338e0b16da03dc5fe8911068e423c1d2824d0c121dca6dec0010d521f64a4d802500aa09e4611859704f21aa4385804327b6064459581fa9b1b1aa400087d900b2015c08394950f5a313c39d85970c021c2c3b54c5980023164a6040fd8fba0cb407e4d8b95ba361e30a820b20521b6a6bec57720861b043d64d63a7562b226acc7cf2375354e196816f0aee03e2681c19527b13166000859518b200042ca8d0315b9345e30b833a9a07000430a8597256640a4240931a995f4c6410580370699328e31d82330c6d316654d8ad7159e3634a288ad6989f015c02c94de92430cbc72f48f5820e0a441d088efa0264aca387d209192d00060008a59025e42cc0008a5e8b0700fc01e8712899f159c28f447b92ca26244e2881a847325844c289bd103506b689b858e8003133c0008adc830312743874001800204bc26781ad047237842ed856308f61e1c27789eb195e0604134828f07ea4a2211cc4cf000208e462788ef0dda3f6211cc4cf0472000454d85830bb2176c65145838472133c47a42398002133c11c835f11de176c2ec812f0b060004267823906be23bc2ed85d9025e475c02a820d0b0e0d2a477c00109de3162267c1ad08f604bc000878709de1f443df8f0d0732133c2b189ea899f11ec000812f0fa23c340d687bf073213bc3c380b7072e133c20c93bb0a51133e09790b3152a04bc47988ef0dbe4c3c859933b15922b444268a82835b04bc0008787099e24846f28cd315ba06b447a4921800204bc2678921035a2b7266ec2e51aa106b60008787025e334c2ed85d9065632b42678b39035a328a669c32b0fb61adc3d74ca3958a0154106861d09022cbc36e86df0e2a2b3c57081a1151106b60008787025e0cac656847b1cbe1ac40d6856706be00948eb91950322010c08293bb072e08341a54921800204bc267892115b92f5e02c8057020e0b44108848f27492486000812f099e11ec1958cad1b3e2484651802511ea1adc5eb4cad8f0e158c6f548f5800213bc66f847b11e9328e00084ef0f0e04bc2678c130fb60d7c62cc5bb020a2fe2490c00109de1e1c09784cf065611ec2b386031cbe337c47ac3f129b64d72267c32b0fa223bc1b08f0d168a345c13e84ce88f704bc1ca847b0f7e248223dc001025e1e1c18a8c35016a0e541488f6b09de23d44af805508f610d42c78105275a16ec24a8499093a130435e85b50fb60a0c35b877497cb09e4438c1bb03fd19be0d589fa8c071adc452412f825e180c52c412f8002180c5cb85db0bb204bc52f8b450b0a3a9c02a4603825e19bc35a80010ac61e1c27787b30c060a3c88e88710f05180e09794cb0c062b72465c4071ded1ea6a00834c89ff2b5c5168a75142213fc5234603800219bc2b18787025e1ad43d988cb0c06532c16f873d0f522f92627c61d09024eec394909097cb2a6c56b896b145a29d450889d1148e4a2456781ab07fa33e443d8c6518e2179478e87e91219232e000866f0ac61e1c09786b50f66454c8f9887188562eea337c12f299619bc56e47b58eea1dac127828487e30fc41f6875a8cdf000433787870f6919be09794cb15ba180c0978001047219bc9d8812f0cde000411c860310e21d1654d8acf15120fec944466f8f9a46ea301c66f000204bc30188cb0f9a2b72337c0010f0e04bc35b86030ac62f4c452874511961f343378ac493d702dc6f8466f953627cc5168a750a8a539447188bf0b7a354a301c12f0d6e180c00087870cde1ed456e475b89de3cec2c7466f93d61d6c09786b70c062b5c35b86031536000435b88a50c062b141d8873d0cdd2f5e0ce91948cdf25ac4f98a2d159e29d45238a8913a202041fd8159071219bc8418c7f1cb22324264835306aa2d3c48686228c071f3430149eb825e2194490c0010e8a2b7247ac7870632257c9dd48658f9a44a23f9c08101a51ea620388f48eb7000409794a904722b721d8c3b114ee15144ef43b18a82153c4f042398f0e13bc30a88f50dd20f8c82d93892776163a0d6c7871a821adc45280250c2a23d437483e320b61b540e4875b03fd04be3f983b1035a04bca1941ad8fe606b41d88001025e2e5c2ed85d90b7a27ac49f8941128636b4473880114b6295c3d48d5905be08e23a3c47108de124c27242398e2e293402a8a53149208e43a347a9876204bc5cb85bd13d61fcc1998001035a24fc6d6892114ae1c5c3d48bd7189d1ea609787f3035a2e5c2de83b113d6295c43287170666000449f8dad124217643d48e3128521b7c56e83330c2a534c5f24c4f8f0e1eb4a6a87e490cb06b4000812f07621fcc5cb85bd13d624fc6d6892106662504473871710ca2f5e8578bd715ba2f96a2286df28512f5e8578efe90cb1e1c6f487af0a561f94a2588649243296c5248a530662295c6ac94a10e2e19920d6c7f3076204bca19812f172e248400087871e42))) (q (q (ReplayFast.packedGroup 6 0xd447058d5324fe2aaa079c0bb00021f7407e8573298a1efc079843d0372174402a820d165e1b7c0b086691fa61ec4196817a8373000407e80bb02c219a42b98fd30fba53143df80f30b264efc3bd87b11afe0cb436f817b80462b5c570928907ea350a0b0c7dd0ae61eb43bd8593277d03ce00080bb01fa15cc3ee86af0f5a1ddca6288ca8177000407e857301761f6435a84df0f5a1e2407981610ba604ec30840f3800203f42b980bb0d6a1f6407987ac82c3423c44f83a481e703cc2c98587223d02ee00080bb02c24c5c0008d59037205ec2c98713007a1eaa0bdc61d02f506e630a94bb02f505860dc81610176095411e836726e9095605d80010b2a2b741af8b2c837302ec00080fd288250f456e416181760a3c00080fd0ae61aec6248255064a1ddc3db87f10f9e058456e828f02f606e412d824d04ae094c0fc86dd031e11e438941b9874a041c65792b282f74c6495941618176000407e85730d760c943db87cf15ba164c59640bb80024c5c00080fd017605ec0dc81611ab218120dcc17b01760e0c00085950371181656b8ae1148e13fc50893a710fe19dc0d58c2483732aac5238a2d13e6390c43d8bd527f105862b98021065e506c30240bb800202ec2ca817b148e2aac53a89f327f2365439a40bb8176015c0bd816101fa00040dc93750c0b15cc35d802129360cbc899860f227506e60bd8161000203f43e791bb1c1e253205dc17b02c203f4000859501761aec9ba40bb800203f40dc817b0c0a16d405d805509a610a489b92d08177165405d4605800206e421e805508fe000407e859502c210a430e86bd25660fd498d86df15ae2b3c57093f917be37620dcc17b02c203f4000859526ea1aec010832f037105ee000859502f62b720b0c0010b2a03f456e84f30c2a101ca5d930c8297101c58a40bb8ae6174c08380bb0296058480a860b0f5910f62e98c4e84ab1e2428c41b983920a2207ec0012982000462c87d9037209541478e6106b60c841568605072a182407e802528fa0d349f786b7087903f676d80fd0d6e009a304ce61032a4aca302c35b16360f640b7947c84ab06e462c8001222e09541cc8395072e181432287448c0b00043ec86a900aa18143068e4a84ab3164000911703721bfc02d805721ee09543228dbc84ab09ec00087d90d521824611825523ae4fac1a3816d0ef61c2c70d87ac8dff3164000911703722b742c993bf0efe1e049da8f8d29bd19163ec86b728c6526c012460980021f6476a86a91db6009421e860d0eda182414081968c1b1bfc95946098d5223141f386388c0b0a04959443d8fb20cac306901e8373000462c8d8d0372445c56e861d12c508f61478d77068e041447741b98372182462c80010fb24ed43028645051e1c3c388843d074a164c2cb8365047a4f6221ec7530592016421e86bd0e751c460008c590fb218240dc86450e1e4ed4302871109ba135c02a8365051e041c1a6859711df4fbc9b64711851e1f6438883a51a061dc42c9859725661eae11993d88e230a3c3ec8711027618442cb85770f564ef2388c107051e23ba387c28f000250fc187870e8c8b00049da87110c8a23d45fe83a491eb000462c91170c1206e43ec943f1b7919160008c59222e18240dc874500021f6414888f500aa135c3228771050a08b41118dc08c8b445c1488f4f204a389c3228dc1869a16342c593cf07da0cea388c00118b2445c30481b90e8a00043ec8789052250fc47a80b9038a0b72302c1b918b200043ec8d8d0ad61c441d28059020e1814147921909ba0d941a68e6504524aca388c00118b21f646c69499051e06e430491171a061c445fe80551c961c9c81292b301264c2a388c28f123a1db41b28b2d0e224094119936c9b1b316400091170c1206e46c68dbd95362b3c5448a2d14222f844f94d8d8372316400091170c121f64a1f87449a070a14111822d068d2ff602c8605989e1cea0dccc5900021f6435b949b004a06e42e885d300aa09e430283250f6e07fc2fc82590ee5181662c8001222e1f6489486b7293606e42e885d300aa09e401286090c0a0e0c847926904a64f6c3b9891d03f617e411987ad00861dec0828d028c0b09e42e985d10d6e445c3ec86050f5a17e43b98775165607ec5b1c2330339181613c86b70ef618149ed891d17fa1dec80a834f041a40920dcc00118b21f6435b949b004a06e413c8b63064a503c1004b6398b206e413c805700021f6435b949b004a44a45b1908f24d24f6c0fd823325652d8e62c81b900021f6435b949b004a445c6de87ad16c604146c68e2f15b9363600087d927b61ca456e4b639b1a4acc01b8b629b1b09e435b8d8c9b7b09e435b877b0c0a4f6c48e911f17fb0414021864527f9181602b805b04aa2cac1a7834703f604145fe41b9800231643ec86b7293606e41478325281e23fa0dcc00118b21f6435b949b004a44a43028055256609fc72582330371181662c86b700021f6402c86050e7636f4300876b0ee608bc9594dbd820e1adc88b87d90f5a165c959877b04fe1db41148645069918160008c591e9e000462c86050706041c3ec86b7293644a488b8dbd0ef64acc1058d029b7b000462c87d90d6e1eb46de827f256536f60008d8d8fb218043ba4d03869a0d445238aab153628b45a189f28c0b041c3ec86b7293644a488b80bb0296) (ReplayFast.packedGroup 6 0x21b483c86970d4610640c0486d86be0cec03d86cf109a176c2e980f30f0a015c2de87370ea6197c20c842d0386237c0c0cedf154a335c0c08a94909b03cc03d80550b2a178c96787bf8b0e4f2c5a2475d89364ee21afd15501e60d7c34b875d15ba1204a6d86d50592194c35e435f8d9e01ec07987850eba1f943df87f10bb60d7c21684070d7a1d4a3dfc75d0d9e01ec07987850f7e1fc62f184390c111efe56e875d01e610f403d810702921204a6d8e570daa0d2438a829101e61e143f287ad0a561ebc2ed85bd0f7e1064216857d065e22dc4a593788f7f03cc8d185db0d7a126454d841729922b14a3b8a2c8ebb03cc03d93b515ba17ee398820d29b917e62fc85fb0f591b3e03d80f30f0a016c9c184bb097e197435284f30676070a03dc07b0b2a03cc991807b0b2a03cc367875d15b91eae9d184f68ebb1cbca0e92b28d9f03cc367807b262e1c94959871184161bbc36b46cf8d9e4c5c03d46cf80f6165407985932566313c3ae86f5090201543988e6680f703cc30d807a8c1b196c3b742a795564a1c5238a2d14ea1434698910680f70a9ca65807b15ba03cc34e860d09e63e32306c0f30f0a313c30642a781e6186c1534343944e02044f64341865a0392153c07b068203cc3c284f3054e1e0a1a0c6cf06821c4456e84f301e61a5c1a0807b17f20d0ca6d8b2e8e2301ec07987850c1a313c3a984f3020e3592306c60900a62d9c32f434181e6186c03d834101e5100612d8736868313cc3c284010f060cec1a0858f0b4218341f4871104b6095c7aa44018f0a13cc3c183410b42163c30683e90ea501ee03d80f30d3a1e1430d84010e5610dc32e440188021f6ca6580f30d3a1e143d58d9f17ae182402a842d04f61cb44694401a99603cc34e87850f5613cc20083e905a2163c39681050cbe16ec125849d092a1dba3d5c75d1c5e1d6e082860f89e62fe2200d4cb1b3e03cc34e87850cc619743968b2b09e60844083843d1cae0d2a0c0cabf15b2183c564407b81e601ec1f886cf080206043d5474587e22b72387c4371625060602d8d9f0d2e1c3c0c0863709320844975470f8e5e10dc76c46cf8c3603ca200c0f300f60fc42008adc887b0a3c5b4440181e601ec1f88c4f0802536c3ad44018eba1bcc81493bf020a43f43c086cf0b1d0fc63df87d1125109569438aab148e27cc4368a2c80f703cc12a807b09de0fc4a6d8cdf0c3610f47248400887b03cc03d84ef07e2186c12a8cdf29b61d74200cd9f08720fcc24785bb21fa4f4c10843f181e601ec277825507e210ec99785630c3610021f8c61b09de1e1401c88f107e210e497287450ea50fc619d84391e7501ee079861b00f61fc41f884f319be2c521f8c0f300f61e1402d80590fe21a8c02e872f07e212d42d08b45087a05d49e8870f0f06163c933828f1c062a5455f8aa514de4e1c5208a27169a27b23d5c7ab15b91fc603d825501e61eac56e840181e6016c02c859f168a105c9e89421086e44dc20047ab9c9200e4a6d407b84aa01eca6d8add01e61d76627875ba19e01523a9c6630cba096439b46ff8f0a1a940de8662847b1cc402a407b81e6186c03d80f30f0a2d149e893290f0608f4351825d885a468a11ec03901e62d149e885a10b3e095403d836b047a02549948027082e1bfc3a286590ca60fa4168858f00ae081c933817504ba08bc3e087a501ee358a3a2cb4527a200e41f9858d27961c4639b90788dff00e40798785168a4f443c1825500f64ca48d184191dbe2afc54a8ad915062b241fd86cd1b2d01ee079861b00f603cc3528785007210b437f8663037a0b4201cc59f06d62d142d08b1d041600e2322c5c10c89116e3d9845b03fd1c3e18c8e5a80f703cc30d80f30d4a09543c285a10b3e2d1420b93d126521e0c147860d00f61bfe5a283e90b1a19749e5873680f703cc35281cb0f0a0b441f981bd0832197c38a8a6f1dbe01ec5538ac125061914521407b9dbe2904564807b15162a3c3cf8c85281901ee55f8edf144e2a944b2807a8c8b3314a06407b93122a0c777940d0d0201ec49e460f9b2e2a0a306cb1d1afd18263318b2b0cb9095607987850c261a5c12a84ef22a61e0c21c86630cba1d6c8d181bd0972120439b425584aa1f94079835f0d2e184c6cf8e3d0b2f10b420386bc86bf03cc34b87850f5e2e84309857d064e531c75d84f31dee0d7c3c144b5897212d432e443d968a4f4499481c287e3197c25e866284ab095407986970c261e145a293d126521e0c651835f87c2468a12ac0f30d2e06e630988de82f703f402a41618fb21adca4d40fd8632257a079c0010176173c2778dd7085600042ca8add000202ec2e78b9709de375c1f4878725661d742ca80f31536106405483f1165e1b7436f871515122b5c4268ace81e713bc2e785951bae0fa42cb8d8b256502ee00094c1000203f405d8db5000202ec3ee80fd0ae65314079828f1cc20d6c19093af240a535c1ef82ad27de05bca3e834c81e7000405d87dd0b2a03f42b98fd3298a03cc1cc839702c201542e884d30c220f04959816f0f621edc3bb866902f61b7c9934161872e0e643ee857329ae05842e8805482c30e5c1cc83c109a60152079c0bb000203f42b987dd298a1efc56e80bb00021f7407e8573298a1efc5168a9b1fa6291c21e81b90b7a174402a820d01e602fc3bd8347069e)) (q (ReplayFast.packedGroup 6 0x3154585859b152e14c45a645ff9e7a2ba456e85bd0bfe19cc51f8a6d120a0bb449e8c5515d6173c2c88aa320ea2a4a575ce190b363cac54945ff9eba174c2e785bd120a24f462a87970f2a2bac29585911c6217fc5764f5d8fce0cfc52c4f3d95b62ba456e859515ce16f42cd8f3d147628d496989049e7b2b9c2de8905127a315472b92d71ada29a25a6cf2b16992ba656e8ae914b132ae2ec878b08661d4a576c797254e1e5416f913b19560bb49b3802115d932ae532853114c52ba6574833f0bea1f9a574cae915b12d3656085cf154d2ba656e8ac915d219fc56d4ae995922b6c9778ae90ba617442e785e70c8216f454a8989138a29045379425270e3cf455292ab00aa1c5438d871d0a622494491892f17aa2c9465f8cab1002419c287850d014e106415f881d1092215450581b7169a05e47a7c9af15052ba652c87e715d2161c5a28037045241441a583a5259e177a79ecadb14de2f3696b8bcd230539c63778e710ed93cee0ca86389e6f1a6c807484984da069c42483b89e6b0fd4334863e9e47191c5e192d69397058c4e54f218d4a340278fd30726d93c6e30986950cb93c561fa84fc9dff39bc4f0854313cd071e5ea8c71038e13da73dc7191cf53bd60d581d89d4f17a43a74ea1946e0b9c50e4e8d94860b9c5144ddba0d6376a744c225042116fe21085be9863305c618874b0e9241a487f4e7b83661922657c28d195d39de0df9244995f02bc6574511802a0044288897e8b7f16fc2864e67802a004483b897e9ccb1a2c34689fc9cc70fec65d4dc59cc62b7c6e28aca9cc739ec7f08a0e9cb72f7c56f8bf995961a145424bdf97f22f7c5434e579526298c51a8a910cda4b5a72aca4d0a86294a71ec6131f4d38de50c8d971445389e5268a5314aa365c5254bf98cfe2fe270dc42b2349386655e8673158138365b681910085170e2e190709c1734449204e0384da3c7a6feca5b1aae295a6fac3f50d7918c63788f450c6218f21bfc9f92586410208fc3d707ba475c8fb8235023e0dfa626ca530a5a293a58fcb1f12462be220dc4cd083633cc62685f0969b1a9c5a64df199322b2a3cfc79f152d32166428a810d162b4a6f4c0d1132103a61ed80e907ad379e2b78ff69bc31a7c03c4dd1862e00845f24dc793323f244ca427984f24e4a6e2c6871419370601b91b89b7b191c56b4af395e62bac5154db5a68a3cf44eb4d959b420f526c6c19103f1328e34c86131945362e1948e549aff19fc5644d6585ce28fa0a7c14f1d3d358e24385ea9aa710b41f94d43945219fc5114d318e22470a681c1951e3508ee2669355000a498478b86470476203420e8818998b2a7c65a8aba995f0c3416b4c858ce619e45424c6984fe063c1004c598cda19e453f4c4d82a243fa5b0ccf116c2471a624c3232365308e5db844c97fb47b43cc4bf98d1629fa5efc68115992f5e570867f159d2e6e13e83d503be08da318c63105911c3e30d870f00a92e5e0b18dc696d72b6c55f8d4715052d360de86609657055c1db4363851e4b641b1822506992c4e0ac89e886830d045674afd929644ea4b1c1bf051125362b88920929704840ba491f8c2a4342149c2931d0922f602a8b2b1179129e0468327094e15c41938afd05921eca48ec41f099a473247ac571208523be19293248fff15b43ff48df8d5e2e6a436c7090591213629c8677123d1d7620f81ab05de027c83990388e8b1cc488a46cf8f0a3e72349c1bf0632309c66c45fd8f9e1eb22ddca4b14b61a3c4fc4597896a0fa430444cf81e61d74164445b8f0a10e426788ac882f293c5268a2f2146276a1a0ca7514222a24562916513e50a9e19380e484ab0c9422d41e3823a05d20c0c49509c901ee079861b00f503863be87850866158c5dd85250f660384011407b80f603cc3c2818103c61a74a6587db172a0a9c2e985db06821e045d887af110a0cb41a88254868301ec15385d301e6078c34e81810bb6386402b878506760d04392907a86831b3c0f1425584aa2a6a153c18101e6078c34e87db0f0a01ec1af860910da4ed4396827b16d624742fe93ea83c713cc03d82a702921d14079818107e2174c0f186970d46120420b86531b3e511c36a41e380f60604153833b0292041c3a28b1b027a051c2ed85d301e61e141a08cb10902165c0f183e10c7618dc77b9029006e0cac87e83d50d9638da0f1c3f10f0a198c8d183f30656102c72f91d70b7615f41ea812503c603d21a0c07b054e176c0c080f302920fc42e985bd0682213420c8692909b0d0420b87448fe331a46a444178902105c1f9469396722b845678aab15122b146cb8c4d1a91105e24c841686831d14240807b054e174c079818102920fc40838b1b0bb616f421683f30932488c1a08b39166a28b43498aaa8e8b01ec15380f302921d140c045fba7de0d32153c0f300f60604153884d0fe217ec02a90b30d2e12fc724941d288d1fc63c2835f0fe121b621c85e2909b03cc2fd93b4854f060403d80f30f0a2b741f88395072e01549db84bb20f20d7a0c0c0f30f0a01ec0c0869d06be532c279843d109a1c94787865f0832067c43685d30bb610b476f8e57110a0a4415388b794ea0e24523489f8a1a28da436c5fb00a921360c086cfa9962b721afc4bb097e19720c0c4f301e60d7c367807b0b7a0cec42680570ba6176c0a480390e6e) (ReplayFast.packedGroup 6 0xca406f8d8b02c610a402a8277022a30dc1f683e903ee096412886dd14b10b46010832901be03ec04684ad06e238c4021818f215249dc800877f04fa4a645fb86a70392095e12c8251234e296206fc3290042037c7d08d7f0d661aec03c82d11a3a02cc05884ad1c760dc421584f11c3650448d2850705561ddc06a818f03e2010c1ea840304ae11842354e1b81be3e846bf86bb00f20b442568e3b08560dc405880b30042386c02a85e104ee1f5c8e24e1b80b612c40e4846b2152100c0214de3893a16ca12bc2d101623e846bf86bb00f2037c256810b016600842788de304ae42a4021840308ee10ac70d83f29bc701541d3842f06b60a3c1a6820b1bc6010a256c329011205a4720446188c20fcc24684ad0905386e16884f1085602c40598fa11afe1aec03c80df00421ddc3bf83e71c3611ac25880532152178426c91fa9c7735fc35d8fa1073701e455c42d19afe1aec33480df0652008416880af051a3e9c7d48075011203547298e3b07363ad41fa8a9b15c64df4555439b89a6136402a839b05453ad6010832901be35fc168828d1f4e3ea404480d51ca61aec334809708d6106475a4e5386e24f240c781f100860f54201921d0852394a71dc2d1051a3e9c7d08d7f0d7601e433480971c753ed6214846a9f530b447d08d7f0d7601e48f78ab89f4f037c04684ed0a06126497842d185a245b40b180be85a30b4405f4d139a261e5271dcae515362b8c5558eab0f2a344c7f142d19afe1aec933866901be025c194802100b2015c0a28163028e390404482a3008238ec20c83ed07d212741688ca11d6b2a6c571907715550b469a782d1186e16c271dc145054638c6201849508d535fe06f83291afe058c72080891f4202bc0109133232a063c24a80429aff037c75a8e3b1c62037c71d8fa10652008413b81ff037610ac6bf4eb59f42037c19480210112035475a846f085210ac02a80bf10e309dc4384eb5880647dc021827d1d693e8606f832900421a9c7ce8fa100aa10c423884b31776323460a80be9f431a9c194802101be05140b18e41085a0224238846f09260a8e8fb94150085037e151805901be0dc465542a380420ca415186a71f3a0364673856500aa10c47d091f71f4e0acc0ee86630efe4bc27d3c6a7180a02fa7d0c2a30d4e00842018f969f3b06f413b81fe81bf036415186a719ce0ca401080df05663a4c02a81450c360f5421681dd0cc53e5e2188f6189a211b27afd3030822366a151c0210652036479e85650ade15d42bc80971f2e0a8c15983711ebd3cf696286b3293d0a8e19480970af215d406c856f0aca3e5c7ce81931ec23d7c8fb91ef017e05145cb81f105463cf27cec77f24aa141c0c98f5e9f2f037c194802105061ae45fb8eb523ee3d8426d8d2a9ec3064c2b2856f01b215d42bc80971f2e100c7b08f5e9f2f159406c832900420dc428391ef0f0202fc0a28b9703e20a8c92b4f6180421ae426d82a308d93d7e5738aab15362b1457191bf12463d7665f8ce29e7b1594933818f032615e406c80df0ade15d4194802123ee3a4c75a828315ce382c79e846d07ea02fc02c81450e720f643f09337186e1ee41074f3d8aca15d42728059017e0a349784eb59d2607fc1ea82cf03913a4e02d805704ee07fc02983d49c770ca40108e4108e211bc0b484931c3347dc9278042854710ac673832900420a8c0ff8e191afe23e40dd8e318852015270cc28d1aff072402b80be8547106404b828304ee0a8c1e98eb51afe0a3c1f484290e723a4a151c09719ce0ca40108d011afe0a348ca80bf054605140b183d89aff0a0c194850718922b9c5718aab20ee2a6c94783cf22d9359e3978adc99cf0ca43bd87650a0e32ae1ad8a5e984b184c34c8636978f1abc2b691ac96d7023c1938571024203fa5afc8c917aa332c470844d249617ca58fc3710fa21f02585c7cf0f8216a480e4af1a3ba247a575c78519cd282630a86f1278a282425e86530e720fa49a34a098c2a3f422ffc55b1609177e30a90290c7a0654897848f008517262cd8a508373184c71d414b95b62b6457585ff02963f1c56e414b95ba4bbc57585ff1482172434686730cd22bc41b88b1f03722c2c572814a837328240c9831d178d052e1b88b0b0bbe4edc0dc8799124632fc0a58a588373184c1b882df05e606e44ea94cf03861d9432f4b1f8d1619cc3348e6503722a02578c5c90d162a0c58f8ae5161638642a18af0963f1724339868b15a22a0c5858a95144e2a941739075124632fc52c8361029517262e48a409617184c34c8caa8b9317244ddd0050f7f150c54a45c98b7a2c7c3ca8923125a2f2c65f88e714b217241b08965157e2a0c0a5933b13762b441c18b0b154a176c2ec87bf00a9052e2de86130d3232ac2ef8aa5276e143420c865d0ef622140a585e2969b020c0888b5e963f10fc5b54129825604a41604aeb95b62b742ca8aea961714dc57c8b1f1bf624ac2108b5d18492bae2ff859b15b235fc57585d90bb6296402a83970f7d2bb64d58a0a95d70ea42de8ae50f2a2494491892d17aa2f2c65f88e70b92296454a8abf14822b2455294611b9a428c053935715d6289c18f828f1ace141a575d10512ca0b9ca3a8aeb0dc62ccc23d88451ebd2bae8b3847b031633ea574c55113d917fe56d8ae90b7a17fc5698ae114e2290c48282ed127a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f45884b37a35e29c4514833714852c465138a41270e0cdc53742938b3600f474c85e1096e4fc414948ef87d2166c3dc85c915660fb498d43e78ec21e9c3e784c10ab213a43c383e7095a166c65e87bd0f7223bc9a0877f1622316c2928e8b07d24a82588c3e7197a1a942ac86bb095a1d843d387bd26821dfc0c7935909d200944778e730fa2130405b8057039207dc9748a5893974d0402143e78a4213a42ac859b116a18ec3b087cf09821e1c74587b907ce2c344788a58916b156427487871d491d862ac84e90f0e1ec447a8325063212b4752863b816e18360a3852187c247c2260c6b70f9a3c1a256c4e92465124e35e8cc722b511d6370914c88cf1be46504461832a010a22ec1bf1725107637d925e842f107458841cd8fb6315a0c6c6250e9645a410b81cd031911661d88a7d0a92279a227c45d004d0f3e3e0836919410ef601b91e887371e1435287ae8553186435286928547421c0df8df30d4a038c1444257a97e52f2107c02104ae15bc1074257885a11c2129c61914b1083e000802106523e7402a814502c603d40f0c125012904560ff81fd04fa0672078c613191a2c041ce8b6681d7101c23640e980861c1459b40df80420ca47ce80010506496c5fb805502c6037c01e8233044a08c45cd941b028a15bc04a80f481bf008400082830652496c5fb80df02c6010c0ce842d080e11b407489cb07be051409180f481d31d8461240df807e010426d819d08221c2c306846c8003349c06f8043000200843538495085a03a206fc0010d4e3122000cd27000215942b785750af2037c1948021022a0dc4154825708c6119c22c80f11c32010c075818f21520a8c9ac944e81e30ca40788507091e0e9a078c371065203ac078827707aa096c129839714b218748d340f181d601e41b8832903c203c410782ab0efe1e0475c420f80b21ce402081f107aa0e6452c8b1d08ee083a078c0eb06e214ac194805508ea0e9c07881f107360f521d3c77f0f020fca1cdc38300aa01d42ee8eab074e130459c871509f2230c5e587ca83c34f240f881e107aa2f9c1ce87770ef230ec02a4257822a0dc469380010aca15e406f83290042095c13e827700860e6c24a84031a560ef423683eb079e03c40ee9279073a0b4a1e7c28d054a46521cdc0df0652008470481630779095e08a8d27065200840ff839b23de141c268877f051e095a1cdcd2717ee063c0218329004207fc08a8371000203ac749852107790aa669380010ade15d435c88f318c6444424a85b2822b00042bc839b01be0ca408a80751c12058c6938e1900420aa40ff8277077b100c1de80548553037c194811500ea38240b18d271c32008420182a900a60ef62148f60855300042bc857501be0ca408a807519ce0aa40ee8cab1a4e386460083d709a21f8412c84db0ede1bb456e42a981be0ca470482b3079e2fda08ac0010aca15bc2ba85790a560ca4010811508320aa479e83bd05062e9c0cf8ae3089e2b5c3368ace889f11843ca43bd95ce2a6c5718aab158a35b44918cbf250e1432154c001022a11542278459083215d42bc8329004203ac25683bd09260aa421480550a4207fc1418ab90fc20f640a4839925b62b72290c1dd17760722249c5790ade15d4194802103fa2fdc0cf828315ce2a6c5718ac51ada11864938ad6877b064c695863a822b0ca401081150d66118208ac001077a03ac69388b50926016c2b785750af214ac010839b0a4213445fb82a9022a1f8467643bd9a4e22d4249805b000215bc2ba85790a56037c19480211e7a38241cd852119ce1344600828d077a0ab2693c0df065202240b48e08916b037c19480211a4e1acca4f828d073a22d48d94d2781be0084194816301ea015c000856f0aea15e4295839b0a422fdc26882a917770e745cb45218736097c1418ae715362b8c5628d6d15ae24ac65d8dad07ea11b457084c3274e1d3a268c32900420142249c0010af2124c55c807900aa12b606f8021065203d413b8e9305522fda08ac329004231a408a804289270ca400080eb1c322ae42bc802100f2100c24a846c822b008426d80e9880611b2000c0df0652008407d81d5095a0234074811509a2148455c800100f2124a290c11501be362c0b1802106521a9c7ce8054892744cc2378747092631a402144d181be008419480fb01d2023425681d5085a2ae400080791a4e44ca168c42b0a4d045608a80df240235fc07480210652037c07d808d00ea12b40ea8521000201e457282d1177609f402184d108e60fd42088ae315ce32ec54d4bbb9afe037c01081d5065203ec046800100f212b45fb818f09e610a45dd9257008535fe25680210d4e10c423884d1008631260c7827d17ed14860748ab888c3527c30b828d18910b4601084d5085211c208ac0e901be008419480fb011a01d40ea81151d4612ec25886690d7611ac1fa8ae315362b142a18cba822b037c6c58163004207542f1842b00420ca406f8d8b02c6075425685e300aa13c4399806f24e614943c385e100f2465492b852081d3008419480df01f602346c5816303aa0b44216842900aa01bc0748001168a01e40c7919481d3037c2568d8b02c610a402a837101d20f241cb8e2d14b103a606f8d8b00420ca407d816308520154037827707da0fac215842d06e203a43e88791022a0a943c141158042) (q (ReplayFast.packedGroup 6 0x1c4c392910e8db30c7436c50798d361a8418e91ab288e1b668d58cbc807f00fc80e86d88ddb1c9430c86ed0ede123436a44dd8dda13743b543dba3ae0e641ed507382de15d46c550718f1a06fc3508ff297a306241718d5117a241f2028c6b70ae244a40128050a0b71cb439580549263306c23f811b0e5e1864724893125be2c74a234ff38c323fca824caaf0d06280a820cacf0d062842815ca910cfe2a5a111c223050d3dae1868f6a9d6715d40108eb29a6f1bec8cf417780423cbc0598d37027a05da811c685120d406e0088013058625d261cc3291871406629b85eca02b1acc64d4ff9879e16ac3824e3f8d1e30746658d191c7e11227fbc3211fc31f743db4fd98c2a1bc47eac63709322cf27e4c74107753ca62af85fc9e3f16ac7164e7f86422f8a6c1c05b0749277e1fd89de9aef010401e85b2995f366451c47a38f961c5c55a444f84660662120c08f163908a61148241051e0d9c3dc8733239e113c65e820b1565113e78f8225195e049422782ad0c2e1e9c3d18d830c6d32be0498043055a43b424c87a7290908a611487338b3601ea227c03d089d08a61b387c1093a3e9c14791cf0452010c227c12521d909061478367064e446415582ad00f6022420582250086090424e87c084830a3c1b38327055a0aac88c807b0112102c11280430f9e1f44120844f1d561ccc02b8211163a11dc30e86d50e2a32bc21b87ca995f1f3c802893d1b660a3c1b38327055a022488c807b08160aac112844f1e511cce147810b0f520e946bb444f851e0c9c1568089223201ec3c38567051e13c43c187330c3a02c40858e7e88170a3c1b38fc884830a3c1b38327055a0224155911900f6102c11280430f121f3c3e8844f1d563f5412093ef01fa084430e8b1d08ee1b5438a8caf1aee0e0c3e54cafa1e632bc085440b851e0d9c7a1834d0742042a120c789051e0d9c19382ad0112446403d82ab0fd609040ca87050c2e102c24786370d2e2f74057810b1aee42341c18c190da93f563e79005127a36cc1938367223201ec3e787d1051e0aac156844f1e5301d45468f291539113e59d856703c602cc0f9844f09e24b9a7e4d1db1e853ede2ac84330d461fec7d4cea30e8d3e9e1b387c1173a1c14383811b1cfd3e860ac854f0be52fce1bb87c084432fcc312896d0536044c11090ca9f33358c27b4f618de218547cc4f3d835624ac5ac867b0c913ad634d86130cc5119e23383ce9d67137c35c84709d4b207c74cc92d19e134ce14186b91a6539d62cd80f29ca71c5c9c64e4f8ada0732718c5731c6138ee5e389389c631ad480c4dff807a082c8d34d7f8faa393a680c58507e523be90d94dc89ff37fc3d84341864a23a216dc38905821f2c04b85bd1e46106429340998bf62b144778a4705b613fc68086411422141453a89f305d60e24562898f12d62b843f291df1e0e3c9c5d088950cd22a241a0854f099a171404c42db958a23bc3c38d7f064a0b6c9544e1b883e418444e4dff8f661adc3f24d7f958a23bc52f8ab915ba35fc2ed8c4e9aff13a491980b7116913fe56b8ac511de15643c389f3148e29d450881ab1afe28b419884ff0c0a1ecc43f86690d6a1aa460e8a89159e00649314d7f958a23bc3c38d6f95ba297c1478e849a03340452f4d5d8ad22bf64778ac48ed315c40108e0f065e2bf402b91330ed207245d34d2789d62ae2680cab915ba470c30c87250e2133b62ae84330a4d339e1768f2a998f0a348d94c5b8f1614740a3860898af13d4525807b14f5312603f84f898771e1c6b74aeb8ab20c9c5b5808d15d603ec07f87d12091078e193828d1aba3dac09d81e298431a94146861b0d2530063c286131db2465c3314bd388722c025ddc3710df61f543e04b9b89320ac498385010b652de63c483191cbd2dce3ee857329892c4601b81270c3a2c425b3c037024e187431e8b1189320f8c980804295d71e1c5b584a7249212642db4947a84e29ba474caeb11d217ea482d1c900a923be55588ef13e523a657588e9157123be53a8d99148d23a65758a5f09d610f630d843c8ec313ac5b4463b8ab217ee55c807b14bd15fe03d8ab8884f186c2bf40998032056441d887d10f203440d1842701323aca2bfc3e116f115ae062856b00f62ae414787cd06ce1f046319307023617ea2b5ca5f28ae294229ece751539130654483fb159d10de51c838914cd0a86374815f8df62b72062c6130d3a1e1415087d90ad6031429e830f051a1a4c2608ed91c7a37fc21c83e1086e07042be80270c6e01540af870a89830a843ec87550afd031626083e105421f3406244c18c261a743c28f1b098218ea2b5c2a10f9a103406242a18c261a743c2856b1a021ebc31d83e107d6251c1508b688c77184c5b98f1a8bff1f642af87ac8aff184c34e863707c61cb4395900f10e61e141f084070816015433180270086070c29e830f051a04742ff857f11d202d40a48c208bff02bc2ff415f815e057c2ffc08901e915fe2bf84070af913064678755201d0b6e35b8bd283d707ac45287870ab22f4c3d9831905b50f9e52d8a55113a295a16dc559095a0a4e31d88b483d71d843e787d10982156427487a70d4a0f9c928829301663c042ff88b5097639cc2cd902b0bc2357416d81eb05a50a4e65e87cf0fa21564274878711de149428f8097016216f41498905127a) (ReplayFast.packedGroup 6 0x15144c0895d0b8e1e1c1d28a7b0ac6146451c84371cb20d541a984f9119a2f5440088e1003e521a1d2cc6929ca238a151cccd01fa1e1c03d85b1018e1f3449f81cb065e274c2b38cd11cbe421c3348aaf14ce2ad453d8ab10e2e150426683fb03421b8c14fc6e116be13da07ec07b0b6224fc11480fd151a0a767558e9c81fb01ec2d8822901fa287a0a0c34d068e05041d24181830244ca07ec07b0b62031c3e6893f053a1e2414880fd28f62a34151829f00f616c406387cd15690a8e19782a2853f3aac5588a9d155a35e453d429d80f62a3403d8a3900f624fc06385b10f9a2ab41978eab0f7225744da8a67156a2a7455982e1221614b41c4829d17aa31c449b83f5053e24f44a0894310fa330c47388010a1a352488285eb21321284a75922508490a7e1978389053a2f543d18ab10d4a039430c863714f62d2c557429d956a238449d8d490f4629ec0728ab0818f01ec5568ccd00f616c4114893f018e0a7422c886510ce28e403d85b10452228c53e829f143929f603d85b1045229f46cc89d694fb01ec62d48a394ca285c518902f13b9219e666807b0b6208a449f80c7053a116435b832f1c1e0e6c53d8a9d1562228c6538aae88b32a3463f8e9c853b01ec59f829d063228e214eca7d00f616c414e8c7f199a11644338787018e24fc1148d41155e315c50f83fb13ca299c0408159206e13f253ec07b15590a7659f8ccd018e35ec51d8a9f26960c6414e8a7d07362aec4518abc9af72cfc66680c7127e01ec2d882291dfe35ec3c286a507361eb4197857c9dff383c9a589d91462284c81d8a369af701ec558807b167e33340638a7b153a228c6bc902514860a763c4829c967f3334063807b0b623bfc59f8e0f18fe3b7c7078c7f155a29ec6bd902507f613dc4618bd5197e23848168c91156140b66a58aa6a04b2a845658d79158d35ee3588ca79fb22aca59fcccd018e24fc03d85b104522cfc4338aad13ca287c55a8f0917aa23846539338967f3334063893f00f616c41149275167e35ec4f24f8b98ca2f54a614d7b9af628746538a6496df2dbc3e04d7ba05e35ec50b4b3f94422a7c4f39017167e428a77fc07b0b620e6c1978ccd018e24fc1148e9d943e299c5568ca713c9333603d8a8c818f01ec0638a8c98ff1e1c8224c69899a3e82063c07b0b6224fc11480c688b3219c3c3852b20861162063ceab10ce1e1c50f8a67155a29ec2a080c722523b2c14e8ab513ca51bc55740c7955a171c2e28a670f0e28e421b82e1018e2ad4a4589e51cb20d443e08c638dd62aca063c43710ce29ec2a08a67130226d44ae84cd18c60cbc4f2808102b239647d08c7f06aa23ac1fb80c690cf1e1c4334c6394f6150453387870f6235042b38aaf2892279249fc07b0b6208a459c832b06c238443e886df093a47fc49485b307060e5409083df04be0a0c5588a1f155a2ad451c8717127e3aac656878714f635040d08aae927f2ad438b87a3127e36b40028a7b195a383c54e8c5ba05e27920c2d1d70fa20612617c59d01e5046e1a493a10236010a5fcc361068d07163c4828d061e2f7402b8145038a400a08ec11d02e522f6144805711791d5630d8439265e1754386d27318b64cba37bc6390c6e065420a804283df4bf4278865925fa1e2c0f7852b0a4a4cbc0a385cf0baa015430d80b71f161cc455b89e50a962a5232cceff2581126e02a81c327051026309869906bf0d7c30441f18f0223fa0f7d2fd086648ac4f88a990a922a1a047c49b155d00fe18e8371011e1c3432c86f7163a1be40b4803f011247ec159828f0f720f7c1ec827703e207bc82784088e1b0dc43ea8c63024230ba32cc7b90cb104ee09d87948db3437452c4659863a023c30d83710cb20a340df9211242647bc9ac80d5184e196e0f883de8cb3023c1b8831d0cb21a6c5b7865b051e127470c804304fa0f7c1eb80e702c64bb402990a88cb7196434d831d06e247941554659811e1964119819323c519661b8831d0566022424e804304fa080407383de811f1ee41b8831d011e497424e8e19024230bc61f8b6e811f023c90645978d920ab225ac5290a4610cc2c0449b8cfe2ad2248d12125aa1e62204c61900aa165c816408f811e127408f42a58fa2301a120d21d242504ee5ef8bf8823f0c7474e91f71395023e18e808f092204ec08f840d0936409470c808d054a196a08fc49d0276023c2488d9b0e120a0c812877b0efe1e0418e91f71c32010c0468c69004a10b46a9865d0b2e1d5408f413b811e12443bd877f0f020c74619813b1b362dbc24e870d1c3208cc046870d04fa08040fc8025037a10b46a9865d096a1cda09dc31d081a126c5b7870d1c3208cc046865a811f0a3c047813b14b2090436c413b8d4e1a6c24d86a10e12443420486d90caa023401290a8811f127434d86a70d420a34147831d23ee023c3848b6f0e1a386413e808d004a42a432c83a702764a74241413b80b24bb41ea83d70fae05ca047c6a70db2023c0468043004a42a432c86bd0d91047e1ef813b023d1b261478a5089231b64152877b0f02023c58e808d0c320c7432d8491008609f41008025085a354c364865c8cb7126c2028043004a3332248c77b0c321d143c080410922443c1f98d530cb600940fe46d98c3241e4842877b0e8a1b6424e907aa10b0c7401b82aca0f70c748d5930325e2))) (q (q (ReplayFast.packedGroup 6 0x1362d78e2c8097012c026872297c74f145f04aeb8d2e3aec3c294c70d2e1e8472848ef8f0a44f2384c6a30c361b3a305c3270ace2bac3058d7488b7159c19687850f66186c8ba8be31ec2342421c845b0af634049e982c911de1c22399cae114b61ccc55a4f698b722f82600c43918013d86278856708722c12070c6a301c213c43674eff83d63a2a770c08d207d3b6635b832b203e1f6c141856d00a2016c4694e8b8ab21e1c7838e7d8f660cac3f243c797fe0f1c9094dcfa0b61982631c6a50632318a300c60113b2284c17b8a309b4f15c419790869a1313bc2b380b121891b3e3678c1498ef1a9418c8cad004a318e7fd8bff0456067262bc77f045930a64ed8a53145e36645274c1f887239f25f0cab315ba1ccc52c439b865e0e6a5d5c7cf1ff12cf60c48541286928261c48c7693bf0ec478484f713be27a24f5c1ed1571270e3e78ab88f9b3ca455c47a593ca2ac45468a7b143e28e460f8a028bbf0eac3c381ed0c2a1bc42dc86970bbe03cc3e68b3f0f4a1f3c4e184f11159270e1f483e11ec122b628f8525028e3a2c2f084b70da91f362dc86150f0e07b41148b770f4a28242788dcf0a3e1d7e88985248bbf1564274840d095a39cc11485de8b731e1c79486150de218dc7a2840d07c64f141148c5687571e1c0f586b11e5222941d586170f9a00942dc875f0de23d1431b83e318ad1f362788787195a158c21583190a3e14940a389ea8ebf1ac44e18325198d1bfe03a92c48b7307ac1d585b88c034ac4a408a168b7303cc55943ab875607ac3c386b11e52031a1d5c6130f0e1ac445281ed08723b6437f8b01278a4edc45680590ea508b61468439234107b60f68c2918c62cf454641ed845a0eac61487cd03da0cb42dc41ed83da08b435b86b50ebe13d43008c2917551d7e1d582291dfe2962380c5a917dd180611687cd07560c5461485b98c021c043af8bef194a0f7a1d5cc29045a1ad453d8c29075611561148a50875730a40f68aaf0f9a0eac22a8ecb185208b435b8a03143e2f844f24455875630a4116869d0d6e07b43e68aaf153a280c5588a1f07f62f840c489e51ed250fc4768aad1d56110665f9192875730a40f68aaf075608b434e8c2915610eae3e681ed045a1adc34e86b50b7211542208979134a27ec5188a4907562cf49844441888211546848c291471342611686b71b4e30a411686b707122d2450144559852287a220cc29143e1f340f6822d0cd21adc34e86b50b72115443f8b59183a21ec63289fb146206ac81c818905c611040eb445590f631c463287cd03da08b435b869d0d6a16e46d38d0913ee11546c985e49a1330a411686b70cd2280c4fec87f16b2307443d8c65035640e40c49263088311047b445b994fe28644fe8a6114662a040c482e303560e2467c85b910f61b7c6388d090f81318e5288c29845a1a7473a4bab919e28e259ec7cd074630a2467caaf14f6280c50f89e517a22a32462c21121f91ed64328a02845b08b41e5c703168a318a116c7cd0f8208b402085a90b3e16b424a83cb0452167c52843cb8f9a0f2c300ce1114a10f2e09387b5018e0dea116c22d0f9a1f045f7836b0796117e2ca8a5087970f2c5284455942628f45d589f687971e142cd812e845b1f343e081270f5a0f2c0218bef06d608b43ba860109c215b422a8ee1025e3c3c52c43cb8f9a1ebc093804128ce16a42d6849507961ed406388cf06f507b63e686a90df6117c59e87770f5e1f04093822d0796010c24c8495118a07b43da4b3d8df61aa43e68fd488bf1bec35487cd0eea2cf437d86a90f9a1dd43bb87ad0f821804a33812709c2010c22f823111892cf65fd8b3c8d9f158c35184330d9e12fc3864117851e0d9c5c8834d022e102a7dec16f0fbe0f7a776c78b051a463405988f91dd9228635588a08237127401b811a9ee33abc7568f71140627e41488a111f7a282a63ecfc118fa2e7a7b8c39513f1277e4ef89e0973718647b846318c2a3dfc3188b9aa09f185c31c432386464f1a0a7c5ed029e17aa6f1c3e326352dbe6f187c086f30de45b750479e3e00dc58550458b82287262dc7cf29352cfe59f8c5aa06f0cb485f502d8c2a331a812c613064a064c79b8201045e064c8234f3b9f521d1c2938059016d1eee30981931e6e1c143dd93c69dff1bac58f4ee19dc21f0276ec4f111e13b3e39e8fb10f3e466a74ec089061a0ab25bbcfa70de22e745bb81270bbd39663838f3a9ca3184c77b83e11801360ea3e82ac8d1f1a3c84e4d7b864e15dc8ba4d79897e178a6a0c7d11825118623082aa99a31f746034ccd851e0f8c8974ca78c2a1ba476e428787b20f7c126828698b72e74093804304622d9a62bc6150db65234063891096bf1a944524b3f891e12647b04b19862e48b253ec40d1ded274e3d987b10d6a1f92043c0d101a601c404349438cc60f8477b493f85ea2fa247fc42b160906e627881b8914701646c148678f0a3b3a432c2e30b7317942dc8b488b630a3c1a644b98dae12e436d45198e5e394222cc39f21290e96136868303a50e8e2d6836a854715c4193808d01f5095647482a70f0a1aec1469211242606fc47f8145031e0e8c85c825b04aa19820c6cb191be503f633594830dc60632063c07b0b6208a450f807b155a333407e807b0b62031c3e6893f04520a8c74e8ab513ca020453382f702b2) (ReplayFast.packedGroup 6 0xfec35289f90cd213346a58f1913b6170452f92e1149d0076846878503ce00741528c06803b41ec526801d13b6094c5278533260a423432089a112ee285404082e5202e230c4668b25197e208443b82c31ffa3d6406790e319ba05e440e81cf21250a9685781e684a7079c00e82b5212a423412985631e4e10cc3ee8f3b00460cac843425384a629540f3801d13b641ec526908d0f0a292c1528a1517a227e4195837e854b42343c282a514bd094e0f382b5211a1e1452f8d411801079e52f8a49003a276c0f3909d149d079e2bc801d056a425484687851e5216e42b184331e76008c0f38253172516e600e908d0f0a3ca452985791492425452d89db149631a4475880111c636cc15a907b149a4cf48ef8a5913f2177c1928a5528f228522bcc01d13b6292417582b5212a296c84687850f661ebc3e78a53267a056461485631496009463488e311d621f440091df077227e412f914703fd007684a8a5b20f629348468785003a285459d87a1064e0a9c52787b3149614ac2bb8a53099a15e42dc8cff14b2238c9e28db3169629522dcd0950fc915e6846878506ff42fc52f401da11a1e1452f9037003a42341bf870909de29421bfca5f211a1e148628a53212a296c83d8a4d149629642a086190b7229541fd8a511a1224c430484190d9a389a00ed08d0f0a297c8628a53212a296c83d8a4d149e313400e857914962f8c2668a5507f613dc5ea90c2803b41ec526908d0f0a297c8628c4d056a293c5248a53052a03043d987ad065e17048858be10c320dfc00e8f950e2a1cc432281c3190d007621f908d12a6293c83d8a4d189a294c2e08a5117c2186484a8a5b13f209b4170829513422954961868314124ae41a983f507fa2044404859f0f7200749f281db235234e442c437fa11a1e143d9832f0f5a0a5484a8be306fd43162bb85fc97c72f8c52f50c391c233fa860c569214130362b48c0c8b771a8c32f437f942a292c2dd8a5b149e27e48468a4905ea09b452f87cf14a6133429a85c114b217ac30c88e311ca21746d6837f0cca33cc0cf87150dbe3f447aa50b3854e02fa37bc5a70ded42be3e88a5e9dcb0a343c28e3f8c361e0a6dcc56d1d8924564fc871b0b8a10fc84686810cca459448a89db1796460c5178f61149e14d46dc4b758b8e2dd220dc681197e13342a085c11b7214341d785f108361c740a8881908e9322634b93c48d9f1a8c27786ce89f70c0400c8613183a38fc7728c8880d313ec03480cea15310cc27785cf265d04e62b38138a13f104c24b84e50c7e01040cb50898e2e19dc84448df978e237a84ecd992137117c52943bd8c2e331a026c3bd009913fe18c84fea12b07b452f50918ae21eca846ca5125ea03ca844c2f5229142160b7831307b9117e22f8a5e85b71c5c16d507ba5ea294283cccbf0b8541860df878d245e0b7211fc4cd19ea1d44845823f10312eb62a0868107f61b8c135916f122e33ca3bac4f1231a3c0c0dd8fce8e070a0c26f86b90eea1bac37d8703175940fe0c88ca0a0732db41b7832299db175c0588ceca0531b8c0c58b22936f171c4db4ff98d3603c47ab4feb862e3f562b281768fdb18940c187ec9bb71a0c1368ce120d6376c40c84751bbd3f0651e867f14853dae0a3921a9e0715847974ee7958a1334570423b8cda08ea424c2e9109103f601980fc9d7719aca534769a55e1da212acfcd04a928261708a089a0313cc68049fd8d1227f263ec54d18f904ee3c9813a973f15345cf45bf8a5a16fa0aac54502a93a7633594829cf70a3474e475589e21d522b5c3410ad538863358e7a8e1f13cc3874d599ab22f8222cc29108b1306e1468f6a962b42cc5f04b07885e159429348a396061e5c33d8a0c8ecb0084583475b80ea32ea3a2c6f106ca2ae237ac7171a9909361ef824d07b11bce3a2840a8c871c5c3218ac48d972b1456b93a70c872aac54490611b5518ce2988ee720e90d9616586f114bd0b2e37a82cb238601ea165d4bb05961bc4374836520521bd4379861515c22b14571863323862a6a319c98f145a25ac2de810d0a8618cc3218a4705ce1e644928923125a31c45e58b2511ce37342f685eb0252131c74f8353043a33744d34643820a16f432146338b7a04143198a470c87488c3218a7518360be45558e511a8e0fd458a8a888c67150c4e8898f12d6043417386331fca1e64491892d17962c944738dcd0bda17ac09484c7134d190e082829108b2015409388848c670be4795892f1002248c5928bcb124a31c41c48e211b9a441c65483b702f2054479943658eb640a2165d029020a183c37a86430d9640a408286f306ca0a3c3d4888500aa13cc60d82cb097632c46f2912d28be4c1c0e183210c6619843c846438c2a190c7f542cb8c2a0a3c27990bb19621bcc8148365165a04943b282cb114539462988b7f20e9102e02a872f00b908960928cbd0b3608942054d7586e21f04092945b0e0a08cc58e849d175a46d42d9438f871e091c3e54d138a6e143480c85eb02b6128442188a7914e109259fc08923dd09361269204915b184c34d803f201d182e088901885472a143998adf15a619e429b85e70a0a4a0c68985371921078e61f8b3e827302cc18d802703c64a6a05fc3270ae2009c6ba82a3027202fc3058c3a8b6f16dc247849d0daa4ad4456467185c619c478143a38746)) (q (ReplayFast.packedGroup 6 0x3cb27a5c6191e953cee85385ec9e530e649c24f198c3a120498d92b29afb18541b28d7d19353be63e787ae882b18dc31c84150322169c021456b8f0a15ac3f28f209dd70a0c3ef9084813b185404e4ee18d5a44aa76bc6ad05060c441004b5b969206ac5ad4e5f8656397a768ca671daa28e270ece1d11293b162e089b09c972edc8e04e459256332c7f64e3b937a3fe44e04e318fae3b0213dc27b0fbe05bc7de83dd006e4882713c4f11e7d385620c90769c07150c6b6892517aa3d6c6d18e252061060635d802109a2016c0c04091880a02442814bf1a03a0aac15882df00ea2fc25a8c10716a1375e35080789b9f1e3c5c44dbd8c3a12046a9935c896b1e2c25a4db38f2a2ef43a84d7d8d3201e25b3cb671739138e0c4868d05fa138c6b5c815102222244048e0306ad048e11881230085082639486d7041249b26acc5731fed353e3ee90d28aff353c52f857f1a9f1abc6a08be11a9718547a286f1122252c431b4d4184520072626c3e30c6d252e3c482911d090976146825c90bf3134430475587ea3dfa24dc08d0ea9022e30c92e10ace1e1c1d1843923e2217c8d081470f4e252c24d80ff219e022c58e4d3982b20c0406849158ab22454256475f89d215643c3875f23e1322633888fa8e73385439c41f1861e0a340f8455585221552643c71517c22ffe7e8865c970b48a41a347b78ae61edc0f690a10bbd1ede5c285730d6a1f643db84df21ae1de4202850301da40825c2c4df0d6a15cc01191311c61258e5e388df12c609a43f2496391be38ec3f28321065619be011866e849f2e145ff824f12c531de3c38f28913714ac43789e51136299a626c8e718d1312e18d9090970b1e147fd8b85037e0c645ff877f05aa08ac85c4c398c26403a614c32d21210fc61ca83f0823b0e7408e4c218ad2412a5b5c3270ae22dac7704c0392562d641f34c01852246425f1c7cf08cd2ebe34b8c00899f1a5c76b422d8f0e18646ea822d090210e426783a684a72f4c1294bab997e44d25b4d21d00aa50540dd9412914b1a9c5ff487f816626cc780806f0baa01523b0c55909591d5620685028cdf104c357856d08e611bc257909e8bef1a9c64645558ec201ea290c6751a9d0dde65e83770b5e32f438281950a420ac43bf8eea8a4332f40ca85af0e0a14049eb44e38dc62c8a241c78b08a615940588409265d0f3e03d801c82f734648c7885881bb03743c3855509c503761f0855f02f60374256417b81ba157c3c3817b1e0e1ec463c83250d8210e4274855f0f0e375c29285d7016d05ee3e78fe681bb157c3c380dd180605ec92485f50a4105ee00e807b01ba157c3c389c3180503763c384f101ba05ec3e78d7d0c36169400e87cf0abe0f3c6ac851708ce10e49978eb907e6175424140f781ee2ae20bdc8a50bee1d543528a7509e200740bd8a47071228b4334855f0f0e19bc6eb852308320fa404b80b1066e21fc5ac8add0c3a10d402a820d0dba1c546de417b8abe1e1c4d98f030baa05ea452c7dd1e191d562fb80dd0d8213c42af8439265e19be2e78ab88bef03742af8787181e3ca445291430eaa4dd206ec55f0f0e248406e91430eaa1e1c7948c0f0c0903de2c880f281bb1e1c2af8921004e13c406e87cf0fba1e9c07b80b30d2e181207bcc4b0a4503763c3855f1242009c27880dd175e148c2fb80f7024a0254271c5a5157103763c3855f0f6213c406e866f0b7a138c30884af1bad19be78687870abe248434b943f012e1ec400e8bab05be291c9d4893d10fa0b0c16083890cde4dfa0f8cb69192e481c0f84bd193ca02045464bb98abe3f4a5c2c6a519192d2e30c84ed06752cee01084df0aea44c47224b0b8baa3dca4d9c78f0bae26ca49bc30d204d24c62ac831b061e12b248ac7870ab22e1246ec42b080a379a464c5650042374469f84f102c63cbc75180548b9b1f7c14184df1df10596099816511ba1732167c78d059e186c33347b38742373a39dc76d1c961cea366c3170d991e863c584f124e6147c058861b06bd1b36059843903191a3e20785028c132f8456d45df81e62ae22dcc7771da115e661382d486ff1a9c03c42a58e3e2ee20b8c16f0fbe30e200eca5f211a0074517817101ca276c83d8a4d03ce294c5288be1162a186452484f317361b3c1469473149d079e3e790d281cb0c6c07241cf8d461e146b58ec482e3117c846801d145e079c7b081cf02e2094e6108c7682e3292c0e78a5514a605c44fc41cf839e297a0f3ca4b212a296c83d8a4d211a293c22f8a530b82352c4718db3126e0fec52c8a551912297a0e7d08d0d2e51a20bcc3151fc105c684a8a5b0d060074517907b149a42341fd84cd0a8213dc4648bd51996238478c8cff13b63d84527401d82f22924846801d0d46292c83d8a4d212a296c34b8a55039e294c5d686a513f2254c4d08977122a05c41c482e9112a2464347871d1bb505c6846801d039e1a8c83d8a4d14961a5c52a83fb14a615040b841cfa12a296c846801d0d4a27e40bc8a4904da0ba483d8a4d0d46292c34b8a5507f619a415a933d14b2297c3e78f1f06a20ed444a87fd0c4e188c96186df161505e600e90af211a1a8c525907b149a05e42a4852f13b63c345274179a0f62934846801d0d46292c34b8a5507f613dc84d908d003a1a5c84a8a5b0d4641ec52688c917aa23846658a4b14aa) (ReplayFast.packedGroup 6 0x6e694689b481b301344de861900121bc431b83f50396022c4e6830301b239646668377135a39440dc89b081b3072c004804d1a9626f2045cd4b0c321bc431b8f450452523a026c61901b227343c2804d134a022c17a82e9044e2662045c0d9139a022c142c2291341022e00480d9139a1e1404589c90d06187c30c81cb00ca019c6e3885d12321d4460b86df0e2a2ffa06cc08b13921a0c30f81cb00ca019c14289a501b20efc3cb892b125e36b460e88010ea2305c6e386df1ee61f021dfc30705e20bf44c8899d13322cfc1b88e2c81b30a144d2861f0c32072c3eb80d905be0c1c17882fd132226744cc8b3f051a1e348f78371163a1e0c04682ab09e64fbc2d983b3891e1b6a06cc08b13921a0c004861900ca018403380d90f2d0a1604589c90d06002430c806500c2019c1818aff01b324ac6d68c1d0ea2305c0ec86df0e2a067c36a83e90cc1022e00481cb03da2734343808b0faa2694181800900ca01840318797125624bc60e880103b20ee40cf83891fe61e344ce408b8c321c9437586d70daa1db43b58e71049212341428bef1afd0026004808b139900264e8800905be32cc1f5861903960c0c18382f105fa26944c8899d13320dc473c828d05562c7447c93ef0cae3cb432991a6811727440048cb307d61864045899901b2089e4ce828d0f0613cc4da40d983960bbc1748991134a39e458e8b1e8117274400482f5134a013658a89b4804f34744d840099966072c5a089cd0d4626a40138009009a27442958e7f011626e42a0854f135a2dac4c8408b8f9e411a026c00903962d044e686a3004e26a434e89c907d619a430c8dc710ba24644e8804d02a601940338c170ea21c5436f86d7044e3282026c1cb137215042a78535135a26444d88f6101162682004cb41139a1a8c4d4869d139200ac0168045008e012401483eb047219a40e5806500c600246e38861183a217445c88e7112e24647f683fb135a27448f089a513422f8c06c40099682273435189a90d3a2724015802d008a011c024802907d608e4334806500c200240cf81d910c2307442e88b911ce225c48c8fed07f626b44e8806500c6478402689a50f9e03661dc8c170f92212a004cb41139a1a8c4d4869d139219a430c806100ce0024430885d1172246422584191eaa1c5460b400996822734351869d139232cc015802d008a011c024802907d608e433481cb00ca01840ec8f3900123f440be80d90561054e3e78f1e80130d447e886690d4626a40be8009133a1a744e4806500c2018c06c82af06420c9c3d389a51322054c45d88211002034415e83b282a726a47f683fb135a01344e840d9935205f4004861900ca0184031806700ea03647f6844b07f6188420c89ad1eaa02fc38a89910e9a054c06940d980ea018403188b311762f5441080d3132202346e489ac80130194030806300ce0a3467b9003061e2e041a88383028a0abc04b8f2d0832112c45d8821100203441d98991134a03641df8008968337544958c1d16813756015802d008a011c024802907d63fd411c4b41805600b40228047009200a41f58239196619a40e5806500c2371c0ec8f39033e05f46ea8b410f3624ac6658f8113923f4415883511f913f4614789a09f0319a430c806100ce1c9434f86671f0226a27e4cfd1134a0dc44e84b418f263f2415882af06a22d0477d89a90d3e27247e889a5063e26440f7853f23b93f4657f8c5328713f2629587811eb226c429d8531135226b47b5c4050a053d6630c8f6a9bab0194030866903b2067c79c83eb0396371c659802b005a01140238049005208e430c8dd50f023f242958f5913623dae21c86670a3e3dac2924fc980ea19a403080631f91375603a86691e7201841f581cb1b8e00ac0168045008e012401482391966018c6ea8fc98f3624944968c6517aa20fc0698991011a26b482b866900ca019c64c89a90d3e36cc4e44dd58c323d644d88dd513693d6629f85311f2932ce015802d008a011c024802907d608e4334861903960194033877b0f0a1e34328878b139a26744d882f11eb226a434f89c90f2e2494495892d125e2f546d68c1d107e200460b87511b8e3ce4310817d13a23dcc1588075196641b429f8f95935a02344c84cb380ea32cc27e89ac9ee7018c1a883711f9226927acc2f1005600b40228047009200a411c81cb00c2019c29d879b125624b460e8ccb107e371c79c844d02fa0fec4d68cb3056200dc98386d50dae123c11380429967018c03a808d21b226421f5c6690d2e1a5434c89cd13520fac3c6878b133a26c4178853b19650fae1f586990d2a272434b89cd0cd2186403280611eb2266417e8f730f3624ac6d68c1d03b2067c87d8c169ee726a44e681cb00ca0184295853b0a9a3bec4d889b90a3e175c90d8797248e24ac0cf92169eb31a5c4e6869913521a5433486191eb232cc77d93b313413d6634b89cd060e3d644c84cb39392273430c806500c2019c3cd892b1b5a30746658f39089a05f41fa8cb30c793d661f58697139a0b7c18182f1134a267414693cd11f2195c796c6192436199a32bc6190caa070402a844788fa1b521f5c69913521a5c34a86690c32195c4d0844713320fac9d944478832273430c82fd088d3bee2a3853b23ba26b2223c9c9139a019403080671df624ac6d68c1d19961d4479c84470dbe)))) (q (q (ReplayFast.packedGroup 6 0x2d042e086690ce626c436689c0823b0cfc4dc82df001226540248047008a00b4031802900ce00ac1ce89c913a204741e28b69133a0b9c179899913222ed438b89c10f7608e46c49120878b0cfc4dc8009132a14ac2a88537004e15342a18991136226644d489ad09d20b9c010899d1a7e02cc7978b0502c601bc25d8054823b0e7416f83d7023a26641b885071aea0aaa08ec3d7023a0cfc4dc839d139200244ca82ff05ce26444ce840316761cec29585370a9a26c44d480b31de60f143b243d7867e26e41ce89c90efe1e041eb837117de266417f82e7132226742018b3b1d721cec29b854d136210ac4d4473b80c6019c45143d78012265408e827d067e26e41ce89c900ca019c3e086df093a32f402189ad024a150c6d9868b0cfe19cc59d89a9137a27044ce8f5f05ce266208ec2df0092011c022802d005200ac08e899d05ce0bcc4cc899106e20f7c0b48e2d08f5047619f82df0e76264417f899906e20a341eb811d07bd1cee1ce89c916760cfc4dc806300ce100c39d89b10a6e17c447188e510f236b459f473b867e26e4201839d1392018c278873b1e5e159463e89a88e7700244ca80b300de4eec4da439d867e26e41ce899905fe2644173899d13a21f5420188c90012265414182df0092011c022802d00c600a4033802b0be2238c62a87950cd22bec4d480211ba222944d18cf1137a2edc37d873a976f52947714afb8cd21f540048995050626e421f90230cf226f44e086fb23fa184c5fd84e0880701240238045005a00a4033802b0b7a170420189b1136a26b43c780b309de3dec57d85290aca08e420c89a91f462edc81148c9801226542a688c90d7226a2464c009132a14dc2a689b1119226a2201c5bd0b823e921cec009132a0b7c19f840313220bcc4ce89d1050647bc1b887d516120f7c1ce921e88070cfc4dc840313411e9e00489950cd21a1433c89bd13821c2c61c44038012265400089a9004e01240238045005a00a40158de526f608e44d686850806408a19fc33f133a0bb44d287a713892ed60048995000226a4345806500ce2ed219fc33f13220bfc1828999170226925dacccf0e9d2e060048995170227425c6c72b04812e062f788f9831e328219fc33f05be05ac4cc82f9134a23e45b5c9c916d32cec3ca892b168336b46658b3f982e1c54004899500c2019c38b89c5138206fc3c686190cce323420c86a7089626a259dc009132a1a2c33f8673135226f44e08b1fa45e3fe247cc2df067e05ac4cc82f9134a00244ca817107d70e544d0416b801226543ba879302d61df427683eb0aea23e43538079136923e601083e5220521863598cc687d726c4004899510c226f444b8cc682d700244ca877513620a341f5816b10c226f41de889780122654334869b1c961e520b5c009132a0a341f5816b00ea26b444b8c6f0f29225e00489950cd22cec4e486730cfe27046e989bc82d726b400489950eea26c40248047008a00b4014802b258a08e4430816b25f121864d689a90d0a3f7c201c3fb1c8905ae0c78575004205ac07d8043012e1364201847308d619a470a433f8012265419f89a5060a0bb417c8991133a26641468775136214c43a6c9ad07d745ec0c78b82867f14ac16f8009132a0cfc4d8874d13523bec2a98547132226b443f899d05ce26641f585a70b4638623a6c009132a1d344ce82e705e6266400089908e9b0cfc4d8878f0a5600244ca84f1085626cc582851f1322175417f8055243a482c4cc433f8a560b7c00489950a7e14c429d8991135a26a4000802102de41cc4cc82e7133a089e057840517062da42698fb483b32fbc4e8400990c227340ec874d05fa0bc41818307133226744d28991067e26c400485310a6e26b44dc8227126d002619f89b110c22734022804700560124014802d0012268c33d806300ce225c4dc85c11147357c2f84897808a011c0158049005200b423d8861139a076418189a50f4f3f144e8433f90c227340ec830713220c0c4d282f1133a0b7c85a89a083b30cfc0ec89d0877f0a448ea433f808a011c0158049005200b400489a310c2273433d81cb13921c5c60b891918aa228a0ecc33f1332076485289b883b30114023802b009200a40168009134621844e6867b171a21844e6833f13320114023802b009200a40168009134619ec1df8045008e00ac0248029005a00244d1806500c221844e6867b03b206ac4ce828d1e7205f403182ab05620c3403a89910aa2317c3ce45ef851a0dc494b433f808a011c0158049005200b400489a310c2273433d81cb00c6019c14a8897125624b460e88e71b8e1e9c4ce833f0fa626e42f985ef0aa2150c29b85bd13223e944d6433f93420cfc4da489790c22734022804700560124014802d00123fc44d1486180122184433c0f3136921864e8885d8b3626d2425cbe300391e9e022804700560124014802d0012268c032806105c63bd2004c049008e011401680290056002423d476d8fb6219a3a6c2fd05e22664146899c8caf33b482d8f848c430e24407448da87226921f5c5470aa63e521dfc35106e2269470e9438801300244e842278b4647da013c5430a9a154429b89ad1352009c4c841b9813e034206cc785180d013630c87250dad0026004804d137a3d147ec817d01b226943e887d5139a272434681b913320bf43cb8bb51e71) (q (ReplayFast.packedGroup 6 0x24ac496892f107e20041dc838313a22684148833f05aa1e3488b89a3059a272216ac009132a018403182d505ba0c5c048433f86fa0cfc4e4437d9342274488b816a867f0114023802b009200a40168009132a06fc4d1811d02ee1e6449582cd8ce62d020bbc177136214c44d6837d02d505de0b581771322152c113c37d135905de0b580c3136905ae0138009132a26e4065852b0aa215342a18537132226a44d689b1062e05da065c11d078a1e62043c5c100df04747c1402780de26e404380270195021e04389d08123025c6f4408780de26e408e8799125a021c5b5406f93a23f1c0b582911341009e3c080270a56024403789b90a6e15344d888ff135101be0138781012214ac004899500de0b3483989a90a76151c4d8887f135901be0138781012214ac0048995044e01bc4d840918a5626442a58553135a26a42028e73012101be18880b3192a01bc7e7422780122654188853f0a6226444d6816f1706168c0ec941482d700ac0168045008e0124014823900122654188816b13720cfc29583eb07ae26c429f85310a7626444d689a902de0084113907287af00244ca878f1de60b5c16a8991016a06ec7e7854b257e26b219fc02b005a01140238049005208e408e8009132a0cfc3cd949316761a144e089c9135206fc7ab91c924390cfe015802d008a011c0248029047205ac4dc83eb125a20fc4e88027133204745b58009132a01840318eeb1322034c0408c33135905ae08e80cb0f32032c08e806100c6019c496883f11ce05ac04b80d1132202cc67489b082d7032c4e88009132a0c440248047008a00b4014802b1be6268c336892d12562d0404389c8819700244ca85370a9a150c4d889a9135a37740598ef31b9e3c0425d921c810f239c03180670faa021c4c88403119217c2043c83f004e266408e806100c61544069808110ba26b2013c009132a01240238045005a00a40158027010e032c4d28001135205ac11c874d135a4dec4d0416b80c2009c00489950616021c06589a5000226a4056892b1996019c0b5844d07ea0a346f2900714b105ae0048995010e032c4d2800113520a3433c86851c75032e00489950616009c043816b13720474065806500c6019c496892f11ce20042f883b90706306c76240cb804e02b608e8798810f00244ca8087137a0e7408e899100c601840138009132a021c4de92c500ea034c41f892d0092011c022802d005200ac4d4833f17a631b44d140879322009c14a82b5023a018402280630052032c4d4833f0d0a1d34282879b125a20fc06980d1010e01c441480ac81972644013828d001226541858049008e01140168029005610fc065848d07ae268a246c28d001226541858049008e01140168029005606fc90986a7184e0ffe30c847a87af0a5408e8061005a018c01494930cda24944968c65107e034c0438075105a0abc427817d07fe189a065c0cb13722644013811d001226540308049008e01140168063005200ac1eb892b125a2d6441f88e701a6034403b80972422268c336848d13621704761448d808a011c0158049005200b40048995012e48444d182b50a0a1e3c0568be7106a067c42893f687af032c4dc811d1e55032e4c880270092011c022802d005200ac1be89ad091a1e3c39d82390e9a26a42ae83d7016a032c2ea842f1bf11d3608e806100ce0fec3428c230f351cee1be8009132a0c2c0c99188891b0df44d68991004e00244ca811d00c2018c4d8873b137a4b1403a848d01a51cee4d8837d135a2644013811d00c2018c1eb809701a2123641f892d20e90f5e4c88027051a00244ca830b023a01840248047008a00b40318029005648444d19493125a20fc0698075055a04740139493125e20041a88b8109190e7618586b307790df62c889b4867f26440048995067e484c908814501710cfe4d48027023a00244ca80610092011c022802d00c600a401589a30cf2470445d8ccb104224ac069949300ea4b144de40cb804e0474004899500c2018c02a920b03760e0c90e8be7134a025c407889901a1009e1468009132a0c2c08e806100c614ac01389910aa2152c2a9853f137226b44d489b123ba26cc3c78b0b00aa257c90581bb070648745f389a5012e203c44a883b019601d42d282af06fa0ab2013c28d0012265401389b10a6e14c43a689b8804f00244ca8775004e26e208ec009132a0b7c19f89b9023a269418282ed132226741ce852b0a6e15342a189b1135226b40bbc4ed02ed0e761ce89c9023a2694176899d067e26e40248047008a00b4031802900ce00ac1eb89b10b8217c44718c550f76268c3ca86690e751eee00489950092011c022802d005200ac838847a8e770cfc4dc811d134a018c03383d7136217042f888e318aa0be44cc82ed133a0b7c004899519e2271481689bc87af04744d282f913320bb44ce830513220cfc16f8009132a01240238045005a00a4015918d037e13c44d183d70cf23f544d443d7867e26e43ca83c5925a239c9ff439d823a269417c899905da26741828991001226540248047008a00b4014802b073a0f144d8918d037e2be44d143c5823a269417c899905da267419f89b905be00244ca806300ce17042f888e516821a2c33f89a9137a271430a8860873b0cfc4dc811d134a018c033892d11ce17c449582ed133a0c144c88009132a) (ReplayFast.packedGroup 6 0x24bc4009439078a26841a8838318ce1bac4e8416b83b2272408e8797125e2004496883f02d605b41eb89a482db268400489950d420a0c37687250c3202b40de8711008605b44dc8087183e26c20b6c7df02da1dcc1ed845e82d71c9400489950d421e2c4d883d7010e26944d089b905061f7c69984dd1352475c29d91c502d5076608e802b005a011402380490052032c11c879712462c942e687c5023a009c4ce8c2b0159032e06589c9008a011c0158049005200b40ec82d51345076606589c9015a067c013899d023a00244ca81bd03b226a4345879712462c941618097059a14ac77d854d0a7626e44d88fcf1f0d0b3606589c903b226a4345811d0012265430982cd0f2e24ac665869b22723fb20ecc009132a184c1668f371332047403080631ede26b40ec89910a962cc40408c5e83b3009c4ce8009132a184c1668f37133202b40cf811d078226c404386211372248c59282c3012e41cc0ec89a4878313c419fc43309050b3629f89c483b302b40cf8027133a0f5c1c4938b1129032e06589a5015a067c013899d023a0f5c44a887d19f1032e06587d513a1032e06589d082ef155c20984ed1ce5032e00489950d5a1bec888849517de1f02056c0cb1372076405689c51c622742056c177067e26a4056811d001226540308049008e0114016802900ce00ac4d685470e9a1e644de892b0d363ad4665841908961a2c1e041d9819626e419f89a9023a26940ec89910aa60b341f58b311b6e266434585a70f4e27221f5c92f10020f5a166c33f135226940ec89910aa605dc0568027023a00244ca806100c6019c4d68bfd0e9a24ac49689bd199620fc75a80d3083202042229253133107660bb83ff019626e419f89a9015a009c4ce811d00122654030806703b226b42a3874d0f3226f4495892f1d6a332c4008419101e112c201868b139107664d88027133a47741c48561004e267408e806500c60ee444a887d1b02102c2914177867e26a40248047008a00b4014802b134619e41668177067e26a41f585531322151c4d68045008e00ac0248029005a268c06581d91371117e26b805483b300244ca832905aa27241418fbd0b460762166c33f13520fac2a98991008a011c0158049005200b44d18679019626e4013899d023a01940338403059a2722201c383001226540b8838913490fae022804700560124014802d13460fac4e480cb1372100c22f448d9c461f2a205c5cf13690fae19f83eb13510ffe19f89a90a761414056811d001226540308049008e0114016802900ce00ac1ff82390d0a1e644958ccb2382112c20c840b0d4227242e687150cce18644e2440b8c36198a1ffc33f135214ec28280ad023a01840248047008a00b4014806700561e6444b892b19960df422586790d1627041e0c3c113910df600489950832107c75a89c081970cfc4d4854d01950cfe0048995067e27041be89b9010e26c430d8b92810f14dc043437d891a0ffc205805900ae0df439b4621823a1e6483a852b135a13b491f437d891a27241ff87150b9a26f40048995067e270430c8b9313620df429fc36513690df6013899d023a3dbc29f89ad134a41d41c4837c8b9b047433f8aff177a305a29fc13713a1102e1ff8009132a0cfc4e086a7015a271430c873108150ffe0048995067e270435380ad0092011c022802d005200ac1ff865e891b00ac024802d008e00a40228009132a0cfc4e086a7015a0f067f9847a867f0cfc4d283c11372009c4ce811d0f2601240238045005a00a40158389101e225462a8f2b135a26d44e28d7d0b990f06004899507821ae44d28027133a27443e98389078a19b44de8fd913890f5e013899d023a18821e0c9c90ce62694013899d07120f1219fc11d00ca019c19f811d001226540318067044e26444e887d518661c0c4dc8e6f1b121e62113c2830e7506e63598bc8815b02b44d04177878a26920b5c177132102b600489950092011c022802d005200ac29f838303720f5c4d283970732015405689a902d6272416a89c10d4e10c4330872f08f505ae29f81b907060f5c4d289d111e626d2056c38307ae26941cb839900aa009c3c982270f2202b448c89b502d60194033868b0ea21b7c72489c4844f1ddc0248047008a00b4014802b0f16268c16a89c9138a4964388848d13a106e60248047008a00b4014802b037226b42a18531137226c43c589a305aa0f020dcc1b90f16089c4d843c1880627220dcc53f070601240238045005a00a401589a30782269429581b9135219e41e241b9801226540248047008a00b4014802b0372173611c866d078b009c4ce811d07890f06022804700560124014802d134614ac29f877b004e1e4c0048995072e0e6402a879105aa272414187bb1372175426b83c11dfa168c4c8811f0aa626a40dc86b90b9a2d8c0fc47bb80122654141854d0aa226a44c8873b86522e9a16ac11d00ca019c16a453f8ef627144e88e2b091b2d144da40ad98aa02b2113c5370a62089c4dc4403a22e27421f5c11d00ca019c33c879d12561c5c6d7411b86c21dec08d87c087af0474635880e878b4b5c1becc53101d0b3638b82cc867f272416ac7170ce60b365df8b0283731acc8d64177804e267408e806100c606e20b5c9c911e62742013c11d00ca01240238045005a018c014802b004e26940b581770f32))) (q (q (ReplayFast.packedGroup 6 0x40c04880c312fd0e76048897f12f615344c180c381862602154c3c112f906f600a80131269040e4b781bd12e20c1c08182858cf60aa43cd41bd92de06f44b9824f020715442a581031305093e17f8013001e004400a893516622614495892d19962d6441f83b1019e262c4c480810d5a1854374897d24be25ec7cd8679132d06f632081bd049e0a1457c8cf10f32262c4c2830506de25e2142c64100260054495892d16b220fc1d8898b050a0c144bc836f07890a16009800f0022005449a80cf0dfe2612127c09112fe1e3c00980150aa2154c2a5898312f625f41ce8b0b130a487449a830512f106f6185828d012225fc3c782d7241602d402a84f1086a06f4142892b049d0a16009801516b2262430e864b061619a43368cc71309093e185879519e219a41de8984837b14ac2a8851f0baa260a0b6c28507fe093c0b6898d130606f44958b59076106f61f5824f037a25cc0b6898d012225fc6ab897d1a3a25bc2a88af887d7093c1f5816d131a25ec2a68ec7199624ac57c43ff8fae263a127c24f05090dbe0c9831d05061ab410081f906de49749ac81b9289e0094073882286df1ab40c9836f0c2e2db21f5c285037a25cc0b6898d0cd219cc33c867b0cda262c4bd8971130a064c18e81b923ee1bf47194285837a25cc0b6898d002600544bc898f050a25d41768935130a0fac33486730cf219ec4c5897b12e234dc37d87d303261dfc7b1863f130625f41fa84110a862fc21f5c97902da2634142897505da0faa142c285130605b44c6840b12e219ec048897f037a25cc4c783ff130a100c1468013001e25dc1b3837712fa150c5c3817d0c622622142c40b12e202444bf816d037a25cc4c783ff130a100c4bc87d3050a262a205c3ff130a06f44b9898f03264d641b38976880725e44c68305060625bc4b887750fce185c69b43ff812225fc4c78979037a25cc0b6898d0026005433689350c960c141818b5912de25c4495877524a233c44c1854312f90fae0b682cd13190f6e4ba83d7871245021e2c9850cda192a1bec2e712e906f60b6898d012225fc0de897906fa0b7c17f82e712de25d485a89768763004c00a83b0878310ac40143b18ce642c21bec1bd12f20df4127c98b0faa263a0dec16d131a0be40de8983049e0df60b6898d064b004c00a86730e2e3df4581424f93161f4c4c741bd82da263417c83a90bce1f8c0de901b110624bc795824f13010b564b8867b059b1e5c154c92b03b32d64a0241bd82da0054009898d05f224d44c2809112fe262430a84f111e225da0b6c09112fe004c0078015037a26140ec816d131619ac647898f1202240c3e887cf1172218c44189791306498c8bb897112ea07ac18c897d195a365c4bd41d983b225ca0dec1bd131d0a16009800f002a1c5c33b8284837b07644b981bd12e2004c007801503da1f444c589790e2e19dc17a82858c9a2d9468c41d9931e08a44bb41bd812225fc1d5898e82d73d8c0c88cbc812326040088015037a26340ec89830a6e1704289881f125a1e540de898d03b2260c29b801500221704289881f125a33c44c288d516b226241b2861502d6262c6c280910cf219ec4bd8971201e25cc3cc8f67179e0b7c173896f12f225d40108283243a3b5c6e8805502c602bc5cb8e091142048a127c59b12f907662ca898e837b190473a898e831b262c0b6c1ed131d05ae00980150e2e193a08ec5c10022005428a410392fa16444c0409181222634069c641131e39d44c040cb8a0a14bc28840918c821e4c03c8980810f1a643098433182a11a425984f10e1901be14681bf24260c2c30d8c2680cf411451040658416040c031c4770085018602b8059170a0502024c7d50dd61f040f6836114b9011e35c912a808b2ad40f68ab6805b234c257877280574d8c44f40298a7221a2013c2910551001e0048007001e206a004c9d110ba00240138867139900264e88027139a002414289988013009c4e681ed00ca00244ca86a50f0a3be485f802b135a421c29589a513722724031806700520bdc1708991133a51ec2b381bf135226c42e085f111c623946618b410a1a1a041be89bc805726944dc8009132a009c4e686a51b4e3bfc6208991136200946cc824f133900a60048995004e273403290870a561a943c290bf134a3be44dc806300ce00a44d885c10be2238c4758cc31002338c286880f012e10641c4818d133900a60048995004e2734843852b03da27240308049008e01140168063005200ac1d58cad16be08e44d4899107f61a040408fed107a034a032c009132a009c4e686a500ca018403182df064a0cbc1958319133226444d2899d07120ee444a883b10fa1cd488382c11362067c04b8c7703d62df44dc89ad07621fca013c16b137200ac0168045008e012401480cb0472009c33689c10d0a26a408e806100c6021c4d884f10f1610cc0b689ad0a861e64037892d0b7a20fc28f85290aca02420b6c02b005a011402380490052032c11c80270d0a26a433689c102d626e404389b1086619a43fd85570b7a1e846ee806e82d72744015802d008a011c0248029019608e4013867f1392445c4d04027805600b40228047009200a423d89a1004e26940ec89c913a202b61b08d7e804f00ac0168045008e012401480cb04720474056819f02d6268c9308715004e2e2c0ec89c90f2e) (ReplayFast.packedGroup 6 0x25bc4b98979051a040e450887323f5034e4be8029131a399c014898d0122261c06982f1060e0bf4181897512de25cc4bc8eed1301034e014898d0f2e25f404889870026003c495892d183a20fc0eb817d01a625d408189731f9604744b7816d12f234644c58f91131d05b604889870f1642dc4bb411d8052263400780110a963f6a081c97701a625d40078013125630740eb817d125a20fc0148091130e00440818c1b03de25bc06780751722263a081c091130e1e2c009800f072a0e7c1d0897900aa346421d898b20b60b3c27885290bb22602069c01312462c940bd40cb89e22c5a062c6a7086615943d040698d0a3d32014c0c5130600a465f80d3023a25fa014c091130e01a44bd86a301a625fc3c2800f002220dc065897900522dcc6ac8573181a3b6c4b8897302f225f44b79455010214cc0674029819625e4048898700d225ec3518785005225cc0818c068053034c4bf89830b82032c4bc8091130e01a44bd86a30f0a0054014897d0a5a143446c8883131e42fc5d982df2035040e06589790fa2263a014c0d312fe260c2e08091130e01a44bd86a30f0a004c00a8db91c9e15b461487d1039e25bc0148974819720dc034897b01a625fc04889870026004400a80cb12ea03144c1810312de0a9c4b982e10586220440f85c10a29040e007801102b20bac29c80d0819702444c3806912f61a8c3c280cb0ae617f44c740cb819625f41d488370122261c034897b01a625fc0078011130614b40818973054e0c3c4b78d3912e215ac11482548207032c4be883700d225ec048898700223204072896e819720dc048898700d225ec35180d312fe1e1400780111f9a312c4b8896f018a260c29c8d38818b01a44bd8091130e079c4c74069931e01a42cd898080d3034c4bf800f002a25f4297806912de03144c283fb0206260c06588d519961124344868112e205844c5410392fa03144c280d312fe063400a81031b2d0316034896f02da25e419680c482db0634048898700d225bc34b878502da260c862898e82db1cf4048898700d225bc06983a915d625fc4be852f001e00542f384cd020611141fa84cf0fca1bc44c4410380223d7445840c58122261c34b8785217e263a034c43f01a602444c380c1004a01a416f80c50d2e45d4477857d0fb21f744bc830105ee25c48128972818b01a416f843f018200940488987130a03144b982f705f60b944bc897112ea1a940df8114818b25f41fd806905be034c4bf852f0122261c007801511d205b2034c0d312fe25f4297843f0122261c0078011002a03144bc8103130a0fec034808112e60c843b6816d93161a04224816d1161040e060897d01a625fc04889870f0a1a5c0de8973064233442be9174818b10fc060802501a625fc4be852f0122261c3c283a90206261434b81bd12e60314812898b12e213ec46a8fc2837b003c0088081019e20dc0b6ccbf1f85040e06080d312fe25f42978091130e003c008801507f601a40408973020625c41a0898b0d0211244588cbf0195040e4be83fb01a625fc297843f001e0054344844911662f543d540d38122261c009800f00220054069898502063c9c4bd816d12de06f44bc81d912e21a24180822d12fa15241fd8449117620844318d391a32260c4c5855f214108b60de897902da25bc0ec8971060202444c381031e4e25ec06989850d12004c007855918f6262c06e8d1910be260a0ecc1bd02da25bc048898702063c9c4bd87850026003c0088f210d4a094c4b98f0712ea18044be8549126506f60488987020624a40b6896f0122261c0818f2712f6034c4c28971037a157c2ac898312fa21d44b98989045a26020dec091130e040c793897b01a62614344816d12de1e14639897305f63f2c42d8c65037a25d418a8c0920fa25f20dec0d30122261c0818f2712f62614344816d12de0bec7e58859164a004c0bdc011058505b6048898702063c9c4bd80d3130a004c00780111ec2159c61d897512e605ec4b882e302d905ee352949682db1a240c48c608207034c4c28091130e004c0078011131e07b43e8898b12f226045f086190d9e25ec34081031ec22d7c4ba897105d205ea081c98f03da262c06989850122261c4c08be10c321b3c4bd86810fa225e40818983001e00444b7854f02b23b1c45d88211a7203444b882eb04a625d2081c7cf131d034e04889870d2e3da44c7409181a602444c640c3801e00442a8815918ba1e62048c0c312ea02444c583b1064a2d6417382ed05e20bcc495897312f225c44b7800112ee25ec9bd91b112f902460618975020625bc179816d13060b5417981bd130a0b3433c897b131202444bf855d0d5a1ba430a8af1233e25f44b9854b049d040e06189750c82004c00a8103130605b417382ed05e225cc4bc897100020dbc4bd898518b2192c5e1902282db02440098015126a26140b68971050a14ac2a1854d12fa25ec8ee86ab123e26220b6c015002624d44c280c312ea004435682c3002a004c49a8985110624bc3cb8799131219e42a186e90c2a25ec64d897c8207030c4ba816d020619a4336898513123f644c7410382da076449589770f2e0b7c17382ed05e225cc4bc897106b62bda061c10312f619e40618013002a336a081c09112fe13c4081809112fe159447f40c3820602444bf839d0186260c2a182a88187)) (q (ReplayFast.packedGroup 6 0xc7c0a593bb163a040c5a2858504ea43841ea408786e200ec68e8001035a00ec08e808706e200ec2b28001063e1e4c28382ab01ce03540bc805b085e2c1c0e18ea3096212fc23586350d7e186c8744179810e0c7c28380d502c600ec2b285e105a102466018796810f021c000831f0f720242043c001007634741b8831f023a141c15580890b66010424a8499091e05e404381cf0c2e06620e7d3771565021e2b28001010e06620bcc565085e11a423580d7160e066431784f11d2104762b2877f0f021dec14794110856149405885e1128a2962048c371050e02445f940f18492088a01dc179007615bc8e1836d01dd00ee0788015063e04746558a9b0f262b9401d41bd821e344a01dca5f1a4a0a3c01d411d802a03c40bc800101820ea4479811d124624b465f88e7037a3d043dc8b45042a33bc3c98ae5200a254c5278a4d0b8234942f6810f0b12296a0dec01501e21e4c572831f152a2964147850700ea34920d6c7d5177639e45b7418d987e2aca0bcc0f1002a05e41b6818d0ade03ba0bcc0f1002a06342b7808d26f601a40bc91fb081e140c3be849d091e4daa0c6c31f0f262b9455c8a51051e141c03a817b9a4a2a320bcc31f0ade02349bd806901de0abc28391fb21f2103c281877d16e2296207cca010d1a2a9a078c0f101871f5c06140f19572165452f816f01e215d40bc8001002a16442c991f70b2a05ec02a84d3063e1fac07c8075031a16340d684311ace4b420d6d1d11536310c555418d89e606b207cc28f056603e49f79267069905ee8fb8a5f051e2d420bcc595063e05bc2c991f702db040c52f40f1863e1e4c2e885d300aa03c40a58fc514be0d6c1cb820d1bdd047608e8a011cba2a9a08ed0750f2e27fc3468a9682070e5c6f7824907a903c626f827a81a7034c52340ef80d24a3a061c37100020c7c0b780c281a728e400080d3051e28ba069c37101e1005600a82f101a600040778a39148e03c618f85070556022494693ef14822c7459740ef802a0bc41b88a4681a7000414792c88187429406140158002005414789f881871f04048c3df045e0a1a034c781011a3daa014c4df1dfa09ec7e74015800200a400a831f05564fbc2278a03165e282a014c001002a0c7c3c982ab055a065404491fb005201a403c8a0280d3185c0748a108053101c30b8699085a2fec23480ef08d90056000835b13f1004e2708281197900463458cf4801f003c4c0859b131d003e014898d0122261c007801112fa034c4b8806912de152c0788979060a030c3cc89831256248c4968ccb197e20fc0bc80cf023a1e2c03a8973002625d40df92c52422484c4c280b5002a25ec21980cb24063cb42ea905b0801004e014898d01e225e44be806912de152c182879912462c94009801107ad03c606989710122261c07889850d36040a078c0f1131625f4014898d00d225bc2a580d312e202444c38013002219fc3ca8e671256248c6658b25002a25ec0b68e0112e905b630d845c81e325f4014898d00d225bc2a580d312e202444c386a102062614078898302da47e43cc902312e60bcc4bd8975037e4724120416d8122261c06989710d42040c4c2897d1256248c6658cbf002a05e40bd897a8207034c4b8897d0122261c0b68923164a32fc0818bd302f105b604889870c2625f4014898d00d225bc2a580d312e247e43cc897305be0bcc0c640f192fa00a44c6806912de152c06989710122261c4c280f123f21e543cc89730d0a0bcc4bd8975171a34ca078c0d312e225f404889871256248c6658cbf002a05e44bd80cb1a66175c82d406981e2034c4b8897d00522634048898700260044495892319962c9465f8179018a25ec00a89850d3601a436683db12f101a64be892b199602444c380d312e2248c65f8179018a25ec00a8985164a2f4c0814015805226342a3800f002a01a2081c97502da406a078c0d312e225f4014898d0122261c078898b236225ec062897f1cce41d433f8985020625e458f816d12e9040e04889870c260b7c014898d05f20bb44b9886112e903c6069897112fa00a44c68091130e1a84081897b0a8e1e643ca82df0d0a261430980f112f20be41768973031b331c4ba40f18122261c30986a100522634078897505ce25cc0c9903881e3184c35081bf219a03c458c905a82db034c4b88029131a0b9c4bb8de512e5040e048898701a625c4350897d00522634062802112fe41d4081897900020a0c4b98c0506f9040e04889870d4200a44c682f905da25cc4ba81bf242237448e4936881a725f4014898d0122261c06986690d221a1c346897b130a262c0b68103031a248c79590751306195c4bf418d80522634069868d13161a444bd897d0122261c65f817902f73d2c4c4410380522634081897901a619a4348897b0d0e2614346898b02da072c4be8091130e25bc01180c31a6a260c49184df197e05e4219855d08e1040e069866900522634348897b0d0e2614346898b02da072c4be810312de152c3cc8091130e184c4508029131a152c0078011124624b465f883f02f2033c08e878b08663e1403a89730cc61cb412e91f7055a0c240e141038122261c0e580d30cd200a44c6869112f61a1c4c2868d1316040c30988ca82f300a44c6897f0a621442081c61304ba040a0b6c091130e184c014898d05e20c1c17e830312ea) (ReplayFast.packedGroup 6 0x1acc0bb816b8e0a05aa227c28d126d1126276849a888b08dc65e443198c63f34012442b8c36354a20dc0510f5a1f6404c440b8c263bda201cd27247d0ffe31e8fab0c7d0fae5f6905b1b7e01521edc21904590f5e3c68e768793016c188921d18590f162cd8add189e120430e91c304164c6c11a9050877b2b6c51382e714810e069778399020e16648e1837d84164e921adc10720260d24093838086b3041c1a4901308f2049c021427b8e32538a073cead141e50c4522405180a2039c55c41538ce221ea08dc9630afd039e0f6878700a2054c75580e70f121e145f0900514a208a45588a9d143e2ad438b811b23c2299c21b827b230614d449e8a7b10fa23f45e38337155e142444e411b83da014455a8a510452287c3c38a9d0f0a2ac40a9900517c23aac0738789151a14b413d87d1023638440b080c70dbe1ed4557427b8e2e2574533843705c2460c322893d084221f413d43339562324453d41e386aa2caa0b0cee30d62078a08dc7d10706046c00e415382a60d647e28be082a70d6c0288a8d06fa058402880e70f0e1e243c98a67153a10dc1ac87cf008a0ccc50f90891406383c4f28b4306a2054c5f0433380a20d643e7818c82c30584028835b0666299c546805113ca039c1c48051077a2d0c55c835102a62aca1dec0510763287c1cec01d04522ae2199c78700a22a720b0c78700a22a74028835b151a014453d833306fa0584399871700a20e746b08aae873b01443588c5b15710df6028878515610cce02880e70f0e1e144f5833286db066408143338e660ccc5588a6707122a74501871703560ba48e988c6801f003c508435b8b4a0d660288ab8801f2aac544875d13e5002600780091c050c960048eb6860f002427142eb801235aa0b2c00902c908fe0078009047d0b56004800f08350b4600787ec859f00240078dda859b003c004888c81fb002407e42af801211d2154c00f00123e2a0a7c00f029d085e0078009042d08860048220854f003c004903084770024007823a850b00240078848838f002400781c68503003c618427b801249c213ac0091d75098600487ee84bb00244864255801e00247dc4253801e002446d424f801e002487f42498012003c59042418012003c3fb423d8012003c782422d80120d62111c00f0012273a0fac009001e40ca0f7c00f00123cca0f3c00f134d07660078e9e839f003c0048b0e835b003c004881c8333002400788188303003c004826082f3003c0048812809f003c004804e82db002440a4035801200d20a5c009102104760048b328207002440640db80122d7205dc00916ad014602887870f0a030a04dd2591d2d014606d810300a21e1c04d80e701762b143f28a751556383c6cc89f281771e143c487870176026c02881030d761da457e410380a21e1c3c280bb01362f1c3c4859b26ea1e1c3c280bb23862f8400e820b185e38bc597405197c21e1c3c280bb013616640818b15178e014400e91d70ef62d448ae839700aa11fc1c180e70eee470c98d8a2d0dbe2b5c5678865142101460818b150f0e1e1405d809b0ada16645f080e70f121dec3bb805120a62aac56285c1238609f40c089f3003a475c5a8915d07060e5c721805510fa507449e8c188207026c5f0801d0f0e1e1405d856d064241fc3bd877906b6398499691c30a0208cc6de409da7c629a204dcbe10f0e1e1405d91c301360d94a2e809c81371ddc0818be102961bbc04d931b0039026e0818be1023a496438a80db0f0e1e243c2877b0da600747948ad715562b3c544809b1a8a32d20a5c7870f0a470c05d411d97c2040c00e87870f0a02ec3bb8d308207036c56e80db158a1e1c5558a890b821e1c3c280bb0f121dec2cc8103003a4ea49df83831e221f2a081c94111ce352439940db8f0e1e1406d40e78f12291c3c387851472036e2cd80ba80a31f6c76c901f06560a0c394856d00a103560b087b681a728445238ad715124d9433e8b5a8187164405d40918bba02449e981c281231b7425b85e100ae070a043c6a70c321bca01dc78b0a3208f2014c03b002a159401490a9010d00a618f803b002a00a40b7856500021e4c04885cf00f2164ca0891f701a64f7c15682ab01ae07d41264091802a021e0618ab8805315940144015810e005455c40878076159400a8087012247dc06980d5063e036c0b6805481b7159468e85d92822367c8fd40d58162176c29340d3885600ea048c087002a1e4c000831f008202443f08cab050d024601d85650f26378426d842b093211a2043c015010e00ec3c98de114be058c277842b01224eec02a84d501a90246147835b063e0e5c6f78207041a202c15684db01ce34ac92b408782c600ec27780150aca347418f87930fc20244a088d2d01aa10bc069808700a903562778565265e149c03c80db08e1034e00a8a5e812300ec9dd80150f261f8418f8a5f06b60a3c932408786b6499200ac03b0aca0054000831f0f260dc404384ef11e6034c08180e701aa114c03c811d2822149c15584191aea4a341e493ef23a237bc048411d8aca10ac7d4410391e60dc41598507251a50449f7844f165e052a069c03b0aca0c7c3c980d30a0e50442d0810281a700ec06980150f2602240818371063e1594a0882ab00024a342778b4504560f541c1842b265e149c8e88097164e1e5a081c8f306e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f440b041a195621e4c02280271406017c557895d14ce068438b910b04a60952072ca9d0bce3aac27a805f155e009c50180510f261a8c07289e503e20b7c18a830f14ce287c0f58bd103122ae400e8097008a0a440e2838305ba067c1d28be910b507162968027140601448ef8891156618640e241f181ca279435180271406017c55780510f2607ac04b8ab9008a2ecc5338301003a08a41488a1f05b20b5c0c4819f07060e9462891de83d7179c7558ab913ca2a7427a802700be01445d98a671566246c30c81f1143d07165e58cbf0f96381428641a19a82287a05ccaad1386123c55c402780be2abc02880b9151a0e7450f80270ffe23d453d89e513d62ad40d086a515620714556856901ba1ec454e871706560c6465a8a39086e514a0e2c05101722a3401387ff14f606843528ab113d62ad41ce805f155e071470d8a9c838b014447a8559181212b418c8292834302e45468051004e23d44f28f070f5a1ebc54e856906560c645568caf14cd009e4f58026830b01441979090804f02e4546805f155e2ad455c87cf03d61f445568a9d14ce009c4f2832f1b4e061470d8ab0804f02e4546805f155e366451c8319030a386c5588ab3004e00720c2c0510f2629ec4378dea81732ae40c28aad0172279402f8aaf039601443c9804528f629ec2a083fb038a1f4453381a115622d7c54e84f71d561fc20d0c05f155e2eb4266868107f6150438b829f0341071605c89e500a251ec53d8793008a0614556805f155e0e6c63f8ab128ca2a720c2c0b913ca01442bb8ab90f9e410a05cc3b100a202e42a485330a8a29ec54e8aad0d761f3205cc08100be2abc3c980b914f6420c5ea88e1030a299c55c804518d22acc4258aac830b2ae455987930fa23f14063801c8173014435d8ab901720cac85f40b99572020414a80c100be2abc53382f7193a230c4668bd5164a208443b880111c2432405c8a9d030a28e49a587cf0539061617b808121b2390c1d6917c8173299c17b8793008a1aec4ae8c77195a2ab44db831902b228e421b801f0be6078c0ec405f8172017c53387d11571038e1f4818481b31854274869700a24ecc20685b7024a3db43b0405f80be2ae2045c57f0d5e15b4209860708e5017e22a8793008a287c02f83ab140613c400e808b1562422468b8a388117184c02f83ab09e200744788bae80bf014402f8ab10c261a5c0458be10de2321a045c05f15621a5c30980b90f9e3aac54e8a1f155a07b41d480510116036419789210a560a1c6468b01037e071425e80e311790a1e1d48a39086e0b848c18645127a106443e8c2b1d69071634b861303da1a4c6468b01037e0a4425e82d3278a100206cc6970c2602e43e78aad03da0ea44f28d9914721a4c6468b01063206fc91784bd004a22f2045c05f15621a5c0458be080bf02e43e78a9d143e2ab40f68793008a1c5c06c8a0304da422433b891d147229ec2bf805f0cdd03663c980450e2e2a7405c87cf1d562ab40f683a900a2036451c831916f207144f2828711c624f444d87a314a22a341c182911d92246a143c9e5050e21bc81d8a8c850f23f46d541c581b228e45bc852b0f26011438b8a9d01721f3c7558aad00a2017c4a68a7b151a19d426694b719860eba06cc793008a1c5c32080b90f9e3aac54e8aad00a236648c189e5127a24848b18cc30a560cca05cc0b90f260bd455c40b98f2602e40228ab88173036455880511826280c3c9839714f602e475e89e5038a0c846398c21181214ac5568a9d1d56107c66b884c838b0714028879318260e5c05c8ebd050d0e5e46f857e850f01446098a0313ca0364558828714721e4c53d80b90eba15a454e832d881a12b2143c0510f260c547f794d1017107163c98161157103663c980d8817302e406c8ab0817329ec55b805118260cb414380b9209a0e5a05cc051064227943208a03153a1d7451c828d038a02e45ee432d80a2304c501867d065a3c343d887af153a15dc3548aad1ca62ad2143ca1f14f62adc0288c13140619f454683a913ca2f4417d80190a920a1c54e841f0eba28e47688315156a1c5c52883bf186a067c04b8f0b0c990a1e55b801d156e13c453d8a8d13ca15240288c131406006450f82fb17a219f432082871772157c51c87a5035605f484080970a4a0fa455986150e8a329c0c2c43526ed036655b805118261a5c4778ba101b22ec416f832d0a5606141cbc01d050f031c55c4185943e28e44f286970c26280c0288d4f181a303c53d8bd10a7a250c00c819f2101058652880c7956e2f84708849d030a0e5c1cc8055072a28e41c186df0452287c1b081ed00a205848f08e2d0df22abc063812114060a1c432832d03862ac446786190e5e16ea17acab717c2123c0b08aaf155a30fc50f804514ce11dc51c8a5107462a340638a032092062417a8bdb13ca3b347658edf206a29ea247cbe108ce294223bcab717c230fc50f8a6705c201144ae8aad02c2294455783a3018e280c824818904da11dc1a8835306aa1f0436f862511da23dc6328b251002245c670906303b2377a23bc26d0312282220ec1ad10aa06d2009c613083a004a1bacbef24f9004e37d87d506ea1a542d2801288df05246dd43ed882611bc1f6910321a111d630688b488e315c422441a982da06a2234d0510bc1117e206893082d71acc2d7816a82ef) (q (ReplayFast.packedGroup 6 0x36406384f10c2601443548027079e156420d90c707d5031e06c80c71ec22eba06cc05101aa1aa42ff80d90ace1fd456e8ab90c2a1ba46c2812f0b3a3424104805481b3035435480d90fb63c1c2fd40d980a2035435485ff0236009c097845f1815009e02880d50d5217fc0138ac4818f014406a86a90bfe2b143018cd301b2046c18c8c0b153603cc063411b883615642ef40d980a203543548cd30c062f4c31d841a81ab17ec02880d501b2303434b80f681b3156402880d501b2302c61483210659036630b8a5f15ba103434b855901b20d949ae40d58ab201447f387e50f5a2e8456e8ab90c2a0d94164935c811717ec04585630d5e13a448f8be0811717ec045856d0805022e02880d501160c5449c85fa811703543578051023653442b9831923e6022c3d6411b839a0354357805113a647cc1f685de81ab014408d947b291209a430280d5157204bc2ce870b0119046e114811b039b15b42ef411b8d5e08ac02881cd1cbe046a115c0510fba4352114cafd1fce17ea0fdc2510385003e0078a4683af2844516876705f6075a0f8c617189907b602886172765068e2f483ba805b0a0c350802d0cb9068679e879a833729c41768a4281af035c2e481659d820a3c2cd8cbd041638ac08b83c3044a141a06bd1e10b362adc71890051866478471881651d82066c0d0907b06c2166c3ca892d11ce32f455a820b0f7224ac6d681ed16b229ec55889e512ba068c266871705fe26dc3a7823b04be2abc22280d703221b120f6c59b143d07ae6f1941e8347166c5568a7b13ca133482a41a19c6230cc09c81a1154e0a8c56041a1986604e40cd91e1034607ac0d08a7f01ae01e453d41a1a3c2068456680d700f22ada0d0c7170a4206820f5ce3123c207aa0d1d1e11c62068c0f5cabd15aa2a049428d468347059471891e107521c5c0d18a87280629e44ab87951bf624ac4918b59179632fc5cc8c8f0f96036c0e2c24302620b320d1c7170c3e38c48f081a3198a2a7c5618b5912563f7a0d1ce1b0343166c54e419b9c6247846198e8102724a7a0b2d1e1186619a406b8e5a82733b04718855b0f72187465e859b0f7a1724274820b263637fc1f4847d08d23674997877b0e7103b621a8d3a81af1854378840d0c6d023630b925e80d30bf409c4015802a14dc80240158f2639ac5728aef0a56477406b80ed1cd201a400a808d0a06104c2078aab15424774046850307ea407415892bd02fa28049528687129103b620280ec81f3489c3cb40ed946e0b9c0768aa123ba140c03a8165004239cc07c8de708e601ac24a804309ca066c336842d1545066e13f802105ce1e5c492892318e22c9414d817d17ee07ec532819f22ed059650081398d0e06245f540f98cd247742818075146e0b9c0768aa10f261e5c4928c7105360624500837f153903b68ee84130a0639cc03a861721a21acc3558a01154e39744928c7103422d5206bc79315ca47747358aef0a5604e40e28e6901f20594209923f0d56140c8d690d107da1dfc07680d717b905965008aa1155630cc95289251542062434382fd23ba1b4207ccaa7027228040d18a6506061e4c5778ae51cd647740e28e691cba2494638852b01f2140c739807502ca066c55040f9954e04e450081a314ca0c0c3c98aef15ca39ac0e28e691cba249463280f907ea104c68d8aa0838b14ac804844900d2023464b41a38f262b948ee8e6b15de14ac0d18e6901de023434791f68347068c5508793027203e4572852b14020bf47fa892518ca31c40c48ded23ba2d4c28141a38f2639ac553813914022b948ee8aef0a56104c22485031ce639a403a82fd1cba2494638819b833606863828aaa8337185c5aa4165a29e249463883030f2639ac5728075011a437c7344139953a1e4c7358aef00420c5c572852b06fe05940cd813900aa02bc3b2419b80421014035417583fa08ac0ff4165837607fc13991c282731e4c577837f15ca39ac2ce8021062e04e402a887102e904e63c98ae5078a293a05cc3171c81017e54e8389008a2adc18185e715721f4c55a826d1cba24ac491892f1b5a2c9440083b9025a2d24558878b00be1c7438d824080bf0c0c136838920d61a34686900d0582266c24484a302c9011605c8027804e280c02f8aaf0f26031c5468be1157229448f0804514ce04e45589373129628e209cca51045207b45f083a323c2009c02f8cbd0f721ef410590cf0516066c22240e58e36073a070c26d10be44fa063c7931572011402f80272092038451c8aaf0bce280c4ae8a510452031c50f8a6703120b8c9b98bdb15622cf453d80e50a5a2a74278870881cb09b40c48a0906aa0d4c17182bb07fa0bac42d885917aa2c947ad81a3054d031e3c987d1018d038655c8d410f26011402f80272092039455784f51406257450f813914f6158c9718a67034227945e881c501c22ac20e2c26d0e2e24fc66a8839112623ec48b86e319023bc48ef93970e9e04c41aa81d88343009c0288f6106363004528413989ea179c0138a0300be2abc21f887513ca4b8409c40e580be2abc2f3802714061e4c54e8eab0a5a039453d83fb0d122ae40228e1b099a2ac455986191a82287c528818907e2299c0e286df03421c5431387fd075d07166ef900b1e2506861488051187905861f786d481cb179c7558a9d01ca2ae42f387930342) (ReplayFast.packedGroup 6 0x2ad40228ab70d1a1a2c339808f140629ec55886131725074e12d92f6839b319c55780450ed61dc412f828314061b0c0c481d30c32067c36a806506921dec1f4866680cb08341058065133e01520dccaaf0cda2ac20d3c045156e1a4433d868714f62ac40618aae80331cf40228ab7011e011455b868d0d16280c53d831d0031061655c8fc5156505ce1b78a0282bf011455b82ed05e6299c00089e482a745a415f412f8ce60b6a077c045156e14ac2a685430aa229ec54680ef13c9047e08a874f0c8e12840e7411b955a011455b854d14f62ab40228ab7002a154402889e4822b1d3c3a5821f0912047207bc0c5156103860228ab70d0e19b45019071156103760658a7a81b3248c65f892b1b5a12ac84583cd2021035605382c1026a3f72069c43309e214a2061c6990c26326c06186f109da43442b68d7d1571030e20986990c26328c64d91b50d32184c0af8c9a817f0a345cd40a98c324eca04fc6eb0eee1b5c19c87c0813306cc1c282be811733245814071a07e3d12028c4f11fd5009e336899b212e33f2012c0710581008e0c48cdc803306e46cd841123ed003e2fd80270046003c00c8051151200942ac80f701160262028c0190046009c028856d1c9e1ad420d408b85262452012c019148e003c56b802713e62aac012875d1421009600c8023004e014466986b71aba106a00cc05117c2297c0548ab8801f008c013800f159e014434e8025142200643448a890ada393c045841a804b008c013800f00a2334c1a084310049006600c808b148d0066011869d00a20ad40128b95003228b2012c02321821a74013841b0ab22bf200cc00f159e062401389f305de008c34e80510fb6393c7838a891556006404f8c61033e3fcc5f04023801e02fc01280230d4a3a2c78380dd0bea1fea011c0250ab202fc013800f0046030c06a80dd01a6026206ac0511f6e1fec6ad86a30bf1034e53a8ae1001e41045088559004e27cc5678a8901ba2b143f280e118f21d9a061c025017e10e40078027017e009406980d500a20c54605855913e6008c0618a8901ba2b142a78ee715c241042748acf1b3a49cc0a3861b01b201542f081c11a023d6443640d98c36284400c93831d22067c1fa8ba503ad03562748ee481a7009405f80270ab2014421c84e91b3a031e88992728187353c7db40259fce2aac05f802713e6003c56292870a72031c50886a501a624a419580c3004a13b406a8a47013e007421e8a2d022a0b9406c40f38c364eca06ac32b0d4a0f1c63140d3804e01443f2912715f9031e5559287008a13ac0638a4715c2003c56786830396009c4f98ac50a7202fc56e8a5f078a343c21e88d10ece3194313862507ea1b7c867870e818f022c05fc0bf0089030e028856d1bd502fe02880bf151215b42c880c30ffe1aec73e40c3801e02fc544856d09d62b3c5708ad70cd63c4450880c3145a297c0638a4715ba13ac30e833a818f32246a640c380a235ba05fc0bf0b222b1205fc43f15ae009c00780510bce03542ac80bf01861b046b940c38ab2014477f84ff01860b2423a83e1006e160c0b983c90af5030e2ac84ad0b320a3408f40bf887e2b5c2f380d50ab2009c4f9854f15c213340078acf00a21d7c20c889d1202239c2f585bd117d009e02880271d0a2f82013c045004e061435b805128f62a246d3800f0cd23f9c56b80d5158a1dfc5678f1115c215c45f08d09017e191c20c8d9d0af616149a386df19ea24641d387fd042502fe570866911f623f46328919042633d436f935c804f009c52f829100a23a1456e408b803a2d2c56e4027942215c40078acf00a2291c0458ad70356009c75e87db15c2323c47d8ab909d6129c3388a2c804f022c013800f018602fc35a9374818729d45088a4715ae06ac0078acf145a18148bb86b513fa2a22045cd27148e42cc5168a1105c6003c5678767004e19a42b886d100a2022c013869d1fae1a8c5448ae111c2030c22d8ab881872b1455592871a91022e52390b3145a284417180270d3a2b840078acf0ece15c4060896b00a229d445b8add04da28241a983550116216c43d8893122e24ec1d283b9033e069c0948f59155641bc1678284811719a400786d1159d009e523805121220c9c516800f0ae20b7c61488b714222b3c55c84eb004e2b5c0a98b48804f01442b887ad1852009c5708a5f157216745f08ff31c5e433c0e140278e7a1f942c88044801f014404580270d2e184c2fd800f1af6253453e400f804e184c00780c314bd003e013808b0bf6003c34b80d30ad245d430983311572031c37b40d3804e022c2fd86130d2e105455c80c786ca2b72061c5550089009e013808b01862ae2045c00f004e01440458afd0bf60114275801d052232c456e408b818e01440458a47189617ea03dc07b0089022e06380d3011628440c285fa81a711c42fd408b801e072c15a80c700a2022c56b8aeb0fca109c205408b801e29d417481cb07120ad4013808b0c8203540698add0e2a18543a29321194d003e55c85fb0b22003c56b8051018e30a4045802501e60cac7ce8a5f0702103438740f3801e2b5c2fd859109d603cc0f6801c81e7184c0638a7c81b3067c741400f8bf601442c880c71852009c04580d51daa334c00740d58c862b82063c02701161aa434b86cb15c1009e06a80d9004e18ec5e2402781aa))) (q (q (ReplayFast.packedGroup 6 0x41643a4410b9aee1f541b08b6f1afe329494a88c481b72ae406d8a5081972ae452880cb01b70d846bf8ab2819702dc546805f155a011455b8ab51aae248c5e580cb1d561e8a065ca9d016e2a3402f8aad008a2adc6ab892b16b219cc1d48923197e04c438b85bf12ba338c324824301b60b3205bcab90c82011455b805f18662ad43398ab301ae02dc5ac892b0f2a032c00a40b7957230cc55a8717008a2adc33983a900be25743248647083202dc54e80151d56205c3ca8dfb1246036c5e581c50f4502de55984ed1572190406b8a51008a2adc6198ab50ce6006450f81390aae032c4918bcb164a03bc3d1838301f61dec28f8b89028e0a4405b40fb9c5632f2077c045156e16f43e38d9d0a4e1e3c04b81a5147103761fd854d16fe4612065c045156e006450f805f155a3d9c3cb89e505ce0f0451c40b9a6aa09ba044c0bb058501c655786152029006655c8ab300be2ab40228ab706e202e40778ab500320a34038878f0112067c2788cb1017e2abc5588cf11786323a038c01901960c2455980b9156a017c556837101de2a747558071124632fc0648ab10f1a143c04b8c3514a103264918bcb12562d6438b87a31a2a0e0c04b8d7080332acc05c8ab500be2ab41b880ef0752011455b8a390192190400c810b01f63aac6a38a5114f605940af80dc81f72acc064861901f5042e559810b02ca2942085c045156e0ea4559837100be2ab407780b9156a28e4064801914060bc430c864101ba03ee3c586c909e21e0a06eca8d008a2adc3ce892d11ce248c65f805f155a2a747558c4320f2343c6a381bd2031032651c8ab301722ad402f8aad06e203bc0228ab71562032438b80dd14060bc40d040dd81ba2abc6f28a5081bb037403a831d156628e402f8aad06e203bc0228ab714a205945d18a8d02fa26bc53d815f02f5037618e83710b2d032e0648019156a19a40228ab700de280c3438bbb155d01c61468045156e46fc0388a8d251e2792064cab1008a2adc0648673156903260228ab7156219b433d8173155d02e61b88d7e81131e3c18483bf14a101c602f8aad008a2adc2a8879480c3017c5568045156e153400a87fb14f5017e038805f147202240228ab7043e018450f81ed045634f44f240a98f1e13c4658405f8112011455b818514ce08240308a1f05f21e5c4918b25179624ac5ac80710a0a1cf42f382b522ee0e24160819f00be280c0548ab1025e02643d1855d026629ec15282408153011455b8209043e01c40f680cb0f1629ec82f8aaf08723ad202fc071008a2adc0c28a6700c2287c17c808904121e5c4918b2521122ac455986190f1645dc0cf8a5115721414233805f179a1c5470f4061808a2adc0c28a67041202e450183031cba248c5928061147229440548ab1086e2d22054cab300e202963c580a480c3018455c40a589e202a2030ca5106ce0a340c280a50b6201842d5810a8173294455c88f9022e0296559820b19410226038820903da011455b86730d16037455840718412011455b8ab900e2287c0448aaf014a1a343398a03156202e430987071e6d02e66508ab8814b01c450f8ab901122abc0228ab7043e2a745598ca1014a4b72044c089008a2adc10f8a9d0a62082433f86e107fa324a044c0b9008a2adc10f8a9d0a62061453382090e7a02240478795125e20044918cbf125630744928bd5155e01c455c823b0bce25748338ca120da085408e814b108a20ac07d8a0304da0ee47b280770192088c0ed40fb924a2f5410f8045156e2a748368075157201c450f8ca10b52063c96c8a508173011455b818514ce01c450f82ed042628e2044cab900e2287c0228ab7043e2a74298818514ce02e416f82ed06060c1451c8a0313ca4b140c9861700ea022466387050cd218f41fa8cba817301c450f8ab9008a2adc10f8a9d1566328472880a587ea340a038cab900e22abc2d480a480e304d40388a39030a299c0228ab705f2087c11d8209153a14c483a892517aa24bc4009067124632fc5e5892b183a31c463284f512ba3944836901703ea0fec03a8bd1052e29ec1838575140641bc18b80b9004203ec0a6809707723f8c2e5824e826b011455b821f04122a74298873d090a0294557808f22c102965288ab906d601c451c8291156616ac650820b1b0e11f45c24071830a299c0228ab705f2087c11d8209153a14c483a892517aa24bc400906712462c945e5892b1b5a319455c85e7066e0e1c7219107014a04d483481eb02ce210c422815d20de0a140cc8ab31406099438e80710cd21d3a0f5c045156e0614533820914a22ae409a821f153a0be483a8925125e200411d8923164a0cdc0528387179631941dc801f04da280c83781cf15660574378861503d632820aec73d008a2adc4ae8aaf011e1b841684135843e011455b818514ce082454e82f920ea2494638892f100208ec84c8923164a390c1c3853117aa419c5e585e712ba0474422815d077241bc1274131826204d47f14213851a084c528423b957232841c18185086e29441488e2b156508ae2788f02845302d4294420984122ad2097c045156e299c51c82ed1606248c5928bcb0ce610dc38b8bcd1e460b04097850b1539087e7f48a8c842706145338045156e0b7c18182f91572280c50f836711f20aaa104cab9222e29420f6ca51157217d42338ab283af) (ReplayFast.packedGroup 6 0x49469284f90b660b7c176830317aa126451c8a03124a401c0378aae8197032c55c8cbd14a22acc112820b022d032e55c8cbd0b5a16bc528930b23b20d8a05dc11d04c502de34a8f9a815b19b417c818322d2472c7d7896d0916097204fc61b11e10246278808781661e2c608407380be2ab40228ab70aa227942a68a7b0a862a3400a81a700e502160228ab70022299c17c805f155a3cac5e78f670f321e5c5468a9d13ca15340d38a7b00e7280c0628177037100960398827004a02140898b2a80e720940cc8fad048a0b12038c5431a4901be0228ab700be004408d879519e219a40378ab080cb0a3480e8e7b13950186186828d203a39ec230403b82a204c41db402d8a863ebc1244019808a2adc0d3866d00e2280a008c0111571004e3c5865c8023017c01d801100b63a3a008c073156200ec0308a9d00be004401681490032294403280130215019634d813d02920164309878b06c210e475a87531e8a07740ef83d4803300ec008802d027a05240a180731562018454e80b7008a2adc00c805f155a29441b09051111e221448880db0f023e4419a8439156a120c080402d80e62ac401d8061153a1e2c05b8045156e017c55685e1087612fc78d840902022ad2008cab300222ad43ea8aaf00e62ac401d8061153a1e2c0228ab70032287c02f8aad0c321c943758f4b207a29ec0168e95096e408c3428a031d7e24ac17e8a51073230741b081cc802301cc558803b00c22a743c5805f00222944559861900ca178421d84bf27063b74048406580e62ac400c8011008a2acc30c803b00c22a7439e8a5106c21e2c1cc8143027a051c4429051111e1e040e180db0872198c19a84530d8d00465578073156200ec0308a9d016e011455b8019143e004438a8ab30c3202ec51c82e715fe24b44738a5106c20224043813d00c9021e0398ab10c321cf43c5805f155a011455b85e10872021c1af938314f634a40f28e07173d00460228ab700e62ac401d8061153a1e2c00c8a1f156602ec51c82e715fe24ac04f8dad0021027e0308a9d00e62ac401d8045156e19fc00c8a1f156602ec51c82e714a20d842788aff124a31c4632878b0752017c556895d028e414410584390a4a14ac1108183031632f40048a8c80cb10e43c58667183e07a49a840118c32017c5568045156e178404384bf096e29ec36a86df0021018601d805f0a0a177201dc0731562011455b8019143e027c01d82fd0196280a01dc045156e006450f8073156201843cc892518e2319404f878d00762a7405b83a912ba02b455a8ab30c3229441b083950522437444783471c56280c0cb80650d1a03c436a8d15012e0b7432a8f45155e047e0c4822081e3011455b80731562027c00c8a1f14a243745018ab30dbe1bc44d58aae815b2acc04f80731562186439286eb207a1b5c5288065111d027e01d8a9d00e62ac403080b7008a2adc00c8a1f14720b9c3cc8a5112462c940788c330faa02b45468383073218cc15f905b08322acc0cf809f1c8d03c600c8a1f008a2adc0398ab100c202dc01d8a9d00be2ab44ae8ab501e2047c557808f05ce1e644918bcb164a0e3c49688e720f224946388c6519fe17b4263819902560764157946c8257182c0878298823f02dc0398ab1008a2adc02f8aad018604066a38a7a81e302dc0228ab70032287c0398ab100c20b9c3cc8923125a239c01d8a9d00be2ab483c8cbf124a2f541d48a8d214651d46a38d1281c7076419285f0815b017c5288c33021500ee01d8073156229440568ab281b70f641ea87d501e1032e86e8a50807728e4528803b156502de55980b714a1018602f8aad008a2adc2a18061151902ee3c58619037e146490e90db016a486c70f40b780e62ac402f8aad1d5216f401d8a39015b0a442788b9a80770d840398ab1008a2adc00c8a1f00be0b9c044843909e20b9c3c58619265e14a429580970f32248c59282c3033e199c331803b027e02c41a4834b04161b4c1d38cbd08a21602044c78b0c320e0c3b1872f0876146432e819f0cd23dd2039c045156e006450f805f155a2ae452880b7151a150c065850500e60e0c1ca87631472127c1738799124a248c5ea8bcb164a069415f8ab3033e06cc04485c7035a20cc05681d71eb634f4055408987060d846bf87a280e72ae40658045156e017c55680b7151a29441b086410032287c04487770ef61e3c0858349068e28e455a81010e2e19cc6ab892b124624bc6d68b591796036c3e58ab30722192403282bd00e602ec24f84c729224dda05dc95d0175036e0228ab70ce61c5c02f8aad1aae24ac5ac8df705ce25742e385c50c9206cc0f74089956602dc546805f155a011455b80db156a355c4918bcb12562d646d6892517aa31943398ab90196150c5288019143e0ea44ae84f10e2e02243d186491c4a090c0718aaf1d3a3c5c0b6888906ae3f944f290b714720e446a690f104c2047a071c05f155a011455b8d57125a239c4928bd50a86257430a88f10bda17ac7ad8a390256131c05d4089951a017c5568045156e2ad46ab8923164a24945ea85430c8225742de85c70b8a04bc55786150de2038c4788f5b0a5228e404b82e7011104be2de8717151a017c5568045156e355c496883f12562d646d6892518e22f54339854301ba227453d84190a3e14a42b2809713ca2f4417f80cd0bd2)) (q (ReplayFast.packedGroup 6 0x16f402d876306922c6c58880bd07e6207c20c892d0c66031c956405b8c1e187402d85d121760d94a6d40c7801e297c5718a2d05f23ba41738a751ee2291c86e80c715ae19cc57040bd8b7a0384286405b801e2ae42798a5f15ba1cf4571896b00b6127c3938d8508fe03e405e8acf0b1e446c50885bd0ba22b1400a8795124a24b463288e70bd6187496f90bd1a5e043436f8a9b19fa32648b08187017502f656e861d001e2b740638a471572375c5718a5f00b603e4279847f0b1e174400a8ac5097601642de8aab1b0a2b3c96f90bd24de34bc09386df153604048ae80f1188e025c05e8ce31fba23441738c65145a32640008a888203003c571877b074e3c3c1fa8b6115ad03c60078a9b15722b7496f8121024a049c85e80c7148e375c02d84f308fe163c52f80f915563614571915d188e3a4414183f50a2e393472883c305e638244f940c79572297c0779259018e015423f84f3020203c42e8858e81e3003c52f8ab901de4964063805501f22b8c8388ad71b0a2b3c336801501e233c44928c650c3a42f436f8e1301c10406082934c81f313cc9dd861d1f1903c60078ae3155600549438ea50a1903be007907115ae0a44571805707420f140838c4f15360d2480985bd0ba6051c9dd801506b2049c5558e2f0086126407086330a1a0b7c46a82d30b722d640cf86d50e2a193a070c4190d79031e106839f04f1023e007866914e619ec4fd8dd100aa00446c28a6e811b0a4452440858ade0fb203dc7e903b101ce5898a6a803b031c997400f801e0072037c65b0499003e007807a80bf07ec921834a801f003c008404d89d61d8c23f85992386163c8eb820b03a60d343bf941c801f166c007401f849e0b841dd801f06a60db2022c01d14b900661b4820b01dd00460228ab700be2ab40088a67157201bc50f82f9010a29444928ab3003214ac2a1854d0aa200540398a8d14f6279427683a30fce1ee40468aaf0da2062450186b911b900665598ab900de287c042892518e200445338045156e017c52882f900322abc02687e7011e2e72026cab30022299c0228ab700de287c5288019155e2ae4042892518e20be4026808f86a20dac14b817d09323dfa026cab300de287c5288019155e01341058ab90de21854042892517aa2e7465e8a8d137e13dc48883f50d5a18da026cab915661bc430a806f143e02144928c71008a2adc0088a6705f2017c36d86d707c63dfc31b817d052e0d445ce87570fcd006602f8aad0022299c0228ab700de287c55c8085124a31c45598a5112ba187c07b80190fce023c02680cb07462a32065c183001101360228ab70022017c3f38ab514ce01bc50f8ab9010a24946388c6505f20a5c6c98b228033011455b801114ce01bc50f8ab9010a249463880f7019629ec5598bd514a203842428eb106d62a3465e820b01e200640088a6700be2ab40228ab70aae15bc75587f913c900660378a1f1572011455b801114ce0be42768ab30dd603e40268019156103c6559806f143e29441058ab90dd605f40c480f081ef0be482e40e18e7a032c53d805f155a00445338045156e01bc50f82f91572021449688e7125e200406d8923197e257412e810302da00d44d5886b1182280c070810b13ca040407b838d086e0eb40cc805118ea2a72085c1591e7503de02f8aad0022299c0228ab700de287c17c8ab9010a24b4473892f1002036c4ae81030e7a29ec08080f701762dd40cc40f7957201bc50f8085124632fc5e5805f155a17143e584ab0e3e03dc54e410195662ae40378a1f010a248c5e5805f0022299c0808a3920e201445588eab2429040655c806f143e02144918b251796011455b801114ce0be402f838f013203dc75540e194061ae439e8ab900de287c042892f1002248c592892518e2011455b801114ce0be402f8aad052e45ac0be815913ca008407083b504be09c41008e17062e28e2070c01114ce017c556815913ca05445598ab900de287c042892b16b210dc1c5907101c201440cc8ab1102e2a7206dc1e30f8e3eba065cab3157201bc50f8085125e200449688e7124a2f540088a67008a2adc02f8aad14a20be44ae8d0b151a0e8c3f3873d01b60fe465e8101042a032a080cab30022011455b805f00de287c5288ab9010a24945ea8d0b151a0e8c3f386eb197a082c3de868519fa26ac0be80f1940603be13f823681b7004402f804515662ae44ae8ab7155a299c0378a1f010a24946328bd51256332c6858a8d14a20e8c3f3873d0d0a24bc400892d11ce248c59282f90c4e188c0c580cb09923e8467f85eb0886279454e84190ab603ba065c25d0dca078c0ab890b071a0e2c262804e816f06244d58069052e044c157406f80de011455b805f155a032c546854315720044533895d14a20634147836717221f9c156873d05be3cac492892d125e34945ea88e7100213dc1fa80db086e02dc95e819313ca2abc0ac807f0ff2342c75885f3076e0ee42e28219017502de008843714722ae455986eb14a2011455b8a0326222ac48678141016e4fba06dc045156e017c55680cb151a150c55c8a510022299c0378367051e0ab416f8f2b124a2f5427b892f100224b44738d25052a2574185830d140627940ac807f0ff217cc3e384871f7e0f6c1db406f808a2adc02f8aad01962a342a1801114ce01d45288ab3051e) (ReplayFast.packedGroup 6 0x3abc0c782df030a0be417f8a6913ba006c536801914e200e4530854d230a248c65f8079013a01e453281bf14de023404b80af2436144c20c90ee811b02346f94079816613c40e9403980421a9c0de401b803600660c282f91d5e29d45248a6f0dd600445a2945d0031006e0c282f914d200e4530854d0cf21e5449688e71256332c6d682ff13ba3abc0e5818f14e2133403c878f016613c404785bd1e0214a453184191b2e110c22583f70036201440388091082211c2f9812d02b608fc01886e6811f061417c803914c229c4534854d0cf2348a03cca690a9a19e43ca892d11ce299404e8d48807319040c282f905fe2774757818f05be014400a8a65013a00e433480790d7229c4064879480733abc0c7818505f20bfc4ee805101d6067c0dd8039012e02bc02a8429002a00840ba84d508da069c203881f1d3229aa01cc0eb033e061417c8eaf031e0bfc4ee8051002a05d401c81851d5e063c26a82f905fe27740288a6500420b7c02c8f9f0ade298c04e801514d2023c492892317aa32fc2868419132611b2047c051002a33c43ca808f14d500e60758eaf031e06ec02a819f030a0be417f89dd00a2005401c817594e22be44958b5914e219cc3208f250c9100e601c818481d7061417c8eaf031e0bfc4ee82df034a37440758055007300e401b40eb85be063c757818505f20bfc4ee81a50042014404e8a65002a016426a8175011e1e544918cbf0a1a10640754175830a0be417f89dd05be3abc01081fd02ea06720d3c09d0a1e29920d2c02102ea07fc028809d14ca0054538828921722be49188bab12450616757818f05be285c18289d7034a005450e806703b6075c0dc8a190042074498e81a714522bd457c8dfb0192025c0c28a1511560b4a0e8c6a7037a2f9448241b9834a28740ed81d0834b285c18289d714423abc0c7805114320694757818f033e0b7c50b830513ae02cc27881d3263a19e40ee8419124e06e20eeceaf031e06ec05984f10f1e14a40e6d3bb002106960c78eaf142e0c144eb81cd0349074e3c781bf1be60b4c3bf84391c3e074c29441d19442153450b8eaf031e141403381d703ba28940e88923204646145118a2920b60f5a0e8ceaf031e0b7c65f850f012e07420eec1b90882248a0edceaf031e067c0df931d03b6286433c8d5483b73abc0c781bf263a067c50b830513ae141400a81a714522bd457c892b16b23d4c32441d7831e0be418289d7015e0b7c16982f9031e0e8450a41d19be607361488a1480af163c0084039831e0be417f89dd015e015c16f801114920e8453785b90071069e0d38a27031e3abc35c8dd1142a004430e80398dd642f402a83a1007106f60df922f114a05d485c8cd8837319e448341a7945a013417c8a74834b1e3c059831705b106863398648832f3ec409d40138c32004a007c00f0779063e0078af281cf003c073418d801e37120c3c00f07fd0616007837e82f7003c25a4173801e396a0b3c00f168d0596007865882bf003c5ef4079801e01e20aec00f1cd9052e0078a0e8293003c5614147801e25a20a1c00f0fcd05060078334827f003c522413d801e2b7a09ac00f0fc104ce0078a86825f003c554412b801e2b92090c00f0b01046e0078a98822f003c515410b801e27c2080c00f0d8903e60078ad481eb003c56640f1801e1b1a077c00f15cd03863cc8cf105f2288a063c3051ef102f630b83e50c7900de01b8adc81370604489405b85da2ca496b4037806e2ae2026c00f15c500de01b8a5f0902183c026809b00b6456a04dc00f15c64acc8e18ac50a862a6a02dc4bf0c3a082c98d82350696414412d8054806f297c082858d0c3a038401b8e97285500de0078a5f01c22b3c30e858d020e2b8c92c8bd700b60154398825b268e2b5c36f849d0e26026c01b915d165a1e5c1489348813724944958c6516b2188c1fa849280b7003c52f80e115c6041c92c8bd715c21c54567861d0b1a041439784bd15ae01e435e83f50932010c98d822f04661b7c31188ed169e31945bd892b122e19243cb874b033e0b7c0e881f91421013652f861d0902013408281070136003c52f804d01c2161c05e84f3090218745718bd70f2a24ac5ac805b2566164454d8da307ea13042498d5315ad016e0078ae317ae1e544918cbf15c22aac2798ac5250e351c2868a8908321af42028cde809b003c05e8aab09e6120430e8a5f15c601343078a750b7a016c1e281490ba604f40a38a9b158a031c3fc834906b627cc01b8b110daa0fcc38a84190a1a33043198645103e01d416f8303148e24b407a8a1101de4b14010813a80b7183c30e8a5f01e2456c69792b300b6178a078cd7925664ed478c820b046a096c1a540bd8902187452f80bd009a183c2ed93bb041a11649a386dd006e423c1a540bd8902187452f8105020e038404d80bc81c3041c08284f3090218741658d87268e010c46b8054817b003c57084810c3a297c5718acf17ae1e54492892b18ca2d6405e86bd07ea126431180430dbe4c6a05ec4190872227456b404d94be02f48e1804d0b320df205eca9b14be1874240860f00b61d8c05e80e12776031c55540e1841a4d1c24e93a4817b297c02d87630c1e02f41a7820d2775031e0078ae3051e0a445168a470c1e0b9c2de86331ca210646fa40bd801e13cc5558a9b14be2b8c30e84810c1e)))) (q (q (ReplayFast.packedGroup 6 0x2f2c01a82e7145a01ac0a58a1d03f228840338ce3050e0ae43e5406b808e063c01b87d50481014e01a8db50216045a023c037001e004458e4035948e011c01a8a43031e0ea47c486fb048100d601a8175027e01ac51d8d47008e063c1d48a13027e0bfc01a817500a601ac51d873d148e46144918bcb001e24b4473892b1b5a24945ea84cd0a9a187c6da895101ce4d8c09c814b002207ec2f9806f0086043c78a941e80df171c65484cd0a9a1a2c2f9815b03ce210c38e823f26aa06a42458da480d700dc0c78047026e003a029c047031e00dc7e3803502ea04fc02e8a3a808f04fc6da818f00a6011c073803700b31f5c8e2827d1941014e01b813f006a05d402c8e8d147646144928bd501ea36d40c7800f00d64d8c09c805280d7351c09f405d8f8e351a02cc0f5027e00d40ba8db505be011c0c780e705063ef451d9023124a2f5409f803502ea00dc0fe80539a16052a01ac035008f063c5238361145d00d6023813f1b6a01740c78a47010a063c09f8db500b205a40298a3b00ba039c0628a3f008e3a3403580f50ce6141401a814a80d736d42b280e70042063c0dd86b303a2010c24a847280bb063c09f8db500b205a40b180e700420b7c03581bb0d660744021806f00b901ae09f805326c6005402c814d008e3a3451d80f51a42448202cc13f008e3a34029818f0752016451f86730e2e01ac07a8095002a04bc9b18af91bf624ac4918b591796323c40b81c50f95025652380df027e36d4073802105be159407f8095027e011c6da818f010b04e4007406b80b2037c09f8db501ce00840c782df0d660744749805d0aca362c035924c80bb039c359813f008e3a3451f87170ce636d40298a3b004200540979363010a01746828dc280b3037c023813f1b6a014c51d80e70042063c16f86a7018a04bc02c81bb03a2184c06180431f2e03a402e813503be0f6202cc13f1b6a014c07380c5002a011c74680f52242248c65f8059083200aa02cc13f1b6a039c06286a7008e014c01082df024615bc89d80590e8d048e09f8db500a6039c0628015008e3a3451d80f52242248c65f81b9025e1a9c01082df02960174671846d012e0fd43ad8e0881bf00445234047827e36d40738047031e0a8406f8ee10faa291a023c18f01ce04fc6da82df0d7200841418201237a2d8c02340df844e1ae4141825909a21cac06f4047948e089c141873d07523e2458483df008e513c0b1905a80df3e741174053827e36d40b8805301ce063c16f816f00de09f46508a4680df0f743eb8a4680a715d416f80e70042063c0b780ff03aa0514144812501ce063c16f84d909a6015413b805303fe07dc0918a470fae01ba092c575004211ac092850101290a2607380210aea0b7c0c7816f03aa051489d842f0a3a0154029827703fe115c52387d70c2105c66da80e7031e05c49f98eb308de089a01acdb5025e15940738021087e254450982df1ada150c492892b125a31945ea8b5911ce3a7414582890be6130c25184cb0526020c15480350e7e22bc2118646852713f41fa8758851335b44928bd50a8636d416f82888517150c2f68289829a372a143cdb501ce3a340a585370f2a24b4473919d02ea00844918cbf0a1a106402e871709561c7414385c3147e1a9c23683f525b90a1e28681ad171e109202ec5e700ba1254273405d8296130c746853719fe238c62a8d570f2a19fc07a805d1aca289202ec5e701ce36d400c82df080e1acc0108f9d0c26179c1438779184a125c02c84b300b90a1e2f38d1108550a1614a82fd011d05ae0b5803684f3184c580869b07c218da139c30d0fd509c630d843909e20fca085c2e5021509be3098695084e18da0f8c6ad03e2041430b86370932075a0f8c6ad03e2015a12dc25b0eee447c31c863d020e084c35983e1259a015212dc26f0efe096c1a4426f8f0618f41a283e300ad09b6278861711e109a63e081fb06d5098e30b8e3484c3184c34d8e3884bf004412b4255a8fa095212dc2090c2e1e0a12bc1fb008509562d887a91d11094e1b38f43186e51f415682b106164fba079c4f10f1603ca128c08105ee415c6a841dd8d3e0772126c17b012e3202124c0b502f509063e081fb17dd08ee1db815782ae05441b6407780ee003211bce65141a1a445424235a0d60abc679422f9f2e01520b8cdb502e2039a115c19f034108963a584890e9d088e3428e62843f0fd46d140fd92320b52018c5c101f900be018802e83bb3cfc0ee41d38f16074a10cc77b18ad00f601e8d868023168400842138b1a0042107c587002104160828010820f041c00842098b1600420fec59b002107ee2cf801083f3165400841ed88fe00420f5c481002107a623c8010838f13cc00840fd8e2e0952017c02f01f904560e38bd88017002c08a41e589ea277a08dcecf0235077e353820e83bb031428d41db9cae046a096c12d1751075e3568e0c808301041ba41d389e23d620e8c6b304ad037e35380de801b003415341bd9bfa0112032c30d00c903b630e80ec83771acca5f4079862e01e20a3cbf5028d066e0cd813c83733f0409f41a7a056046a0d2cd43022d04be750812e833b39540224185a84a18220bad39d026503d699980f482974e4408d412d8c560112075d1eb0c1103265e08146815f2bd408b408f9ee2052a046cc3f006d006e67281468033) (q (ReplayFast.packedGroup 6 0xe40c640b5822a07f454b8543159600c40fc80ed14b603e406280a5124a248c5ea8b25027a02d46858a84816b1e2c21980b50e621cbc0e6805509e208a209ec78b235e2cdc3e580971a1613c42de8f47150903e652d8a970a86259c0a19283154e1f2c0468383235e0064514878d05223cac7ee910b124a025c5ea8c7105ba3ac407b81bf04ba26ac50640ed822a07f454b854300621c5407c80c5124a051405a8a85027a1b7c02340b58f1618640998c150866070427881cd0a52114405a80ed00a905160fe8115152e150c062892f100224b44738923164a24ac66589250f161c5456589670062186432091af033605140cf82450cce04cc20c8a851f46129409e84c90136266c2e38faf04b90516521803114b645dc0528a28827b31946f840f98e2a04540fe8a970062186432081f925062a9c09e80f9027f19a4646818c81f31e3438a8a970a862b2c4b386190c8203e4492892b124624b45ea8c1d197e239c758850d09563ebc20c90ef0cba067c0df8a0d01e20c0c21f8267023a22a4212413d9486066c6738633124612a459280d4822b07e4802403180621822085cfaf1f26040a018c03103f2050c09c8a58810b07e455f4031810a07e40fe80310215043e531854314d1042e0778abf1ada2a5207ccac11ada2a5a018ca6f14b207e40428ad900624cec4958b5915a206840cf80f9003206148c680ea81f307e4042933b01de24946328cb715b200c42828abf12462f2c09a8543159224ac6d68ad116b206840178d8f18e22f5462a80f9144e3c7406e82751152042c1c6838b0f8e07641d7410b9952108a07cc1f902860a3c09e8379093a010c69280751b8100c60fc808515b203bc4928c65196e24b44738c55002a04d455f8aa515922b442e08faf006102160428a58818b1e6409d8d350336389c4f7408583f2050c134813701f207e40a181fd021604f400c8a95018a2afc5138ac90a8629bc795892f100224b4473892b183a24946388bd518ca2b643708965021e27b406d8d0b022a2a0c1838084821703e43c581f903fa1b7c062828f09e238fa062c10b152a04fc0b280c51f6104fe00c87991592289c4928bd5157e342c7848a83018a27b209ec3670f8103e60fc814301f204e6134813780221c1207cc1f9028600440fd836b0f8204d40fc801503fa1b7c07c804304660dac14782b1224601d416f8d24826b07f454a4133886643aa097c3b922b20eda092c6190f1a1a9c0df922f0af1048e0e78199023a0abc1fe8dd8816f0e2c13290ab20d60894116405995fe24946388c65033202dc20e916900b242b208bc9ff27320e9201cc0390371043e2a58250821718245648aed144d03fe0fe8383270e030e14780c281f318245528ad9159219fc54a8a270a6246fc4928c6517aa33f40fa862281eb3d0c909825327de4bea074c199049e0abc3a540e783320abc14040a78b96029c7ee40df855e047484b8cfa80bb2c7402e40d9873e046206ac0d5048e026e04d87228187306c1294049838e0122042c0c5141501be3cc892d11ce248c592892b1b5a249463280d90c46358c11e405986aa0aba029cf51142d0136023810724b100e618b80388093184c994402184c232f2007ca6f12ca1cf44cd825c800b063c0108005001e012401b404783d635a2010c005009a063c07381fb0022010c13e80c317de014c023806f00b2008400282df001e037c022808501cb187425c80ae81bf00843538f9d0c32018c9f2805503be2e5a061c18f03f6039c029806f037602e60088042810b2e2c0d740598e020162037c06f010a003c0c78005002207ec02180470c32018c02280af84164c6c3b18213274901be0428005026604f40c780f9015e1f5c0a480450172052c2a08675000a011c073818f0c1200440fd8043041601bc02080f502fa50d205cc18f01ae003a057c005010a063c0578361008902be02387c1010902563098d90810b0014026406f84fa0d74105942e80d71c7407240638c321cbc223405d80c61b5201ac4191c6d004e36a871100c50016002803505ce07f4516400581ce00d41738053031e0b7c0a5806b1d1a28b400291b102ea004c6b68795144214ac0b781e11c81004e3348094800b00d41738a2d00d63a340a580e7008e014c4958ccb000a017451080850e2a289c7a986190daa025403780c500260f8c20c86371c6d021601a82e7000a28b40358085012b00440574085812a00d41738a2d00d63a340a5800512562d644928bd500de07ec008818f006a0b9c0738a1506c2011c16f80b9008603d40c7803505ce039c02982df04fa02146858174817307ec021827d282a0984a278d8c812b00d41738005145a01ac029818f02d20254057ce8d006a0b9c02980e7031e1a2c05781a502ea184c0dd80e8812b00d4173806b145a017450a8005125a239c4958b5900de063c16f80e700a6011c01a82e71442052c2a183610f820f4c0a68e8d010a38a40ba4085804203140ff822b1449017601a82e703f228b2002c03505ce28b4035814b0cd201bc2828e8d006a0b9c0fc8a21010a3d4c01a82e7010a28943348923179624ac5ac8dad01ce072c0c783a900ba32a43e585c70342191c0d981ad009e2e3c4358423099a02e400240858a8619a4073869b0d4e03d47a4817480bb00d417380e7056e068451286a700ba05d2037c923197e) (ReplayFast.packedGroup 6 0x29840c4845d13f5014e33f8d6d124632fc5e5892518e22f54632854312aa027453287cb19c6342c1108383012e29840c4906113f500ce08a81f903fa00345318a7114d600c430c8143146200ac61f8a490032285c01984f100ba00e6398872f00aa0734083803583d6015a019c67f1ada24ac6d68f17125a239c4918bcb124a31c45ea8c650a86255404e8a651b9a40bc83c94750442062c071402b801a00c430c871500ba2922006c115006207e40fe8039001a24f462a8197005635b479580df031a0b7c092402b9522069c57f914f25ae0b7c4ff81251469003601c8115006218640fc81fd00660034015805314aa029400c8f2b12462c9401a815f031a11745c99147147900d6795892d107e288c52a861909e200d41488087039a083439880d8810f021c12689e8806b3cac4958dad12c2150c51e8389230600d47d98da280a700ac00681150066150c01c803103f2050c0fe867f1ada2494495892d18aa30fc6328dad11ce3c5c0468c9f00a601ee3e583af1f5e0e341c584c701d1014e33f8d6d125636b478b8019125e2004496883f124a2f542a184f10f8e171c2e2807b0b8e17142de808713ae014c0bd83b9012e221c127408d8cfe35b449688e7124a319462a8543003e02348c187cb075e3ebc509838d071640a40ec408d8cfe35b44958dad1e2e00643e380358b8e17142de8d6d125e20044918b251256332c6d6892517aa150c278803500f7389404640358f16284c160809702f614a42298034805707e400681150066150c01c8031028600ac3c6807312c22a8493d8a5521ca1f2c1488c3f07060e2c00c8a231e563f74885892518aa025c63882dd037e0634503807b075d01ce2a1803103f2050c33f8d6d18aa30fc00c80730cfe35b44958dad1e2e24945ea801b125a239c2a180a10f963ebc1c6838b01d1028633f8d6d125636b478b892517aa006c4978801125a239c2a185c7208a024606d87c7011b093ca5a402b83f2037c492892b125a24bc62a8bd51b5a239c400802b147a49ec8c1402b8a8600c40fc81430cfe30fc00c802b00e7171426383ae80573c5c00d802b0f963ebc1c6838b01cd00ae2e39363208a0e24062400d822a00cc2a18039006218640fc81430e2a003409f8d6d125a24bc4738801011a0064050802b12c2288c3e18a55052202d4085826b06a60ed41dd838300e60464048820d039902d638e871b03321f140a8874316e900ae6b6892d11ce2494632871d0e36150c01586e30dc21cfc64f80ec805735b44928c650c5200aa050c6190e2a04fc0508a5500bb37fc008805c814335b44928bd5003624b4473871d0e36150c3e180a10dc602d2050cd6d124a2f5400d802b8f861f146b6892f100224b4473871d0e36150c8b08cfb212e0282006c03903f21c7438d8715022a00cc2a180310c32050c06f89251256248c496892f005631c46658b2511ce20040068a3d07120bb461f8a2322ee42640f1819f026643a40b98a7f08321334221844b16ea0fdc003400d98ca07e438e871b022a150c01881430cfe00344a8806b0032284c81487c30f8a4584050c157191501ae01881f9028630fa006c71d0e36150c1c482ed187e003437186e10e820ee40ab801f828e253a006c2ed071219fc632871d0e361c542a186410c52054c03587c31f5e458402d8cfb0c460b040cf9097001a04cc0ab80a1003e286206fcd6d19ce06e2015c03903f21c7438d81150066150c0188143124a248c496892f17aa31c44738801005628f4550838905da41e48829067187e08e484c8a22805724945ea801b125a239c38e871b022a150c01586e30dc21cfc076401b8036256a015c67f125a239c4918cbf124a319462a81f90e3604542a186410062050c31480df146e00ac9b191051f5e03f461f8a132052229c08540df924a319433f8629125e200449688e712462c9438e871b0a860e2417681530f863ebc67d86230582425c006810b01420662019c039022a00c430c81f9028607f454881a7006629340638a3501f2029400c8aff125613c46d680df0dbe433c03181cd00aa021c12440df9a3e037c08d40f992b2005454587950b824394492892b125a24bc62a87cb18ca36b44738801075e02341c58f17098e006450d81cf2052036c08e40c792b20e241768bcd25ae32a42e3892b125e02346d6880114363c5c062c1e3003e093c753403383fa069c5488039022a00c430c81f9028600cc0628a35018e065c8a780df88ba27fa063c71d0e361c544ac892b125a307447380df1f6229dc3cf80c70dc61b84076c1570be5037e30c845d026627fc0cf84f1060602fc08b40c7925a239c8cc89ff00f231a44f040c583fa07e40a18031022a00cc38e871b0e2a2564320838905da4b5c492892b124624b44978c651b5a307459288e7100203147d88a770f3e2dd40cc82350e82054c03540c58f1600c430c81fd086604cc65c819f149a029408b406b85da1c7438d84cd0a9a46645ba804f10ae06dc67c40338e3a1c6c38a89590c32005454587950b8224944968c6511ce00cc51a919d14ee17dc4ff808d14364e64814806b016b1b8439f806f82ae17c2035c30319f500ce38a85c1149a37fc3ca892f1002248c38e871b12b20e24176907900ba01ac0cc810d01be0abc019806e807304540fc81fd152e02d449e8c55018e35b4673819713de))) (q (q (ReplayFast.packedGroup 6 0x1e2c71e400d801a1822018c01103f613dc27c8043042a01da016c1cd016214a200dcf8f1249003e116816d24690036537800f03f207f454a800d157e35b4568866d1591003656481fd03f200340078a95157e150c49688e71f5e24946388bd518ca001c39e801b12ca2b44336802d22c200c45138d0b01ee2a0c12e85e514163c2402889ec806307e40fe800d001e2a54003873d0036296455f8ad10cda150c8b0802d09e2259449688e71f5e24bc400892b16b20a5407f80c3073e073402e80eb128e009c11683b6805b07e44918bcb001a003c0fe80070e7a2a5455f8ad1242a19b44b28543125a239c7d78cbf124a31c45ea8c65154a51842df8eb10062289c07b825d08f6028c016403183fa07e4003873d001a003c00d892512462f2c49688e7157e2a542a18a5915a2485465f9461154a2f5475880970cda3ebc148892f100224ac5ac80310f9619241c1819f04a60c341694031852a2b443e28031060603ac505803b83f60192018c5bf12ca150c013847b045a00ea00dca9500362afc02c8ce71479006e4928923125a24bc5ea8bcb164a239c4008a59166a150c7d78965159206149c38a4115a23ac43e58027071e1c7c988816d00d5003e5378ac9026a045400681f900de1e340078f2b00320a340e38e3e801f003408a813500de003c2788052801f150c00681f9125a239c7d78923197e24946388bd5000e1cf40fe801b154a2964a30850d012e3ac420c800f144e342c07b8a8304ba1a7c4d58a0b037e1ecc830400f8a8624945ea800d1d62248c65f81f903fa518404b8a59052224b44738faf125e20046328007242200c41b38a0b07060e7c1d086870606003c02a8c990c4a2a0c0be91c9058e0aaa037c543000e01bc27880732046339c5fe81dd146501ce0378543000e1cf44928923125a2f546388bcb164a239c7d78965030a4e1c5208a590f9603cc38a8a271d6203dc67c8d0b04ba067c54189ab2406282a037c641000e1cf403781851e5501be2a1892317962c9465f8aa5030a4e1c520850d0f9612a406a403185220d9c07a400d94de2b240fe81f9010a00c40068019152a3cac4978801125a239c49285c10f8625945138ad1004b19b4037400d959202142e285c7006207f40fc85bd001a13c454a80070e7a009403987c70f1e150c14a896515a219b46788d8f125624b4497841916b220fc400852900ba025c07589ed128e45840668027076e01fc1164073800e1cf49c38ac90a8601644928923125e2f54592880112ca06145208ad1004e452c04c8eb100e3013c035c15710d604ba02cc54319e2339c51f40258a860a542e385c50b7a2b243e4802515a21c843368cf112562d6402e80eb00b101763c7918d0166067ca04852880b3150c678892f1002009c49688e7124a2f540c088c113da251c48483b71e7611ec0899082804b1f242e385c50b8206145208ad11e561c84491892f164a200402c80c1004a01c202cc5431e5624bc40080270b8a171c0c088c1009e242c49688e713da251c4848f3b0dca3112018cac9001a13c404285bd000e07e40fe8031003204d4795892512462f545928053270e29041608d0b012e2a0c0ee817a80a7027c52c403181e62962006d3c30109001e0038045006207e40a18052800f07e40a18031000e2ddc5ce812702720dec1188b66800f003401881f9028607f4077800712aa298c5348a7114d629b461f8019142e00ce6b6892518ca3a7463885430017032c1104007801a03bc01881f9028607f403580190f2e2494495892318aa31945ea8dad179632dc802805d0066001c2a18059158e288c71280730f960ebc90a838d00f6131c0e781d9049e002c1a9808a80e71e5c4928bd518e2150c712892f100224ac6d685c50b8e1f1c84c807304ca09ec11281a880e701cc7d984f680f7132c83240738472093c9aa8353034501660fe81f9006200340358019200a050c077805d0066001c2a18797124a319465b892d11ce248c5e5892b1b5a315478b80730a0a01ec3cb892b1b5a3c5c2a1892518ca32dc4978801125a239c2e285c70122171c2e28797125636b478b8543124a319465b892f100224b44738b59144a498444e802f016e060407688af099a108a003c0190f2e24946328cb7125e2004496883f12462f2c4958b591b5a31545488a93143603e452680c71e2e40a4930889d09e228d40cf84190f1e0a4400392150f960e0c1c6805905ba131c0598165075d001e3c785bd0b8a171c2948167012e02cc4f0815900fa03441278465000d00ce80280ef0f2e24946328cb7125e200449688e712462f2c6388a9715962b4c514854324c200cc282806f1f5e48543e580ad22c20e248e5816d04ba215c043c9ab036901be2a18d8f18e22f5463285c522c2342c06d91cb023a22a42114033952e1e5c4918bcb12562d649418aa7242a205c019405d83f200c4006814300ba1c5c0298a5680bb07e4018814314b6014e00881fb06d638b2019c5430f2e24b44738923197e24946388bd518ca4a0c55391931f5e3ac48e580bb00dd003601881f90286186408a800d16ee3f6400c86690d321a6c3cb892b1b5a00ac38a813914b61994524402b8de21b5c36a891107c63dfa006c115006218640fc814303fa00344aa8a6314e229ac2a1867f1ada24946328bd518e200cc0158c3f0032285c0298d0b0442) (ReplayFast.packedGroup 6 0x293465b8a55145e276c52b87171c4219240178c490245009e0238a5b03f207f402381650922248c013804703f207f40b2849114a624b4473892b16b224945ea80190066293452a8a2f13b619fc0aa803514ae1c5c6fb8030806b00fc01a87310399011e0018033063a07f4009804c8067011c52c804703fa07e40b280050f3224b44738923164a2f2c4928c7116722afc02885c115b22a940fc81fd02ca00143cc892518e2248c5e58b25125a239c0238b39157e01442de8019107e007c5138ac900a619fc00183a9159200cc568405389e200140b286a7086605ec04b8fff00ae382c00b89ed0686033a028cad9009f007c0028a4113da289c1c78fe51aa2055410e814e806b13c43c580d31ffe00d2023c01303fa07e40b280050f3224945ea9172803307f40018019008e0c7452c804d80060dc41478ba304aa141a023c01914b207e40fe801902ca04ec4928a27157e2f540f28b38807f000c01f804680974d6c20b40498026009e9ad8cbf082d0096278851f0a460fa400dcfff00ad00660fc81fd0026294c52a8a5b149a03745254013800600440fd8b1d0086082c072400f89e210e400e400d93de1544560400ba5fe023a003c8ad00070034003800b001e01140fe8007001a000c005800f002607e400c8025015200543cc892d11ce248c65f8bcb124a31c45ea8a4914a628549ad8a4f00924c4c52b92150035009600786150dd6011c0f587290db6523419e8f450eae2e7200dca4d1c4a295c4a98a4f025a3e642df86ab039e3d1408e817d0405002e0058045000e0034001800b002607e400c933d001a001c39e81fd145e06745248a4d14a6339c4918bcb164a32fc67c805d033e293c00d8a57262227e435693c480371c9402840138c2a2ddc9e28e8703d20f8c68180b88007003400380030026003c022401380060114005c1fb001a001c375804d038e004c0058c470c3a4a8a005c36b00160d2a009c6eb009a00d2001c00d000e000c0078a49000e0034001800f056a1cf40fc81fd0026294c52a838b033a254c5268027003228543cc8049124a24b44978a5718ca2f5463888e7100219b471280250f8a458407b9261023a0974056801a804b17043e48024804f003c526819d004e0c0c182806e804f003c0298a5719e224ac5ac866d071a0e2c02d87c50c8e33c449688e71f5e086c00881fb19d601aa009c007001a000c007873d03f2004c027805900ca00642a180e1125e20044928a55142a254c336802703c64584025406580b2004c0278007001a000c0fc806506060c14007806f93f200ec4ed40658a86003c032879880d706642a180c90cda45840814065925e200449688e712462f2c14a854314aa254c336802722c2016c90a87cb1f5e1c7c116823a80b70a349ad84f10f1e320a02cc007001a000c007804914ad014e37587250c32058405f404f800e0034001800f03f2294a009c007001a000c00781fd1499003e375804d03f60a441b5834d0017082c05c400383f207f4001810f033a07f40fc8003001e0e24005400f946a150c51d400b83f2000c00585432009002e0fc8007001a1bac02681fd00063ec40958f4b151e014c0ed400383f207f4007801300064cf45268a4900321e64497880112462c9400f9005145e295450a8a57057e19b401381b10011000e00981fd03f2003c00c8799124a31c4632801f0006298c5348a6b142e29b433691cb0015000e00981fd03f2003c00c8799125a239c4928c7117aa319400f80070e7a2cd400187c50f8e4dfc1c58389273628d451e8e2523963e643369261023a09748b4801b90a6021a001c1f9166a001c009800f00321e644978801124a2f5400f873d00b6000c00d8a3d142619b475880271c4a012e12e82a88037003400386eb0f3224bc4008923197e2c945e5873d00ba2d24160809900b217142e38179009e20d4435812f02b20192001c799125e20044918cbf164a2f2c4928c7117aa007c5638a3f144a3ac402e82bf0582389484c811d04ba20c4429890f1356006c03587cb071e012c00181b680d7171c032cfad1a49016e0fc8b35001a001c375804d03fa003c00c879900a7248c5e5805300b31f2c38a804680a716f42e08a8b09e200d2009c1fd03f2003c00c8799124632fc5928bcb124a2f54003800d0026293499e873d200a28bc52a805d1a16293c7a58a4a8027003400386eb0e4a18640088012801f003400380591492001c0068059267a07f40fc873d00a6293414a9005145e29544a98a5705da339c988866d124624b4497805b1796239c40081b322c2009c03287cb1f5e1c7c0ab800e80cb17142e3807080b31bac02683670b6200440fd940a80a7001c00680498dd61c94023400d8c1207f40fc89bb14b20164006826d00b207e455f81fd152a29bc4b28007001a2a9402485c115a2019400c8a270f3218cc4928923125a108420f8c711796239c54192152626014c0e78a0b105e1fa4102817f03dd01960fd87f904e627b202cca5903f2001c39e81fd152a2afc9c38a41030a29bc673892317962c9465f805d154a00340328ad100b24c4450540658df61e2c02c826e80bb170405387cb0c6612ac123848d0135014e35586fb00a648f42f18d7909aa1dbc13f825e8007000c0554059827213c437d81f1039a083c3de87a9002207ec3bf81d680a71bec0e381f080a3)) (q (ReplayFast.packedGroup 6 0x1a3469e4011801e1bc413c86f10c2a097c008941f03220f8c05e86d5001b4ddc9a184bf0212015a005c00317de0dcc1e883b303d201b4a4681f68013002456c81fd001207e40068a4313de0bcc3cc892518e22f5454b8001001628a40198a5a8017020400a8cdc801300040fe800b0012296400183711f4e013414783c3069251f4985825e8013000c005837103f207f40b280091d361e644918cbf00021bc4019825f278a340c0ca935f0386101c090810103a6012a005c1f903fa0024005800114b204e43dc8a95144e059474d8799124a31c45ea942313da020466e8d3d09fa05f479a400b801207f40fc800300021bc40b28e9b0f322494638825f03f600644fc8a2f12562d645ea800b14ae1c5c0d581a08033185405781ed0079002e0b2800b149a28544ed8d51010200560be8f151efd002e008801880130004001800906e249741bb920c801307e400480150016006c80293c3005d006e00581f900120054002800102d61e644918a592576000401087072369002e0fc8009002a0014000800b0f320124491400b8c2a1bc400190150042035a004c001003607e4004800b03fa059401785bd004616d40008a5909e2000c1b08139004a1acc3dc825f03f609f49ca80410392096c1e18d8c804b13c409080250f721ddc31e83e307c24c7c02b402f800a1e6449688e712462c945e5892518e229640278b388047000434d801b0c2604dc31c400b810a002600080090016006e0c8825e8017000400586150de207e47bf8f450d6604841f193770daa12fc25e852709e2006a005c00302ee035a004c6f1012a098424c80b88003000456c80010012003c52d400180622b24001800b06e20024011844f006217bc0be828d005e00049f7801d14b100c600580230012000c2f783711cf62c7401893ef0c3a07ac36d403180760022011c0090006002c8f781fd0022024a00ec003072a2fe2005c01d159219fc00e800b001207e4001803114b23ddc00a8795124a31946388a27050a008a018c01d0006002436c8a59003a19fc005800903f2000c7bb80150f2a24ac4918b59197e07f45689461191e025c0cf9236803b007452a800f0011007600e81f90012002c33f8115001e000c18983a912a62854526819d1ada24946328c7100620a149618220806319fc5268d6d125a239c4918cbf179624ac5ac892517aa31940ce8953056a00c41f38a5708321c5c06e8c8f149609d4445803926b6293c3e5813104860e4a01cc56509e22c12018c079024a293c8ce8a4a803b0024007907a801700240058a551592003e0188002801707e400781650cfe1e544928c6518e2007401c800b004500e60fc801d001200d652c800306220d841ca888f1b420414a0a825680630e5444782911c56041412b401d83f2003c0b2867f0f2a24945ea900500264542007c01d15920074004800f14a9007683d800903f2000c1b08395111e0a446d08bf9001e007416f800b07925054108401d83f20024001888f001e2afc6d0801d15d22bfc4928c7118ca19fc011401d80060e541b08311282a32f2007c29100060e5407d4009803a296c00e8a550006003c004831f00520dc400e81f920f63ec45268a4b135e45c4111400983f200740028aff124a19fc6328c71193e40140188003075228540ce8009149900c683d801d803a004c56c401d80260074564402f950626bc54a4023993e000c1d48a272526088200ec013001e000c00e802920024dec0be8f4f16710076009800503f22bfc4928c65157e000c33f8c71193e07f459c85430752289c004c2210306062c0044019963a000c30c806303f602bc021400f801e29640078a5b001e29540078a2f00323a6c0fc8aff124632fc0c6800f004600bc0258e9b15fe24ac5ac818d13f2007437a8a56803b13c430c878b0f0608640f5843901e209c4231801c805f003c83d40239d36000c1d49291124a294c52a8953142a276c6d48c6518e21544110400f801e2b640078a41001e2b24011800f00323a6c0fc8aff1256248c5ac8cbf03fa2a5455f89ed005e03cca568aa4805f0634013d33b27c1008e0078a4100320634948800f03fa2a545648a27124a31c4505802313d9003e0fe8033003206340fc81fd02ca1e544928c71006a00640fe8031005e07e400c81fd031a05943ca892518e2009c2e0800f00ce49ec5458a010046278a017c019031a07e40fe81650f2a24946388033005e00d65658a43141a2a5c514802313dd00ce0018361051e30fc00881fb0086082c71585b10786360a017c1f903fa059400c8e9b031a1e54496883f258e248c65f892518e2319400183a9006200bc0078033006a27a2019d0a3140228740118aa0806328f451a8a1313b227dc0408068801f07e400c81fd031a05943ca892518e2009c0a08e9b125a20fc963892b16b22f546328003075200bc0078033006200d64eb811f13a900ce563871727d900c601880231ea6271c51240319e1227d2007c4f100060d8474d81f90c320224007878b006200e40ae40318386092c6ca805e805f1e54496883f258e24946388c6500060ea45488a1b27320882013cabb14762a3c4f38a210046281200cc019008e296200cc04714b6011c0fc81fd02ca12444918cbf009607e400c8047004e07f40b2849112562d646d6892517aa3194019803514a617142e380ef02ca) (ReplayFast.packedGroup 5 0xdc00080030faa0f2c1204001800218240008013008900060008009000a001c0fd8060800f00040048005000e2964001831f03f61faa003c00900060014014831f06e200040fc83771f62001c11b8795124a2f5400a825f1a0606541fa82b300ea13f4526400780060dc430a86f122f2001c0c98de50f020c8c7bf83e3001a2c32002c001000a2b6400a8a5a800b07e400081fd000a0454005893d18aa46140078cc300463ec43ca8237190a2f4c5808a79280636c2007c6f1002a003c00b81bd1499003e00a8a4a8017045400281fd001200040fc8003001600840078a4d142a27e41428e5d1256248c5ac8cbf0022006452c8a570de2005a008c5bd00224d6a00cc71706261f2c1c181a1033e48e4169917f149d005e2038c24801f00040058009001e000a008c4f11f75002e08a800503fa002400081f91f62002c00d82370f2a24b4473801914b1002e0fc80050002004452c800306c20e54447829121ba041400e85b50e0a097c0fd820f041206449ca825a800b002c56c800503fa005c012801f127a315472e87990a8627fa00fc02b004a07f400b800b0012000412f87bf042a00143cc892d11ce248c592892b16b2007c5208a2714162a54346802d0b822a94278833f004d00b62f585ed071e04a45a681d8805700140fe81f91f621e6449688e7125636b44928c71002e08dc012800b0012030400183a90056171c2e28005144e282c54a8eef1da617cc0f3808302220a62015cd071505005e00480030002003c0058a59000a07f40fc8fb1003e009400180090652002c00081391672097c3dc8261032209f40208b8b03ee005c5138f31190a4cec3cc8923164a24ac5ac8ccb1b5a29045418eef15a2351c3a7844b1bee171c70b8216804b0214005c001002a296c00080150de200140fe800903f2002c5268a5313f20674517868d1cba24b44738019004a4f0452b4025843e309200cc0150c2a00ac52593c5233a040452787310ca6194490d84f100590056378800304be07ec00c400b80060ca4005800f8376097a005c01300061bc412086151f624f143cc869b1256332c5258a53099a003c005825f032209f49af9144801f19a400b81f30eaa1132004c0010006002400a800f001200040128a5b0037008400d4025801e0024000801115b1003e00480010006003c00ac5ef032a097a007c0090002003c00a802394b20086001888f05220074083825f0426082410380550852098a00ac015001e00240008a590037000c4478291003a04144888705209e061c104862d2652040200ac00f03f200d4004400f83fa0024000800f0022293450a89db13f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h61 h63 h64 h81 h97 h110 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3339,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1003,Z4038,Z1003,Z1003⟩,(R Z1716 u33 33),(R u110 Z2472 110)⟩,⟨⟨Z437,Z3578,Z437,Z437⟩,⟨Z1204,Z4107,Z1204,Z1204⟩,(R u97 Z1895 97),Z2659⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,Z1392,(R u110 Z2161 110),Z2793⟩,⟨⟨Z849,(R Z3961 u45 45),Z849,Z849⟩,Z1533,Z2275,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z187,Z3388,Z187,Z187⟩,⟨(R u6 Z1077 6),Z4055,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2560⟩,⟨⟨Z486,Z3635,Z486,Z486⟩,⟨Z1297,Z4125,Z1297,Z1297⟩,(R u7 Z1965 7),Z2680⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3854,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1414,Z2218,(R u63 Z2824 63)⟩,⟨⟨Z899,(R Z3987 u29 29),Z899,Z899⟩,Z1572,(R u110 Z2365 110),Z3084⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1124 7),(R Z4072 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,Z2594⟩,⟨⟨Z527,Z3696,Z527,Z527⟩,⟨(R (R Z1345 u25 25) u59 59),Z4143,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2005,Z2696⟩,⟨⟨(R u71 Z726 71),Z3885,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,Z2234,Z2863⟩,⟨⟨Z942,Z4003,Z942,Z942⟩,Z1619,(R u63 Z2388 63),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3514,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1168,Z4090,Z1168,Z1168⟩,Z1837,Z2643⟩,⟨⟨Z561,Z3759,Z561,Z561⟩,⟨Z1376,(R Z4163 u62 62),Z1376,Z1376⟩,Z2059,Z2765⟩,⟨⟨Z769,Z3925,Z769,Z769⟩,Z1511,Z2256,Z2899⟩,⟨⟨Z981,Z4021,Z981,Z981⟩,(R u97 (R u65 Z1670 65) 97),(R Z2432 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,(R u97 Z1724 97),(R u110 Z2476 110)⟩,⟨⟨Z459,Z3603,Z459,Z459⟩,⟨Z1213,(R Z4111 u62 62),Z1213,Z1213⟩,(R u6 Z1921 6),Z2663⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3811,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1402,Z2179,Z2800⟩,⟨⟨Z860,(R Z3969 u53 53),Z860,Z860⟩,(R u63 Z1541 63),(R u110 Z2307 110),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1093 70),Z4059,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u97 Z1773 97),(R Z2567 u58 58)⟩,⟨⟨Z495,Z3644,Z495,Z495⟩,⟨Z1312,Z4129,Z1312,Z1312⟩,(R u7 Z1977 7),Z2684⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,Z2222,Z2836⟩,⟨⟨Z905,Z3991,Z905,Z905⟩,Z1587,(R u110 Z2369 110),Z3097⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3472,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1139 71),(R Z4077 u29 29),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1823,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z538,Z3712,Z538,Z538⟩,⟨Z1354,(R Z4148 u53 53),Z1354,Z1354⟩,Z2022,Z2729⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),Z2238,(R Z2880 u64 64)⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4007,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1623,(R u63 Z2399 63),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1176,Z4094,Z1176,Z1176⟩,Z1846,Z2647⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,Z1380,(R u121 Z2093 121),Z2780⟩,⟨⟨Z777,Z3933,Z777,Z777⟩,Z1516,Z2261,Z2905⟩,⟨⟨Z986,Z4025,Z986,Z986⟩,(R u97 (R u65 Z1679 65) 97),Z2444,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3375,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z4046 u62 62),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1731,Z2486⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3614,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨(R u121 Z1255 121),Z4116,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1941 70),Z2667⟩,⟨⟨(R u6 Z647 6),Z3823,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,(R (R Z2194 u41 41) u59 59),Z2804⟩,⟨⟨Z884,Z3979,Z884,Z884⟩,(R u63 Z1553 63),(R u110 Z2356 110),(R Z3050 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1100 70),Z4064,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2579⟩,⟨⟨Z507,Z3652,Z507,Z507⟩,⟨(R Z1320 u122 122),(R Z4134 u45 45),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,Z2226,Z2845⟩,⟨⟨Z913,Z3995,Z913,Z913⟩,Z1601,(R u110 Z2376 110),(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3491,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1148 71),(R (R Z4081 u29 29) u45 45),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,Z2625⟩,⟨⟨Z552,Z3718,Z552,Z552⟩,⟨Z1367,(R Z4153 u53 53),Z1367,Z1367⟩,Z2038,Z2739⟩,⟨⟨Z749,Z3909,Z749,Z749⟩,Z1481,Z2242,(R Z2885 u64 64)⟩,⟨⟨Z956,(R Z4011 u62 62),Z956,Z956⟩,Z1628,Z2410,Z3303⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1186,Z4098,Z1186,Z1186⟩,Z1850,Z2651⟩,⟨⟨Z569,Z3778,Z569,Z569⟩,Z1384,(R u121 (R u97 Z2104 97) 121),Z2784⟩,⟨⟨Z786,Z3945,Z786,Z786⟩,Z1520,Z2265,Z2909⟩,⟨⟨Z990,Z4029,Z990,Z990⟩,(R u97 (R u65 Z1685 65) 97),(R Z2460 u64 64),Z3321⟩⟩⟩,⟨⟨⟨⟨Z161,Z3382,Z161,Z161⟩,⟨(R u6 Z1071 6),Z4051,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨Z477,Z3618,Z477,Z477⟩,⟨(R (R Z1292 u25 25) u58 58),Z4120,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u110 (R u70 Z1949 70) 110),Z2676⟩,⟨⟨(R u70 Z667 70),Z3828,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1410,Z2203,Z2813⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z3983,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1563,(R u110 Z2360 110),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3433,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1110,(R Z4068 u45 45),Z1110,Z1110⟩,(R u97 Z1786 97),(R Z2589 u122 122)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3658,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,⟨Z1328,(R (R Z4138 u45 45) u62 62),Z1328,Z1328⟩,(R u71 Z2000 71),Z2692⟩,⟨⟨(R u71 Z717 71),Z3881,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2230,(R Z2857 u127 127)⟩,⟨⟨Z924,Z3999,Z924,Z924⟩,(R Z1612 u64 64),(R u110 Z2380 110),(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3508,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1155 71),(R (R Z4085 u29 29) u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,Z2630⟩,⟨⟨Z557,Z3724,Z557,Z557⟩,⟨Z1372,(R Z4158 u53 53),Z1372,Z1372⟩,Z2048,(R Z2750 u125 125)⟩,⟨⟨Z758,Z3917,Z758,Z758⟩,(R (R Z1506 u29 29) u62 62),Z2252,Z2892⟩,⟨⟨Z976,Z4017,Z976,Z976⟩,Z1636,Z2419,Z3307⟩⟩,⟨⟨⟨Z428,Z3572,Z428,Z428⟩,⟨Z1196,Z4103,Z1196,Z1196⟩,Z1886,Z2655⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,Z1388,(R (R (R Z2140 u41 41) u46 46) u58 58),Z2788⟩,⟨⟨(R u1 Z795 1),Z3953,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2269,(R u121 Z2937 121)⟩,⟨⟨Z999,(R Z4034 u29 29),Z999,Z999⟩,Z1705,Z2466,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1005,(R Z4039 u45 45),Z1005,Z1005⟩,(R u97 Z1720 97),(R u110 Z2473 110)⟩,⟨⟨Z440,Z3579,Z440,Z440⟩,⟨Z1207,(R Z4108 u53 53),Z1207,Z1207⟩,(R Z1902 u69 69),Z2660⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,Z1393,(R Z2167 u122 122),Z2794⟩,⟨⟨Z854,Z3963,Z854,Z854⟩,Z1534,(R u110 Z2303 110),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3390,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u70 Z1086 70),Z4056,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1768 u33 33),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z487,Z3637,Z487,Z487⟩,⟨Z1300,Z4126,Z1300,Z1300⟩,(R u7 Z1967 7),Z2681⟩,⟨⟨(R u70 Z676 70),Z3858,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2219,(R Z2829 u53 53)⟩,⟨⟨Z900,(R Z3988 u29 29),Z900,Z900⟩,(R Z1584 u127 127),(R u110 Z2366 110),Z3085⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3469,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u7 Z1127 7),Z4073,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1820,Z2604⟩,⟨⟨Z528,Z3707,Z528,Z528⟩,⟨(R (R Z1346 u25 25) u59 59),Z4144,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2011,Z2697⟩,⟨⟨(R u71 Z727 71),Z3886,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2235,Z2869⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4004,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1620,Z2389,(R u63 (R u61 Z3225 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3515,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1170,Z4091,Z1170,Z1170⟩,Z1839,Z2644⟩,⟨⟨Z562,Z3760,Z562,Z562⟩,⟨Z1377,(R Z4165 u62 62),Z1377,Z1377⟩,Z2060,Z2766⟩,⟨⟨Z771,Z3927,Z771,Z771⟩,Z1512,Z2257,Z2902⟩,⟨⟨Z983,Z4022,Z983,Z983⟩,(R u97 (R u65 Z1673 65) 97),(R Z2433 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3357,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1039,(R Z4043 u53 53),Z1039,Z1039⟩,(R u97 Z1725 97),(R u110 Z2477 110)⟩,⟨⟨Z460,Z3608,Z460,Z460⟩,⟨Z1214,Z4113,Z1214,Z1214⟩,(R u6 Z1924 6),Z2664⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3816,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1403,Z2188,Z2801⟩,⟨⟨Z863,Z3971,Z863,Z863⟩,(R u63 Z1543 63),(R u110 Z2309 110),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u97 Z1774 97),Z2568⟩,⟨⟨Z496,Z3645,Z496,Z496⟩,⟨(R Z1317 u122 122),(R Z4130 u62 62),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1978 7),Z2685⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,Z2223,Z2838⟩,⟨⟨Z907,Z3992,Z907,Z907⟩,Z1589,(R u110 Z2371 110),Z3098⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3477,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1142 71),(R Z4078 u29 29),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1824,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z548,Z3713,Z548,Z548⟩,⟨Z1355,Z4149,Z1355,Z1355⟩,Z2025,Z2730⟩,⟨⟨Z735,Z3903,Z735,Z735⟩,(R Z1478 u125 125),Z2239,(R Z2881 u64 64)⟩,⟨⟨Z951,Z4008,Z951,Z951⟩,Z1624,(R u63 Z2401 63),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1178,Z4095,Z1178,Z1178⟩,Z1847,Z2648⟩,⟨⟨Z566,Z3764,Z566,Z566⟩,Z1381,(R u121 Z2096 121),Z2781⟩,⟨⟨Z778,(R Z3935 u62 62),Z778,Z778⟩,Z1517,Z2262,Z2906⟩,⟨⟨Z987,Z4026,Z987,Z987⟩,(R u97 (R u65 Z1681 65) 97),(R (R Z2456 u46 46) u64 64),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3376,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4048,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1733,(R u121 Z2516 121)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3615,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨(R (R Z1263 u73 73) u81 81),Z4117,(R (R Z1263 u73 73) u81 81),(R (R Z1263 u73 73) u81 81)⟩,(R u70 Z1944 70),Z2673⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1407,(R Z2195 u59 59),Z2805⟩,⟨⟨Z886,Z3980,Z886,Z886⟩,(R Z1555 u29 29),(R u110 Z2357 110),Z3052⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3425,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1102 70),Z4065,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,Z2580⟩,⟨⟨Z510,Z3653,Z510,Z510⟩,⟨(R Z1321 u122 122),(R (R Z4135 u45 45) u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1994 71),Z2689⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1423,Z2227,(R Z2853 u127 127)⟩,⟨⟨Z916,Z3996,Z916,Z916⟩,Z1608,(R u110 Z2377 110),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3500,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1150 71),(R Z4082 u29 29),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,Z2626⟩,⟨⟨Z553,Z3719,Z553,Z553⟩,⟨Z1369,Z4154,Z1369,Z1369⟩,Z2042,Z2742⟩,⟨⟨Z751,(R Z3911 u29 29),Z751,Z751⟩,Z1492,Z2243,Z2886⟩,⟨⟨Z973,(R Z4012 u62 62),Z973,Z973⟩,Z1633,Z2412,Z3304⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3568,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1190,Z4099,Z1190,Z1190⟩,Z1851,Z2652⟩,⟨⟨Z570,Z3780,Z570,Z570⟩,Z1385,(R u121 (R u97 Z2107 97) 121),Z2785⟩,⟨⟨Z787,Z3947,Z787,Z787⟩,Z1522,Z2266,Z2910⟩,⟨⟨Z993,(R Z4030 u62 62),Z993,Z993⟩,(R u97 Z1687 97),(R (R Z2461 u46 46) u64 64),Z3323⟩⟩⟩,⟨⟨⟨⟨Z162,Z3384,Z162,Z162⟩,⟨(R u6 Z1073 6),Z4052,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1751,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z478,Z3619,Z478,Z478⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4121 u62 62),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3829,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1411,Z2206,(R u63 Z2814 63)⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z3984,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1565,(R u110 Z2361 110),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3434,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1116 7),Z4069,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,(R Z2591 u122 122)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3660,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,⟨Z1330,Z4140,Z1330,Z1330⟩,(R u71 Z2002 71),Z2693⟩,⟨⟨(R u71 Z720 71),Z3882,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2231,(R Z2858 u127 127)⟩,⟨⟨Z929,Z4000,Z929,Z929⟩,(R Z1613 u64 64),(R u110 Z2381 110),Z3199⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3509,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1156 71),(R Z4086 u29 29),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,Z2639⟩,⟨⟨Z558,Z3756,Z558,Z558⟩,⟨Z1373,(R Z4159 u53 53),Z1373,Z1373⟩,Z2049,(R Z2751 u125 125)⟩,⟨⟨Z760,Z3919,Z760,Z760⟩,Z1508,Z2253,Z2894⟩,⟨⟨Z977,(R Z4018 u29 29),Z977,Z977⟩,Z1637,Z2421,Z3308⟩⟩,⟨⟨⟨Z431,Z3574,Z431,Z431⟩,⟨Z1198,(R Z4104 u45 45),Z1198,Z1198⟩,(R u97 Z1889 97),Z2656⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,Z1389,(R (R Z2141 u41 41) u58 58),Z2790⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3955,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1528,Z2270,(R u121 Z2938 121)⟩,⟨⟨Z1000,Z4035,Z1000,Z1000⟩,Z1707,Z2469,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3351,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R (R (R Z1028 u5 5) u29 29) u53 53),Z4040,(R (R (R Z1028 u5 5) u29 29) u53 53),(R (R (R Z1028 u5 5) u29 29) u53 53)⟩,(R u97 Z1721 97),(R u110 Z2474 110)⟩,⟨⟨Z442,Z3598,Z442,Z442⟩,⟨Z1210,Z4109,Z1210,Z1210⟩,Z1905,Z2661⟩,⟨⟨Z616,Z3799,Z616,Z616⟩,Z1394,Z2170,Z2796⟩,⟨⟨Z856,Z3965,Z856,Z856⟩,Z1539,(R u110 Z2304 110),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3410,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u70 Z1089 70),Z4057,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1769 u33 33),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z490,Z3641,Z490,Z490⟩,⟨Z1303,(R Z4127 u53 53),Z1303,Z1303⟩,(R u7 Z1968 7),Z2682⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3859,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1416,Z2220,Z2833⟩,⟨⟨Z902,Z3989,Z902,Z902⟩,(R Z1585 u127 127),(R u110 Z2367 110),Z3095⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1821,Z2613⟩,⟨⟨Z529,Z3708,Z529,Z529⟩,⟨(R Z1347 u59 59),(R Z4145 u62 62),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2016,Z2698⟩,⟨⟨(R u71 Z729 71),Z3895,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,Z2236,Z2875⟩,⟨⟨(R (R Z947 u67 67) u81 81),(R Z4005 u53 53),(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1621,(R u63 Z2390 63),(R u63 (R u61 Z3226 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3519,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1172,Z4092,Z1172,Z1172⟩,Z1841,Z2645⟩,⟨⟨Z563,Z3761,Z563,Z563⟩,Z1378,Z2061,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z772,(R Z3929 u53 53),Z772,Z772⟩,Z1513,Z2258,Z2903⟩,⟨⟨Z984,(R Z4023 u45 45),Z984,Z984⟩,(R u97 (R u65 Z1675 65) 97),(R Z2434 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3372,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1045,Z4044,Z1045,Z1045⟩,(R u97 Z1727 97),Z2479⟩,⟨⟨Z463,Z3610,Z463,Z463⟩,⟨(R u121 Z1246 121),(R Z4114 u45 45),(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1935 70),Z2665⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,Z1404,(R (R Z2191 u41 41) u59 59),Z2802⟩,⟨⟨Z866,Z3973,Z866,Z866⟩,(R u63 Z1544 63),(R u110 Z2311 110),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1097 70),(R Z4061 u62 62),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u97 Z1775 97),Z2570⟩,⟨⟨Z500,Z3647,Z500,Z500⟩,⟨(R Z1318 u122 122),(R Z4132 u45 45),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1988 71),Z2686⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,Z2224,Z2839⟩,⟨⟨Z909,Z3993,Z909,Z909⟩,Z1590,(R u110 Z2372 110),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3479,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1144 71),(R Z4079 u29 29),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1825,(R Z2619 u59 59)⟩,⟨⟨Z550,Z3715,Z550,Z550⟩,⟨Z1360,Z4150,Z1360,Z1360⟩,Z2028,Z2733⟩,⟨⟨Z739,Z3905,Z739,Z739⟩,(R Z1479 u125 125),Z2240,Z2882⟩,⟨⟨Z952,Z4009,Z952,Z952⟩,Z1626,(R Z2404 u45 45),Z3301⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1181,Z4096,Z1181,Z1181⟩,Z1848,Z2649⟩,⟨⟨Z567,Z3775,Z567,Z567⟩,Z1382,(R u121 (R u97 Z2098 97) 121),Z2782⟩,⟨⟨Z781,Z3940,Z781,Z781⟩,Z1518,Z2263,Z2907⟩,⟨⟨Z988,(R Z4027 u53 53),Z988,Z988⟩,(R u97 (R u65 Z1682 65) 97),(R (R Z2458 u46 46) u64 64),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3378,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,(R Z4049 u29 29),Z1057,Z1057⟩,Z1736,(R u121 Z2519 121)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3616,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1269,(R Z4118 u53 53),Z1269,Z1269⟩,(R u110 (R u70 Z1946 70) 110),Z2674⟩,⟨⟨(R u70 Z661 70),Z3826,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1408,(R (R Z2196 u41 41) u59 59),Z2806⟩,⟨⟨Z889,Z3981,Z889,Z889⟩,Z1561,(R u110 Z2358 110),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3427,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1103 70),Z4066,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u97 Z1783 97),Z2583⟩,⟨⟨Z519,Z3654,Z519,Z519⟩,⟨Z1322,(R Z4136 u45 45),Z1322,Z1322⟩,(R u71 Z1997 71),Z2690⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1425,Z2228,(R Z2854 u127 127)⟩,⟨⟨Z919,(R Z3997 u45 45),Z919,Z919⟩,(R Z1609 u64 64),(R u110 Z2378 110),Z3103⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3501,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1152 71),(R Z4083 u29 29),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,Z2627⟩,⟨⟨Z554,Z3721,Z554,Z554⟩,⟨Z1370,Z4155,Z1370,Z1370⟩,Z2043,(R Z2747 u125 125)⟩,⟨⟨Z752,Z3913,Z752,Z752⟩,Z1493,Z2250,Z2887⟩,⟨⟨Z974,Z4015,Z974,Z974⟩,Z1634,Z2413,Z3305⟩⟩,⟨⟨⟨Z421,Z3569,Z421,Z421⟩,⟨Z1191,(R Z4100 u62 62),Z1191,Z1191⟩,(R u97 Z1879 97),Z2653⟩,⟨⟨Z574,Z3782,Z574,Z574⟩,Z1386,Z2117,Z2786⟩,⟨⟨Z789,Z3949,Z789,Z789⟩,Z1523,Z2267,Z2911⟩,⟨⟨Z994,Z4032,Z994,Z994⟩,Z1693,(R u110 Z2464 110),Z3327⟩⟩⟩,⟨⟨⟨⟨Z163,Z3385,Z163,Z163⟩,⟨(R u6 Z1074 6),Z4053,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1752,(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z481,Z3620,Z481,Z481⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4123 u45 45),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u110 (R u70 Z1951 70) 110),Z2678⟩,⟨⟨(R u70 Z670 70),Z3830,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1412,Z2214,(R u63 Z2815 63)⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z3985,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1566,(R u110 Z2362 110),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1118 7),Z4070,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1797 u67 67),(R Z2592 u122 122)⟩,⟨⟨(R Z525 u67 67),Z3689,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1339,Z4141,Z1339,Z1339⟩,(R u71 Z2003 71),Z2694⟩,⟨⟨(R u71 Z721 71),Z3883,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,Z2232,Z2859⟩,⟨⟨Z931,Z4001,Z931,Z931⟩,Z1616,Z2382,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3510,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨Z1158,(R Z4087 u29 29),Z1158,Z1158⟩,Z1835,Z2641⟩,⟨⟨Z559,Z3757,Z559,Z559⟩,⟨Z1374,(R (R Z4160 u53 53) u62 62),Z1374,Z1374⟩,Z2051,(R Z2752 u125 125)⟩,⟨⟨Z761,(R Z3921 u45 45),Z761,Z761⟩,Z1509,Z2254,Z2896⟩,⟨⟨Z978,Z4019,Z978,Z978⟩,Z1638,(R Z2429 u127 127),Z3309⟩⟩,⟨⟨⟨Z433,Z3575,Z433,Z433⟩,⟨Z1200,Z4105,Z1200,Z1200⟩,(R u97 Z1890 97),Z2657⟩,⟨⟨Z578,Z3787,Z578,Z578⟩,Z1390,(R (R Z2143 u46 46) u58 58),Z2791⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1531,Z2271,(R u121 Z2942 121)⟩,⟨⟨Z1001,Z4036,Z1001,Z1001⟩,Z1710,Z2470,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,Z4041,Z1032,Z1032⟩,(R u97 Z1722 97),(R u110 Z2475 110)⟩,⟨⟨Z446,Z3602,Z446,Z446⟩,⟨Z1212,Z4110,Z1212,Z1212⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨Z622,Z3810,Z622,Z622⟩,Z1395,Z2177,Z2797⟩,⟨⟨Z858,Z3967,Z858,Z858⟩,Z1540,(R u110 Z2306 110),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3412,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u70 Z1091 70),(R Z4058 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1772 u33 33),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z493,Z3642,Z493,Z493⟩,⟨Z1306,Z4128,Z1306,Z1306⟩,(R u7 Z1976 7),Z2683⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3860,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1417,Z2221,Z2835⟩,⟨⟨Z903,Z3990,Z903,Z903⟩,(R Z1586 u127 127),(R u110 Z2368 110),Z3096⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3471,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1130 7),(R Z4075 u62 62),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1822,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z537,Z3710,Z537,Z537⟩,⟨Z1353,Z4147,Z1353,Z1353⟩,Z2019,Z2699⟩,⟨⟨(R u71 Z730 71),Z3899,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),Z2237,Z2878⟩,⟨⟨(R (R Z948 u67 67) u81 81),(R Z4006 u53 53),(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,Z1622,(R u63 Z2392 63),(R u63 (R u61 Z3227 61) 63)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3545,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1174,(R Z4093 u45 45),Z1174,Z1174⟩,Z1842,Z2646⟩,⟨⟨Z564,Z3762,Z564,Z564⟩,Z1379,Z2063,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z775,Z3931,Z775,Z775⟩,Z1514,Z2259,Z2904⟩,⟨⟨Z985,Z4024,Z985,Z985⟩,(R u97 (R u65 Z1676 65) 97),Z2435,(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3373,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4045,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1730,Z2481⟩,⟨⟨Z466,Z3613,Z466,Z466⟩,⟨(R u121 Z1249 121),Z4115,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u110 (R u70 Z1940 70) 110),Z2666⟩,⟨⟨(R u6 Z644 6),Z3820,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,(R (R Z2193 u41 41) u59 59),Z2803⟩,⟨⟨Z882,(R Z3975 u62 62),Z882,Z882⟩,(R u63 Z1552 63),(R Z2328 u125 125),(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3422,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1099 70),(R Z4063 u29 29),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2571⟩,⟨⟨Z506,Z3651,Z506,Z506⟩,⟨(R Z1319 u122 122),(R Z4133 u45 45),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1991 71),Z2687⟩,⟨⟨(R u7 Z700 7),Z3864,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2225,Z2844⟩,⟨⟨Z911,Z3994,Z911,Z911⟩,Z1595,(R u110 Z2374 110),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3486,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1146 71),(R Z4080 u29 29),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z551,Z3716,Z551,Z551⟩,⟨Z1365,(R Z4151 u62 62),Z1365,Z1365⟩,Z2034,Z2736⟩,⟨⟨Z746,Z3907,Z746,Z746⟩,(R Z1480 u125 125),Z2241,(R Z2884 u64 64)⟩,⟨⟨Z954,Z4010,Z954,Z954⟩,Z1627,Z2409,Z3302⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1184,(R Z4097 u53 53),Z1184,Z1184⟩,Z1849,Z2650⟩,⟨⟨Z568,Z3776,Z568,Z568⟩,Z1383,(R u121 Z2102 121),Z2783⟩,⟨⟨Z784,Z3943,Z784,Z784⟩,Z1519,Z2264,Z2908⟩,⟨⟨Z989,Z4028,Z989,Z989⟩,(R u97 (R u65 Z1684 65) 97),(R (R Z2459 u46 46) u64 64),Z3320⟩⟩⟩,⟨⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨(R u6 Z1069 6),Z4050,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u66 66),(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z474,Z3617,Z474,Z474⟩,⟨(R (R Z1291 u25 25) u58 58),Z4119,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R u70 Z664 70),Z3827,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,Z2201,(R u63 Z2811 63)⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z3982,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1562,(R u110 Z2359 110),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3432,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1105,Z4067,Z1105,Z1105⟩,(R u97 Z1784 97),(R Z2588 u122 122)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3656,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,⟨Z1327,(R Z4137 u45 45),Z1327,Z1327⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨(R u71 Z714 71),Z3880,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,Z2229,(R Z2856 u127 127)⟩,⟨⟨Z921,(R Z3998 u45 45),Z921,Z921⟩,(R Z1610 u64 64),(R u110 Z2379 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1153 71),(R Z4084 u29 29),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,Z2628⟩,⟨⟨Z555,Z3722,Z555,Z555⟩,⟨Z1371,(R Z4156 u62 62),Z1371,Z1371⟩,Z2045,(R Z2748 u125 125)⟩,⟨⟨Z755,Z3915,Z755,Z755⟩,(R (R Z1505 u29 29) u62 62),Z2251,Z2890⟩,⟨⟨Z975,Z4016,Z975,Z975⟩,Z1635,Z2415,Z3306⟩⟩,⟨⟨⟨Z425,Z3570,Z425,Z425⟩,⟨Z1194,Z4102,Z1194,Z1194⟩,(R u97 Z1884 97),Z2654⟩,⟨⟨Z575,Z3783,Z575,Z575⟩,Z1387,(R (R (R Z2138 u41 41) u46 46) u58 58),Z2787⟩,⟨⟨Z790,(R Z3951 u29 29),Z790,Z790⟩,Z1525,Z2268,(R u121 Z2936 121)⟩,⟨⟨Z998,Z4033,Z998,Z998⟩,Z1704,(R u110 Z2465 110),Z3328⟩⟩⟩,⟨⟨⟨⟨Z164,Z3386,Z164,Z164⟩,⟨(R u6 Z1076 6),(R Z4054 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,Z2541⟩,⟨⟨Z484,Z3632,Z484,Z484⟩,⟨(R Z1295 u58 58),Z4124,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1958,Z2679⟩,⟨⟨(R u70 Z673 70),Z3831,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1413,Z2217,(R u63 Z2823 63)⟩,⟨⟨Z898,Z3986,Z898,Z898⟩,Z1571,(R u110 Z2363 110),Z3083⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3690,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4142 u53 53),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z2004 71),Z2695⟩,⟨⟨(R u71 Z723 71),Z3884,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,Z2233,Z2862⟩,⟨⟨Z933,Z4002,Z933,Z933⟩,Z1617,Z2387,(R u110 Z3204 110)⟩⟩,⟨⟨⟨Z315,Z3512,Z315,Z315⟩,⟨Z1163,(R (R Z4088 u29 29) u62 62),Z1163,Z1163⟩,Z1836,Z2642⟩,⟨⟨Z560,Z3758,Z560,Z560⟩,⟨Z1375,Z4162,Z1375,Z1375⟩,Z2054,Z2753⟩,⟨⟨Z766,Z3923,Z766,Z766⟩,Z1510,Z2255,Z2898⟩,⟨⟨Z979,Z4020,Z979,Z979⟩,Z1639,(R Z2431 u127 127),Z3310⟩⟩,⟨⟨⟨Z434,Z3577,Z434,Z434⟩,⟨Z1202,Z4106,Z1202,Z1202⟩,Z1892,Z2658⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,Z1391,(R u110 Z2154 110),Z2792⟩,⟨⟨Z847,Z3959,Z847,Z847⟩,Z1532,Z2272,(R u121 Z2943 121)⟩,⟨⟨Z1002,Z4037,Z1002,Z1002⟩,(R Z1715 u33 33),Z2471,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
