import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 7315267629) (lf 121510330671253) (lf 8121024568)) (node (node (lf 1695879) (lf 16913072200) (lf 1695879) (lf 1695879)) (lf 1515577) (lf 139103053717661) (lf 3490073)) (node (lf 7969714099905612644488) (lf 4228358177) (lf 1908841) (lf 3424613)) (node (lf 1351717) (lf 113813212455107) (lf 16175177901) (lf 2064517))) (node (node (node (lf 172037) (lf 14631108648) (lf 172037) (lf 172037)) (lf 7449485359) (lf 123709622509781) (lf 1153060608667254972)) (node (node (lf 10403094675) (lf 15034171488) (lf 10403094675) (lf 10403094675)) (lf 8120639529) (lf 122610245099727) (lf 3473717)) (node (lf 4093911069) (lf 55531042054213) (lf 57731139051561) (lf 3457393)) (node (lf 6641602578041397330052) (lf 15906480331) (lf 62129856897071) (lf 14362402902))) (node (node (node (lf 40134926082057) (lf 131953475846196) (lf 40134926082057) (lf 40134926082057)) (lf 7583703087) (lf 9150593986187843240136) (lf 3260675)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 105016045559963) (lf 123709890961617) (lf 3547567)) (node (lf 6375596055) (lf 8412670172896167501956) (lf 132506789388489) (lf 1187845)) (node (lf 127005875314855) (lf 13893198023) (lf 13577312605488510992464) (lf 10201735192))) (node (node (node (lf 1417361) (lf 14362820694) (lf 1417361) (lf 1417361)) (lf 103916265447589) (lf 1567303803253391388) (lf 3260685)) (node (lf 100615985504407) (lf 139100905971885) (lf 128108474179749) (lf 3359063)) (node (lf 6509830175) (lf 40136939708425) (lf 16040960171) (lf 14228168788)) (node (lf 8560081976655523119240) (lf 123709085556937) (lf 8892402629997261095088) (lf 15033171985)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 11611234469) (lf 120960574849172) (lf 16712016089)) (node (node (lf 927837191354318982) (lf 125358553464916) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279136309) (lf 9298167940976408625308) (lf 3326245)) (node (lf 155033153011739) (lf 1441185969646010416) (lf 57731273498665) (lf 3359079)) (node (lf 55528894341157) (lf 14698537163) (lf 16980484301) (lf 11275395112))) (node (node (node (lf 1220741) (lf 131952670539816) (lf 1220741) (lf 1220741)) (lf 11879702699) (lf 123709622509721) (lf 141304224751857)) (node (node (lf 29138736029715) (lf 16644784248) (lf 29138736029715) (lf 29138736029715)) (lf 101717107974297) (lf 1843297) (lf 3408183)) (node (lf 6241624093) (lf 125907571876035) (lf 66527500509225) (lf 3449251)) (node (lf 56627600613411) (lf 14832738501) (lf 7449927727) (lf 15033491552))) (node (node (node (lf 110512261243017) (lf 109963377180726) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526761) (lf 122610379350171) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 16913465464) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104466222637210) (lf 9445746397716005191888) (lf 3227975)) (node (lf 12819112095) (lf 47834058006599) (lf 128108474212521) (lf 10201636888)) (node (lf 8486322024707362447494) (lf 16040714439) (lf 13577312604388730732592) (lf 12080783412))) (node (node (node (lf 1679517) (lf 15436562534) (lf 1679517) (lf 1679517)) (lf 103366442524820) (lf 123709890977949) (lf 3211535)) (node (lf 1253401) (lf 1564735) (lf 127558718357668) (lf 3490135)) (node (lf 123705863954585) (lf 12101532530700077006856) (lf 15973843114) (lf 1785989)) (node (lf 102816082665643) (lf 8265082710607389065360) (lf 2040039) (lf 15435874321)))) (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 188022797295686) (lf 141303956185273)) (node (node (lf 663569) (lf 16913170516) (lf 663569) (lf 663569)) (lf 66524279136297) (lf 53332690001951) (lf 3375401)) (node (lf 120409073885339) (lf 4765294659) (lf 66527500755017) (lf 3506535)) (node (lf 125905424130211) (lf 6241787981) (lf 132507057823917) (lf 12214919222))) (node (node (node (lf 188423) (lf 12483723316) (lf 188423) (lf 188423)) (lf 12819226795) (lf 123709622493337) (lf 141304157634784)) (node (node (lf 46732801187861) (lf 131956428636256) (lf 46732801187861) (lf 46732801187861)) (lf 136901614280873) (lf 1585320401457348688) (lf 3522871)) (node (lf 14832345243) (lf 117111747322053) (lf 128108608659657) (lf 3359103)) (node (lf 56628003266595) (lf 1695823) (lf 16040911055) (lf 15436144742))) (node (node (node (lf 237585) (lf 123157516910646) (lf 237585) (lf 237585)) (lf 1080961229026328720) (lf 122060556427418) (lf 3178761)) (node (lf 47830433718291) (lf 1548349) (lf 9445746397715736690848) (lf 3178833)) (node (lf 14966579355) (lf 56630687948871) (lf 136904835670185) (lf 12080685108)) (node (lf 89464347826474012186542088) (lf 53331750395977) (lf 132507192074449) (lf 13422362641))) (node (node (node (lf 385041) (lf 116561655005256) (lf 385041) (lf 385041)) (lf 1396149973103861798) (lf 139103053766861) (lf 3326223)) (node (lf 10330428896601853558792) (lf 516127) (lf 61029808136231) (lf 3375457)) (node (lf 1008894837821472912) (lf 128107668906181) (lf 1941613) (lf 15301910628)) (node (lf 12550774955) (lf 51132995510293) (lf 1892535) (lf 16643981329)))) (node (node (node (node (lf 1597603) (lf 12483625000) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 1540282755446259734) (lf 141304224522429)) (node (node (lf 1712273) (lf 126458199326806) (lf 1712273) (lf 1712273)) (lf 8120639541) (lf 6376054815) (lf 3522857)) (node (lf 837756402579759250) (lf 111063963566275) (lf 62129454227529) (lf 3285391)) (node (lf 99517413531813) (lf 7315628109) (lf 139104127590573) (lf 13422878792))) (node (node (node (lf 1237127) (lf 14631206964) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 136904298930377) (lf 3187075)) (node (node (lf 117108257235091) (lf 131956697071716) (lf 117108257235091) (lf 117108257235091)) (lf 1116994424628740264) (lf 141302345490653) (lf 3440961)) (node (lf 12684861589) (lf 7822338331541218279556) (lf 132506789404841) (lf 3473791)) (node (lf 96218610196643) (lf 7449862223) (lf 62129856946257) (lf 16644104312))) (node (node (node (lf 630813) (lf 136351656640566) (lf 630813) (lf 630813)) (lf 1387141674337476628) (lf 1810525) (lf 3326217)) (node (lf 47832447049751) (lf 103916399665309) (lf 1603340847951945764) (lf 3424597)) (node (lf 8191210140627843104918) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 1523845)) (node (lf 101716705222821) (lf 101553310987325458780586000) (lf 141303419314353) (lf 14362001425))) (node (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 105015777091735) (lf 123709890928797) (lf 3277079)) (node (lf 101715094446217) (lf 105015844192414) (lf 13208364209916567142438) (lf 3490145)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 1639370194458083372) (lf 16107217008)) (node (lf 12550758563) (lf 1531274456545656852) (lf 991336) (lf 92369177608216))))) (node (node (node (node (node (lf 548883) (lf 116558433779736) (lf 548883) (lf 548883)) (lf 7315234853) (lf 120960776315076) (lf 17249018089)) (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 3825655861) (lf 9298167940976811344076) (lf 3522841)) (node (lf 7969822186296669536392) (lf 4228325425) (lf 62129454243941) (lf 3457381)) (node (lf 55528894275619) (lf 120410282221763) (lf 16980484325) (lf 1187975))) (node (node (node (lf 303109) (lf 123156577386536) (lf 303109) (lf 303109)) (lf 4228243495) (lf 119311441764553) (lf 139104060407996)) (node (node (lf 10403111059) (lf 15302606948) (lf 10403111059) (lf 10403111059)) (lf 8120639513) (lf 122610245099679) (lf 3506485)) (node (lf 6241394717) (lf 55531042086981) (lf 66528037642313) (lf 3482023)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 7584211023) (lf 1785863))) (node (node (node (lf 79790579942186610048679940) (lf 136351522422836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703017) (lf 9150593986187843240088) (lf 3326211)) (node (node (lf 117108525703317) (lf 16913317990) (lf 117108525703317) (lf 117108525703317)) (lf 103916399583387) (lf 141302345474265) (lf 3178821)) (node (lf 6375858207) (lf 1630279) (lf 132506789388457) (lf 1089553)) (node (lf 127005338427555) (lf 14966972619) (lf 13577312605488510992432) (lf 11274616849))) (node (node (node (lf 1679505) (lf 1786042) (lf 1679505) (lf 1679505)) (lf 103916265447573) (lf 123709890978005) (lf 3293453)) (node (lf 100615985488019) (lf 139100905971869) (lf 130307497435301) (lf 3408215)) (node (lf 2214830105) (lf 12101532530700077023300) (lf 15906463915) (lf 14362001413)) (node (lf 8560118005452542083208) (lf 132505178579145) (lf 9445818464107209818288) (lf 15033573472)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 12684992683) (lf 990910679573102740) (lf 16712016057)) (node (node (lf 139273) (lf 126458065109076) (lf 139273) (lf 139273)) (lf 3825655849) (lf 1826911) (lf 3162407)) (node (lf 102815008792731) (lf 1441185969646010400) (lf 66528037642343) (lf 3408231)) (node (lf 88255274378863047984037892) (lf 14698504387) (lf 16980484269) (lf 12080021511))) (node (node (node (lf 1351813) (lf 136350717116456) (lf 1351813) (lf 1351813)) (lf 12819243183) (lf 119311441666201) (lf 141304224751841)) (node (node (lf 46732801122323) (lf 2064602) (lf 46732801122323) (lf 46732801122323)) (lf 101717107875993) (lf 53332690051153) (lf 3424567)) (node (lf 10805813403) (lf 117111747289283) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 56628003282983) (lf 15906480325) (lf 16175194343) (lf 15301640199))) (node (node (node (lf 6198790635083801870468) (lf 116560447045686) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 121510733373595) (lf 3514795)) (node (lf 7822122132367603810436) (lf 855787295844155546) (lf 8302034753247350751392) (lf 3375433)) (node (lf 14966595743) (lf 56630687899719) (lf 136905372803273) (lf 11274616837)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 132507192107241) (lf 12214255633))) (node (node (node (lf 1679533) (lf 16107651184) (lf 1679533) (lf 1679533)) (lf 101167217803412) (lf 121510733455565) (lf 3244303)) (node (lf 18143619768341) (lf 4228309023) (lf 129757741613220) (lf 3539287)) (node (lf 123705863938201) (lf 128106595147973) (lf 130857723052202) (lf 15033171973)) (node (lf 11745468587) (lf 8855378520966094717072) (lf 2040023) (lf 15436226662)))) (node (node (node (node (lf 1597575) (lf 16912678936) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 188022797295638) (lf 1153058409375531192)) (node (node (lf 1187977) (lf 14631485526) (lf 1187977) (lf 1187977)) (lf 66524279136281) (lf 6510338127) (lf 3408169)) (node (lf 120407194820755) (lf 13356277955) (lf 66527500754985) (lf 3309929)) (node (lf 99517413499043) (lf 7315529805) (lf 139104396091597) (lf 1523719))) (node (node (node (lf 319495) (lf 109963242962996) (lf 319495) (lf 319495)) (lf 16040452267) (lf 136903762026697) (lf 141304157569248)) (node (node (lf 83418980732527781374738436) (lf 136354475212896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614280857) (lf 1585320401457348640) (lf 3350935)) (node (lf 10805813397) (lf 125907840344261) (lf 128108608659625) (lf 3383707)) (node (lf 56628540137507) (lf 5436465223) (lf 16040911023) (lf 16107044871))) (node (node (node (lf 368657) (lf 125356540198966) (lf 368657) (lf 368657)) (lf 1080961229026295952) (lf 999920078253801626) (lf 3211529)) (node (lf 47830836387863) (lf 4094074925) (lf 9445746396616225063072) (lf 3342673)) (node (lf 12819095703) (lf 98531217785703672605851654) (lf 9150666052579048063176) (lf 12214255621)) (node (lf 89464347826477860678582280) (lf 62127843418185) (lf 132507192074417) (lf 13422960712))) (node (node (node (lf 647185) (lf 117661166649416) (lf 647185) (lf 647185)) (lf 1396149973103861782) (lf 139103053766813) (lf 3424531)) (node (lf 10330428900450345598984) (lf 105015911309487) (lf 1612349146718330950) (lf 3408225)) (node (lf 1008894837687255184) (lf 128107668971721) (lf 62129722662989) (lf 15435874309)) (node (lf 102816082649251) (lf 186923151433796) (lf 1761463) (lf 16644186232)))) (node (node (node (node (lf 873787397950718084) (lf 109962437656616) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486564) (lf 14967054551) (lf 140754468831452)) (node (node (lf 1543675923) (lf 131955757547606) (lf 1543675923) (lf 1543675923)) (lf 66524279119913) (lf 123710025195735) (lf 3375413)) (node (lf 981871590655615122) (lf 1613893) (lf 62129454227497) (lf 3375473)) (node (lf 125905692598437) (lf 14027432139) (lf 9298240007367613317292) (lf 14227767303))) (node (node (node (lf 1368199) (lf 123157382692916) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 123709622395033) (lf 3195139)) (node (node (lf 99516339626131) (lf 136354743648356) (lf 99516339626131) (lf 99516339626131)) (lf 1116994424628740248) (lf 123710025179345) (lf 3473729)) (node (lf 14832345237) (lf 8412634141899923931268) (lf 136904835915977) (lf 3506559)) (node (lf 100616656707747) (lf 14027448523) (lf 62129856716849) (lf 2064391))) (node (node (node (lf 630829) (lf 16912924726) (lf 630829) (lf 630829)) (lf 1387139475112755220) (lf 53332555767885) (lf 3178765)) (node (lf 84022336846697872777953286) (lf 139100906021045) (lf 1603338648727093284) (lf 3473749)) (node (lf 1318945) (lf 8486466157489772093574) (lf 9150666052579047833768) (lf 13422362629)) (node (lf 101716705222793) (lf 101553901283135817486237712) (lf 141303419117745) (lf 14362484822))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 12819308727) (lf 139103322218701) (lf 3375385)) (node (lf 119307280490633) (lf 105015844126878) (lf 1612349146650951718) (lf 3514795)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 16175177957) (lf 16643981317)) (node (lf 837765199746654370) (lf 121510599237829) (lf 8121024568) (lf 98966247473176))))) (node (node (node (node (node (lf 548899) (lf 117657945423896) (lf 548899) (lf 548899)) (lf 7315365933) (lf 120960776315028) (lf 17249018073)) (node (node (lf 1695903) (lf 14631469140) (lf 1695903) (lf 1695903)) (lf 31339772813353) (lf 8265136760400524181660) (lf 3162395)) (node (lf 7969822190145161576584) (lf 4228259873) (lf 66527500755045) (lf 3506533)) (node (lf 29140078370853) (lf 13758980291) (lf 15906676941) (lf 10201653272))) (node (node (node (lf 565253) (lf 125355600674856) (lf 565253) (lf 565253)) (lf 7449468967) (lf 119311441764505) (lf 778303)) (node (node (lf 84672462880915) (lf 15436824678) (lf 84672462880915) (lf 84672462880915)) (lf 66524279021593) (lf 1008928926440472734) (lf 3522869)) (node (lf 4093878293) (lf 97926681079912863791333380) (lf 66528037642281) (lf 3506545)) (node (lf 8412526040113556504708) (lf 14832771277) (lf 7584210991) (lf 1785991))) (node (node (node (lf 79791760533807327459983364) (lf 16912908340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7583703085) (lf 9150593986187843141784) (lf 3350935)) (node (node (lf 117110136316053) (lf 136355548954736) (lf 117110136316053) (lf 117110136316053)) (lf 105015911211163) (lf 141302345474257) (lf 3227973)) (node (lf 10805829787) (lf 47833655337027) (lf 136904835899593) (lf 1187973)) (node (lf 127005875298467) (lf 16040714443) (lf 13577312605488510795824) (lf 11275477032))) (node (node (node (lf 1286277) (lf 15033909344) (lf 1286277) (lf 1286277)) (lf 103915996881045) (lf 123709890977997) (lf 3326221)) (node (lf 7896026205551489900678) (lf 851282596235411612) (lf 129757943210180) (lf 3424599)) (node (lf 6509830173) (lf 12101532526851584983048) (lf 16040681643) (lf 14362386518)) (node (lf 8560118009301034123400) (lf 132506252353741) (lf 9445818464106941382832) (lf 15301640209)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 1761367) (lf 16711884985)) (node (node (lf 270353) (lf 131955623329876) (lf 270353) (lf 270353)) (lf 3825655833) (lf 53332690001999) (lf 3227943)) (node (lf 120407194837147) (lf 1441185969377509408) (lf 62129454243913) (lf 3424615)) (node (lf 95119098552483) (lf 981897982156300482) (lf 139104396091621) (lf 12080701492))) (node (node (node (lf 1613957) (lf 16912810024) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 123709622493385) (lf 141304224686305)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297257) (lf 53332689952801) (lf 3473719)) (node (lf 10537361557) (lf 125907840311491) (lf 132506789404901) (lf 3219847)) (node (lf 56628540153895) (lf 15906611405) (lf 16175194319) (lf 15301927012))) (node (node (node (lf 7379382255801213173892) (lf 117659958689846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030833321) (lf 122610245001371) (lf 3547567)) (node (lf 7822230220957683957892) (lf 103366643761306) (lf 9445746397716005191840) (lf 3424585)) (node (lf 10671579287) (lf 47834057990211) (lf 136905372803241) (lf 11275378728)) (node (lf 1384489) (lf 1712209) (lf 132507192107185) (lf 12215001142))) (node (node (node (lf 918828892453732484) (lf 16644522104) (lf 918828892453732484) (lf 918828892453732484)) (lf 103366241058964) (lf 139103053766869) (lf 3260687)) (node (lf 18143619751945) (lf 516151) (lf 1892455) (lf 3342685)) (node (lf 725166411895472272) (lf 114912455614601) (lf 15839346858) (lf 15033475168)) (node (lf 102815948431523) (lf 8855446076609906966672) (lf 2039991) (lf 16107044881)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 188022327394326) (lf 141304224653533)) (node (node (lf 1319057) (lf 123159664394326) (lf 1319057) (lf 1319057)) (lf 3825639465) (lf 6510338079) (lf 3424553)) (node (lf 120409073901723) (lf 13624713411) (lf 57731273269289) (lf 3309933)) (node (lf 125905692565667) (lf 6241755205) (lf 139104396091565) (lf 1523847))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 12819226791) (lf 119311307448473) (lf 141303889133792)) (node (node (lf 86321931657363) (lf 16913268832) (lf 86321931657363) (lf 86321931657363)) (lf 136901614182553) (lf 1585320401457250336) (lf 3375425)) (node (lf 12684894365) (lf 125908377215173) (lf 136905372803303) (lf 3408255)) (node (lf 56628540203047) (lf 6375989319) (lf 1080995317645164718) (lf 16107233392))) (node (node (node (lf 630801) (lf 126456051843126) (lf 630801) (lf 630801)) (lf 1482805) (lf 120960977551514) (lf 3227913)) (node (lf 47832447000599) (lf 4094074909) (lf 1876069) (lf 3375445)) (node (lf 14966579351) (lf 118210990497987) (lf 9150666052579048063144) (lf 12214902838)) (node (lf 89464347826477860678565896) (lf 62128917192781) (lf 141303419347177) (lf 14227767313))) (node (node (node (lf 9961593105864873607174) (lf 14631370824) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396146674501730326) (lf 123709890928845) (lf 3277077)) (node (lf 10330428900450345582600) (lf 105015911309471) (lf 1612349146718330918) (lf 3440993)) (node (lf 1335331) (lf 8560262142083443769540) (lf 62129722662957) (lf 15436128358)) (node (lf 11745452195) (lf 186923151433748) (lf 136354878636214) (lf 2064401)))) (node (node (node (node (lf 1089541) (lf 116559507521576) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 14967038103) (lf 140754468831420)) (node (node (lf 1234000593027235859) (lf 136353804124246) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524279119897) (lf 123710025195727) (lf 3391797)) (node (lf 1286173) (lf 55531042021443) (lf 66527500738633) (lf 3408241)) (node (lf 125906229469349) (lf 13758980293) (lf 1957999) (lf 14228185172))) (node (node (node (lf 1630343) (lf 125356405981236) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 136904298930329) (lf 3219847)) (node (node (lf 117108525670547) (lf 16913301604) (lf 117108525670547) (lf 117108525670547)) (lf 1116994424628641944) (lf 141302345490649) (lf 3506497)) (node (lf 14832607389) (lf 8412670170696942895236) (lf 128108608430249) (lf 3539327)) (node (lf 127004935774371) (lf 14966989007) (lf 62129722499121) (lf 2064519))) (node (node (node (lf 9887797121271134814212) (lf 13423296584) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1387141674136010772) (lf 53332555767837) (lf 3195149)) (node (lf 87421443301523) (lf 139100906021037) (lf 13134568226422339960868) (lf 3490133)) (node (lf 2214846489) (lf 8486466157489704943750) (lf 9150666052578913616040) (lf 13422862408)) (node (lf 6789194545579406164104) (lf 123709085573321) (lf 9445818464107210014928) (lf 1785873))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 12819292311) (lf 139103322218653) (lf 3408153)) (node (lf 101715631349897) (lf 105015575691422) (lf 16040927463) (lf 3375461)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 16980517101) (lf 16644087928)) (node (lf 1417261) (lf 121510599237781) (lf 991288) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14630977560) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 118761551593620) (lf 17249018041)) (node (node (lf 1695919) (lf 123159530176596) (lf 1695919) (lf 1695919)) (lf 31339772813337) (lf 9298167940976811344028) (lf 3309861)) (node (lf 7969822190145161560200) (lf 4094042145) (lf 57731273498697) (lf 3539301)) (node (lf 55528894308389) (lf 14698520779) (lf 15906676909) (lf 11274616839))) (node (node (node (lf 1122437) (lf 126455112319016) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 136904298930391) (lf 210014103650366)) (node (node (lf 1220629) (lf 16107913328) (lf 1220629) (lf 1220629)) (lf 101717107974313) (lf 1004422578034032798) (lf 3359031)) (node (lf 6241361941) (lf 117111478853827) (lf 62129453998121) (lf 3252619)) (node (lf 1368103) (lf 15906513101) (lf 7449927759) (lf 15033171975))) (node (node (node (lf 79791760605864921497911300) (lf 12483739702) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7583703081) (lf 122610379350219) (lf 3416479)) (node (node (lf 117110136348821) (lf 16913399920) (lf 117110136348821) (lf 117110136348821)) (lf 104466222637226) (lf 141302345375905) (lf 3342661)) (node (lf 10805829783) (lf 56629748359235) (lf 136904835899561) (lf 10200743941)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 13577312605488242360368) (lf 12080021521))) (node (node (node (lf 1417373) (lf 15302344804) (lf 1417373) (lf 1417373)) (lf 103366442524836) (lf 139103322218715) (lf 3162383)) (node (lf 7896026205551422750854) (lf 1135011022027194524) (lf 129757943210148) (lf 3473751)) (node (lf 6509830169) (lf 12101532530700077023240) (lf 15973843146) (lf 1785861)) (node (lf 8560118009301034107016) (lf 132506252353737) (lf 9445818463007429755056) (lf 15302008932)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 52232641372183) (lf 141303956185305)) (node (node (lf 401425) (lf 136353669906516) (lf 401425) (lf 401425)) (lf 8120639543) (lf 6510338135) (lf 3309863)) (node (lf 120407060603027) (lf 1441184869865881632) (lf 62129454243881) (lf 3457383)) (node (lf 99517145063587) (lf 5436448837) (lf 132507057823949) (lf 12214255623))) (node (node (node (lf 73735) (lf 100067638165556) (lf 73735) (lf 73735)) (lf 11745452199) (lf 136904298930389) (lf 141303956250849)) (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 101716973658265) (lf 53332555735073) (lf 3506487)) (node (lf 12684861595) (lf 125908377182403) (lf 136904835916005) (lf 3416479)) (node (lf 30239724199971) (lf 8707854109071898132676) (lf 16175194287) (lf 15435874311))) (node (node (node (lf 7379454313395251101828) (lf 14631223350) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 797232803100295312) (lf 122060556427466) (lf 3383707)) (node (lf 1237015) (lf 104466155389082) (lf 9445746397716005126304) (lf 3457353)) (node (lf 12819095707) (lf 56630687883331) (lf 132506789159081) (lf 12080021509)) (node (lf 89464347826477860678582308) (lf 62128917192783) (lf 141303419363561) (lf 1523729))) (node (node (node (lf 253969) (lf 2064570) (lf 253969) (lf 253969)) (lf 846777897163456660) (lf 121510733455517) (lf 3293455)) (node (lf 10330428900450345598996) (lf 516143) (lf 57731273252903) (lf 3318163)) (node (lf 1008894837821505680) (lf 128107132035269) (lf 15973564586) (lf 15301640197)) (node (lf 11611234467) (lf 1744981) (lf 1892567) (lf 16107315312)))) (node (node (node (node (lf 1597587) (lf 100066832859176) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 1540282755446259734) (lf 141304224653501)) (node (node (lf 1450129) (lf 125358687682646) (lf 1450129) (lf 1450129)) (lf 3825639449) (lf 6376054863) (lf 3457321)) (node (lf 120409073868947) (lf 13624729795) (lf 66528037642341) (lf 3342701)) (node (lf 125906229436579) (lf 7315497029) (lf 139104127590605) (lf 13422362631))) (node (node (node (lf 1122439) (lf 117659824472116) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 136903762026649) (lf 3162371)) (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 833265998702641304) (lf 1585320401323032608) (lf 3408193)) (node (lf 14832378013) (lf 125908377247941) (lf 132506789404873) (lf 3441023)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 1974385) (lf 16643981319))) (node (node (node (lf 368645) (lf 131953610063926) (lf 368645) (lf 368645)) (lf 1387141674337476644) (lf 122060489179290) (lf 3293449)) (node (lf 47832446984211) (lf 103916399665325) (lf 1603340847951945796) (lf 3391829)) (node (lf 14966841503) (lf 127008023060679) (lf 8855486620552901755048) (lf 1523717)) (node (lf 92919941079177) (lf 62128917192777) (lf 132507057856721) (lf 14228267092))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 11437260579666835849238) (lf 139103322218709) (lf 3227927)) (node (lf 101715094462601) (lf 105015844192430) (lf 1612345848116068390) (lf 3473761)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 1639371844329504812) (lf 16107044869)) (node (lf 12550791339) (lf 186922681532436) (lf 2039929) (lf 2064529)))) (node (node (node (node (lf 73733) (lf 117659019165736) (lf 73733) (lf 73733)) (lf 3288719399) (lf 999917878962077846) (lf 140754468700348)) (node (node (lf 10134659219) (lf 16913186902) (lf 10134659219) (lf 10134659219)) (lf 3825541145) (lf 123710025195679) (lf 3424565)) (node (lf 2214830101) (lf 55530505183301) (lf 66527500738601) (lf 3441009)) (node (lf 125906229502117) (lf 14832738507) (lf 7584211047) (lf 14362001415))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 3288719401) (lf 136903761928345) (lf 3227907)) (node (node (lf 117110136283283) (lf 131956831289446) (lf 117110136283283) (lf 117110136283283)) (lf 105016045559979) (lf 141302345490593) (lf 3522881)) (node (lf 6375612447) (lf 8412670172895966150788) (lf 136905372803301) (lf 1089543)) (node (lf 100617059377319) (lf 16040730831) (lf 62129454063665) (lf 10200743953))) (node (node (node (lf 1286289) (lf 14228602964) (lf 1286289) (lf 1286289)) (lf 11363464596172608667668) (lf 1567305453124812828) (lf 3244301)) (node (lf 100615582834835) (lf 139100906021021) (lf 130307766132933) (lf 3539285)) (node (lf 53328528793625) (lf 1646665) (lf 16040960203) (lf 14227767301)) (node (lf 8560118009301034123428) (lf 132506252353743) (lf 9445818464107210014896) (lf 1786001))) (node (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (lf 855785096552431766) (lf 139103053717709) (lf 3424537)) (node (lf 6789122479188201341064) (lf 4228358193) (lf 16040911015) (lf 3391845)) (node (lf 93469629776035) (lf 8560262142083443753096) (lf 16175177933) (lf 2064389)) (node (lf 3288703013) (lf 119311307415701) (lf 8121024568) (lf 12483493912))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179a36ec6dd124a09624cfc0d5051a264c176899f04e519ae3358074932316744c84953854a254c3e249c5896e1be637d86f8938707e416749c191a61fca4dfc96d0de126f628085f8937714042fd429385261fda4dcc5b50acd26de0628106936317f43f9499b8a4617ea384c2b9018a0af22f0c18709b10a4e4cd82930fde178428085f9135517862be8099012e024c2f085ab0bce1fac31487f30bf217f44c3851305020a643f387c50f9206740f345e18132025c2f286150bc10a4e4cd82930be61f32149c2931355193e29785b48857026404980630e8a0ddc1be831b0a0226c42a287090fce0cfc32788db0dfa15c426b4293936a1f4c468829306af0d5c3f542938132024c2fc85fd0a020a4c1be842b0f8126d629185f8932f0acc4cb87c0936702bc12d49b18a0215443e289af835a13d24d6c3d7096126ae2f587f28d571ca435549a98e6e1c36394870c934f026404b857d0bcd26963f989a391a61f324d0c2890bf91b861a583d708221b8432786f10961267e37486fb0d5d23ce1a58321082223cc1f9499d854617f24cdc07b00ee129425384670fed25be4b783f49333193c370899313191b5e06a816708261b8432786f10965191e05783f50dae191c379899782ce12ca4cac5e90fd5264e06a84129317262c12c49918afa178a4c7c2470b8526362f687cc931725b434d415f82be12d24a9c09701260a0414989528d7f119c30f464d8c9a1afa4c4c3d70b910ab615681e6930f14142fc4985812e024c0e081dc930715c43114981882a0d84078497f82c602b4077465d8cba01d24bec0d5082925ee06a827492f30ac40f34977815e0fda32dc65b00b9259e0c3890e92a707940e087cc929f10fc3e08639815e0fd231bc6390c6d24ee1a58410926702bc12c491d862a0e7419f4913920e0e32476c3a906711d4e1d4833e8a431404015802d0eba14843a5c4e90ee11d0623988ec8e5f10ec268469d8e5e1a72381c2990bf91b3e2f3822d0bb91a8639186ce84430884186464b842a01b2324c64905021dec49a87470e8200742f6875305060a2c3a7874b0eae1dfc3b382db04d2099c060819911be01b423886228c931dec49a87470046008448985ed0bd617a43a987630ee61d5c3bf891d0e9e096c34d86a10d46193c324864b0e121c0c36e894f1266184c280895312ce1ddc3ad859f12c524ce15a89330e9524763a0801d05660b6c30f861d04d204ec46f49138ef624d43a380250046008448e876b0bda17ac2f486050c0e1d4c3b1877305da123c3bf86290eee167c31387310c9e1a6c36a825b0e9e244c49d49678a0215144b34933835a0bb4499494f886e253a4bac3e70b5617722e2c5710b891cbe397869292e7245c20849718e521b924b7c8f3082125b639986e092271d0400e80c5122609a44b5c21504d525a648a86fc92a7140429f8966926b24d43bd82a312a5259e4aa876e92cb15f430d4963869613ca4a9c9350bfa1dea14ec29d0bf919c62bd84e68c8b01d432286708b77189c18685bb096924d64a9893492c31b5c39786f292bf0b6c311495d822e0b3a4adc58f00d91a66326869892b315ec2f046958e521a52495c92b121d255e249862692ab009401184da928f164c4a3495381aa17b43a949518b3e13ca4a7c9410ebd25362cf850309e9252e35b89498e5e1a7237fc72f0dfd251e2ca806c8d031bec34049458662100a342c72b0d09250e0ab82fc9283009401083f6927f239427a493d866e01b249dc3f70ebd1a5e324869692730cac20149378b3201b249ac5eb0ec524ce011802104b609c4353869a926314142ff492f8716115a352c64d0d4924b632586dc92570fdc494c7030e461b6a493c6dd124b1bec35149238e5e1b5a490c9010d41247e3998730923b18ac3bf468d8e4e1a3248dc33506fd24662c1861c87730d4420883b909e5245e37287290e6d1b2639386c8922b1ccc3844913880a101c134813d12230ea4036490f8642136a483c39f120d243627484e707561644036490b83f215ba484c3a108a9241e1d0861a91df036406b872c91cb1c8c3874669916a23bc47281f703f207c43f187a90eda19a4450838b07120e1c00d808900da045c23989058592055c2284903822e1142480c6490e0523fe06a827291fb202447dc0d5015e104c1fa88f391e61b82477c8e503ee07c43f187a90eda23bc45a88a1022a044404488df00da159c23883cb089d23e61d6856691df23940f888a10fc61db422a88b511de11cc03648f78c8e1a7412c48f581560fd2479c64f0da923c627584e50a8e0682477c47108a923b6238806c91d70b7c46f48e591ca1f8c3b688b511d60b34334c8b505be19a2475c56d11be0b7c16648e58fc61db4472812f0cd222d446f856c91d315a42b78219074201b2472c7e30eda228408882c711ca15a446f88b491cf08d40bf48e5829e1f8c3d4876d047202241e2856d116a228408888de8cd31f8c3b688b511420b741c3806c8cbb19a431ec05d0c7a1972471c639015618de31b800691c30e2c2b646a78e661a9a46fc58b0b1201b2396c1b3036a18ee00380750c761cb433448dd8cd201d246dc3150acd236628585fa91af145c2fd48d590ae234e14785fc91a3142c2fc48cf8542205a466c28f053220ba465c8cb1176230428188c49197232c45b850b1171232e2828517117d) (ReplayFast.packedGroup 6 0x17b44294a218bda20ba50fc091011a12d250ec7df0026003c0088228800f009400386c6943715c430d4a1988b60c8c1f9493f835a24fa50bc51f0bf1285615082991029284e5098291053620ba509c8150512205a1e3c8a1091e224a1dec3bd078e0df2508c1f912b5283e1ea83cf0cb927be06a841693d71644036833709d52566119823702fd25460fc89f70ad11ef64fb85668f73147c30047b5878e0f0c18c40e582aa03923d8c15102311eb61e585b50f53020c25247a5805600a413547a1810201f425245d58b9e17542b3479d8a36149445d404d812601323ccc4070276100a3c4c29308d61e223cac31506561e423c2c0150f091e462b387690b351e36275875982f61d623c4c44708de1da40364785817e09ac134821503451e0e1c58387088e0cec201478187160c623b4c567041a15ba3acc20903411cc628487308e9b140c4a8401b8ef2006a3a2c7650f111cae3b087848e531d543c147278f021caa38cc76d0e511bee3be87268ddf1d7438c46e98ea21bea360c7490ddd1ace3ba86e88d171dc436046898e9a1aca341c7590d1508a63b48688834b1d143414037804e00da044c02b0349013e1148958809b009c027404b804e012a023c027009900be045802e8087022c02140458116011a017c02f0089010e0178042808f00bc023401380260222008c0110111003e007808880371ed400d47898f42006a3c2c79d00351e0e3c8801a8e571ef400d47298f52006a393c7b900351c663cc801a8df71e3400d46ef8f0a006a374c7b100351b063d6801a8d671e2400d468b8f2a006a344c7a500351a0e3c1801a80ff01fc00d407d80fa006a01dc03b003500de01b801a8103020400d40398072006a02ec6b300b9001e35980068cef1acc34446598d66196203ac6ef00e9195e37786568cc31c6433046438e32190a320c7190c8118fe393863e8ce71c9c33b46558e4e1952337c72b0d150276394809c8cdb1b0434146658df61ba204ec673013901d633780748cc319b403a405d8cca017232fc65f00b9190e330805c800f190c00346418c82001a31fc63f000d23be01888ee8e5b00cc396497f852e25fa2f0c2b513dd0d4e15a89ea831714242f040b3804202ca011c0230315036e01880da836f00cc0db4325806a0d4a012c02506490f6604883d8808b007c0224043803e010a1edc09107b5011e00f8046834b08240d24959812e283a476c52d12b11d4e01688ec86bb00b43a9403d807a0d721adc03d06b50d6601e8358867b00b419e404f806e013a1f4c09907d10fb604c83ec87d702641f540c980520322065c0290195033601480cc849f025c1274253812e094a0b6c09502d905c604a8170809700dc0254173812a05ca026c0370099039601c80e4839300ec0e440e78072039a19cc02d0671094604b825082df02540b741cb8076072a0e3c03b038d0cfe016833e867700b419d4341805a0d020d1c02b0345068601581a0923b00b448e4a0f840e0942506c167052e0c2a505c13d091201ac1734a09871215b2503c5df077e179a502c51d0bf1280e1c485b10acd280614388fe93ff012408349fd8ac6115234fc7290d3d27ee2c28567073a13924fcc151059127de2bf858100d927d646f861c93e707c416346678cce01d2113c3a909d50896113822504e11c8e0f8821a8cc7017437786628e43177c1d385e48def1c8439186f68d8b1c9c36249f185a20b1a4f7c55113db10fc30941a582f606924f5c049087e041248bc917132527a610482c693cf06cc27a49e583f20b1a4f1c31b09b5277619984e492b70b3c163812f11d116462c8895a93ab11b430f82f988a2113c10c812f120e01b217bc2f901060bda4dfc5110bf113e627c870f8e1e1c8c35682709357120423f806c934f11ec23e806c891b123425a83b30821265e034806b05c925a613582670272032a4a7c029005a101a490c21105c91cc60c387310bc11cce09784548ccf1cac33347319242095a372c4f312d2135a36cc029005a1022215c3f31252136a075c9a70fde17a43f586d90fce140c07589a30fbe1fdc23687d708ce1f8c03c807b08b216d4247859f11e627643e983430856263236cc0eb134e268c3ef87f708ce1f8c2f487eb081a0264049878300f611644ee87d3069626ac24789be81d7268c3fb87df08da1f5c22c84670fc6269c07587c90dca1cdc39887290e661b64378894f13561f4a372c9a30bd21fac3fb87df08ce1f8c4d3848f0fde167c37240eb934617a43f587f70fbe11b43eb89a708ce1f8c24787ef0b3e116407586e593aa189a075c09501261cdc39887290e661b6437286f107ea104c2598997014e03ac06780ff0f81269e3ef87f708da1f5c49287e70c52268c23387e30bd21fac22c89a7091e152c47987d293c3140c26b49df8e36091c2e349dd8a8a0dfc1be832906b9256604c80970b562562285c4330a15276e39486d893571fbc24789ac8e031ca438049a38fb6268c4d5467f8e5219fa366c7290d99268e3ed85f313451ac636086b093b3104427989d791ca1b9a35dc9cd0d75264604c809713212756176898c93a717ac3ed49d18fde145c2fc49cf8bf61fca285c54512350d5e04c80930a02142c1ab837c92370264049891a939b1c8c39049cb87ae0d8a4e4c5e90b69271e08387c0937f26fc20849258b1a026404b86290a7e)) (q (ReplayFast.packedGroup 6 0x56c11043458eaa0e4409487490dba2b6c176828300ca00a40138273019e03fc0ad816f028a0d1439e864d13410d161c880650dba00a40948749004e1d54520876505060bb413980cf01fe05bc0a2815b01ae09c4175876d0e061df421f875d15b6123c3a1873f001a002c00e80090c4e1a0c11282c913420b4435c869f12e2095c552841102ee0d12569c15b15a605ba56dcadd029204a43a480270052054c56d4add87222904094874900ca00a4013800902de039c56dc10101fe1b7630686dc929f253c3954ad98eaa0e44094874905060194014802704e6033c56c8100944f0b4c51341ff85a6095c0ff830895b3056c0b7814915a705144d0c75505060034005800906160b444d04ad1884a101a55fc2d304b12906004800b001a1d541418a4094ff29fc0214a418bd62b4a1c8c755001200340058a410e8a0a0c2f585ef0df61acc1c885fa845f08bc2b44a9384720bf2520c00d00160024393800d0016002411486dd0eaa0bb4006800b001204a43a4840d087a260415a8689050629041388a43835a290a520c62b08ce186c54986a91292095c0c38a4085d70a0c17580d904e528e616a8a38954b125c1a484108dbb003400580090db926861648682930300a401380090206041c3a5c14701cd1b7637d89a10ea91a6e4ce86fa828707dc1674129801a002c0048129053a1bea094c00900160034393800d0016002409485eb0e8904a6094876d001a002c00481430e5618ec11441438eaa03540b382830e86007405780ef0cfa19ec49189490d4e25b431c825904e62a94209841508b61174169814282531d54141800d001600242f5876501aa2604315874b015e04a44c586dd04b21a6c24584590d461bbc340843901de056c2664129930204a45494981801a002c00487268d3702bc55f82590d361a8c4b6868113011b7605786dd0c712a4e006800b00120b44393862b0c3d255e016802b0a0213a231dc02d005211b42044521805a009c2808ad10a410d161a2863a8e97003400580090e5610bc5494391805a00ac28085050e950e3e3d2875082530034005800908ce08a2092c5a312ad048618681210611048e1c7839107e5047e092830b0246047c1fa4125825204941fa4ad783ee15a256ac2ed04e12b4e2fe86fa95a30f9c1bf4acf82ae05441654359810a0d62265c4cf0c1e132a4c5c0af1316264a566c1070206051c0b74acb8afa159a4bec3c308a91ac62c3858500d909de062826881e710544eb84f6808306b406a834b0a2a01044be86e70dd61a5c33686b103a603cc18282769593152c1bf4ac7869e0d4431d4ac585c20b8c03649118c3a186c17082e31221192e30e861b09ce04f43254ac385ba0b7c4d5806d0756186a560c6d908da187c30d82dd05be0eac0364abf815e1b741fb4abd87ce0df255dc31300792ae61f384d291ef23dc3544ab785920b3c10582e6956b0b2410582ce956706742734ab18dfe1c723c1ca9708c6298c228878308a92ab623b861b0c3e0864556806d074e2abe26484d3029605b2556c13915212aae0ce85870b0a099c135813900d92aa633488648e331f8c008800f0e31050e01a8142954f17ac3f841438c7a0ed40a188dc954b09cc1118274815302a412c493d880a101c09e893c95471524024837a9543004400980388c4318b4233857d0c412a7e28b8824953b19b43754933852e24ca54dc21905c92a661b5831306752a5e2318404952b17b442b408f8122023c2e349378b2e24da522ca45030e1f92547c13309a50a4e1498a8e952700a4016876108ee102a149c09501320a4c2694a9188ee1012547c09501321342546c03500621052545c05d0da51376191857309b92a2623b8a52950f15d42e141a9835213d2542c31515070e7419d4a8194c6102253fc6550cbd29be5378362844f089c53f439787aa0e5c2e04a7f89d6139c2e7854111b60ce253ec345082129ee0b28127096529e61688a5e94ef11b42024a75873a1152539c4e709d6151419c4a718bda1f2a507c091141d29be4b686ca94db17a4535c5ed10a9299e533844e94d315ec272498385a2260a533c15108a9299625a83910965298e09680a1019129862f9878e94bf160c3114a5d8f92003c00980110dd1296e2f583c694b304dc0834a578a12136a49ac0110d1103c600886fa813717f43db40218136104a00fc021003e24d40784a558bda212a529c335080529461978402949f21042cf883e949b187c30e85990e81292e2478412949328cc31c417d82fa07ea523c58309cd2916045808f03a90fe633388dd0cb628cc19183f8948717a43ba4a418b061dc251fc5830c3528f60f78568947711740b284b2902f17b440b4a39816209624eac013001e00ea3d8c58709d51cce2b983d50b8113760c384dc85f3187c17c861a8db311b430d858308da187c30d82190db22754399813900da241c22a80a10f611cce10c846d0db21014204843307560cec03683150e6528de2f8883e946b160c2754a3388ba116c31e43d188b60f422bbc57700ba1c5a518c7e90f5e1972517c52910f128b614d85fa835706ac0d4863a9457144c2fd43d187a212c2514c4e909ca085c0d04a27830a095a489c583122626ac30d49138b32187410a820b09d615a42b6832f078a244a512c5f9115112162c1861b0c3a13941d4813d090921362f6884c9447) (ReplayFast.packedGroup 6 0x1c3e0d6870f09e926162cf87ef0c522642306c60d0fd617a43e683b70f8a0a2c3dcc7b90fe51e562be86228c1b1f343fb83b70f8a0a2c2cf87ef132218a44d843b78f9a27041db87ef01d61fdc3148964876f1f3417680610fc6026404b80930f2a0edc3f985eb0bd21f6c3f5848f0a06189c39b870d12c61d344a687d30686069c2a8837d0c1a07923cac59f0fd617a41db87f28b770bb437589710c9a1bd439b85ba819b072c0ee406180c21fda04ac32f0f29017e04a809300be041c082809f01991976120865c8fbf17b417e47c98c0e09a224cc5ed0fe510a60698499082505f63e285f9033a14040f3406182fa18ac3f9862d00c10d5e17688fe85270e2c227417d85260d5c0be87f30f920a8c3e0843b0fa626d421447c982fa26c2214c57d0fdd109e123830e82fb0a4c21787d7084e1f6c21e87c108721f4c1ab8571013202540be84cf0916160c3f383210afa1fbc28c84d713321bf21abc61b02fb119c3ef406193a21f9c3f78097012601e4030807b133a1f041ab8281051e0a8414c87cd0f8a1f240ce898504ce07742da861705b605f42b4435786ae1f6c0d2843b15c90d5e214899b0fa60d5c2fd4ae593361f4a571c20106112b8623687de95bf045c1664a8b95160f6a50ec48b1439254e08b845492370f5c19085c11562135a0e0c6ff0dc506960d287d315be1fac2068097012a024c03b89bd0bf217f4294828112a61f143e081e5020e04140e0891a938f041c082891b813e039a14dc5830fed06964de8adf12361fac20680990126018c1be837f06260cfc2fe8097012a024c03c807700f60a044a987c1020a041c04f80e7018a06940e28a5d03ca0a6c3e2491b95be1fac04c8095012614c448d837d06fe1f5c1a1831b15c21b8c49183f70bfa029c1408953138d2b8656f87eb012a024c20a80cf0bfa0a0408289530f812b7e20685f909da0264049807b0a02144456c87d2943b113c50e4add818a101256dc1bd03c12b661be8abb06fd2b4e2c2832d0ace0f2418c4ac585b60b1a541c8db15052b0e0fc856c9583099c556c2d705b201b24a3c94709cd239e2af821711ce1dd2555c1f7058e08e42b44aa185920b3c09e820b00d9293648a84f294930ac4159804a94870eb409e806c9483284423e87790eca286e16e861c9423187c30d82df0ec927de3a882e30c3d27d638084da93d71f34008800f00261ca24bec97d08a125860588a3b12c20fd24eac7c10022004c00786c093570a0c13849a787aa116c1a249a1827203224c0c3710ea51976122865c92230c442084009801224424b4c0091581256e0048ac292af0024562495180122a8249bc009126d1ac600486b0929f00244fa494780122aaa325c0090c9524f6004893c9227002455642f980120be2486c009149923c600489d491d700244f548e98012244a46fc00912a11ef60048a1080ff002403f47a180121e823d2c0090f791e26004878880fb002403e4039801200e2040c009010100ee004803a8efb00244d54591801216423bcc009134d1dd6004895a8ee300244fb476d801225a23b2c009128d1d0600487408ec30024486475d801223c2036c00900d91d5600488e88ea3002446f4749801223aa3a1c0af02ce00a407a8a490ca6011239fc3ab06751b761ce838c8d7b082c2b6463b88ee18b430d45bd841207ea290c13102350ede14788d6876b04ec1c8c26904da0ac40d1438f89320bc43134345891e12c2121c16d099d08fe20a83b5082504fe0698413027e03ba117c18704b5089606a80ee844716cc56b402985a6062412f401d82ce03ba006c4591436135a004c2230011002e17782f10cb90026006800900161bec00e80290be21dd2014c029130e1dc2111c5ed00390886227821f8796159a015c1c7046e08ba014c01d005217b43be4029801a002c00480290d12255c2fd828105360e3a014c00b0012003401487030dd100a600e80290056056e153826a805b088c016412982ee095a016c21f06110076006800b0012007401640278b7a0c3a00ec01d004e1d44014802b0c1a09aa032c11508a100b637d802d0bf9007600e82ed0ea9007600e802d804e1d4414087a4803b009c3a88029001a002c004802b00ca1aa435686ab0dfe248c47286b90bfa1df4135826d05620acc16886890d820c2c184823f048e090c0ae816702c61de43b681290a4217a4359802d0ee2253c3a1873f003a13dc27a83b711ba18f419184d707320fca016c02d005614fc2744065801a002c00480650df6009c3a88029001a002c004802b04d626743a482af0d1217ec28f89570ee101963aa8271004e01943a84129804e1d443aa8065805200340058009005609ac1588a430d11009e3aa82ed04420194013873d0c9a2b62013c22102521d2401380290eaa29043b2828305da019413980cf0202056c175898107221db424787430e7e0034005801d0012189c1128ad90e4e08a435c86bd0c761a7c4b886f90ec21c0c3be848d09660ad446e8689144e28ca032c22115b629043b283910eda123c3aa82ed02521d240328029004e1abc35586650d72104c0678ad302010886520876507221db4247875505da04a43a482830e861cfc0148027003a1b74381877d086e10fc3b0875d068a1aa435786ab1246252433286f90d721cdc08f8413154a0f440ff8627019e036431e80ff11ba))) (q (q (ReplayFast.packedGroup 6 0x1144251841d0836003c0788b0116070bf41644b01801e00dc4e7813502722974080829d13a92ba657489d495ff01b41c387a495fb15a42bf87710fcf273c3f3414d82a605341674afb846a0bf2051c14d0146039a0e8c187052a074257cc2e10b2a187257bc46d147d2a0e3d2877115051cbe1f3872e884b109456e4ad1818a2b4238bc05d0e2e15e257ac1bf04fd12e625e84b908051b26364865e95e708ac2f14af18796055c11c8010842717942ee8213049d2bbe009800f00221d12571c6670ca20112128c1e503c6083c12845ff80da0cdc20142a5854a17fa570c43108ea1012478c49f11e1252e228844f02220e1c03642578612252c12b4ad385ba27ca563c2a3051e1ff2560c61d0c3611fc4ab4aad831e099a2c9c61f0c36164c4ab41f583ea00420e2c1c50376156a550c2cd029e046a545c623150f0b7c53dc2dd00d9289e3168a2694f30d2c43a49d1907e222c413880d13a221ea102c20515c529be0f682c694a71d443114a4d8b5a16bc00748e7917a147c416405f80be239a521c05f1485292602f8a489483017c5504a3180be2b02513c05f1481284602f8a108013017c004496980be25a24adc05f12b5255e02f8956926f017c49b46b180be1ac24a7c05f129d192e02f864a927b017c49e491380be244a17cc05f05f1243602f890c8db3017c36c48eb80be23aa474c05f11d1237e02f88de8f7b017c3de47a580be1e92008c05f0021003e02f800e8027017c009477d80be1df22c8c05f0b211de602f87788eeb017c3ba477180be1dc23b2c05f0ec91d0602f87408ec3017c3b0404b80be012a023c05f008d01b602f806c8eab017c3aa475180be1d423a4c05f0e91148616682c7029e14824fcc05f08de11ac03649f7826a09da054c297015103c602f801301e1277e04c863c928f017c0ce894693a721440d688ae939f017c55649cb896229ec54549c180be1d442b449b180be0b7c16e82c100da1d041c38452926b017c0098934850b055c4fc41cf850a06b4284818709b61bf438386a70d321a9413881cf05fe095a4d2c405081210b419d447580be11d423c806c93470bb43134995891e267a0fdc56d0ace08cc0fd498b848a2a1a4c2c05f08e211cc4ab894e92a3017c4fb861a924b04ec134479980be0cd452984e509d21e641d6821700d9246e388866511ff123c49d48f7835a145427b48f180be0e1c0368469021a1142476c19112b1236622b87f7858a15b23f9c239046215a23f7c1570fd7053c22847e782220b32243c54f090d1f8e0a980a48fb7270402f81db00951f5e02f838b070e044408b806d11ce01fa3e9c31306b91f3619087c58696141c37247c190ce061c40c46cb80ce1222351c5190642272a306c5070a0621f21ddc05f001e25421cdc3bb07360fb22dec91d08ae113c09883a9091100760578297003905c60b781710266012408145bb82720b9a285c50306960c841eb8a6f1275137647b88fe8933017c0088013001e1c9a243c04903c9120e11b806380be018a1abc28d06ad110602f812d00d910862418069090d103628c891a80830a2c02043b7806a2b1a113c57b044d06ae01981aa87030e0456940ef850e262a075c7731461026614a8a268127146c26e407b88422a4203cc17b0b7901de02f8011001e004c3594063802223c2030ca4b113d017e04980630fa60edc3f3805f0a8a15242a085310fe628543f788d90fd5017e03d807900ee024c52e805f00c20a6424c409794f2097a030c5fd0fe617b402fc9a50f9a0edc3f3809700c21f8c1db87e70fee01ec03c80770126297403187d30a161f5c141805f0f8202bc0b389b30d461a0407780d513a5017e1db87e700c61f4c2858093087e017c15a87c5132a0edc3f389250fde091c03d807900ee024c52e82830a1e06b40e786910d4e2b5204bc1811345024e04b85fd0fe617ac2fe87f30bd217b43e683b70fce018c3e980eb081a1cdc2dd897100c21f8c04c80930fb618341be87f7087e24943e084410fdd16ee03187d3076e1f9c2808545139d10364d8840d0f9a17ac3ed80610fc617a43fb87eb091e0bb44c28626888303540b3848f0b76292a206c5ed1361018e03187f685370a0c12b4063876e1f9c03189250fe60a6c2fc436385da06b44d5429b876e1f9c031892511da1fca031c063053601843fb8ae10c3618d42f487ef0fd6167c286840d00c20a6c3fb806315c2186c31a87e307ae0c6c4e981a586960d8c52686ca80c701e403d840d0536018c1af833911b616d403085e90bde1fcc3ed84410349268e14d84e691db144447687ea881b10341db87e705361392206c3b70fce140420687db137a1fcc29f85470a5e1fbc3e287eb069601843f183d70b3e263652689de92f313f42b4429b876e0a6c3f340c9802a0322206c40d134505f63ac8568812f0a041db87e7012e024c4bc87f3054205f24bcc9790f8a0a2c4c64aed830213a24bcc3b70fce151c04b809312f12bae06282af04d525e60ce897895d30a7452e4ae782f6068a572c0c50811287614c860093ff07e42b449d1855e10d406289fe8c1b0d0c03c807700f61f6c01e8411062e28721dbc3b70bda18324e0cac915760df2306c7f30c1a261c3f5499b8402081418747b98ca600ba306c5f1076f1f341db87c5051618344c887eb0bd21ee24ccc5750cb5264614582ed0a12) (ReplayFast.packedGroup 6 0x2a145338ac301022ca2152c4e1066e14cc2f88709146106f61ae8405017e031c5a98101037a07cc37d868b130e1aca0f9cb5306ba040420280c716122d520dec1bd09c20cdc47589cf13e506f62808b570aa60cc459689cf14de01b200dc35d080a02fc0638add16a604042808b6d03e6006c29b8539150a0cec2aa8a67074606f437d86c1054a1a220dec49d16d61764557401b82022d4c1ae81f3080a2db405f8b75150a15742aa8a67093a06f43778b05003506f60c781bd164107ce2028b6d017e2b745b88b75150a1564023855514ce12740f986fb0dde26fc35941f3831e00440f981b904960b1c13181dc96eb10145b9c0c716dd2dc65b680c70aa62dbe1988b5496db031c5abc33716ab273c4f9806c86bb2d4c0808b5706ba2d543a94b5796a604045ab895312be2d9a5b5c011038607cc27e823a96d3254c2808ac316592d9e561872696cb045424f845296c713f42b34b21964200425b0c95316bf2b0c0408b5a96bb12745adc567153216d25acc2c30ad92d562708333139e2d525abc39d123a273c2708b55858e0b2453a81f108812d4e59a8af710de0dbc301c6030c351ea604387a88f0b1e142024b51918622f4463882d10b62c6e2cf899095ef2cd44378b1b0c062bda5a7c815135e20ba4dcca99044226e258dcb350a8a14bc29f875316352d3613682670566032a5a5c9bd11912d262188adc968f030c2024221871208820fac1f5151d2cbe1538266963709e419c8b2f0ace15b454c8069002a2c6c04285b4968b1eb42274b43871212742274a8f8ad2120c54785b48403171c10085c0884f109c4134b41857203fa59fca1f0fc12cf60da8b3b81ae0eda04fc09f00712ca62f784a4963704640fa83cb08a52ba613f85f49533159c119856c949b17c43944a17912221144bb8812941317e446449b1810616d2089c11300f924c645e8931118526060cc826692f3127c24e801091b3055405247f7854217f23c2c44f0ba611523a5ca850ab216ac2b3469b913e230c49d88808ba7054458d455b820e1e143a581028aab2a1419d83a9089d0dbe236835c8583118c1ae4291919220b442d82910ba5040659d82c502022cec16083a9083a1554270852f06de29ca2aac2c10752040420e8b3b067e0cec4fc853b0e45107629f854b0675040659d8101058b0c542b687f311b60b1422b81571411094e0f8856c82032cec16083a904a627e40808335083a14cc391441d8582094c1d48101066a2cec19d853d06df1c8c4fc43358a86153c19d410182020b0412989f916760dbc19a836b0ab50dbe1608b3b04a627e4080855506d707c44bc41018582094c2368b3b08020dbc296833508c627e423789810c6210741ac85f5009a0bd40b7810103e21fdc2b685690712293434d89d486b317cc1b5835905f910760438b2908390dbe16083a9067614dc1b78a9904a627e4236846313022cec318841d06d617d417a81f10fee15b42b48389149a24d43458a170df50dae2f982fd02a6055c20f42538582260459d83a906ba1d4c270836b0a6215242a0825308d201b4391c7f303e215a42b683890b69094e1d489b104a509f604085b484a71fcc59b825304fa0e2446c43bb858a115a13ec7f30bea107c0a983ba84a70bd4129827d0e46122450581110276115c16680a5071207e457486fa93630ea458e84890c6a0022486c74105ba2432391c74113621c8a59dcb350bda0bda59bc4470ace0f2c2da498187f6260259ac50115e52cc6234806c963b04ec09e826c95e717e44364a8f82fe01fa515c2a904d528261e580128fef07bc50480108fd7054c0a7864f814a01f22e9c8c3119228ac416441d84722bca160c501163a2cd43fb84e10fe6193c19787ef066a0cdc16083c301022ccc29f852f07d616d42b481f100da180c20e8609094a2a3c20242c18fe6240c4a58451010207c416085690436174c27e85b48c9f1fdc3f98b35163a14043f581570786193c2a283291659193e3f581570fee1fcc58e850104f2159c1e580130c9e2cca3f5c7f70fe6138459a8b1d0a020a4c481844f0fd602041c38a73166129d64e7826c8fef2cd43fb862305ba0b7c1608a7500d91fde59b87ef166a2cec3f983c3163a1fdc19387268fef2a143fb845496771fbc59a8b1d0526240c4a5844f03e22a142b4807f0102140459c8b30966f2cd458e891d163e254c2278b370ace0f2c0098501067a02045968b398a9614ec2da4b378472236c03f4b358fde1fcc17d4b33801e2cb2327c53f0c9d2cbe13c8b2f06712cc62fc80f0965f01ac0fd4b2d8bf21bea1e1c00f0786254a13cc39d062a0ce2080c10104f2041a3e0c7c110611b961a586e496570abc1344b2986de0e8c1f44b2785320a0c42c4b1b81422c6a592c36f07460d02591c235164307cc0bf4b1d963a1fcc00881570fe61fac0084a13942617ea58fc157029e114a58ec3890ace2bc42274b1b825a046210fc3c3043d274e4e988228c0328543004aad85622ab258cc2b104cd2c5e45e88c3105a216c0e78844962b227c24788b496172c2c44b4b139136123c4584b11917e0d2c43e4b0f913a123c4594b0d8c6a186a585c48f11592c261ce8ac2960f0b7c0364b0580fe01f404089b501e12c06088813905992ba6009800f006e04dc09d813d077617f4140826901fe2ba2396c72d04e1107608885f30bd6)) (q (ReplayFast.packedGroup 6 0x22041a5889e8077006c01d84eb020214bc0be8537097e1d0452f82df00da0e1c5b044bf842a1c8c25f8a5e82fb150c2e7817c8a5f243430d428985ea0bcc008410192be067c3a0403b80361404080852f137a0a2410f8b5b070e11342aa803b139e0b222aac7f302ae03c2297cac303f20e0c1c383890ad2065403685b502221fcc4e142898a6e14bc37d403b843e2d6c1c58447070e00ec144452f822e098448184570e461fcc1c3838900da14bc007453787160c642b383c916b50e0e56181f902fe0e242b482370b690d561aa831886e711442278111070601b2130c11712062ad4164845713f20e8c09e839f0911071e26783730999040629683710a86006c29b855501e204540ab81550946270c0e3810105920984275410182ae13ac3ac81010341155629b852d0a86006c280855509d6065c0e3860102ae0554251828504c3098457446018a5a0dc40098b328abb044416c82c88aab14b41b8878d11c215b4226855502ae0b3a2aac011001e297451686888a6f14b41b88543003626f407881150a6e13ac0cf819708a2115c47889f9070e0e2c52084890df614be0a9852e8a6f0dc429680f109d604543ac856d0a6e0e1c4a587590a6e01b409e82cc8a6f085416640f1801e03c2297c13b014914b62d78ad6874711945984371871216b42b3436b88061024062844486bb2ad44fc433f842a27e2137c06b0d95089e10a82e682030854165401b820217a400d41198026045422b401b966a006c5a5846d0e820dac00d8b4b0e8211b408085310a5d04061378227123a006c1d4833f06ba040422b8473002e0dc408c808516b609bc113891d00360ea419f81010e82238410583a286e309bc113891d003604041298740839f230441581cf1175040600d83a904de089c19f835d0b7a11a448e8457002e0d041b88b2502020464042814509a217545ad436b923a094a113c01b07520d74137853715ee0c54113836b002e115c098852c844f14dc57b801700362d2c239831506ba115c08c808516b609bc00d8b4b0a6e2bdc2708741044e2384105861c8a7701345a0410184de006c1d481010aaa14ec244455588d212fc036453d939e2d3229bc01b0752040429b806d0a77044452045378036040425f452f84f2094a20ec81d035a212a137c35d003609bc237841d16a6005c18a84570a5b04640428b5a883b006c080841c84df09bc29f854b150a006c23689f904a621ba25fc4bf04a509be00d846d13f21004280852d11c2082c104826e8a5b006c0808b53083b10744fc856d097f112c55a441d83e227e21b5c53f0a960d021aec36b0bd60d721b5c41d06ba006c1d4836b08ce11b43d484bf0a590dae20e835d00360ea425f852f0f520dac296c3410a762cda1b5c01b13f20dac00d8449020214b2297c4bf0036111c1608a99066912fe20e835d0036111c29784bf0f5a159a296cab516a512fe1ae852f083a006c2238b5c883b006c1ae853f0752152c1a0846d13f210741b5c8e103e221ba0e7c1cf10b10d761ae801b0a0223841b58af28747175430e436b83e21d04504426f86d609bc14085fb11910dae4648a1d10890d7600d83a9020211245208b52866b127424f80128037006c18a80ee8587212c4bd88028477188c1958a7a84470bb442c41f5837e08ea0e1c28f119d03be53382211532004a00dc0ef16a6088c00d8903089e11444a58115058608541ce841d07122d4c19a81c303e90cd61ce841d071201fc19a8568803703bc301822316a606f41ae810116a6006c226891d150a0dc42028139156d0d760808b5301de006c2a281bd04f2113416781f10c122adc09c893c84472d4c0808623044627cc4a543358b6a2ce42978a84844704045a989e504460a964a9872681df2d4c00d81010a0203bc152810116a603bc19a850106ba254c596435d82022d4c11180ee866b2b0c22689c2854b06f41ce803b837a11344e182cf03e207dc0368139007623641e1403b8df61ba401d85fa85132d6c111c44d059106f65ac845481df03bc5a98101089e11444a5839d071207c40de8335058e07c408a8903042a2a3a0dec01b16a6252c0f88451022a113c1c481010a020b1c4818215037a1ef44ac8010837b180437d403b807200ec140828904fe1ca2077cb530202280c11180ef037a0a940fc8011022a0b3a0dec53703790ae616e8622854b03bc152853d150a2d8a152c0ef16a6006c08085010aba0dc415285f109fa0d742b4839d123a11340f8806d080a04e416442a592062cb2077cb53020203bc27e87bc81df2d4c11185f10a6214cc026852d1406006c1528a5f0c362c3416882dd05be0ae44a5806d091612f425f849b093e0cdc1e18a5d13d62bbc4e3872b01de1b02152cb53044617c42998a030036040428082a506ba0e7422682c9059e082c036813909320554327435d92a6284c37d42a596a60dac4a541c39642070c00841ed83da05fa0f9c2ed10ad006e5a9810106ba006c1d4840113f2273c4f48a748037006c304835d080a02fc1d18b5300360a940808b730aaa17ac0f987a087470d7400d842f152e02fc063810116a60a944af83a3150a2d9a1d1c331139e01b45378726854b138419b860b1461006e5a9835d00360dc41ff82a5150a2da2152c4e1066e29d20dec5390e95006e1ae8405018e006c0808b53037a0a9405f8b6f0aaa) (q (ReplayFast.packedGroup 6 0x133c09584528c430ad430945918c5e10e41f3861309a21324307816b07461d842c8820f0bcd131613c842b953210aa189c62f0872184c189860e85831314160837e8783113c228891d014610e40248353098e0dfa18bc91d06ea0c5c1e0803c862718bc1f3872f099203f456482c186fa0c4c160460f8c5e0f9c26884c9026e0e8c0b680850fb6175e2c085e68aaf0854036412d814204b4065442b80f215b21f5c77109120e942f341c7962a1a6a097c03b10de04bc36c846d0c1e10142288403025a1d4400d412f807621bc09781c703fb18ac2338a3e838f00ec09785eb0a7e151c2a2850110d621a42cf886110322174432834b07ae2632097c03b10de2ccc0fe862b08ce1afc30d85d70432265c172812f026a114c2678389038e0faa0fec03b0bd607f212bcb1b10d507f601d850103fa15442a6886910d6069443341fd967200ec0fe854b04ae2be443442578c4222fa0fec55710d106962cf81fd04ae217419083d7034a218212bc76b0fc221dc372889483fb21c4441888712362b9a005c5b710be20c43ab87cf10c21e4c40c87c110ca167c247824713b20d440fe800b05a2188c2b88b2f1562062a005c247052a095c22e845b0015095e1238295091e10ac4b0832300171cc412b8575001507f614a848f08b21d04215864712c207f4191865f0caa19cc01781d50d261a44491891f12da23d41c780db14950be6315846705f1188601d85570a9621aa2abc86f0076155c3148b310c42119c2eb861a966300ec43785570c52219c4b2845910c2217c42e8b3110c92cce437803b0a022d642a88b3316c621a25accb5910d12d8e5b188eb0c56167c430885d16ba21925b1c59310d52d8631588ea96bb246c4b14b59807621bc2c9886b0bda2be643388191636211a2c9c62915f21d042c94b578efe1fd446388bd1102227c3728b558b3e231a5a9c59f1171033604481eb009e03324d8c08513612bde57b881296970eb42cd47b1833e1ec25a0c463085e100a537c70d12c6220a372c32112c61b9438585750ae629ba59cc5ed00752cd62f6885a95e7003c579455b818a0acc21b855a92570c841348267014e06044954b338bd600ea598c48f11e529be49183f316620fda2cbc59714dd2cc6093845e965f21ac4c7881882b706740ad4b2d85461fea594ca5f08a20854097806c964b06645974b0f87920f1418c8080961b0e8c478844e961311bc4fc86b10f6208242b44a1b8d62286a583c34f11dd2c160a48153020923e61c388f895ef224431c884494371fcc2b4807909d516563a0859514351f463b8837081231fa404887d095e70044009868a86bb11241ae4ae990d2218449d885c95cf222c441896310e103be1c580ee95af248c31c4ab78ea211cc547c7490c3d196632c86c694f70e6c1f683bf0acd28760f88ade930b11c4543861c839f0bbc507403b969600ec0e78553137a28744c2863510da1d245438a6f88e2186a4c2c9850e9221b24c2c46700362614543886c943b073c4de8b4b143a18d4537875108e6187a537c61d169528765a58467143a1d442c5886d0222252c24e849f01e228b60fb82cc943b2d2c23386229407123c4d149fd81862a5a4f7c299107d09262c5804f049227042b683c50b69272e08889fd07c526161f08728924b188c59580c10ea123ae4c2895088bf0174376845e8fcf10d456e47958afe1f8a3c6c1a302f6156238cc1f10599175e2eb87e70ec907a60f482c686cf11b44b2421b80261c620e7cb4b137a073c1b3886c839f073c4de8b4b10da086c3c643678afa006c1b3879500d201ac39485d115fd0d9e3a0844704a5086e126857d0b9e0b7410d40918122022c3ec834b06cd233e1a589ee8df70f9447543558b020d5210dc1f115be1bec0c6c18d03de086a459c38b0ed11f9e09a84ce8fc70e1c561474b84c21f8c00745cf87160dc429681188ad72494036455987c60e1c2b643e38fce01b21ddc3e5119d0d5616b824d03e2066410d41cf839e15f45a5425b8746252a0e7cb4b003626f401d855907c6073c2368623081204e403682dd10d9073e4de886d007615644de8b4b06aa006c1f1835f0b6e15ac421825b144e22cc0e7897b02ae0bcc1b880f084b726f45a5803b0ab2006c1f1856b10860d541af85b70e9622cc0e783bb12f5073e41582951176061c44788c10fe21dec42c8223039e06b44c889ab0646169c35486af12921be412d809907e2272a2b5c957121a18743a085cf03e228f44708a0286ab122c3a58b0f00360d54436878d05ba07c456f86fb13ca28f41dd82cd022a2a4a1ddc2f505e603c41c485ad077615aa0afc05d0c7a1b4c0af4a138b4e0d44279415f91ba0f6c0af4a0985ea0bcc0784a0395be1bea4f9c9f912950d561c5835493d3273c46c4795950e1e5249ac00f12690f8e2be838707c611c41d7497b91b22b4c583490d92ae188a46cc2c9058e044446c48eb8afe006c46748d983e201b2467c57f070e11941d747a9806a00cc27b478d8e82252a3a5c4670c5a2592394c387075d1ba61048ae68d9728cc0b284b68d8302c416a825e8c9f0514095c12b02d9182615082a30ff1180e3018608807700ec59a4609833e1d0452f4603842a160c0cb8957070e07ea300c7410c4500ee5a585830075037e06f80388aab231c461885b0b3e268a2a1c9f908a10f0e1e1890282fb) (ReplayFast.packedGroup 6 0x1d6c13742038a061c0436689710e1a255404883b90406292c3a6894d069e23bc102c5ed1091080e1a586a283171e840af850301e6000c03085f703161bd4066848f0b3e16a459f826f0c9207043a34141852e140c2e085c3095609040a041c1803a2a74209418b86be140c380897112aa03342478a4b0b3e25c4281870d0772073427985ed0316287c37b808e83171c341ed836e82bf1e8400188bf1626057c41481870a12062c49d81c1121d062e14a88b1162616a43f68777117e080c35c86f50e6e07cc313818b040a15dc1c983990689062e2848187052a062c39886fd0e0a1c1c169896d125a1a643528411143226cc278863d0f720742101c509030e1fb43bb87010d561c3426d8a13063a220a0afc0030f4222c458985a9117e1fb43bb81cd12261ae437a873702be2c44306887d08220c841e886e30dce1bfc49186a109ae243c4bb8365040629fa0afc003162622fc0d287b30eee22c4030835f03e6189c2d380cd101e059c5068a6505a6057a066c5510fae03320f9c5ed03e5244e3f687770d5625c4474c41106a20d3c441c74b15291e8600188831116221c444888d0b3e123c28187d50ebe1d0c39b86ab0e1a1d34509834f14aa1d2e176828301b11d0e4d18a548b2b2adc1db414182ce02bc56b84b30cfa007407a814115c50f6e4ed867f0d3e1d0a079c035006200cc07943b7930a186a030c845000622d444f88c311221dfc3dd87f516aa22f44638b150a0616a44ec826f06a20d3c4b8870d00c225344778b3484fb0e2c08c426f8a0627641a886f50e3e1cdc4d381a5071e199c4c5865a82eb09bc5a540038bee002c00186290b2a2842001c84502ea17dc00588c3112222f41c4800308b2115408887d080072c543fa87bb0efe22d444f85b70bda000c42d4175908a17dc0058175094a05440aa81570bda122c2db889f116a230c448877f0f761fd445e885b0006270c22c8a6707161e841428ab50b7602920bac8450bee002c44f88b51186224445e8b15166a1fd43dd877f0b6e0bb4001845912060a4c3938175036a1cdc313859d11be019c4a541b585061aac4b882eb135609cc59e841080070a0c17688f3036a1bd439b84b104fa069431385a70cce1b441ed81230daa1a9c3a5800301b106d64ed86ab12e223d417589ab082206d41db48d18bda2142244c083022a114422b839f14161224166813b0dba0e2c0fc807c90bf20c45b0886e8fb718bc21c83e70c26292456c47cf8562151c4a347578a92251a005c86d10d21f6c41885ed10c221943e787570016122c423885f10d6167c17686270e6e25c43868a4b13262ba420887ff06a20d3c3eb88ef1032143c27a485f8b2621ba3edc00d10d91d2e353896d05d626ac20883b783660eda2efc2ab15e907662bd84390c5e152c30983e70bbe179c2738011041e07640d042b78c2617b415b46cf88722ae22efc62f0a960f9c36742718496177a006c8690e96122c006886110d617b42cf87cf0eae211c176828313461cdc355897105d609c41398411036a06cc59d47d7887e01242a883bd094a05540a58352807b003c00980110ddd00363a5848b10c221bc42f86290b1a219c01e8ae910ba1b8c190850711e61bfc006403d8b1a152c01e458d8c5214fc2c645df8a9a177a3e9c4690d610dfe1be87d306fd1f06058845d07e91e4e50c81890c7a28cc05883f4831315d40c484d88e97002c43644c38c56130a396c50712c5036613980d901ae1cb23a1c2970e85057e50f815e8dcb1464372472f939601b236ec1170e951a4e033825a898710bc48942c189860b02348c5630fad017e0fc805e8b5311744b0448591d212122d0c43113f91316236840289230c5436e439b8432290a0d8c63d0cb623740d8863685f30e5c012427d8922058425941b18b4206c427a4257907e09264688840834b0bbc2d48626831b23243818844825f1c0c41840f78af60dc2005c86f05f217ac07b886f001604bc04b886b10d2219c30681a4812f160c27284c509cd002e07b886f025e002c475818d012e0acc18b87410c3218541348267016e08240c988e10ad201fc13e409781ee21ac2f6886910ca21843ff88470b3e123c48b89a2801721bc07b812f0016160c27284e70666060453d8097019a10fc43587590ad215b42ce83c515760df401f85ed10ca218440c8847091e091c4d1891f10d220c414a850f0d22075204bc58309ca139c0c0831b10be219443087ff1062123c057829712ee191c36f84590d4a025a005c35f10de03dc0978249019a219c43588691032140c12b800a849317b4349418d8b06180c27340cd819a160c27284e70666066c3a08b28819b0ad421f85ed0092178418b847108e61d0430c86150492063453d80cd06fe24742b64317887e113c1cd831686f720ec3fd882f01aa292a1b7c80d0ffa202c2818b0709e903de437812f0c52163401ec5ed0afa18a430e89650e82082c47084670e5e17ac1088a07007a177c2d7821506de1e4c2f0843f0392184c1bd80f701f215b40bf844b014a00da3c9c62912ca119c2f586928e5f11c423987410eca187410883e98bce281c1f4469390ca21843ff8995108d16362cb858d0c95145628a882c8ce719cc28a850d105119ce43e850f103513762cf850d14dd0e5650b839508bd0a1e057828709b9188621e86208cab10f415986128257))))) (q (q (q (ReplayFast.packedGroup 6 0x814055c2b5009210fc1a98aa306fa05c4199808507d90276010803f000e143428789710cfe276c00184d5011a057c057829702ce18e44bb80f508b6062c2478910811b0a0c4b886ab091e2b542778410800f00fc2db86ab000e02342f68823052a21444e98ad4811b1f843b5870d015a25c43558027154a1d2c46840278d5621dc2f6885106ae22d40668808800f008401f89710006009c47f84d5000e25c454689db12821f0438680ad0d2a023440b809d14e20a5412381a908b602ac01788e307ed00be328865b005e06140ea40ab8e1a1a7c26a80ad004a1b1c04c805c813b1c3440b81a9048e0a544b88a8d13b6250434a84d507e623d405680b3028218dc320805502c2194433c802f01b6074c11f81aa811b276c4a0870d0d560a0c4f3808d035a2b52046c7c30155001e4b88a8d13b62504386867f015e0a5c0b38639003a25dc07a845b01a202b447f818b0352001a013c97111fe17b40018021007e16dc4ed894102ca009c0468091819a2122046c971151a276c4a087c10e1a1b3435584d505d6279c046845908b602741fb80a701460244055c48f05da06d2051c2b500921f5c21f84510146040a04ec70d13ce02b41f88025000e1b0c06b809d0d0a0422046c70d13ce0a0c2a38971151a276c4a086ab09aa0fcc47a831b015a0504003808d072e02ac38d8301123e049406c4165839a1c344b8867f13b613540b280af052e059c31c897701ea116c05688ff0317011432c802482cb276c4a089710d561efc247841106a20d3c3a5815f8bda1ff20a0c6370d86001c17c83d5138a1c92059c4d5000e06a44f38816815b0d3c27940ab8d3e2bb414d403f800600fc420858d108900fe01089710d56276c0018941007e009e4b886ab004d018608882ce808714fc534403f8b1a1fb458988e8804f1fd458a84110bda0d441a7874b10b50086001888b004e008439b859f007e221a010c0031116009c2cf8003004e224401088871116143c40e803f0e7a193439d86f909ba21c424785b7106a1e6c3af8043019a200a021c29702ce12d42df830f061a0b4c16a82f1039d00fe24787428043222c3558835004217b440e82951096107456a40218006222c01384dd10e222442db8835019a221c4018167052e123c33f84d5004200fc021806112fe035452a40618faa1d7c38b40438166299201fc99b01561ad2010c8871006059c14b84dd10e2151434f867f00420b544bf80ad0086035412f80f5047a212c0c0803f05590086443848f0faa1d7c401816700c20084169805d0dda118425980b38de202ae48f87428043221c247880302ce018414b81cd09aa010c12285ed004101861ea8a650dee1702021c5c30d760c3a010c7d50ebe190c33a86630d0e25c4355869f10960a0c14d8259004600840d980b301d20b0a014c597150d009e446858d1121000e00180270f8e1e2c3a7883f106e20d441d883d1082140c527848f13b200a437a8a3b04dd00a61a783510e9e1f1c4b8870d149625344778a20804f000c01388b716162d4c01487371346288a014c8970fca1dbc45b86ab12e210441a8834f0e96288a013c7a10006018401487630fb21e7c44c88951136140c2cf802707ae10342b885730aea02ac3808967008502ae37a871f0b8e0904054849509262374365865c81531cdc38f86f5060a12d2021c32107ae140c38089db0d3e1b3448786a306d2060c1a383f308b2117451986230cb6194c16886370152010a013c0030052226c44c859f0f420184013881f13222132049c3870fc602aa013c89510e6024c39b815f0926122c0e6871f0dea1ae444d88990b3e1e7c3ec818b02ca117416a84b7079a080c4028297004e0502101c551009210fc1bf831683172254249849511362264281859f0e661e7c3ec87630cba171c2e184ad0aea283c06682ef100a0a5c186415f913622642cf89a3109902ae4a987448127226c44c85030fb21d8c38086950d3e0624055881f052a061c123809303aa1b0431e8653136600ba055c89911361c344a681a710e607342a880ab00920ad43eb81e303ca0c5c1078740815722543ec876307b62012014c7a1000601840af818b0ee61ebc457848f0b5202ac41382470a3600a410186f50e3e08bc4d389890b4a168c18e42038642061c4fa4029904e146c1238187052a123c2d487e90f5e1dcc10186b90dea269c11785a50b460c7426c86fd0e0a1c1c4b6892d0d021a6435281d5068a00bc057813f00520fe21a2c827052a1fa43d787730ca2194c333863d02c20b4c213431d8aea16e40758161096908be39b871f0a36091c247838f0c4e171c4c782ef0aea283a101c51b048e061c14a87010d2a1a7c049822f03aa02bc01789df0ca502ae457848f0b521ebc3b981cd04060f5c28c80ab0dea1c7c39b89a7096a058418285a50b4603ac122857513110c1631383050b8d02ae190870113b61b344b8897707ee0da453e80ab0086194431b8183121d080e457848f10f6033440681c101aa29b20c5c5f7001619a40af85030f4203cc0c5831d091e167c2d4850b04061bd459f826e863b250449489548407140c380869512aa080c3e182951489080e3558503091e167c4ec834f06a21d2c40b8295048e061c281870113b61a5434f822f0f26075405787b883171e840af850301e6062c10186f5091e167c2d4850b167e) (ReplayFast.packedGroup 6 0x24408b80a3010a026401f809d163228c405381390afe0e1c57f81bd0b3a116444880a987ea1b5448f801e8147045c17e800f07860b241cd8370807f045c0428099013a099456f8285007d027608b80a501ca1b7204cc0b701ba0292048c5f70016000401780930bda164c0488726812716bc0fb8afc81230e2c000802f0b2617dc0058091010a299c08c848b050a273c47c83a90b3a1e041a1841112e21cdc00fc01f10b5024600982fd0aba1f42046c117139e098c1c380a501ca115a045c6e90346085456f402585b6009450e8ad300fe01f43ef402f803a17dc0058001005e07e4046838302fe022c2f681c9046a08dc3ba408b8bee002c58c82d705b20e6c0458754811b17dc0058001003a00bc02b81f9031e064c3c683e316960e84485808b8f5a252a02bc1f9002a0b6c5628aad059a04443a88b4d0e461e32017c5f7001600042f6802700ae022c133826d056604b416682c903e207dc17e802f010a01f43f785b5017623e4036408b939e0b5c1c3802f0e4e045c0228457043e2d6a02bc5f70016015c0d186e9042e085439182c680af17dc00582b1033200bc3938117008a156401f821f094a2d6c1428387139d01162cd8b4b121100fe08b894b04c2115c15f83870ad500be1c5802f0b362d2c1d5829314ce1ed4252402f871626e429b8a99166e16f2013c2db11d6009c3038266804f009c0d182170e462b4a013c199004b1d044af85890e5d008e2c789dc803b17dc0058001000a17b400e853f01ee010c2bd852d09ce065c0cf802313d2273c03682c505fa0a1403e80bb0db9008e1c3832d07520a9200ec0010bee002c00285ed003a216a010c585070e2a645ad89b9166e0e0422b811716bd007631988c316aa2c5400f873712e2264c0e388130a8a0acc4f640078b0a0f8a002c5830202000e275801b09cd0006000889f0002000c2fb800b0b1a160c002852f0c321d040f882530e46112c16540058b06297c0778093150d00060018021000220fc2fb800b000e230c2ce85830ace15a41c381f10009001e45788c30b1a22fc536848f0b521fa43d7877314060bb414187370e721cec39e89db0d3e1aac4b889cd0df2193417589ab04e610444d381ff01ae197c00e81af048218fc003831107e500763f487730cbe10443d780eb141e0d3424684b10c7e001c1838128800f1164184830d05a212bc2e28622800317dc00580030002001c2ce8b55162a14fc4fd80430af603dc29684e711b615a424c83390eb217b4244885b0fae267c40940078b3a16342c180070ace15a413c81f103f21d72003c5830a8a291c2728333097e00165438600800300042fb8669001500060038737000a000c000801d004614545ae402386be16343398b5c803b001c39b801d14062cd200ec001000e1cdc01080030bee002c00e8a030046143c40b40238e6e1c7c37a86b90bee008c012848f0e3e023c37a86b90b52009c14b81670382191c25a8a65006219240698459079e19742e18983061d009e39b871f0ff2263c31380a90ae20ba41e68ad312f61d041998728804b1d6c3cb881b10020a544c78247091e0e3c0d281670b8e16a44cd8a0e8047023c26a80e9102e0a544c78247091e0e3c0d289a70b8e16a41e780f300ea199c38a857900ae026434e802e800300040038737000b123c31382ed1441000600180070e6e0004002850d003a007c59a401d8b1a2c4c0f98626800b000400387370dea1ae40108003003a009c0118167052e02bc0e684d50bee001436a86df12da19b4546848d027e03d404580450ca2195c33387130a560904177830c8047059c14b80af01aa08940e0867b0d4e25b40118414800b073426a848f0c72116c4bb87c11282059c14b80af143e009407a818b000a275c48840258cfa19ec4a4896d122200943638abf00b90016022818b0ca2194c002834f0cde18f427d82d3005a06da00ec003000e1cdc501801c804713bc2078274803b2cd42c685ed012100065ae80210006073400387370e3e1bd400e80e900461b5448a896d151a123c525838f0822287c0d2862706a20bb400040238006008400386f50e3e1cdc00e8a03091e0e3c0d28a1f13b203cc1a8866b0d8a008c1f983f708b2029c2f680a31091008e003848f13b20d3c38f800309aa0c6c17c804310fa0334463400180ea198427a868f0cf206dc00080da803f2c544d1401d839a009c057829702ce008c36a86df122a25b433686a5015a2a3400f801d01ea034402286510c6e13d40bb89b28047009c0b38297015e073426a80230dce1bac472866d015a0272011c941039a135401380af052e059c31c897708b60c6c021848d00461c4434080f5011601140c58653122228cc25582011625008e0b38297015e073426a80ad0316009407a86c70cfa19dc4a480230bda2a343e5848f085206943224023852e279c49989b305a6008a013c48f1346057a003c971000600fc2db80071076123c525893b0822033c41983430a8a02342878027102902362db870d011a17b45a7408d92e220ec247893b1066151420883431496033c013c0ab0bda0dea003c03f0b6e001c287850d011a009c411408d807e001c287802112e21aac4ed8941011a1f0c247841106a20d3c3a58816813b18e44bb80f508b6062a046c971007e001c28685010b6e000c04e808d091e292c20880cf0686)) (q (ReplayFast.packedGroup 6 0x15ba010c0210052161c1d183e303ee158c5b282fc804f17b4013800b007a00fc16d8b50807b00f400540578a1e263a01ec02113d1009e0058001003a10e42a885ed0562184c3e7862b004e00a401e8239045608d411881df0ade06641c3859a807b0bf424f811500ca02ec58640298fe61c8c17e83a3093e252a013c00b003a17b4000855108720ac4309862b113e216c4f4804300d611944a58b430916017c2aa89171025002e000801d001617b40148027019a015a014c5ed00160ba400e8001095200a401e40579186231c42d809d105a2d54356850f127d00f644f877f0fea216c4228813007a280416a82d30d52248c1ca8af6804f10e402482b5160a0bf4043805e8017000400e800b0052009c0fb85ed13e200f442d400b804e020c04385ed00160074000805716a2017e21c85510092188415a8ad9098e271a02bc0cd000100f617680dc804f000400e803d0052010c24c849d0712098402b872713ca270c0138ac280af000424e829301a6119446c403d8bda002c00e8001019a2d4400085510092188415a82c104a20f044bc81ca805310e431584670c3e0b7c54383e1155d002e000801d0a8a00a40058057010600f2005c001003a015c0fb805f0016257403f400b87160ca429b87d30015017e47687bc80af017c000403d810e07dc01e823700ae2574030405780ae2792030ca29065201fa02bc0571641017e014804300bd00a6233802880bf07f4010849911b212741c48b4301a60e6c1308b5e80af1d6403082268087127c055401d800217dc006805f0122024c00e403f85920b1c08881170dd22d3201ec1f70ee9009e0888056803b0074021805f0002289c31780af007a02442f680db0ba200fc17e82610146119423489cf004e14f201fc5cb0036174404280ab06b6052401f86fb0f02132c4e7807d143a0e8a06dc00100be007404885ed144e02bc01e80db07ca03a417e89e881d3273c08a8065059a07c41d140db8c5e036a072c2170a79036e01f86fb01b6273c4f485e30b9e0bf41278a1d00f9028e051843d0991036e3498770815f127424f8498807b010c02f8001012217b401e82fd015200fc19e87ef00fa0eec1d189cf143900f6000805f0c5e024432a85ed003a289c05780db015616b401e40db8e4227a2048c01d00be000451380430bda0242057c24f040e0844163401d80be0004513862f0a9a1884023801d093a127c24c824b015e0ac430981e5097608dc2f240af80be0004513862f0bda1534310801d093a127c24c824b008e02bc1748a9315f608c4138872103c2085c036811101c902be513862f0496153405782710e4203a40a1401d8002017c317854d0c42011c2f68a27003a020c12580db056207940f38afb03720664130807f07460dca06dc05f003a092c04180010c5e153431080470bda036c5498afb04e2078410b825a81b7017c00e80010c5e15343108047144e092c2a680af04e21c8406d80e9822201b402b81e881b7290422840af8106021c1198483059e0b1c0f08111044d0076000805f0c5e153431085ed144e010c06d82b10c2603a417e82610eda06640c783a306e61a2c39586ef0d6602bc00e40e9822a11441d184c1049a175a06dc00100be18bc2a686210bda289c06d82fd09320f7c051846907460934503820d00ae0b1a06dc00100be036c17481150c5e153431085ed144e2c340f880e5859a0b4442d80dd913e224442282871025036e51380aa81af08ac2f2404380be00045138043093e127424c857b0a59028e267864f08a1010e000805f0146010a057c9cf05b20f94121403d95de00f403b89eb13aa010449a40438c5e010c2bd82790b9e1d4c19c83e5099210f409540a38002289c02180a9015609e43a98b1e80bf00042fb805f001b003442f405f800212a40518467015e000405183a300be11a422380d183e21ac42b640a38146000425480cd015f02bc44840cd8c561652051c5ed000200a402f848b0aaa1cdc4b8869a805318ac014861e80bf000405180cd0bda035c02f8465074607c40688a9305fa1c8c05d86910f21034646c8a410736112c2b6405f9206113c5a1894b01a2004402f8aab042a0e0a06bc5ed019a0004051800101ae0bf43f9858704b5035e010800104c223644f480d30e4e270c08886b1044e29ca069c38b05260e8c1cd825281a31c9c1c5829308ca0d043c88781161e0d6a066c001022a114423283a3148202ee39181f107360b32059c4e9042e1392057c8c3117a18345ab88c2815702a408a8261138601f2054c083010a09f2051c62b08ce1afc1db82df150e0e9c48384cf09922d9421e816c813b230c422882d06c6216a04cc5e70bba08b41274091912222f44408321162d023640c88671322211a045c673117e209c293887a800317ac000405784320b9a017c2151555002e4dc800b08a9009e37482c6803b141c495400b82221ac2000c01d000217dc005889f0b26001401380050b26015a00ec5f700160004017801d007f07e40498afd0b5a004408a82cd0f2a273a00ec001005e164c00e85f7001617b4049803f0122045c051808b010a026404e80bb0152181c046860b143a0b2412783eb0fdd02a604980a3010a045c04c809d0176029c518806b070e2bfc4a9859d08b202a444588891096264440e403f8bee002c000802f012617b42c982b106aa) (q (ReplayFast.packedGroup 6 0x16bc2d68013046e08fc2b0814f059a0bda11fc2f510dd08de1cd8b1f1155050e1798142820710dc15980c5020508ce042808705f508163a889b9073a035c54240cb8bd60084210800f019620e20ffc2cd058e053c17e40cb8bda00844428021109e008422c8205084218a445083c70ece1f744538893050616a41768233124625241f980cb0e6e1cec39e86ab12e21be43268411122226b44d384b103fe0ecc3a586c90649032e17680ca84671cd4065c0cb046317a44524205804210840078459046208142f6854d0bd608cc11f8851112a08dc2f085e910ee22bc47981a9115908fe1198021046217ac2f6823f109e11640108421001e090c41b86471009090e0108421001e090c4ca87fa8487008422c88fb100d08fe119802108b2108411882050bd615342f085e910ea224c45288f30352228a102c5eb047e234411f823304620084210800f08b2090c2f48204848717842f687fd0c8e20ba102c23f14d6008411f82330462108422c8205109a2a542858245049508fe11982310042108422c85e9047e17842f5824310ea0914125832107e61b54491896d0de6093449d88a4849b26b444d424b912e22e437088b6848722bc44a887711e6090c456423f8bd608fa122c5470351090e2a38484847f08cc11880210842003c22c8237100e1b5c3238836846f20ec47e88948467008444242318042296a117c46f001908b6217813f080a2944115c0bd00f908a6149890300f908960fc82cc827f11d42ff40a389ce13940cf833700d902760638479080901fe3bc895080fb01f403f40818bf20274051407f810201fc009410d821a1152092c13f0249086e062820f88622a420eac9f90fcd06d62a480d28353160c30d84e50752192a078c61f08fa253a008c62b002211dc2618a911692187c30d80c3153500961d58402802b021c17e400f836a0054315800f0049032e0788626804b17b40d440158196005c00a8024819706d4315800f019617b401081a98bd6224c450884f132a201a078c59f114d032e0da80cb12be0b6c30380f082f7100c20283ab0881032e0da800f05b618540ed8521019607c43be40cb835205ec10480cb02761f22065c0cb00da09a41c883a90c2213920dac2db0c3e07540da81db88da00820eac2db0c3e00dc00a894f00ce0ed20dac2db0c3a187c1d680370a4208343be806d035204ec0bd8390801f0b6c159827704ce09a401080c1016e06d4104806d001e18741d6861e801f0b6c1598269018209dc01080b7036a099c0bd82090bda07540418751001e01b40428629070a27242b341d5823628b4581400f810201fc03e800e836b0b6c5508ac481e316240da40cd94ee031c3a8403785b62462008c01103a9004e007803701e100463a481da801f083c10d80130022003c3938229019a1a0a107c5eb095212942f480130022003c39382290d06003423680e51295078e29f867080c710e403140778c5a11dc4b240638a962af201bc0130022003c01b80630bfa17e41408501041e0a8414c80770d12297428281e3033a2bca107c0130022003c4698a4c840710b4544417980ce07c44e0405f886e01242f082b500be02140418ad90bb6121c0bc81e683e707cc44f408988622942027c089009e07720b6cad9010a0ef426484d1026e05b2100c39b027a0ea418a86bd00d907f60488b4083eb10bc54b41f39026265442d41e9859a0b1c0a78a9282df0bb44274145956a16ec16440bb88ee02ea09ac135028a05ba0f2c98100d9010e21b804283c3187430f858b0ef9077e2b9899883b7187c2c5877883b3067c03641d58c3a186c16e877883a70e6c56041cf82aa12920e3c18f0376078a0e0c3bf079613420dec54508661e62083c0c7056610dc4fb8106837318ac30e861b08f6255a0dac2691462031c10b806c83671ac4275819f032e07ec1cf806c835f0a3440841ab833e139a0d4cb1d169905e60bc81ca8247023c4a085c30b82048c32e418b8a46149440d412b8316231409588b883171e7454f882a830b027446280a39172147443e409d8146027443f417190fe0c8445d40a38a2e028a0b3c8d310b503a607489870bfa0a3c42941658ec2066c036416191a6211a0afc583148e024427540db81b621ec28e88b6828317f44f78141130e20f20a0c987053a202a09fc04903c104b612581f48257147c41441258576077a08ccb27119a210a084c531016504060cb84ea81eb00f44f940f3919a17f2074c8d310a90396236858b057103760ca84e681b71414288887881af24dc0368623042a139a069c2af128d02ee4ad861e815f2b1c2fe40a38a4621e204ec5191175024e46385171179024626f801a80cb147428f881a80c329d416b82090599017e4e3816f026604dc20240438172101a01fc969098900f60f885810ad100a651686dc804f123c4b98a02804317a4006401d8c5e1534310400d8bd6002e00085f7001a000400e8439001618bc2a5861300421f6c32a849d0c1d0086000801d0016152c31785ed07ce009c0108313093e2a4c06b82fc8043152c2c8849f0041009e000801d0872002c2a5862f0c26289c1f3804300420c4c24e8ad9004e0adc07e86cf08ca112452040278a96076c24c85af0bc9008607b81d88017002c2f68027000203340108029007a273c2cd8067143a039201ec465070e2d9454982fd0462) (ReplayFast.packedGroup 6 0x1e9c2478031006a105a039c033006a140427b87110cca2a32038c107013101be041808501fa07fa028c8a7000222a200dc7f500de01443f880790f8601cc3ee846d04e201c43df812f03a210dc00d8a870c2e29dc10b87e3017101c603887d900a21fc43ee807304e218ac3f0899514e101ce02887f100de06aa038c051154d01be028820c80ab08a4204833712ae09b2028c0510bf9014e153875680a30a3c3e5807300e201bc02a805100a617c407585f90a020a643e3828100f21f0c4c389470fc9023e0628aeb03322b8203cc08f00f106ae00687dc811f01bc038805300e6014402a81ab01d61fd400087ed0b3e143c047871f0e1a26bc5384251864e100a0d5c5e900f31fdc3f84005948e00140d5858309ca10ac03c839d04f21df44864005800a180a106c5e90fe103c631580f08227044c128404580520b34106804484f70e2c0778253074509d60368475128909ce088814683e7139427383370322066c0f9806c84e308d436c426f822e0b32132c539007508de11b800284c7299c252844e84c308a4572425f951e186a086c13d027204341c5809884b7118c08a8251893e1142126c019040d08fe10a813900d908de0c8819b00da041c2a14079948e160c21584e509220ccc194808700f2081a0eac2b3001a0754062896b04ed085e202840301861d4411d42138eaa0892103c5690ada0f141c641c1947a05b64ac85b4807f00fc00640178b36019c10b820d043209b402082c703d207fc1668b230ed2020c0508691002d03f616382f505e6004a07cc0f9000217a400688aa81f305b421c854b0c5e184c1f380fd080e03e456440fd8c5e152c2f585e902da10e430983e7064e0cc411b806301f203f40fa8ae109a207040438083094d070610981c1071a175c2e682070ad908de55d80870792084a0b6c3e70c5e152c21c804b0bd217ac0b6422d816e02620a3c147022a2412114c77d05c21df40cf826d0efa067c2408937080213aa0dcc62f085e184a0c3c2af0371057e1548276819f128c2508012817b14cc01d40a389ce028c0cf819703e501062f482290bda0102046c0cf083101060c38819108e02f44348041011902f643481871032057c43588471062010e2cf850f017901062f581bd10c2217402180410ffd061e2f58861030e008443241878bda211c0c389950ffd074e0f081d312a10236046815f800221ba046c86b10de218c434859f0bda08a436c862b10ca21a4423808d02be17ac3ff899510c108a60068862830f218c0afc00d025e21bc00dc43701ce0ad40e8846d098a29dc3c2875101c60b9400d8211148e079c0248a84825f061c00640bd852a0bb4387402190de008443184670c4602f4418812f10ce180c0af412f90c6119c0108237047e21b205ec255132e04ba010c863017a21b431586d9004102f605e858310ce15f443585890ea21c0c4188957006e08a205ec58310ce02f44368847051e15f411640bd8ea218ac0788139017a218a11fc5f90a02145c282851d10d621a442e862d0afa25d2097c86f10c6119c11b886d121a04ba116c8d710d508a63ff82a311ad06c61e983688313214c28b885682371ea40d840818bee020205fc503031101f605f807c816b02d403e40b9817201f205bc0b700f9045e08b807c8143028403e4017802e046a102c04d101d07ce23c822c821f0e8c11f4107821e01f205ec1f5004100a6003858310dd001e2c386b10222001c083802113f200a42d081f5045a02f44d08224831b21144648b270bf9051e4be8131945a004a081c9c315e2242a014c0290d6204442c38102820f001c2c1818c820727e422a897d0ac60b3c1668b0102ae24f420d84a480531ac40888029044a04f422840298d62044449785870b0608a4081807d073604ec01440078d6204442c380070ac6115c2c386b1022216144e78a2d050a041c0094007800e1562083c21f0b0a1ac44e789e90e5e04ec134827b0029040e114838908ae04c408b806d070201f2026c5e9049a10dc02688a701ce040c00d8751118d040e4638437114e039c02681f30bd211b410240e7818611bc202404d886e231c26288a680870314159804d020e010c2f5855b066e09dc2ab826a8087040c1598437136e051c0218ad101cd093e0628a2a812b2a1404a873f0acd07ce46385e903e6093600688a6846b078416e87490efa186a0f9c43f114e13140e88331150e21aa0e8c43708da29dc0618a52837303145664187856210dc0628add16560cfc135410b83e622d2071c139042a099417240cb846a0722052c10b059d000605280010a9621d405280cb001e218a065c5ed014a000429a854d0a0206e44518821109e229441c81ad05162b5435688e50d2e1aa437f81ad11ee061c0e8836114ad029600085350c520d9c00640018afa000204cc0a500f900e60718038800318a430d861d000201ac23d847f074a026400786290c3611c443140998c5204f404c80cb05c90006314861b0c3a2a1c000846710c5000643185e90c520d9c00041b98a7e18a40d440238a82008a03fc62b037201fc10c80f0849718ac31040c1818229620d9c157094900de06082a904d1002601b858312a22464004813d036506ae2cc81aa848b0f2c25241d983b2099a121c5ad0b5e004a11fc8f114cd08de315861a802b021400a41258a9e04920a7c57d0abe)))) (q (q (ReplayFast.packedGroup 6 0x29600088a90a0a17c445240a3800217f445440a180020a3c454409d8ada15a44d883c50905026e2018405066208ac036409580aa0ffc2754091880a100c061833701ad022e19b8260810b0004460407f82d20384082407d826605ca006c3d9001a1b4a03cc04915b501d623f877d08da07bc126406f80920abc060818680c30004512403380661a340db405d93620bea028c07d0809013630a8b470ea1010e06282af033a09aa01dc4350815000e00180a90716299c4fc81f104a608645674011822a2ad4164810d05cd000e08a804308a211b40088543156a07c40378211042a0e6c12d82f502a611ac04280030c6215a4026817f09fe00ec2fa816d0196175c1f48423083e0db40f3828112622322026c1150086150c0f88451156a01bc1cd856905ea000c23682d70422085412d8153010602641fe80b9021617bc1ac81cb13620494148404382ae05541ae801d14cd004608a800300222ad44fc854314ce055400ec11505922ad41c389c3021a01b2008c11502ae150c00e804d016600ec0ab81150a86007402680b3017a101c17a84510022054c0a4825b0bde042429d8042809b04540ab854302a60244197800701ba0262021c3fb0212111200ec11502ae11442a18401016600ec08a854308a2100405984fd161100462358061033e28c43848401017a13a2007c11708a9000600188ab0002000c4538863001e20e42f588930bd222940088aa9078e043c2f6859f0ece05bc14189a3004e1cdc1a783510d5601d2008c0110006221404a801d0006043c2f585ed0bee224c0b780790c5601440268839008620842f0880701160a1a026c07f00f1007600e8003002201344428003100e043c176800300ba0a1c455808b85a203c202ec0031072010400788aa809b17ac0018892803b17ac001889300060044442800310ea022c04a801d009a167c00184a901361d9c02e88a28137000c2a3824b1155025600182308117000c08785eb0bd20254026808b114a0bb444988210b3e06b41458a7909f1025600088aa8023000c455842f002101e600188aa8037006c0ef40318062048a03ac01b01b101ce00d811a80cb006c3a540638062006c32e405d80361b92025c01b08bd0116018801b11b900ce018801b0cd5007e00d80310ccd005e018801b00e9003600d805c8017006c31e40038006007c01985e90bd601cc5a1800b085e2d040fa800d008a027400b80ef137201f41c3806d0326070200bc5ed0756005a022c003003e00cc2f485eb00e62d0c0058b4103ea0034020825b002607dc580804b075601b410c804511b21a4411c8790809717a42f580731686002c12d801303ee00cc0fa800d01de26e43f98aab0ad20e1c0a2823f02da0282001c01f006617a42f580731686002c5a081f5005207f419b81f30006028c3ac823f0ad216d45558040806717ac2f4800b085e2d040398033005207f4528833703c607cc051809a806717ac2f4800b085e012c00e854d037200cc1588782809717ac2f4800b085e2d0402580e700f20194541404b8bd617a40058b4100e62d0c55d842f0096018c3c18a85013a299c02fc2430f49007e2f585e90016007c219805f012a02942f681d50215029623680cd1219017e2f585e90016007c219809501ca02942f5801f021e017c45a8633113e17840bd405f8bd217b42f5800b003e02942a8805f021502962f585e90016007c0de85ed01d611b45a885eb0bd2002c07589f908da01040f8822f0bda1dc401e80a50a5a238412181e9089607240a6822703da026405c810a81d717ac2f4800b003e10cc04a81bd0bda03ac5a880e5808217ac2f4800b02260392075c5eb0bd2002c00f8433080a06f4000804101ea090c08a87ef028902562358944803f007c2f585e9001600a4001809513f203bc1108263070e01b407580c7032e01c408381cf0a8503ae2f585e90016007c014809513f20884131838701de000c075806d034201044f981110366270a04ac01f0052000c1048195042a23841378040803f02542ce812f0bd617b42f488c3113e22f4440801f13521cb204ac095008203d62f585e9001603d401e878915fe044422a8147027203e204ac12f0bd222d42f5889f1102002c087814f012a10dc0bdc9951025053e24785e9021e17b422c85550e6e1cec4b886f9135a22fc4678204812b04bc2f585e90016100c04a8a85168904be2f585e90016000423682710c0a131454289b908aa162c0bd410f808217b442d810f109e044e16f81db04e5043e2f6885b021e213c00085e903b61d444dc410f8bda216c2f585e9109e002c1c380e581ca01b2052c56d0ade1dc40a780a5048503e6204840508662a12075c237033606440e7844d00da08ac04c409b8eb217ac2f482070ad201cc121811301ba043a032c5e900ca090a03cc01d01f1019621e862f0bd600040b48065099a22ac039c4630015019624f88aa807f01945178824806b153c1ba4031806a1edc2fe80310f5e00d43db828f0be21e3a01ac0310bd21eba018c03500621e7c01f87b7051e298201fc09b006b00c42f5879e80631e8c01887b70bf200c43db89870f5600a403985130f0e2acc381878a806313b401887bb001b0034217862b007d00ce317800d08c607d421783e70d9e04cc557403180621b9c47280330f6600043dd4033806600d42cf84fa8063) (ReplayFast.packedGroup 6 0x63c060402583a6009c23b80250076031c52982db12ae03ac097403b88ee2a4420484bd150a0462013c15b0afa04244af8040804b08a452f858300aa01d416d895701c60254050400f801e17cc140800f008600ec304815702aa00942f8805306be01a40b9825507de18240e682a31016261c4e8402588fe011c02f80cf0142009419b81bb031e03940ee85f1004e1764560403b82aa11fc0ab800f0502093c062812b02be109401d818f08120e7419580df013204d407f81d704fe1fac11984a5023100ee0aa847f018a00ec021808b007e17e201dc3310075056e05181d282af086c02182a3008601dc407815500d201ac07389b510010556021800f0502255c0af826904ce031c03681990c11010e007804302560102021c00f050200a414f80ab008605544ab806d018e09a20aac069001e00a414f80ab00861df4529806f85b60102021c2e11649003e140800702aa0104003812300de010c007415585b609da007c28f001e214a021c0070086048a0a3c497028d054e0b18062829f05345318061022e0e7425c414d880a102425e839d02310456086814b11be04520a5c0ef0acd03d654c8013020a0462068c0f101a203d20a2c5b1028905260a48566807b159c01e814981d601b20a3c349082d0516078856681eb03d40788103023104f6075811882770434030413781ee0462093c115022d03e6093804a81eb03d407c806c826703dc4af412f8232174c030412d886a2512095c2db02bd04960c588290a5221f2091c1c301260a2c055411b8b860e4c2e340fd81e20462047c43b00920ddc55183e107ba013c54380fc80df023c03740d180ce0342030c45500c104662278060822f11440304115822e0182089c44700c104462398060821f112c030410d82220182085c11500c104262368060820f11c40304105893e0182081c49d00c103ee24d806081f311a403040f788ce018207ac46500c103c61c4806081df0e2c03040eb870e018202ec23900b9039e216827480ab08a402a4037855200da072c2a7038d02d60c4809280470a64011408388a60182011c00105461fec04188330be2008c4f74083800226fc51b402384920a040008a15010627bc41880110afa01242a78a4714d2008c0c88329150e059406f8623016a04dc07f400180020462070c00102550376000818481b300040b840d780022822069c0010445033e000836a819b000459340cb80020712060c001057902ae000882a814f00043bd40a3800218d2049c00110b1021e00088c480e3000443f405f8002111201cc001113900d6000888e805f0004421402980022042013c0010aa5007600088ba802b000446540118bfa261c14c883c801f2814424400780022b1c0d78858800722ac4378003022a003c08b81f9000e15bc3ba89ff0d220e2414482fc800f000c437800f022e04540888011003a001c00a401d800621bc08a8243018100563f1822100da004c0178958801f0004437800301962324088801101de1dc4049400380060004007886f119200741518299051e204c422885b004e08b4437800f004e050c01c8013002a25f2013c90b13860e24144401d80020072007c86f001e0e1c1c485650abe0b3c16687f3139e004c17a8001031900762fe88c8801f115c437801d0796040c00783a301460b3c0fb80cf039e021c04c401d83e20b3410c856c80070e2c0018454802321bc088844b003a004408b401d8002112c4378115119207e4485856d048600a40494015800621bc00a81170896242a00ac00110de000c464801d00d204f409d8a2d11b208940388013002a037c4ce8812803b21bc00e81f90425007600080031192267440980870132037c0b3400390de0e2c00181110023045402f800110de000c06580aa80070004066889f0716006422c886f119224bc24580350006055c24f814b02aa224445a899d05920044409839b0402159c18c859d068625bc2fe8027014e0a04150885b01fe20b400e815b0092020201ac92f10de034c4598789074600d425240d3848a0e8c19a827b03e2086411c82ca819b0e2c43780cd125e128c06781f702862a642b7839b15260b2a066c38b10de044408a80cb00be0302065c11502220e2c00380d1153201b41c0801281830004055c8c90127024c2fc4035925e00d424e821f005205d2043c001119217f404180b70546204a041c00111920a644224035800222ac46485ad01ee00d447385f8806b22ac4be88f9115625f43e8813d006a021c1c4845710de250c46c403590de22ac00e82430182004c2f888c301ee22f400089871191007600085f11186232404182f50006045405582c913862ad4245849f02aa033c00e810d113e299c3b8806d07520e9401a85fd08220a04373827f11ca069c2b3859d09f500d60008265068605f43c0803506f2026407d8442818307dc179812c817b17f414c8b2c816720c43818040804b0eb40124041808221b204dc77d013501562048055066e138c486403792ae00dc0f240a98552255c01b81d880eb160c03a8197121a0cdc51a40a580d210c4061840b042e0cea04dc251013501461288050814708e40ab83cb0025018603080a2814324e40284061800222a403082a11041018605480611146000445482a3100e26f4069406180c20284052884e80df10d403787e68153000445482991071)) (q (ReplayFast.packedGroup 6 0x4009857d0be217f415082a3104e203401b806b01d617e428080db009203940fd400b820e15f4005890c802715f401f8013002f041c021401382862a1c16482cd05ea07c4009806d01e2044409d40158016045c006c11100d9000601380e9000e15f400085ab028a2b2c0a5856901d6255c48681110226043c02f803d03de08240f582f704da004c05b809f00fa0562005c1070279001e00080070146003402040078002028c003800a801b097c0888107150e253a005c00d0002028c00a8007801206a401189ba800300042be862d01ee186a000c017008201440058001002e00642f880070532095a003c5f10b060a040298609015201a423d83e1066604041d7802b070a037c13f805d1435000600580510032000400381b5024500662fe8041002f0134005c021008e002c01040158bf201bc2fe400d802a17e2005c05100e2029c043801d007201d402a802f002e1cdc39c873d0e021aac38689cd0c9a018400a808509e625340568a130686069c0328093001600bc00e800f05020a5c14a802901560124047804f0636247426b85710ad9002e05380390e1a0214056802f0d56284c0328093010e25340d384f306861c0405f89710d3e003c01a835f0952006c51c800b001a08f412380ab00320aac024808f0076077200cc0190071006e17782410242170c2ba800c802f00bc0078035003a021c053805100c20054042801b05020a5c0668295005202ac21d804900fe005c1d8849714260d4406b80130e22177c332808c802f014414080cd0876012403f801f052a018400a80f706be12a400780170e1613cc4a68343034e023c48e81370276040c3a88b5a802f0e3c37f8949002d007e07b821d005a069200bc0bf05060a0400b801f00161a3c368805905aa02c41ec825d0302060c0db894d0e1a1c7c2e3823d0606077431381bf005b122c07e801280370184042801b092e0d444ec401b814e0184042835f0952011435486b70e161c744a680ad00ca006c1778241005a0484169800c80370e3c1af84a9003e00c431382e915a6012c38386a51472006c02b85c300ce00ca025c01f0da203dc1af84a9017e002c02c811d07b21d4403685c707c203ac1d78247063600cc0bb84da8063007c312804b00c600c402d86db1202002a025ca39124e047a022c38f0dfe248c4a480bf1472002c120800d0e3e1c340568045064615cc26b4045809623d4039400d82360032005c045003e002c00d832313c101d603880870b3e018404240718bf217f4037801480ab0b6c07b813314a6162c0868055145a0a14081801280df0a3c2f880b480cf0bfc09440638da2018a028c07700ce0144023804080cf003c028803500e200e400e80d9010e029c2548067010a167c39687cd0e1615d42b9892307e603e41fb40678042018607b806702f201bc02f810500c1019e2d985b100ea019a018c01b006101d6082801280a30144040858300e901de026802080eb26d42fc85fd0a02049414c8ab31065003600685c680df03dc033817900a9019e2d985b10026042c04180eb0abe2a2a031c01b07b2018c2e4406182060b7c086813080bf1d440a4405581ee04dc07580ef150e01b4093810d044901460078051010226f404b405191aa17f415082a3053220a4407884105b600dc23d8924809b160c06880f7009a03d40758a86808f03ec07b8047022e03ac0868a8714a5013607b8622808f03ec09b4019885200a2007c019001e02ca00cc109003215f43118a87008703ac030803f822a042c1214019801e00640594027804617f200cc019014608d200cc077003217cc013403b8302278a013c03b001e009c020800f003200ec0138477085a100c1938a91040600fc06180b901ce17c4529875103de038c04e817e807f003c00c85f10281009e23b842d15220134013403b801e011c00c804108ee00fc021803a807f00e4043807108ee007401f8431041e100c06185f1063602ec042859f0f8a15c4311823b00a1011e040801908ee011c2188089041e024420180b90186137c27080cb027e05fc1058622808f003c05e40438862011a01dc4770076297a01fc23508ee00ec01f8a52803311dc00c84310086015431683e709a605ac3b2863a80ab01540218019086211dc026804080ab010c00c8431001e000423b8203009a10c423b800f041e04b420180c300da0c9c5298215017224842fd8501002a01e4070404d846a04b40268a8a808700640218041086211dc0238235086211dc10b80a514a61d44028ca8701d6053456180b8808f100c048833709be2a2a00cc019001e02bc216847715220104013ca63004e04e416e80c90135009e529822500ce026a00cc077001e010c0698027001e00bc049802900e211dc01c8a0101aa1aa435686af0d56252435086650d72051c00c8a5f0076010200cc00f005e021c03880a70002037400e804705a20c2c12c801901da0c7c0d8404788ee294c0f0803f0081010e00780f2807f04ec0868a850972045a01dc477150e053c483895b15020182013c47700f603ec5318116804b01840a882430acd0066184830b02ba054a007c019001e17f200cc06f004a009c0ad84770c46294c52f858b0b12031c1368269054e068c00c89a4804f15f40848622804b009c10d802708ee0094216805100760b8417180e68077294c063826d04d2) (q (ReplayFast.packedGroup 2 0x162be8009000a15042ea80eb04f224343d8800c8003001c000801100260102008c0010082002e003857d002e001c2be803f001600443f9894280232a1c16581f1001a188a005c57d007e2a1c38c8014800300640088019000e00042be85fd05420a8c4c38825101600dc08380eb004a002a00cc027000e) (ReplayFast.packedGroup 1 0x6001c00480130082003c00380010012004c00280268013002c020800b02c1))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h58 h59 h61 h63 h64 h117 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z2161,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z310 71),(R Z4111 u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1375,Z2374,Z3437⟩,⟨Z575,(R u32 Z1590 32),Z2647,Z3778⟩,⟨Z845,Z1879,(R u117 Z2783 117),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4039 u45 45),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),Z2250,(R Z3208 u125 125)⟩,⟨⟨(R u65 Z399 65),(R Z4132 u45 45),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1393 32),Z2419,Z3568⟩,⟨(R u6 Z647 6),Z1707,Z2663,Z3829⟩,⟨Z892,(R u70 Z1941 70),Z2813,Z3960⟩⟩,⟨⟨⟨Z161,Z4059,Z161,Z161⟩,(R u32 Z1172 32),Z2270,Z3323⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,Z1457,Z2472,Z3620⟩,⟨(R u7 Z704 7),Z1745,Z2685,Z3900⟩,⟨Z933,(R u71 Z1997 71),(R Z2880 u64 64),Z3980⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4080 u29 29),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1306,(R (R Z2354 u45 45) u62 62),Z3376⟩,⟨Z506,Z1525,Z2583,Z3716⟩,⟨(R u32 Z749 32),Z1803,(R u117 Z2730 117),Z3918⟩,⟨Z1000,Z2048,Z2908,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1089 70),(R (R Z2168 u105 105) u122 122),(R u123 Z3086 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4116,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1379,Z2381,Z3496⟩,⟨(R (R (R Z604 u5 5) u29 29) u45 45),(R (R u32 Z1609 32) u64 64),Z2651,Z3784⟩,⟨Z863,(R u117 Z1892 117),(R u117 Z2787 117),Z3946⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4044,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1139 71),Z2256,Z3301⟩,⟨⟨Z424,(R Z4137 u45 45),Z424,Z424⟩,Z1404,Z2435,Z3574⟩,⟨(R u6 Z653 6),Z1722,Z2667,Z3861⟩,⟨Z902,(R u70 Z1949 70),(R u63 Z2824 63),Z3964⟩⟩,⟨⟨⟨Z187,Z4065,Z187,Z187⟩,Z1190,Z2306,Z3335⟩,⟨⟨Z468,(R Z4165 u62 62),Z468,Z468⟩,(R (R Z1477 u89 89) u125 125),Z2482,Z3645⟩,⟨(R u71 Z720 71),Z1751,Z2689,Z3904⟩,⟨Z949,(R u71 Z2003 71),(R Z2885 u64 64),Z3984⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4084 u29 29),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1318 u89 89) u122 122),Z2359,Z3384⟩,⟨Z527,Z1534,(R (R Z2591 u113 113) u122 122),Z3722⟩,⟨Z772,(R Z1825 u44 44),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R Z3922 u45 45)⟩,⟨Z1032,Z2059,(R u123 (R u121 Z3027 121) 123),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1097 70),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3096⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4121 u62 62),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1384,Z2389,Z3508⟩,⟨Z616,(R u1 Z1644 1),Z2655,Z3791⟩,⟨Z875,(R u6 Z1920 6),Z2792,Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4049 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),Z2262,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z440,Z4143,Z440,Z440⟩,Z1416,(R (R Z2456 u44 44) u64 64),Z3579⟩,⟨(R u70 Z668 70),Z1730,Z2676,Z3880⟩,⟨Z911,Z1958,(R u117 Z2844 117),Z3968⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4069,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1213 u96 96),(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨Z478,Z1481,Z2486,Z3689⟩,⟨(R u71 Z727 71),Z1763,Z2693,Z3908⟩,⟨Z975,Z2022,Z2891,Z3991⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4102,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1344 u25 25) u59 59),Z2363,Z3390⟩,⟨(R Z551 u44 44),(R u63 (R u32 Z1544 32) 63),Z2613,Z3758⟩,⟨(R Z790 u96 96),Z1839,Z2753,Z3926⟩,⟨(R u117 Z1039 117),Z2135,(R u123 (R u121 Z3040 121) 123),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4034 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R (R Z2196 u41 41) u59 59),Z3200⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4126,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1388 32),(R u63 Z2401 63),Z3515⟩,⟨(R Z627 u69 69),(R (R Z1687 u105 105) u113 113),Z2659,Z3823⟩,⟨Z882,(R u6 Z1925 6),Z2797,Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4054 u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),Z2266,Z3318⟩,⟨⟨Z451,Z4149,Z451,Z451⟩,(R Z1423 u96 96),Z2464,Z3616⟩,⟨(R u70 Z676 70),Z1741,Z2680,Z3884⟩,⟨Z925,(R u7 Z1978 7),Z2862,Z3974⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4074,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1292 u25 25) u58 58),Z2329,Z3359⟩,⟨Z493,Z1513,(R (R Z2563 u49 49) u58 58),Z3710⟩,⟨Z735,Z1795,Z2697,(R Z3912 u29 29)⟩,⟨Z988,Z2033,Z2903,Z3995⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4106,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1354,Z2368,Z3427⟩,⟨Z567,(R (R Z1583 u96 96) u127 127),(R Z2619 u59 59),Z3762⟩,⟨(R u65 Z821 65),Z1848,(R (R Z2778 u53 53) u62 62),Z3932⟩,⟨(R u117 Z1048 117),(R (R Z2143 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4021,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1076 6),(R (R Z2164 u105 105) u122 122),(R u123 Z3083 123)⟩,⟨⟨(R u71 Z311 71),Z4113,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1376 32),Z2376,Z3439⟩,⟨Z577,(R u32 Z1592 32),Z2648,Z3780⟩,⟨Z854,Z1883,(R u117 Z2784 117),Z3942⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4040,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),Z2251,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z405 65),(R Z4133 u45 45),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1394 32),Z2421,Z3569⟩,⟨(R u6 Z648 6),Z1710,Z2664,Z3830⟩,⟨Z894,(R u70 Z1944 70),(R u63 Z2814 63),(R Z3961 u45 45)⟩⟩,⟨⟨⟨Z162,Z4060,Z162,Z162⟩,(R u32 Z1174 32),Z2272,Z3327⟩,⟨⟨Z460,(R Z4156 u62 62),Z460,Z460⟩,Z1462,Z2473,Z3632⟩,⟨(R u7 Z706 7),Z1746,Z2686,Z3901⟩,⟨Z937,(R u71 Z1999 71),(R Z2881 u64 64),Z3981⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4081 u29 29) u45 45),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1307,Z2356,Z3378⟩,⟨Z512,Z1526,Z2586,Z3718⟩,⟨(R u32 Z751 32),(R Z1820 u44 44),(R u117 Z2736 117),Z3919⟩,⟨Z1001,Z2049,Z2909,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1091 70),(R Z2169 u122 122),(R u123 Z3087 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4117,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1380 32),Z2382,Z3498⟩,⟨Z609,(R (R u32 Z1610 32) u64 64),Z2652,Z3786⟩,⟨Z868,(R u117 Z1895 117),(R u117 Z2788 117),Z3947⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4045,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1144 71),Z2258,Z3302⟩,⟨⟨Z431,(R (R Z4138 u45 45) u62 62),Z431,Z431⟩,Z1409,Z2437,Z3575⟩,⟨(R u70 Z661 70),Z1724,Z2673,Z3866⟩,⟨Z905,(R u70 Z1950 70),(R u117 Z2833 117),Z3965⟩⟩,⟨⟨⟨Z188,Z4066,Z188,Z188⟩,Z1196,Z2311,Z3337⟩,⟨Z469,(R Z1478 u125 125),Z2483,Z3652⟩,⟨(R u71 Z721 71),Z1754,Z2690,Z3905⟩,⟨Z950,(R u71 Z2004 71),Z2886,Z3985⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4086 u29 29),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1319 u89 89) u122 122),Z2360,Z3385⟩,⟨Z528,(R u32 Z1540 32),(R (R Z2592 u113 113) u122 122),Z3724⟩,⟨Z778,Z1828,(R (R u117 Z2750 117) u125 125),Z3923⟩,⟨(R u117 Z1034 117),Z2060,(R u123 (R u121 Z3028 121) 123),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4030 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4123 u45 45),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1385,(R u63 Z2390 63),Z3509⟩,⟨Z619,(R u65 Z1670 65),Z2656,Z3799⟩,⟨Z876,(R u6 Z1921 6),Z2793,(R Z3951 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4051,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),Z2263,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z443,Z4144,Z443,Z443⟩,Z1417,(R (R Z2458 u44 44) u64 64),Z3613⟩,⟨(R u70 Z670 70),Z1731,Z2677,Z3881⟩,⟨Z913,(R u7 Z1965 7),(R u117 Z2845 117),Z3971⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4070,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1214 u96 96),(R Z2326 u125 125),Z3352⟩,⟨Z481,(R u32 Z1492 32),Z2487,Z3696⟩,⟨(R u71 Z729 71),Z1769,Z2694,Z3909⟩,⟨Z976,Z2023,Z2892,Z3992⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4103,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1345 u25 25) u59 59),Z2365,Z3405⟩,⟨(R Z552 u44 44),Z1571,(R (R Z2615 u49 49) u59 59),Z3759⟩,⟨(R Z791 u96 96),Z1842,Z2765,Z3927⟩,⟨Z1041,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u123 (R u121 Z3041 121) 123),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R u123 Z2202 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4128,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1390,Z2409,Z3563⟩,⟨(R Z628 u69 69),Z1693,Z2660,Z3826⟩,⟨Z884,(R u70 Z1935 70),Z2805,Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4055,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,Z2267,Z3319⟩,⟨⟨Z453,Z4150,Z453,Z453⟩,(R Z1424 u96 96),Z2466,Z3617⟩,⟨(R u70 Z677 70),Z1742,Z2681,Z3885⟩,⟨Z926,(R u71 Z1988 71),Z2869,(R Z3975 u62 62)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4075 u62 62),(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1293 u25 25) u58 58),Z2340,Z3372⟩,⟨Z495,Z1514,(R (R Z2565 u49 49) u58 58),Z3712⟩,⟨Z739,Z1797,Z2698,Z3915⟩,⟨Z994,Z2034,Z2905,Z3996⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4107,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u123 Z1355 123),Z2369,Z3432⟩,⟨Z568,(R (R Z1584 u96 96) u127 127),(R (R Z2620 u49 49) u59 59),Z3763⟩,⟨(R u65 Z824 65),Z1849,(R u117 Z2780 117),Z3933⟩,⟨(R Z1051 u69 69),Z2154,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4022,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1077 6),(R (R Z2166 u105 105) u122 122),(R u123 Z3084 123)⟩,⟨⟨(R u71 Z312 71),(R Z4114 u45 45),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1377,Z2377,Z3441⟩,⟨Z578,(R u32 Z1595 32),Z2649,Z3782⟩,⟨Z856,(R u117 Z1884 117),(R u117 Z2785 117),Z3944⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4041,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),Z2253,(R u63 (R u61 Z3227 61) 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4134 u45 45),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1395,(R Z2433 u127 127),Z3570⟩,⟨(R u6 Z650 6),Z1716,Z2665,Z3831⟩,⟨Z896,(R u70 Z1946 70),(R u63 Z2815 63),(R Z3962 u45 45)⟩⟩,⟨⟨⟨Z163,(R Z4061 u62 62),Z163,Z163⟩,(R u32 Z1178 32),Z2274,Z3328⟩,⟨⟨Z463,Z4162,Z463,Z463⟩,Z1468,Z2475,Z3635⟩,⟨(R u71 Z714 71),Z1748,Z2687,Z3902⟩,⟨Z939,(R u71 Z2000 71),(R Z2883 u64 64),Z3982⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4082 u29 29),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1312,Z2357,Z3380⟩,⟨Z525,(R Z1528 u96 96),(R (R Z2588 u113 113) u122 122),Z3719⟩,⟨(R u32 Z755 32),(R Z1823 u44 44),(R u117 Z2742 117),Z3920⟩,⟨Z1002,Z2051,Z2910,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),Z2170,(R u123 Z3088 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4119,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1381 32),Z2387,Z3501⟩,⟨Z610,(R (R u32 Z1612 32) u64 64),Z2653,Z3787⟩,⟨Z872,(R Z1900 u69 69),Z2790,Z3948⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4046 u62 62),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),Z2260,Z3304⟩,⟨⟨Z433,Z4140,Z433,Z433⟩,Z1410,Z2444,Z3577⟩,⟨(R u70 Z664 70),Z1725,Z2674,Z3868⟩,⟨Z907,(R u70 Z1951 70),(R u117 Z2835 117),Z3966⟩⟩,⟨⟨⟨Z189,Z4067,Z189,Z189⟩,Z1202,Z2317,Z3339⟩,⟨Z472,(R (R Z1479 u89 89) u125 125),Z2484,Z3654⟩,⟨(R u71 Z723 71),Z1757,Z2691,Z3906⟩,⟨Z951,Z2011,Z2889,Z3986⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4087 u29 29),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1320 u89 89) u122 122),Z2361,Z3386⟩,⟨Z538,(R u63 (R u32 Z1541 32) 63),Z2594,Z3749⟩,⟨(R Z786 u96 96),Z1832,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3924⟩,⟨Z1035,Z2061,(R u123 (R u121 Z3029 121) 123),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3198⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4124,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1386 32),(R u63 Z2392 63),Z3510⟩,⟨Z622,(R u65 Z1673 65),Z2657,Z3816⟩,⟨Z878,(R u6 Z1923 6),Z2794,(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),Z2264,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z448,(R Z4145 u62 62),Z448,Z448⟩,Z1421,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨(R u70 Z673 70),Z1733,Z2678,Z3882⟩,⟨Z916,(R u7 Z1976 7),(R Z2857 u127 127),Z3972⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4071,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1269,(R (R Z2327 u105 105) u125 125),Z3353⟩,⟨Z484,(R u32 Z1493 32),Z2541,Z3707⟩,⟨(R u71 Z730 71),Z1774,Z2695,Z3910⟩,⟨Z977,Z2025,Z2896,Z3993⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4104 u45 45),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1346 u25 25) u59 59),Z2366,Z3417⟩,⟨(R Z553 u44 44),Z1572,(R (R Z2616 u49 49) u59 59),Z3760⟩,⟨Z792,Z1846,Z2766,Z3928⟩,⟨(R u117 Z1043 117),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R u123 Z3050 123) u127 127),(R Z4011 u62 62)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4037,Z35,Z35⟩,Z1110,(R u123 Z2215 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4129,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1391,Z2410,Z3564⟩,⟨Z633,Z1701,Z2661,Z3827⟩,⟨Z886,(R u70 Z1938 70),Z2806,Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1163,Z2268,Z3320⟩,⟨⟨Z454,(R Z4151 u62 62),Z454,Z454⟩,(R Z1426 u96 96),Z2467,Z3618⟩,⟨(R u70 Z679 70),Z1743,Z2683,Z3886⟩,⟨Z928,(R u71 Z1993 71),Z2875,(R Z3976 u62 62)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4078 u29 29),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1294 u25 25) u58 58),Z2342,Z3373⟩,⟨Z501,Z1516,(R Z2567 u58 58),Z3713⟩,⟨(R u32 Z745 32),Z1798,Z2699,Z3916⟩,⟨Z998,Z2042,Z2906,(R Z3997 u45 45)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4109,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u123 Z1367 123),Z2371,Z3433⟩,⟨Z570,(R (R Z1585 u96 96) u127 127),(R u123 Z2625 123),Z3775⟩,⟨(R u65 Z830 65),Z1850,(R u117 Z2781 117),Z3934⟩,⟨Z1057,Z2156,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4023 u45 45),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1086 70),(R (R Z2167 u105 105) u122 122),(R u123 Z3085 123)⟩,⟨⟨(R u71 Z313 71),Z4115,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1378,Z2378,Z3495⟩,⟨Z579,(R u32 Z1601 32),Z2650,Z3783⟩,⟨Z860,(R u117 Z1886 117),(R u117 Z2786 117),Z3945⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4042,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1130 7),Z2255,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z421,(R Z4136 u45 45),Z421,Z421⟩,Z1403,(R Z2434 u127 127),Z3572⟩,⟨(R u6 Z651 6),Z1721,Z2666,Z3854⟩,⟨Z898,(R u70 Z1947 70),(R u63 Z2823 63),Z3963⟩⟩,⟨⟨⟨Z164,(R Z4063 u29 29),Z164,Z164⟩,(R u32 Z1181 32),Z2304,Z3331⟩,⟨⟨Z466,(R Z4163 u62 62),Z466,Z466⟩,(R (R Z1476 u89 89) u125 125),Z2481,Z3641⟩,⟨(R u71 Z717 71),Z1749,Z2688,Z3903⟩,⟨Z947,(R u71 Z2002 71),(R Z2884 u64 64),Z3983⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4083 u29 29),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1317 u89 89) u122 122),Z2358,Z3382⟩,⟨Z526,(R Z1533 u96 96),(R (R Z2589 u113 113) u122 122),Z3721⟩,⟨(R u32 Z758 32),(R Z1824 u44 44),(R (R u117 (R Z2747 u113 113) 117) u125 125),(R Z3921 u45 45)⟩,⟨Z1003,Z2054,Z2911,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1095 70),Z2188,Z3095⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4120,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1382 32),(R u63 Z2388 63),Z3505⟩,⟨Z613,(R (R u32 Z1613 32) u64 64),Z2654,Z3789⟩,⟨Z873,(R u6 Z1918 6),Z2791,Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),Z2261,Z3307⟩,⟨⟨Z437,Z4141,Z437,Z437⟩,Z1415,Z2450,Z3578⟩,⟨(R u70 Z667 70),Z1727,Z2675,Z3875⟩,⟨Z909,Z1952,(R u117 Z2836 117),Z3967⟩⟩,⟨⟨⟨Z190,(R Z4068 u45 45),Z190,Z190⟩,(R Z1210 u96 96),(R (R Z2323 u105 105) u125 125),Z3341⟩,⟨Z474,(R (R Z1480 u89 89) u125 125),Z2485,Z3656⟩,⟨(R u71 Z726 71),Z1760,Z2692,Z3907⟩,⟨Z973,Z2019,Z2890,(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z4088 u29 29) u62 62),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1321 u122 122),Z2362,Z3388⟩,⟨(R Z550 u44 44),(R u63 (R u32 Z1543 32) 63),Z2604,Z3756⟩,⟨(R Z789 u96 96),Z1837,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3925⟩,⟨(R u117 Z1037 117),Z2117,(R u123 (R u121 Z3039 121) 123),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R (R Z2195 u44 44) u59 59),Z3199⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4125,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1387 32),(R u63 Z2399 63),Z3512⟩,⟨Z625,(R u65 Z1679 65),Z2658,Z3817⟩,⟨Z880,(R u6 Z1924 6),Z2796,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4053,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),Z2265,Z3317⟩,⟨⟨Z450,Z4147,Z450,Z450⟩,(R Z1422 u96 96),(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R u70 Z674 70),Z1736,Z2679,Z3883⟩,⟨Z919,(R u7 Z1977 7),Z2859,Z3973⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4073,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2328 u105 105) u125 125),Z3357⟩,⟨Z490,Z1512,(R (R Z2562 u49 49) u58 58),Z3708⟩,⟨(R u71 Z732 71),Z1780,Z2696,(R Z3911 u29 29)⟩,⟨Z980,Z2028,Z2897,Z3994⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4105,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1347 u59 59),Z2367,Z3425⟩,⟨Z561,(R (R Z1582 u96 96) u127 127),(R (R Z2618 u49 49) u59 59),Z3761⟩,⟨(R u1 Z795 1),Z1847,(R (R Z2777 u53 53) u62 62),Z3931⟩,⟨(R u117 Z1045 117),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3052,(R Z4012 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4038,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1116 7),(R Z2218 u105 105),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z396 65),(R Z4130 u62 62),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1392 32),Z2412,Z3566⟩,⟨(R u6 Z644 6),Z1705,Z2662,Z3828⟩,⟨Z889,(R u70 Z1940 70),(R u63 Z2811 63),Z3959⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,(R u32 Z1168 32),Z2269,Z3321⟩,⟨⟨Z457,Z4154,Z457,Z457⟩,Z1456,Z2471,Z3619⟩,⟨(R u7 Z695 7),Z1744,Z2684,Z3897⟩,⟨Z929,(R u71 Z1994 71),Z2878,Z3979⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4079 u29 29),(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1295 u58 58),(R (R Z2353 u45 45) u62 62),Z3375⟩,⟨Z503,Z1517,Z2579,Z3715⟩,⟨Z746,Z1799,(R u117 Z2729 117),Z3917⟩,⟨Z999,Z2045,Z2907,(R Z3998 u45 45)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4110,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1369 u89 89),Z2372,Z3434⟩,⟨Z574,(R u32 Z1589 32),(R u123 Z2638 123),Z3776⟩,⟨(R (R Z840 u89 89) u113 113),Z1851,(R u117 Z2782 117),(R Z3935 u62 62)⟩,⟨(R u6 Z1069 6),Z2158,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R Z4018 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
