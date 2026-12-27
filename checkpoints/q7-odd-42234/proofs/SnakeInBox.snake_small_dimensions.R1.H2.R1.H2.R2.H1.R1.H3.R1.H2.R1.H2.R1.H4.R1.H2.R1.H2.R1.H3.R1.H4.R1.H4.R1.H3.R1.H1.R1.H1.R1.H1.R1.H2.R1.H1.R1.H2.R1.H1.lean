import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (lf 1053944579064430763) (lf 128107668906181) (lf 61030211084331)) (node (lf 117110136316053) (lf 1080969475564863656) (lf 62127843434569) (lf 132507192090831)) (node (lf 12684861595) (lf 35738222026805) (lf 423388948615282762) (lf 3350935)) (node (lf 55528357437477) (lf 106115557105825) (lf 1153045214564909216) (lf 3277149))) (node (node (node (lf 13423149193) (lf 125357748158536) (lf 13423149193) (lf 13423149193)) (lf 12685025453) (lf 129207314784459) (lf 1941613)) (node (lf 18143619751945) (lf 270246767524986900) (lf 132506252353737) (lf 141303419363561)) (node (lf 14966595743) (lf 106115557187765) (lf 51133398294557) (lf 3178773)) (node (lf 1026915284316102818) (lf 13624713411) (lf 59930162274341) (lf 1245208))) (node (node (node (lf 1543675923) (lf 128657893703776) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 7315497029) (lf 68726792429613)) (node (lf 7969822190145161560200) (lf 31339638497305) (lf 51132995625029) (lf 6577340466)) (node (lf 10625756950164884652056) (lf 7084401006900703232156) (lf 794719) (lf 3227941)) (node (lf 3837174995301750308872) (lf 117111478853827) (lf 1908935) (lf 116559507521576))) (node (node (lf 46732801122323) (lf 62126769446953) (lf 6375989319) (lf 139104127590605)) (node (lf 120409073868947) (lf 34638710399003) (lf 6308905030) (lf 770110)) (node (lf 2617548835) (lf 105015844126878) (lf 53332690051153) (lf 3178821)) (node (lf 8560118009301034107016) (lf 5302198343) (lf 62129453998121) (lf 131953475846196)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 8560262138234951729288) (lf 495455339820105802)) (node (lf 954862087519248530) (lf 3959840803) (lf 62128917192781) (lf 16040943823)) (node (lf 846764701413228692) (lf 68723570860085) (lf 122610245001371) (lf 3178765)) (node (lf 10773348923201055662114) (lf 7121298999747529801888) (lf 7181475939) (lf 3228003))) (node (node (node (lf 1417373) (lf 119860995244116) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 129207314768067) (lf 62129722712109)) (node (lf 119307280507029) (lf 103916265447589) (lf 1080987069898670280) (lf 141303419347121)) (node (lf 12819095703) (lf 103916399665325) (lf 68725987057749) (lf 3227927)) (node (lf 96218610196643) (lf 46734143692867) (lf 486444291670442020) (lf 116558433779736))) (node (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 15906480331) (lf 132507057873101)) (node (lf 50031738707987) (lf 4362543145) (lf 50583239802948) (lf 8389492796)) (node (lf 106113677910169) (lf 1564735) (lf 6376087583) (lf 3309863)) (node (lf 101716705222823) (lf 125908377182403) (lf 16040648871) (lf 128654135607336))) (node (node (lf 46732801187861) (lf 106114751783085) (lf 14027448523) (lf 8855504637150434525356)) (node (lf 1286173) (lf 279256166205571098) (lf 123709622493385) (lf 141304224555201)) (node (lf 2886000675) (lf 292768064666533936) (lf 53332622835744) (lf 3342661)) (node (lf 10994736874783114616866) (lf 13893165251) (lf 15638241449) (lf 1638472)))) (node (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 50033081278531) (lf 131407546245323)) (node (lf 1252017190694215698) (lf 33538661834789) (lf 114912858317001) (lf 62129856946257)) (node (lf 6375612447) (lf 35738221977629) (lf 14698496154) (lf 3293453)) (node (lf 99517413499043) (lf 9445602264933327044768) (lf 7181459491) (lf 3162479))) (node (node (node (lf 385055) (lf 131955623329876) (lf 385055) (lf 385055)) (lf 4228259887) (lf 1053962173398212802) (lf 68726792478797)) (node (lf 119307280490633) (lf 103366442524820) (lf 5704933443) (lf 9445818464107210014896)) (node (lf 1318945) (lf 139100906021021) (lf 68725718556749) (lf 3244315)) (node (lf 95668787273890) (lf 55531042021443) (lf 128108474179749) (lf 128653061865496))) (node (node (node (lf 3025491222364862709779) (lf 138554572243056) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040583343) (lf 1062963875027697860) (lf 130307900350637)) (node (lf 102815008792731) (lf 106115288703129) (lf 119311307415701) (lf 140754468831420)) (node (lf 123705863938201) (lf 4228341807) (lf 778271) (lf 3309867)) (node (lf 101716168319113) (lf 125908377247941) (lf 7584161893) (lf 102266661453876))) (node (node (lf 86321931657363) (lf 132504104607919) (lf 13893198023) (lf 1957999)) (node (lf 2214830101) (lf 103916399583387) (lf 123159866671304) (lf 141304157438144)) (node (lf 11476967587) (lf 106115691421857) (lf 123710025179297) (lf 3162443)) (node (lf 129204227498147) (lf 468418346611163204) (lf 132506789388489) (lf 1867876)))) (node (node (node (node (lf 145140367032329) (lf 138551351017536) (lf 145140367032329) (lf 145140367032329)) (lf 11611234469) (lf 120410416455883) (lf 130857723322570)) (node (lf 10604437650) (lf 33538930286613) (lf 132506252353743) (lf 508967238012370992)) (node (lf 4228112407) (lf 68723570810925) (lf 68725987057755) (lf 3244303)) (node (lf 125905692598437) (lf 6644342851) (lf 59930162520133) (lf 3252619))) (node (node (node (lf 1695903) (lf 128657491050586) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 5436448837) (lf 62129722662957)) (node (lf 7969714099905612644488) (lf 1515577) (lf 679955) (lf 9445818463007429755056)) (node (lf 53328528777241) (lf 139101174472877) (lf 105181121531399715324264476) (lf 3244321)) (node (lf 2066251531580122365960) (lf 55531042086981) (lf 1062977070777794724) (lf 1376296))) (node (node (lf 84672462880915) (lf 62125695688745) (lf 6376005711) (lf 132507057823949)) (node (lf 120409073885339) (lf 105565532881048) (lf 118761551593620) (lf 140754468831420)) (node (lf 1008894837821505688) (lf 106115691405471) (lf 123160269373598) (lf 3277117)) (node (lf 8560118009301034123428) (lf 1026937276964839618) (lf 7047258153) (lf 119858847760436))) (node (node (lf 117108525670547) (lf 132504104607913) (lf 16040714439) (lf 7449960527)) (node (lf 6241361941) (lf 855787295844155546) (lf 1794139) (lf 3195139)) (node (lf 29139809902627) (lf 141300197744825) (lf 123709622460577) (lf 3211601)) (node (lf 129205167055019) (lf 119310502125765) (lf 1080992018976014504) (lf 105565599039546))))) (node (node (node (node (node (lf 548883) (lf 125356808634426) (lf 548883) (lf 548883)) (lf 1053944578930204834) (lf 128107668971721) (lf 59930565173323)) (node (lf 117110136348821) (lf 3959857203) (lf 62128917192783) (lf 132507192090799)) (node (lf 10805813397) (lf 68723839311931) (lf 423388948615282714) (lf 3178761)) (node (lf 55528894308389) (lf 141300197728433) (lf 1153045214564843680) (lf 3342685))) (node (node (node (lf 368669) (lf 128656283091016) (lf 368669) (lf 368669)) (lf 15906250925) (lf 120410416439491) (lf 62129722712165)) (node (lf 252215324504653832) (lf 252230719546621972) (lf 1008921229322191048) (lf 141303419347177)) (node (lf 10671579287) (lf 106115557187757) (lf 68725718605901) (lf 3227925)) (node (lf 1026919682631049378) (lf 13624729795) (lf 486445941139456068) (lf 102264782405656))) (node (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 7315628109) (lf 110016382146554406048989228)) (node (lf 1269787) (lf 3825639465) (lf 51132995624981) (lf 2072701)) (node (lf 10625756967207516225564) (lf 9298023808194401632412) (lf 6510338127) (lf 3309861)) (node (lf 97318121824421) (lf 125907571876035) (lf 1908903) (lf 119858042454056))) (node (node (lf 29139004497941) (lf 11215908654132681343016) (lf 7449731143) (lf 139104127590573)) (node (lf 837756402579759250) (lf 34638576115739) (lf 6308904982) (lf 7382745150)) (node (lf 2885984291) (lf 1581121) (lf 53332690051105) (lf 3195205)) (node (lf 1400875) (lf 1468216364308684866) (lf 7047028777) (lf 138550545711156)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 8560262142083443769480) (lf 495455339820105770)) (node (lf 1237015) (lf 3959840787) (lf 62128917192777) (lf 16040943791)) (node (lf 1302559) (lf 68723570860077) (lf 14899962058) (lf 3195149)) (node (lf 95119098552483) (lf 9445602264933595545776) (lf 6778806339) (lf 3309923))) (node (node (node (lf 1679517) (lf 123159530176596) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 981897982156300482) (lf 68726792478821)) (node (lf 119309428007063) (lf 101716973625493) (lf 1080987069898653896) (lf 132507057660081)) (node (lf 14966579351) (lf 103916399665309) (lf 53332555767837) (lf 3277079)) (node (lf 11342766243) (lf 55530236715075) (lf 486445941139210276) (lf 119856968712216))) (node (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 14027432133) (lf 132507057873069)) (node (lf 10404224882845128286226) (lf 4362543129) (lf 50583239802900) (lf 8389361724)) (node (lf 123705863954585) (lf 4362592315) (lf 6376087631) (lf 3162411)) (node (lf 97318121824393) (lf 117111747322053) (lf 1630375) (lf 131952670539816))) (node (node (lf 10182836931263069331474) (lf 132503030849709) (lf 14027448519) (lf 9298240007368015970476)) (node (lf 2214830107) (lf 270248416591036442) (lf 123709622493337) (lf 141303419248833)) (node (lf 6644097059) (lf 292768064666533920) (lf 53332488618016) (lf 3162439)) (node (lf 102816082665643) (lf 113263121064130) (lf 16175145161) (lf 1736788)))) (node (node (node (node (lf 40134926082057) (lf 125357211287616) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 58829979607107) (lf 131407546245291)) (node (lf 87421443301523) (lf 33538661834773) (lf 132505178595533) (lf 62129856946225)) (node (lf 2080595991) (lf 68723839311925) (lf 122060489179290) (lf 3326221)) (node (lf 125905692565667) (lf 9445602263833815416992) (lf 13060772240729089523746) (lf 3285391))) (node (node (node (lf 647199) (lf 138552693194836) (lf 647199) (lf 647199)) (lf 7449485359) (lf 1679437) (lf 68726792478765)) (node (lf 119309428007061) (lf 101167217803412) (lf 5704933395) (lf 8892402629997261095088)) (node (lf 53328528793625) (lf 106115557138605) (lf 68725718556701) (lf 3277083)) (node (lf 1384489) (lf 46734412161093) (lf 130307497435301) (lf 131951596797976))) (node (node (lf 10134659219) (lf 8781505959783715651750) (lf 1695823) (lf 139104127639757)) (node (lf 120407194837147) (lf 101716973658265) (lf 14497259716) (lf 17181941948)) (node (lf 123708011454621) (lf 4228341791) (lf 123710025195727) (lf 3178801)) (node (lf 128105521160357) (lf 954875284611965122) (lf 62129454227529) (lf 105565196386356))) (node (node (lf 99516071190675) (lf 106114751766697) (lf 14966972619) (lf 7584211051)) (node (lf 4093911069) (lf 105015911211163) (lf 123159866671256) (lf 141303352131776)) (node (lf 11476983971) (lf 141300197744829) (lf 141302345490641) (lf 3195211)) (node (lf 129205167038635) (lf 468418346611163144) (lf 132506789388457) (lf 1917034)))) (node (node (node (node (lf 110512261243017) (lf 116561655005256) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 129206509478091) (lf 130857723322538)) (node (lf 1253401) (lf 31339638464533) (lf 123709085556937) (lf 508966138500743216)) (node (lf 6375858207) (lf 68723570810909) (lf 53332555816989) (lf 3260687)) (node (lf 125906229469349) (lf 5033746499) (lf 59930162520101) (lf 3187075))) (node (node (node (lf 1695919) (lf 131956025983066) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 6241787981) (lf 68727060930637)) (node (lf 7969822190145161576596) (lf 35737953542185) (lf 6107586627) (lf 811091)) (node (lf 53330676293661) (lf 139101174472861) (lf 1826911) (lf 3277089)) (node (lf 3837174995301750325284) (lf 11953868503918762827842) (lf 127558718357668) (lf 102265856147496))) (node (node (lf 1220629) (lf 62126769446959) (lf 7449747535) (lf 132507057823917)) (node (lf 102815008776339) (lf 101716906541208) (lf 14295793812) (lf 7449862207)) (node (lf 1008911880453079196) (lf 105565935583406) (lf 123160269275294) (lf 3162431)) (node (lf 8560081976655523119240) (lf 1026937276964864197) (lf 57731139051561) (lf 123157382692916))) (node (node (lf 117110136283283) (lf 864788446912544936) (lf 16040845519) (lf 7449960495)) (node (lf 6241624093) (lf 103366643761306) (lf 52233044189259) (lf 3219847)) (node (lf 55528088969251) (lf 141300197744817) (lf 141302345441441) (lf 3342673)) (node (lf 129205167022243) (lf 110514274869385) (lf 1925227) (lf 109963645616186))))) (node (node (node (node (node (lf 548899) (lf 128655343566906) (lf 548899) (lf 548899)) (lf 1053944579064422562) (lf 8560262142083443769540) (lf 59930565173291)) (node (lf 810733705035423890) (lf 3557187619) (lf 53331750395977) (lf 16175194319)) (node (lf 12684894365) (lf 33539064504365) (lf 414381199000682522) (lf 3211529)) (node (lf 55528894341157) (lf 141300197728417) (lf 9445746397715736690848) (lf 3318163))) (node (node (node (lf 630829) (lf 131954818023496) (lf 630829) (lf 630829)) (lf 12684992677) (lf 129206509461699) (lf 68727060930667)) (node (lf 252219172996694024) (lf 270245118056103956) (lf 1080978823360118984) (lf 132507057856689)) (node (lf 12819095707) (lf 106115557187741) (lf 68725718605853) (lf 3277077)) (node (lf 1026919682631073957) (lf 111063963566275) (lf 486445941139456036) (lf 105563317338136))) (node (node (node (lf 3422724115) (lf 138553498501216) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 14027432139) (lf 132507057873125)) (node (lf 50031738724379) (lf 3825639449) (lf 46734814781461) (lf 68726792364093)) (node (lf 106113677910173) (lf 9298010295745849426076) (lf 6510338079) (lf 3211559)) (node (lf 101716168335525) (lf 117111747289283) (lf 1958087) (lf 123156577386536))) (node (node (lf 46731190542357) (lf 11216124835161333678124) (lf 7449862223) (lf 9298240007368016167116)) (node (lf 981871590655615122) (lf 279256166205636650) (lf 5503500310) (lf 141304224686305)) (node (lf 3422855203) (lf 35738356260897) (lf 53332622934096) (lf 3227973)) (node (lf 58827831894059) (lf 13490512067) (lf 16175145189) (lf 1523770)))) (node (node (node (node (lf 1597603) (lf 116561118134336) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 8560262142083443753096) (lf 495455339819909162)) (node (lf 1677910035) (lf 1482805) (lf 12396644407632502292552) (lf 1080995317913600174)) (node (lf 2214846487) (lf 68723570860061) (lf 122060489179290) (lf 3244301)) (node (lf 99517145063587) (lf 9445602264933595545760) (lf 6778806307) (lf 3309933))) (node (node (node (lf 1679533) (lf 125358553464916) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 1053955576194228418) (lf 59930565189709)) (node (lf 101715631349909) (lf 103915996881045) (lf 696403) (lf 141303419314353)) (node (lf 14966841503) (lf 139100906021045) (lf 68725987057741) (lf 3162395)) (node (lf 11745435815) (lf 46734412128323) (lf 130307766132933) (lf 123155503644696))) (node (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 15906513101) (lf 139104127639781)) (node (lf 10404368998033204142098) (lf 3825541145) (lf 46734747664404) (lf 141304224653501)) (node (lf 123708011454623) (lf 4362592303) (lf 6376087583) (lf 3195179)) (node (lf 101716705222821) (lf 125907840344261) (lf 130857454583974) (lf 138549740404776))) (node (node (lf 10182981046451145187346) (lf 106114751783081) (lf 14966989007) (lf 9298226494919463764140)) (node (lf 1946378261) (lf 279255615845777434) (lf 119311307448473) (lf 141304157569248)) (node (lf 6644129827) (lf 292768064398032928) (lf 123710025179345) (lf 3227975)) (node (lf 129204361732267) (lf 1646665) (lf 16175145129) (lf 1785946)))) (node (node (node (node (lf 145138219417609) (lf 128655746220096) (lf 145138219417609) (lf 145138219417609)) (lf 7315365933) (lf 12175256455500821782594) (lf 130307900137643)) (node (lf 10201784466) (lf 29140480991253) (lf 123709085573321) (lf 508967238281003088)) (node (lf 4228112411) (lf 68723839311917) (lf 53332555817045) (lf 3162383)) (node (lf 125906229436579) (lf 4765294659) (lf 1876069) (lf 3309935))) (node (node (node (lf 148439304618014) (lf 123159932829786) (lf 148439304618014) (lf 148439304618014)) (lf 4228243499) (lf 5167996997) (lf 68727060930661)) (node (lf 119309428072601) (lf 103366241058964) (lf 745555) (lf 9445818464107209818288)) (node (lf 53330676293663) (lf 106115557138589) (lf 105180088500219139439820828) (lf 3178785)) (node (lf 26940786647049) (lf 55530505183301) (lf 129757943210180) (lf 138548666662936))) (node (node (lf 10403094675) (lf 1450033) (lf 5436465227) (lf 139104127639725)) (node (lf 102814874558611) (lf 106115288604825) (lf 118761551593620) (lf 140754468831420)) (node (lf 123708011454617) (lf 11732417495893935505438) (lf 123710025195679) (lf 3211569)) (node (lf 128104984289417) (lf 1026932878649893058) (lf 62129454227497) (lf 109963242962996))) (node (node (lf 117108257235091) (lf 132503030833321) (lf 16040714443) (lf 7584211023)) (node (lf 6241394717) (lf 104466222637226) (lf 119311240331416) (lf 3162371)) (node (lf 93469629776035) (lf 106115691389105) (lf 141302345490593) (lf 3342667)) (node (lf 102816082649251) (lf 468418346611146760) (lf 128108474212521) (lf 1966192)))) (node (node (node (node (lf 11275534473) (lf 119860189937736) (lf 11275534473) (lf 11275534473)) (lf 15906218155) (lf 120410282221763) (lf 129758144315562)) (node (lf 18143619768341) (lf 33538661720085) (lf 132505178579145) (lf 141303419363565)) (node (lf 10805829787) (lf 95507501207548606221221916) (lf 51133398294605) (lf 3293455)) (node (lf 125906229502117) (lf 6644359235) (lf 55531981545509) (lf 3219847))) (node (node (node (lf 13825851550) (lf 138553095848026) (lf 13825851550) (lf 13825851550)) (lf 7449600047) (lf 7315529805) (lf 68727060930605)) (node (lf 7969822186296669536392) (lf 35737953542169) (lf 6107586579) (lf 811059)) (node (lf 53330676293657) (lf 139100905971885) (lf 6510338139) (lf 3178789)) (node (lf 3837174991453258285064) (lf 11953940561512800755778) (lf 129757741613220) (lf 105564391079976))) (node (node (lf 29138736029715) (lf 62125695672361) (lf 6375989323) (lf 139104396091597)) (node (lf 120407194820755) (lf 105565532782744) (lf 118761551593620) (lf 901214)) (node (lf 1008911880453079192) (lf 105565935583390) (lf 122610177917086) (lf 3277119)) (node (lf 8560118005452542083208) (lf 1630279) (lf 7584161865) (lf 125356405981236))) (node (node (lf 99516339658901) (lf 1080961229026328744) (lf 8781650092566125297862) (lf 13503521126143666798638)) (node (lf 10805813403) (lf 104466155389082) (lf 52233044189211) (lf 3227907)) (node (lf 55528894275619) (lf 141300197744801) (lf 1153045214564909264) (lf 3178845)) (node (lf 837765199746654370) (lf 119311039013061) (lf 61030211084387) (lf 116560715481146))))) (node (node (node (node (node (lf 141841429446674) (lf 131953878499386) (lf 141841429446674) (lf 141841429446674)) (lf 1417261) (lf 8560226109437932765320) (lf 61030076801099)) (node (lf 954848893111279762) (lf 3557187603) (lf 62127843418185) (lf 16175194287)) (node (lf 12684861589) (lf 33539064504349) (lf 423388398255423514) (lf 3227913)) (node (lf 10773132750418941878306) (lf 141300197695649) (lf 1153045214162190496) (lf 3195235))) (node (node (node (lf 147339658756124) (lf 138551887888456) (lf 147339658756124) (lf 147339658756124)) (lf 15906218149) (lf 129207314800843) (lf 62129722712141)) (node (lf 252219172996677640) (lf 270246767524872212) (lf 1080987069898670284) (lf 141303419347153)) (node (lf 14966579355) (lf 139101174472891) (lf 53332555767885) (lf 3162391)) (node (lf 161631296610338) (lf 1613893) (lf 468429893160960036) (lf 109961363914776))) (node (node (node (lf 5570207763) (lf 128658162139236) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 13758980293) (lf 139104396091627)) (node (lf 50031738740763) (lf 35737953443865) (lf 51132995510293) (lf 8389492828)) (node (lf 123705863954589) (lf 9298023808193998979228) (lf 778331) (lf 3227943)) (node (lf 92919941079177) (lf 125907840311491) (lf 1958055) (lf 125355600674856))) (node (node (lf 46732801155093) (lf 11216124835161333661736) (lf 4058707078566841499718) (lf 9298240007368016167084)) (node (lf 981886983952621714) (lf 279256166205636634) (lf 6308806678) (lf 141304224686273)) (node (lf 6644080675) (lf 35738356162593) (lf 53332622934048) (lf 3260741)) (node (lf 10994520702001000833058) (lf 13893181639) (lf 15638241481) (lf 1572928)))) (node (node (node (node (lf 13020446866) (lf 119859653066816) (lf 13020446866) (lf 13020446866)) (lf 7315267629) (lf 1663051) (lf 486447590205374506)) (node (lf 2080579607) (lf 33538930286643) (lf 12396716465226540220488) (lf 1974385)) (node (lf 4228128799) (lf 35738221977645) (lf 14899962010) (lf 3260685)) (node (lf 125905424130211) (lf 9445602264933595480224) (lf 7181459523) (lf 3342701))) (node (node (node (lf 13691617436) (lf 128657088397396) (lf 13691617436) (lf 13691617436)) (lf 3288719399) (lf 1053962173398221003) (lf 59930565189677)) (node (lf 119307817394325) (lf 103366442524836) (lf 6107603027) (lf 9445818464107210014928)) (node (lf 8191210140627843104918) (lf 139100906021037) (lf 68725987057693) (lf 3195163)) (node (lf 11745419427) (lf 55530505150531) (lf 130307766132901) (lf 125354526933016))) (node (node (node (lf 5570256915) (lf 138554169589866) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 15906480325) (lf 130307900350669)) (node (lf 87421711769747) (lf 106115288703145) (lf 50583239688212) (lf 17181941996)) (node (lf 106113677893785) (lf 4362592287) (lf 778319) (lf 3244331)) (node (lf 97318121808009) (lf 125908377215173) (lf 1908841) (lf 1474612))) (node (node (lf 10182981059645553156114) (lf 132503030849705) (lf 16040730831) (lf 9298240007367613317292)) (node (lf 6241361947) (lf 105016045559963) (lf 123709622395033) (lf 141304157569216)) (node (lf 11208532131) (lf 292766964886405152) (lf 141302345490649) (lf 3342663)) (node (lf 102815948431523) (lf 44535120437257) (lf 15638012073) (lf 1835104)))) (node (node (node (node (lf 145140366901257) (lf 131954281152576) (lf 145140366901257) (lf 145140366901257)) (lf 11879686315) (lf 12175328513094859710530) (lf 131407411765419)) (node (lf 10604445847) (lf 33538930286629) (lf 132505178595529) (lf 508967238281003056)) (node (lf 6375596059) (lf 68723839311901) (lf 53332555817037) (lf 3211535)) (node (lf 99517413531813) (lf 5033730115) (lf 57731139264549) (lf 3342703))) (node (node (node (lf 1433759) (lf 125358956118106) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 6241755211) (lf 62129722662989)) (node (lf 6789122479188201341064) (lf 846777897163456660) (lf 680003) (lf 9445818464106941382832)) (node (lf 35736342732825) (lf 139101174472885) (lf 105181121531399715726917660) (lf 3211553)) (node (lf 57727649128485) (lf 55531042054213) (lf 129757943210148) (lf 98967321215016))) (node (node (lf 10403111059) (lf 35737416622121) (lf 5436465223) (lf 139104396091621)) (node (lf 120407060603027) (lf 105565532881064) (lf 14497259668) (lf 16980476092)) (node (lf 864779649745649816) (lf 106115691405487) (lf 123160269373646) (lf 3309873)) (node (lf 6789194545579406164104) (lf 1026937276696404162) (lf 7047258185) (lf 116560312827956))) (node (node (lf 99516339626131) (lf 132504104607917) (lf 14966972615) (lf 7584210991)) (node (lf 4093878293) (lf 104466222637210) (lf 123159866572952) (lf 3187075)) (node (lf 1351717) (lf 106115691389089) (lf 141302345441489) (lf 3178833)) (node (lf 129204361715875) (lf 114912455614661) (lf 132506789159081) (lf 2064508)))) (node (node (node (node (lf 13423018121) (lf 123158724870216) (lf 13423018121) (lf 13423018121)) (lf 11879686309) (lf 129206375243971) (lf 130857655943338)) (node (lf 18143619768329) (lf 270246767524986916) (lf 132506252353741) (lf 132507192107217)) (node (lf 12819112095) (lf 95509714830349899919622172) (lf 68725718605909) (lf 3326223)) (node (lf 810742502202319010) (lf 13356277955) (lf 59930430971973) (lf 92369177608216))) (node (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 6241755205) (lf 68726792429645)) (node (lf 7969822190145161576584) (lf 4362543157) (lf 1744981) (lf 679987)) (node (lf 10625612834976808796184) (lf 139100905971869) (lf 6510338139) (lf 3195173)) (node (lf 3837174995301750325256) (lf 112713432342723) (lf 1958121) (lf 109962437656616))) (node (node (lf 46730922074131) (lf 62126769446957) (lf 7449731147) (lf 139104396091565)) (node (lf 120409073901723) (lf 1531963) (lf 6375923735) (lf 901182)) (node (lf 1335331) (lf 105565935485086) (lf 1843297) (lf 3350935)) (node (lf 8560118009301034123400) (lf 4899528771) (lf 7584161833) (lf 128654940913716))) (node (node (lf 117108525703317) (lf 1080969475564880044) (lf 1712209) (lf 16175194347)) (node (lf 10537361557) (lf 1548349) (lf 51133398278171) (lf 3260675)) (node (lf 29140078370853) (lf 141300197728441) (lf 1013431976446263456) (lf 3195229)) (node (lf 1053937981860438178) (lf 128107132035269) (lf 61030211084363) (lf 119859250413626))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x164e3c385928e371e242c947138f16164a01ac71d00691c3e38d8034804f1c4c013470d8e1a009a37fc70f004d001e37f80068dfb1bf400349e1843227824dfc2cf137d26662238998944706340cb81fe9443006c05f4a1f8ce61b7a50ec34911a1286e2c1857d02aa13d250cc14f0725285e23d846d0d6d11be358846f0d71285621386890c31284e00d80c093fb066401740d581aa003a38bc1990b6d1c2e5008679006a1c5c3ce870b13fa18cc31880269423193c30c84470b69283e32686d6941b049c17b4a0b893e160a504c6490c9600ba503c0f90d951c5638a8034940b106c30c4a03843a07fa500c52f13ff0c6c36549fd8d921b1c18d83190a5a009a4fdc5450dc127e6031831b054127de18d86cb13eb03e415049f382e20bd24f8c0db05ed1c4601387850e2127be2a384b509c1036e06d800e93db189436448298a3220a24f5c6b1089a1ada37cc6f9000d1bee13180270df61d523b2c7990ec927a602d82a08ec71e743b149e78c4620ba4f1c6710db6278a4f2c05501fe02224f1c4e707ba17324f0c1710345277e00d80b693bb0f941d249db8caa1b5a4ecc17305e9275e28c86c693ab0f342dc49d3893615fa4e8c1fb05e9273e0bb829e939b0f0c2da49cb823a03f40ac49c983c6224a4e3c2ff0d91271631a86c8938712d441449c18dd6128435b49bf833623ba472c3cd0b69199e17e82f5020221e232dc65b11c91996332802d0ccd1dae3cd876a937b16942d5858b077526ee2ea895293731b7c4dbc34b0fcd26d601580290cd126ce36989b18a1e142c114835d8202221c017435b86ba00dc1ad49af8a5e1b2c0798566935b154437049ab8f8a210c400826106960da223cc3eb08d611e435949a9849607fa4d3c45709c12696015802d0681268e4028303102926861db881c933f063c2db499d84420d024cdc2830fc91c563cd871493330e842164997820e236a3c8c79b0f211cae01a80910e361e4c395499585060a7a4c9c62b0d8d2646130869a89bf137c1f9498f86920e3a4c6c2d50711262e1c483490dbd262633886de930f12d429e84e0930b14fc4af49838a8e25321f8c48b07e126062f388e092ff17c4470497d8a7e1b724bdc19b0bd216ea4bcc34b0dbd25de2c485a492eb17a42da47198e3200d24b9c5e50b6925c625a853d09c525be18486ca92db18d4363496b810203024b4c6210d8d1b4631086d092cf01ec15a436586ca159a4b2c2d701020b724b1c6710db922a6454803492c3019c151495f891615924aec183053d256e1a486e092b30c041734957827a159a4aac4ad09c5254e130869692a319c4359494f895a13224a6c6730db9252e2c486230b4925261db84cc928f175c4504945895a132a4a1c1330ad11c2601384150ee21c224a0c4ad0d8124fe2a086dc927b122c34d493b81020ad249cc3b50b4524de25b86f4926b14a436349338dca1b62498c4b1096621ba497c5890c5a0ee42d1492d8c561b22495c5890c4617442d146f98f3a1be2494c13b10eb21d401a492789161a52492c0630541230603388c092470afc1418301053d24863848026923f1894363491d895a245e03384ca8def175c48b46f58dee1bd248dc3130d95246603382a0922f0edc2d14915806a19f438e87850f291dc63cd877092270e8422383d8920f1b9c48348df893e237a459c33b11652446226844b0b692436486890f8cc21b3a486c8bb0d9d242e0a9858092131a1c35b49058d9e19843318904920f1b3c32f865d120b00bc19d86d29207004c053490185aa055405f48ff89de161247ec337056123ee138836091f314ec37048918d0e224247bc5ed0d6513761e784dc91eb00d41aa871b0f261d72479c19b0be616da478c19b0be619142db445b88b2116a45bc2cf116d23be19082ae8e3f0b3c13c83888e0300d4380871e91db0c2417348eb891615a2474c6bf0999239e19686d691cb196401748e38a861b8a470c3cf0b69237e32c86b891b7197446d424d849a00f246ec5430ad2116e22d86dc91b7197c01748d98796134a396c79b0e59235e096835e91ab1b8423286de91a700d406687170e5f1e7439748d18a821b82467c3370da5233627084630db9232e33a86dc919309e41c848c7865a0bda462c3d109b6230e15685bc918312b426648bf86061b2a45ec3c509a522ee331802e917314fc37048b784f20e4a45ac2cf055d22ce19c802e91630f3c26948af83360aba456c5190d951d1e3cc87469157193436848a98e321db63cc876c914f195c452c6e50d9d228e1418309053d22861db85a6913f0f44268889d856a226e19a8333005d1d863b8879b0ec122662dd85b7089e196c01748978b7616dc22783d2912b07ec30f48938b12188c30548918d0a00f2447c67f0c3d22362c4862b0c11222e0f5803c9113112410e802e910f1124367485d90ba001a442c05b0995220e02d82a291030384287487f8762168a43ec6710c3121b6003818510d921ee198865490f3186c30f822910ef112401748758e2e21ce01386fb8df61c2a438c6f700c21bd637a800690df001c436c0270dea1e6c384486b8ba21692434c21d05e9195632a8653005d219e19082f690cb18d4431c3130d9121861db881e90bf108c1d2485d806a1be43ce871690b71c5c01a48598742186242bc2bf0fcd21563f382c90f71214e3f382bf0f9d) (q (ReplayFast.packedGroup 6 0x1c37e87330e32033455c44c5850624143e38a9d0546297435d84c50b5218843674a9d920a1f1c54f817d153a2ada55cc23705d92ade54d86dd0dbe15142a1835115631c5438c885b12422a1c1d68ab50df92aae555854115612ad6259806109950eb625883ad09912ace1d385bc95630a0c370835306a20d2c54d811314b22abc09f806715460a82557c7350e6e1c545438aad88b61592555c28309f21ef41a583010dbe1b842a2854315360a8417382e500c2234a554c3b70b552a9e4248673108d2a9640a8673102d2a8e17f86d2954307c430d4a9d920e1f2c3398a9c953f0c14141818504121f1c172890506961ef254eca650f912a6e1418307153301a415049b3809226cc3fb41bf802606fa54bc72f0e9a07a4175804301992a563228a6e952719442de4a8d80260fd2537c5e50b6d26ce4d987c1151a14ec4d849b394de0b0c3678a4d0a7626ca526ca6f0da60bfc16f86e106962934548890514ca241c423894d10912a460c18994949b1b4c36782290c420d044d88101020e144426d8473074e2664326864710262934547c1830b5528a619d88b3110e113c2888a2909b529be4d8853b0dc20d2c3de8a65120e29bc3e448d3846e234a4d8c6d313621b3a546ca8d105a2414064880c951b060c3c5880d120e20c42ea894b14ca20ba545c473133128a602a8a28951319ec36f4a878a56149c4394a858586044e141811295070a8c35d84c50b4d24c60bc817f12612a0628a84af122d29fe25884b30de929e606487d2897b12f437e4a77891619cc34a4a758bc62082539c58f09761b0228bc51714c712142b241b7924606dc1b447d98b7616d4113819e85c32444251416184c20da2089c30502fe0a7a075c1c1037e05840d3404994a2044c02480eb106620f442287e3095a145426585030dc2019c0638a6281d7294407586070fda1fbc36e86710fd6145451686570d5e11fc2b240eb81d61f6c3ec82e10c0e1f7a075ca7301d6181c42085e5129a210a539c607107217944a6883a81d712d4370835306a20d2c30385e501d61c6e417894d106103ae28a891701d5181e32686ce85c7145426540c986961b82024c4bf0226165452880c9107a21143f187cd096a0a0c02486c0819303243ed87d914e629943ef89070fc219cc4be42e192fa19cc2f287e081931ee452882e30b2a1fb4370834b06a20d4c36e86bb097e01244088a651082163c2c886070cf2141c38c80c90df90126370834b06a20d4c36e86bb09c2138c1ce846305c21c640bc80490e350b8e14186c1051712d43f6411394a20b7c089828b10961f74171883694d3096434c42e3896a0a0c41f87c7097e1b0427084e30dc21b74231839d02320d441a5871910260b845328179108e012637e860700910a2e16f8113097e2944145883d108a1f8c3e684b514ed0a2e5288a690fb61f6425a8a7512fa1b04144828b09c2138c370846302320d4417187190a0e0e6c37e4a6994a20a0c5348a790f86060c3c582c30bb2203c53288390b4a0a7c37086dd0cf218b43178a7d860e29ee1a9835110e929e61418a71896a1b02534ca6914a2162453887c3107229943c5880e94e3162453c87c914ca29c43de4a7783061e2c53b4a798f16060c35d84bf14ef1b8427082e109c529a614187c5106a1e2c25a8a6894eb16243ef8a6514e71f4c538c34b11a129be4a687ca94db1c8c38642e182320d4436e84630e1e1c54392873b14da140c2b380c505c129b6141851b0a2e248418282a5132a0104160806c85c30b8409f82c113290126024850694d70d4436e846311520f8a534c81114ca2104533c5890d81296e52d80ca94cb1b3c369833b0ca9298e1a8834b01d529861a8872a94bf04fc37f873a94bb0a0c36082a3132a162c2c6806900c20c1437a892114a7149c3ffc3b90991044e5288a5310021ff43e887ff0a2a12bc4be89450a06140427186e10aca01a4030811294a7294452944558e6a04fa075c4af0a2a15942b3845b0e1e1cec09f80eb0a05044e08980cb08aa08f452dc72f10b529662b388dd0a4e21d252bca5705920afc3db4a578f7a0b0c3e94a558f720b0c3e74a538dc21fac3f787b90f9e1fc43f684ad05860a0c0c18515053e0b84281478b86021e2a528c5410a8e20d2527c30306d129363de85d5102d292e0fd8666949312242418874948f0ff420086b2948b020c19a82b094871ee416687a094831fcc31587f0947f0b3400981c0947b04840ac4a3b8496093c0ba4a3983f6282430d4a379412186251ac4d709b60f0427b4a338256025a518c7e5145f26dc3704a2d8fea28ae4a687f29453049c0714a278b12168a512ca25109a18ac4244559806e156a2abc5590072155a512c6250c6a211a4aec07f09ad1dfe3bf86c70d920c243ed85190fb1243613e82230f3b085c30d479b87420f143c3c6190f0e19ba3c2c1710f091e660c188a28f270acc158822503411dfe3bf86c68f170a0c15d895c8f1310a41d247878c32087430f47858432067a3bfc8010a321ffa3afc6e91219009e3af8026806b1e1401a470f8f261c3a37fc7930dfd001e3c980068ecf1e4c3b3471b8f321c6a37ec7990df91d063cc87408e531e6439447238f321c8a383c7990e0d164e3ce85928ee71e743bf475b8f3a1dca3a6c79d0e991cfe3ce873e8e971e6c3ad47278f361d2a38ec79b0e4d) (ReplayFast.packedGroup 6 0x1e142db4af58a5601a44a244678bca195c2db40c58a360312208c8731242216c37a86750822119a0dbc301036d2bce245895f01ea15a2024c0490fdd27d624386270d29234e1e784f6818b031428141b98a0610dc28340498fee01243dc405f824e1442024c05f0a8201244fa81b9009215044694af1827e2b76387873a93eb27d44694a598bc6004c56e49f585862a1436e86e10d1e177c4a686750de624941a8835315be2924439856508861a6c4928adf0506296402d89f494b30a8c0bc81b5014628d604686f9096e1b041ce84e093eb2b7c43984330136136c51a89f483730b0c0dc49f5874e0d441a98a4915be15944398443151a27d41e78a8f0fe127d61ea8823126322cc50748d38dc20d2c389471b81fe015404241b9950a1b7433a86e106960d441a981b90e1e139439d8af28e271f9c37387f48a4f134c26b850f0a16016c07f805501c60e8422382a100720bfc4ed842c89cb0a0c4fa405f80be1fba22ac28305420b9c1728061022e234a11dcadf15e210ec439416986a20d4c56f823b02d21c6443980050eda12b427284c907660f8a0dcc6e106a20d4c36e86750e1e1cec1a5828315e6115418382a080bf012452c85410f721b841a5835106a61b740dc82c100be20cc4068a850dce20c438d85df0cea249442d88730866110c21f88b3141e2a3c416405f8a56149c03382c10dc20d441a986dd05062a14151818302f2017c388867912621c4a0dcc1b90fd527d618389f495e704fc5248568837314ac370834b06a20d4c54281b895e31b6c56f869515df110c4394ae590b61d340f44a59809215043dc87eb14b22b92575c1e905d92966370834b06a20d4c1608aeb1066203454286e71062249452c4aeb8dc20d441a98aea95db05e41514aeb875a017a574c64d0b792496141830712492b9e57382e480bf019c1608283150a0a8c0bc805e95cf078c30d4ae58dc20d2c1a88353150a06e4571c2c315352b8618586c904160b92534c67714d12b7e1a9835110b52b7622d846307e5012602487ce95b31b841a883530d961b1c2b283ad061610f443a4abf89da22c2531c44509450126531804915b20b0c55f48298a5220a255fca6300922afc56cc7c515ab2b543e14abf94c6012455f8abb95762b6256dca510dc12b6641a8309050625bc17384fd0dc12aee184899502f20a0c1508113152220d41a8835305be1dfc4b784430a4a21cc388885b0ea21e342a58ad1157629cc465864295af147c4b74abf80922af655e8ad5157d11561d685670e2a03c422a4abd957a2b5628c896e95a7046408780a4955b04545564ad18086011c17586c1046a2b02531ca630fdd2b3e141830912de1b24221811313f22b3629a86ff0f012b2e184828312de1b244fa8ac9888614d43c18113004d298e53188d0953b0c244b786c90a5a0a0c4ca82e50dbe084c54e4a6d94da01b255fc283061225bc50082e70dc214b42a28aac94c72afc3dc40918a5a298a026c4e709c201340484ac786960d441a9828306122b1c4b78a010d922654150852d042601742a088730dfe248438886dd10b61ccc393878d0e1619d4066864305d605f40f44ac7861225bc50086c9132a14b41098ac2958b010425c84e2958721cc561885a957f01241618abe9587150c1d6845b0a5a297e52f8568958318140f44abf89f22af64b7852d14020d441a98283061226540898aad02f221cc38882eb10b61d442a181e90e161b7255dc995022605e44374ab9822621ca557c3c909a52ab6141811305421bfc0218733019927a64f484d695570a0c18486c905ca1b7c310860103c619c430d884094c301a415248cd8a9e233252ec46309c126c61618283061225bc3648a85132a2a6c150844302f2018426189210e1a1bf4360872d0e4e163c066848983d20baa1d6c543155905a638a83ad10b5012616f804902d21f8c24487d7136214ec53c8a298d9e1b4c51489b094b329242b249b38b121f7a497c7df0ce61f82244c7db0f6e23443f1835306a20d2c3e989050fba1764497405f8e2a216c543805f0912132a02fc06500be0eb649083ad0df124be48287dd09f21b3c4838a650c421f843ef85890ce624ac4978609129a0ec422e84150eb6216a4d5c58d0b161be239ac58d034d0aee2a0895482d305a415d88448e532514262c43f09990aee3e284c510220aec1808a91107e0b7c367865713551316482883f0306241c3678a651086188442085d512ed12ce23284ad0aa21b042c6858b14b912c64218673108105a60b487f6891312c425986f8890b05cc0fe423b86a629820b4c9b3009229540b4417f8e021c643b78729012201844a483e282d30a0c27c8aab06c613140bf8a9b02260a8c033816906a60d442a081b9955e04fc52c416985060a8c033806102262a6c36f86e10a8a150c11d8ab10e2a216c38187350ea624843978a87027e03342b582ed090a12240b4801704ca06e211dc233046e08ec0dc82ed037603342f18731156f1c1c00b4a9f846608ec0dd4a9d846e21d20bfc363050613e40c1817902fe2a6c55b8a9d0db60d4c1a88a59155e04fc0338ab108b619e42b2852712621c44389c6c1099a0e643894a9d8dc2150c2a286df153605e41418a9d02fe05e40c182830a4e2a1c498871110b61b0433d82370e260e64172829d09992a7655a8a5d096213241cc86c094bb))) (q (q (ReplayFast.packedGroup 6 0x5e408987990dba19d456f874d129a0d441a9828306120a84360896f0d92164c1ce84e50a461a44568841089bf1b7433a894d06a20d4c451817902262b7c1418309054225bc2728a9689bb0b0c58244c5896a25bc27086dd01f2148c1f08796896712b43e0445588d21292183c22906810a76033894882d317540b441b7874611c41f541698306252a00bc283002e1f343e581690f7a0d2c18086e107e61b7c46a86710ce61f240db87c70c9a2b9a0dbc3010506248c17282e702fa061408b8ae482d3005c3e68b110dd21f2c2af81b702d108de3bb848c836f1f3414182df0aa2153c2a387c3120a28a43e387c1095a1b041f9885b0ee626ac0308ab5099a0ee42ce83070a6d05a63e58169162105fe02d84cc82d31ba4532894d0f91005e58881b7002e0b0c11b829c802f06dc00b87f50fee05a40bf43f386a22c720b5c661117505a61618a850bbe0b7c2a78547120a05ac1f986730dbe27d422a8a290fd605a4230c3b712551156161883714fa2a421f9c2c30bbe24142a382df02d60fcc532884708aa20ba0b4ca9b0a9e13140b4445595220edc17f86d1151d0fce5148a65107105ae2a382c305060b7c40e88211452060c40d82a300ce05aa1efc15509d61602117c1030b0d05fe58886dd0cea253411784550dba19d4370835106a6177c14187eb095a0fcc4aa84e107be1fc4394817e88ab1b841a8835305860a0c52684b314ca060c41c82a3096a216c56289ab0d8108be4078a2c836f005c588822f058606dc14ec85109be20620dbc2c3036e0b0c23084df0dba2534338881515ee1374409422f802e115411787f716220b0c14185df0a760fb42af829d095a1b0429381831156162c2c688708a4f0b0c14184ad0d822a6c2a3852702d70b0c54285df02d2287c2a3854f0aa20b0c54285df02d21b7c33b816a8a4f12b4033891d099a0e6421f83bd0a6e1d9c3c0429d8586241414e84dd10590a76274857d09361d1a117c29d10a106f60e081bd045e099214ec2c305060b7c2a3829d107628a448288311092060c2ec8a9105fe1b5436086210b16163454783b910e1115600b84550fee149c588430785060c1c53048718506044c54d82a310e22482455c3b90c6e2a3a293c3ed05060b0c4a6852707e61faa407c8ab0ebf0cec3af43f38dc20d4c25683f28f17188c2d1474791661b4a394c2c1124a0a0c0898adf163e29ea262c82d00ce247425684c514f5149e27488b1096613765518a9089672994423445590a21b841f6835305060b7c14e83f389c21b041ce8a6a853b12b425a8831145220ea00bcb11002e2c843778237858628bc11b829d022626dc3c588d50dbe202c3d286730cee2054141853b05be15442a3885b101e0fcc40684ad1536115443982ff0766283c266881300c212ca1f9c4eb0a4d0a7611b82c30abe177c0898925053a1e2c26e880a853b177c1a5880b00260fcc14e423785860a0c40b834b0602044c49182a105ce0b9446a86df02f2045c02180ed046e00d4387885b0df21d4439981e914e6033226fc34b0f151186064881687e7116c23083f289bb249400981130aa2153c14e86df0cee1c3c42d873b1572050c24384df01490a7636d8a7b090e1a542208a8c802f2c4400b8b210dde0b0c0dbc9b70dbe151c2a78551053a1d1c4db853b07da0a0c16f86710ce619dc39484dd036e1e2c406816b8e322adc0b547298e522b023a3c29d136e14ec36f86710ce6151c3a3478b860205823a3c2c105060b7c3a38ac109ba1e2c565806706020a8c0c188128f1720343c5882c9583203c3c588368e8f0b0414182df0e5213743a38acb05fe0c0450788148e8f2bdc417472995ee20e226ec4e90a4d0a76141855f102e0b0c1a58301053a0a8417382e511aa1b7c1b580f1022e08dc560429d8586205c1808a9110920a0c1508acb00b620c427484dc82d7216c3a6872f150a0b0c14184ad1536115436088730e520a0c14e8061037a03340b58aea8477019c26641698a9e2a6c11d8ab502d11cd627488b0802f005c37041b78586177c0db8816802f0d2c1a8835307da0a0c36e86711642206452b88170bbe253433a881515be1c6457b87070e8e204c542818315220c1c53d8b1f0c6e005c2d2873503792c8637487f6963f060c31b82a30b4a01744d54b1d8cee1b7a58dcb170266248458cc52d0c761b1a099c52f061a1b2a048c48b12be02442b4852f02652c5e1858b158c7a1b223cbc35106a61c0453d8797061619f4589c6330d912c4602487ce95ef19342f38af70c352c3e2698b0d8742111c1ea4b0b8ec621cc0c089bc9613143c583c71b09b52c1618489e896071c1c3864ab382ee2aca2c8c5910d812c0625784c893d30a0c4f4471d87be12da026c71d0dea0f7c0264aff80b6136a57ec4ed09b12b762c5876507752b0656e814082db05b45604aad8e221d44184828315592b2e1608918955b228c5568aca896f12dc2704afb84ba18f434b4ad58cee07a4388875095970bac0bc81e8958f12b42704abd873a0f8a55cc2c1124a2ae2099c13310e90bb602182ec95770bfc1504aab88e210b202fc05f0a152a7632285b48093012454e87c505862aec27c8abd10562aac1a9835113612af625f82c309f22b2a54eca9d05861ee254ec049157a2b5427c8ac70dc223542a28a0115392af655e804895f316f43c2861c95ef) (ReplayFast.packedGroup 6 0x2c0714a778bc229da5eac2d305652f4e4e382b497a305c40d04bcf83f6186a5e6c4ed09ad2f2e16984ed0102284a5e4c3150d91252e2e8894a8f030c2c3c04bc78cfe18625e2c2d114512f0e0058084978318ac2c4892d0b4a0bfc0bb82ae977f18e449049bb8ce626ea5dec1e103be05bc0d14bbb8c8e1b3a5dcc6770d312ede07a836a92d713ac4b54aff95fe0a825dac5250a4621ca3cdc3c90f352ece31089c697631b845d7c11909c52eb618b8bab8a661b2a5d4c531076613225afc25b16bd166628086c7081e188430c43bd8b320ef25d3c34913112c5618a8b14974b019c1534ba38c7a1b24106869694bb119452e4ba1832a0ad25cfc3030d912e7604382b488b311642328694973710a42854ab395660a9a4a9c5df12a523a6162891900ce23a2171c4af05c51a4e31086930dae0bfc1b44b998c561692503c31b140e0a9a2ffc5010bfe1b725cbc51f0d8d2e56294891e972703842884aed850a2bb25c8c3a70b69030605f80c100a602625c7c08109ad2e3618187e4971709e43584b658bd22d925c4c32d05e918263118608970f002c0434b8583f618725bec2b3055e041c5be4b83855e2e06194832b005d2dfe15982af0b6e16ec083844f16fb08a40174b7b8a821b74270846307c52de60fc82f504a2186a58ec23116392dde36386cb0c760c344904a5b864a036408444bd84a20d8401c868c897712ec25e428985121b02283c5070a0204540778a5a96eb1b4c367833111b52dce32a833f0da52dc626d85b305692dbe25084e90af924e631f893896db0c2418c83550e9624825b5c6e704f21ae25b4c56306d52d9e36f88d5022208cc42d4b658bda19ba5b1c4a10dd6161a5b0c0270f1e190a530ca610a1d04ee09d852b0acd2d7e12f8874872b0e5425b4b5d889e0f525adc5470db92d6608080e296af08640fe4b5583420aba5a9c551069e1b8a3e1c3b907621f0a5a8c67f0b9929963748a64969f05f414282a28bb7019c2ed4b4d8d162ada5a0c54701911a7e34f85828bb7176c5a04b4b861e06141534b49862e2d1e29286ca968b15343704b4394a21b7259ec4b516792d060c1878d0d7a228259fc47f080d2cf62a384e2967712643574b39869e21d259bc5470dc12cd6294894e8223043c08886e0966705342bf4b31876e1bdc35d84cc965f0cb415a4b2d8a3e1b2a595c4af0a3e132a594c74103112c9e128835e964b0c4c1b44a9986222a62591c54f07c21382590c6790e292c7e31f8a8f087e1b1a585c04301952c1618c8b148eb314fc37085030692030c17b431f863e1bfc3ac4aeb8a621b1a573c39708290dde1bb8580863b1bfc3ac831c95cb0c9c17a4ae386420bd256bc35313f5238e33a88e295ab10e421d894e81e32b441b580f501e22512568c0fb01ee2512567c54f11952b2e0d6826d04a52b2637486d295830c243644ab9830a0c3c14f4ab783f2186a2ccc5990d8d2ab62ce84cc898f131c15149778bb225da2ccc6c10b3213224bbc18312ed2a8e0aa8390952f17640c185a4952304b409382f8950b162c2c686f494fb191c30c4a7380d229ae1dc83b110dd29862398510949b04840ad4a35830a25da517c6510c9e00ba514c0810561280e01580290cd927a617f82b4867b0cf419f802e9363113c367496f8d9e0cbc198844f005d24ce1a482f6924b1284205491d85ee086c17e4905823a15fa45dc2f705f6092450148ab833616da453c2610bbe1a62451c48d16161de2438c317026e0dba436c6bd053d20e60908156903b10d41dd47c382fa21b23ccc3190f031904364475f8b1a0a14360452785a223ba26ec05d050e0a82262c5f500361022089c5af0b621142026c113009a0d441a98ad71361044e02683090b261a3c58884dd0ebe044c26284eb05861e02262c7970f5d044e18482830abe0b043c084e90f32044c15088210a4e1314567475f86121a3c141855f0ebe1fac16184eb09d22a143d3852712de1b2415084e5098a2b223afc2c106121b2445186210ebd1e5e1618a908f032a4441644dd809a13743f546d584e200f2368c3a709a501362c98b110daa1b4402687f68e530f444b9404d8dca0bfc1a5835305060b0c5428a91053e0a840bc872915c6019c03088a710261ebc45984ef02aa10cc24f88210b06248429d804c8e530bfc1618283053e05e454886e506960b7c4538813105a13ac51487af106e1e0439486dc8a97152c36e47818a8e20da36ac59316221e0436a478d83060a8a3c0c6d10fee0a0c16182ff12322a441a588a70dca204c3d788b302aa1d9e24f85868ebf05dc5374747895e140a36ac2c30696164c58886d515221d1c419880d105a195c3af89328e8f0b0c4f44729896a138c2708a3508c62b7a393c68f0cf91b5617f86d18fee175637286d28b27005c3dc420982c608240f444898ba21f1a208c1670311005e00b8b11082212242c944fd8c6a1a52244c30905060b0c4b786c9162e0a7c1f984e50c7618940bc848905ca2b5436f448989ca0a0c1848921155a1c9c27e84888b270c24141855f05862a44542896f0d92139422187110f1a190c29382e50c021b7a293c96f06121b2422182c309ca0d4c1a88a7b0a9626c45644411802e104418482c315222a144b786c90dc21b74272844314f61c4433c878d0c851046161841089bf148c2928a7a88231b8426f84b51146)) (q (ReplayFast.packedGroup 6 0x186c0f68ce709ad34062858c85122533fe16287a099bf335c67c8cde99fb20cc3f188c10f6933ee0c5817481bb03740074cf98bde28545868ccb0c32144434581270079337e66b8cd90bf2100467b83cb074e173c67c84d700f6020c2df8cde99f332a4588880317de2fb42d54cf7942a0f64489802d0c3a017c6198c0e85e7325c1794cf5832e0aba679c6ef0b0604740ab4c9195821f6a179cc9105e6168c20c4cf1829a2d8a677c30905d533b6619861a99d7034c06e8cdf99be00ba66cccd90bd62f1a674c93f1021339e0178ce580f2003a671c50b19b614425e3cb0d178d33860048c0e99bf2a84007499b93361f3a66ec8411992234266dc127191d336666b8be90a76241c5184cd7874e33562e78cd3999e1fda668c40107fe15f2667c7f10fe629045134ccd90060d2c4094ccb961a142a664c80506962052663c1830fc5331644d8bc513960e3a5f4cbe90a16321401c8998998732b43658993134533061248243045532fe495882e98e3253c6384cbd825200f265dc7f30c4a1fd265cc8bf101932de10d82b4996b12b44194cb38ffa164c3eb4cb186120c0c3e94caf80b2003a656c803117e204a5dac2511769325644d82b09923325c36382f2845f08bc26b4bdb964a07cc5ed4c8b888e1872641c50b0bce32aa5d3cb8105690bbe6418c8b05de2c940f98ba70c35322e60282ef192a0d82642c50b0a1e2c346478c8a85df0bbc642834911f22204651850a92cf226c4b34c8599220d8401d8c8486ef0de41bb4cab888e0e841e94ca990121f3400b87e2994f01dc02c4ca5900a18944034c9180722664648495985062562651c3a1001d2fbe5f787d09943323c62d4c9f873e0faa4bbc62b12ed327616982b0991f01546474a25944a1b2264dc02b005a0d0a177c2ef180a00f464a82ef190b26646424c97944a325c4254c9983ea05d264bc84f0c46214264ac2510492186a649c6eb0d69324609681250a19323e07f80e2991b06340ba4c8b8802135a476c28311d932263128696990f12b44184c8190621f8446087b285df0bbc63ec03b00720d8263cc8b30dad31a625687fc883331e441642ef85de179464182ef001a142c20c85eb07a9298613d86f10d691e2e2a0884486fb150442142f390a2213c3c5884a85df0bbc2d88a610b860bcc0ba42ef801a298464284190a1211a41ea840105de15f42bf837d18d10bbe53082f305de3214006841907aa036401784270dae0e9c2f78c8118fa2144427884b0fc605a43e64c7d944a0d242e786e10b8605d40bb8c7c990b142c641c53b12b532060c88c7298ff1b5c36783270de531f62d58c7b8a8220fa63cc529107d31de15782b505a6021a63ac5890b4d31ce2e1817498e320b4417892b106131be61586d6972b1f6c3f187e10fbe2e543eb4c6d8a522042635c7e10fbe24ac3ee4c698a1e0bbc36b86ee98cf0ff4632c44b07a5318e1068acc824710ec56640578246015c04c4c6183360b3c15b47678dd61d9a62fc6350b49317613c85ed03bd316e53089990a21316635a86af047e085c2f9827a98af0efc203844507492d9e017889b16cd31560c68bf691ff128447f4c538bd2063c44b4c51832e0ada0b0c2c902c1313e4898406989b15bc2694bb584861ad22eac6cf176a1752625c7410e19312617f82b0988f00bc1e884d2988b087c13e446b88d60faa621c4eb09ad31060ca82b2987f008427880bc981715546054c3d84de1aca590c67b16412d9e03e82b086cb150429486cb06ca2342282c51f0a092c96287850b01b210840174aef86262c941b588631236083c5b380f515dd30ee3d082cb85961f9a41cc587107215f25f8c51517e1080610d82009873063c2dd4c37831a0aba5dac65d0679137e1f98bb509be30d633a854a89bf0d4c58b84df0e2a2dda5dac3f3162e1b8446a854d0e2a216c5da8b76986707dc01e4c3182d61b5a617c2fb024a0392616c325064600ba615c33118530cbc0174c278da61b3c198816a984b0abc4b282b496eb1b945ba4c238dbe235448a4c21842a0c7260fc5eb0d0a0f9c2e64b998b122e6260ec22503450af615e84dc9837066c45585bb089e2df260cc229044e0ada60bc07d05a20ac260ac541095a14a449f8a010ace245c1d686e1022208f45784c138caa186a34fc69d0d3d28360968a0c9823135c26d84e907a9303e30e8619049607f2606c24903f92dce5b986ce884b003421281fe9817108401780d30a1d30262c086a70afd301e31287de980b04b4092850e980707cc30d4b0b8dd62e2a08bc5050a02045c5854c018bee1ae25ffc12d0b05298e2348a6297fb024c0074bfb96221f425fcc21704f52fde0d581dc97eb14a44c94bf388ee093222fc6e10dba140411e845f12292fc629e856497df200c0c187ba97db201c31a880287e3174c1db83f0905320a4415851f10692fae2348445094d2fa6489850a97cf006c0f04b6d86262db2026c28d0099005e0d9801692330b1448c4049851a012251ac62f14692f9607f802e96db0c6c5b6404d836601322c9c28d0b2518262c486088e5319643944a3f8bc628fa40ec397103905b6105816c890b091c2424b5782e22d5a5f1c2bb10652f861e784da925304d44944bdf8a7e14642b2405d80ba0a8a5dccb1d17712f763c282f497b716fc30d4bd98a822532042c0090109232e2a188ca97af) (ReplayFast.packedGroup 6 0x2f6c07140af81c602bc12084550bd617b458683d518b62e4c01681a5001e1ab436b82f118e51ab612084550b9e02bc2f683a70fe61fc463a8a270c560f5a22ac24108a70e9c66f43d3993206bc01e424181c616c41208c5b07a2038406c802f0b8607bc00742d7865e1b5a0f7c1ef02e909062f385e901c617942d880af074e0f4c655802b08662e4c288805f0a1602242e182410dae0bc40ba800e848302642e1853b0b9e13e468c8453001e154c0ba8b9503c6090461f82d708aa25341b1885110623054421440182d21ee21ebccc70f990bce3758a1a848333f4120882f0fbe23043d84241990219cc4f6891f0c4a03ec34b860b0c1a08342c7870883eb344c41840b5862627b2057c0e3015e02d420084d103ea2c341ea8ccb172600b42258241001e017c47384f70b7e156c01d828105e606345ea42f394c217e2140c3211789090605780b50802038c26881f519960f54225802d161a017c5c988e7074e173c2b88553050217b45e3824103421e4c15a832105b909061208177199e212c63a884e85030f5c2fc41f58b620f445d340b581c6239c05782ef074e135c041807b03ea0a0405a82f3178e3352179c0af09ae020c0fa82ef01c6239c140807b016a2c341d3800f170a337a140c0830b620f442f285e917062e0401789650dda0bd417b8217198907d605784d700f6020c5c780e305de0a0417985eb161a0f54665805f0896003c2a981f5007a1ab4138883885e70bbc07180af09ae0a0403d82f3161a17e4665805f0aa60f5e007818d03563262179c4d700f6020c05ac3cb01690a0603d808307a202d65c0802f05ea07bc00740af85de038c65188e717260bcc2008c6707ae0f4c2d8802b005a2e742f285e909e213d41408cf90dde003c05785830aa607d2057c0af016a3102642c2b501660aba120c5530ade090251dc529105d0bce64283d701c60bbc6518b9311ce0e9c2f58a3b001e2e1464b85cf19a20bcc2c4845499a3212c4168935107d28ee64283d707b200b401580e311ce0bbc6518b9319f228ec007832105ea2e4c0b88b9c947717bc2f582810dde33442a9800f03eb00f40d781f50b7e094a120c03d193228ec12086b499f3037c2aa850c990b16c407182ef19462e4c4738a6f0bce0f4c015844b173a321467c83a71946142c29d86dd08aa19cc3fa4c858b6229bc37780e3172615f464285531a33170c0078c99993200f24b1c9630c312e7619085271739328e2238913170216c417a82f7174e03845f281ef194529de53b88468ab300ec2ac4d1799c6135a68ac039191d344e4288529108533863658ca1996233843e847b78d961b1c4d186250243201c45f881681c7038c09086cf0dae32842f285e90f6e1bcc63c8337088e33ac6898cdc8f6f038c2f485e502421b3c36b85e705fe1ba43db8cab1a12142a689c50b0a762532650c0e30bd2179409086cf0bce32843798c79088e33e62df861899431b5c17f86cf0dd232843dbc3d1067a33ac3f285930fa61edc1a58160994332ac30c8c838ce226e64dc87e48243038c2f28120966b1fec1a5880a8ae313ac5c74455909e210459a882e824315c409080e3190617a422a85b10b9e12fc27c8ca119ba33ac5ec8cf899430f44650889c99f332a466e8c6319d5320e6418c078a7628b222ac5e70b6217a460383d106fa342422a4c0787a6112c1be86ef1a1233e46548cdd19d6301c3128d038ff2218c3e84cf98afa160c27a80af016a0aca679c7b30c4a1ec222accf308aa142a675c8070b261f82631c62513da247c33986970d2a03ec21d8c6299bb20142c987de980f32c42c986c9180e1f8264dc809100214a43fe4571824215c21beca3106fa337433981ec990b1554689850c8ae300e44cc805e8243038c2f2812083db33a44bc893f1001048607185b11936179c2f48a15190a0f442528d15024207b42df855b19da33ac28741ed942a129468a85bf19da33ac287803d1a0607b467c8571021200ba675ccd7005e07b401e496792ce003a090c0e30b62326c2f48a1505de179c64283d1094a345468b86ed0b7e00dc67581209a2f155428785bf19d534566128d0d1a1233ca689c11d0b05344603f8c4299e71bbc67984eb0af907b60f6826984d208aa090c90d071e04842874d0f8a822002685c2bf15dd33ce377850f0b0603f46794c9b81c6326c2f385e9142a342c64283d11136343658887e49a17285464284bf07a2226c6548a5505fe1b2c4cd855f09f2342c07c82a10f9d3216655805f1909342e36486cb08862b3431e87f49937326c2df861b043600bc080850f1a1314ec5184d0798860b72682c4270aa6142a67bc2e5022a0332107c699041e1a520f4c2eb05ce08d40f44ce186261fe266cc2d7016d335e06b800e990b32ac5f4c24b00792416625818687ff133407c84c881c7335c66c80e30072017c4cc8421161a1b5c459840107fe1b3c3798555120a143a071ccd701c62fa467b8c850d9e15bc26b8ce30842154c68240e397d20f64489802b005a144467080e280a7014c0074cf797d2285467b855b1909340616e8792997f32fc4164be997d214ec66c8a2c99bf1fc43f9892b0fe9335e66f8cd70aaa332c287840107fe241267cc24b084233b430d81ed19cd092e30c824b0c39335e66b8cdf1a02154c66c8cf719f217e420083cb1a0b00f4681c68b19da)))) (q (q (q (ReplayFast.packedGroup 6 0x9d40cb81e092a311fc4a84daf832616da6d6c89b178936ae0b5802f0dae08942db4da98df624f209ac13516bd369e04082b69b4b09d40f082270d652a5e1698c1a860f26d418347cd90961f8c54b87cc9a7b1774410488d90a21744425422b84e60e240e2822a8c13325c3048a251346223469e460990a2213c304884a99233244400485f90be00f24c6c1491319368e2eb85d90f7d36861f284049b3f06b42e64d9d974e0ca410c82fa9b372c3430f4d998d16187a6cbcd1d09c114ae29582fc9b0f361c4184d95876e364e0c187be9b2307cc325861a9b132e646c44d8f904a19cc41145c98b921aca346c2510d193636339860890bf0fa442f4d8b903e20945ec88229b132aa44114d878ce620ba3dac3cd1855199e0fc8666858320cc42588270fc61f3416087b490ef360c43b85b4964b19445924d8582220daa6c1c5bb044e16d26c0c02b005219ba127c24f0c3d348669082fa9aff1ae4357824504f535f636586c91a7e18ac20c4d7b84de077a6bcc067014d35de20584090896129a6bac83f1086207c23088409a9f353c3f04d738fe21fcc31187f487b7113c1ed4d319a621b3a511ca2317a135c632c88e49adf00ac014866a9adb00a40ce8898923b2e045c182b1033a01f4017452b923a07fa09cc52b0272159a1b3c3670ad135ae09a856886cf1b8c1b386989ad31b8436e83490ce2292a6b3c2cf183535962fa8c1a98db2e7c63686c69ac711342534d6184e606645f34d5f80d214ac265470b8cf61c2a5bbcb1716ed305e2af804895930cd460b4505895e1412487c6e91592243c45940e386ae038a00bc28d002d314e0068c5298bf174462f41d784e6075a677c28319dd2bb61618aec95cf11dc1f544258076109221ac43515cd203e374880e97cf0b545f34d5d8c9a16da4e7c9cf0b6d356e02181e88bb719342da85db0b6d2cfe1ee8b3e9ab311243344d57833a16da6aac6b908de128a49bc4b9126d2dfe0ca8b7e9aa732ac2da4bd583362f5244bc195112d176e655824b16ae18720aec109023e0572160c2c10bb5021e02a80ff010d221644282b09aa3279405b4d4f8fba188c3ef4d4d88d211142524d4b82de003a646c49f1135230e46186d698cf10fc63341a9835232326a4c8030606204a1a1c87904360d0a656ccad0d8e1b2c5f686350606205a64ac2cf1929351e16782b09a8b09cc1c44d43900e2e7c40b4d4189a6136c03f84f69a7f07544274d3d90262e7c4014d3b9986326c20c81d50c562e7c4068bf5102134e60a985829a070b541c84cb19a0632c4364479786121e5a69bc07d193934d667184da9a671afc54c4d3190f61b4a697c4ed09a534b627782d300fa05445094d2b852a169a3c1ccf5005d14de01387830a6d34a60fd8174932f265c3674d278dce1b641c9814f11b534962768b8e8d471b4c35186d69a4708fc35a4d2184920bda614c3cb1851347e1138b7c9a3b12b43f54a8395061b02663c009010d075e167819703ad1c163828cc692b3030c4ac4d1b8c82169410886c894f329e43e84d1992721aec5d44d13852a133267ec279059e1bac44d838a9947192c6514cf9865233d266fc30b0d91336607f8cd5961a136a669c6c71582326a668c151005d332e37588b6998f00541fa4cc585aa05541c94cbf8dd6053445b4cb999721ff2651c32904ea07cc64cc19704552ce65778943869a2ce2247c02710e61dec42d848f128532061e5845098eb0cf436b4a9f8eee123a118ca9f0dbe08c411c81ba98e719045e44c6b8a86151442d88730a5e0c5c3654c678886168a62dc1f3005d2ede18b8bb70d95310622086c697570c6c5d545758a5a15d261fc1110ad130a627484d297a308645e84b39975a2ce260ac53315a21b2a5f4c3b90c7e168a2eac6e50ba923fe0aa88fe82af047407e815697bb127c0174bdb80f6136a5e3c7fd12f220325cec7f50f7205843f34b958a6614c44904b938106136a5c2c30905060b9209bc13710e902262d6808896cf185417d4869864621a25acc81b0a52207a589c19f044a2f7255bcb8105ed276619189d903dd29de1688b6694c31a0c55b4a4d86ae02ba51dc3191625286e18c86ca92cb134c26d808109ed1e4e0ce85bc8d5b0bdc17d824903fd17e611283468aeb18fc36342f180423362177c7c7104229dc41f42d7985a0be2134c5530aaa00f2120c7ef0a521faa0eaca3b108106960d28a270fbd06965138a8f0f91038e17a823f071502be138838e811302bc1d0850b015e0e84005808904d2144402f8b590dad022613486ad18fe09a417780af07420904071851101b20b5c1df86ad0dae0bc417f83a7078a239c005808900be154c01e85f9035a239c367856f0aea16fc12981d503491ab605780e3077e0e8428880d904d20b5c1e288e704820e9c2e785ed0dae2dd406c8327149a0bfc010800b011213c402b87f301721fc463a86ad0f9e060c474879e8d5b1f5c0c187c0878b1b5c1e28c2881c702bc1d0851101b2038c13442d7878e038a134c0af0742090429d82d7145907ae19181eb04d111560c18b9885af02bc1d08241074e173c2f28cd28483017c50a8be8834b015c63580b9190232fc47487b112561eba071c2d7005d02be05780e305de06942df8a4a834b02bc0718b4d142a0bbc0d2853b12c6111c28482f705fa086c0178107007a04ac65741a5815e) (ReplayFast.packedGroup 6 0x35642ac8473146600bc214815b807a056c0074a4593861fac26587ed0a2a1fba145c2cf0f06113c224844d17b60a2c19b82af1452063400789dd074a007c1f485c10a7a00f44b286e9029a2ffc1c6483b8bda09e40ec428b85160bfc270c6210d921fda145c783089e112416782b1055e01ec0c6800f074a17043c1844f12f60b3c514844913ba134c1d2801f0a7a0fa401e8a4507ba18842e5805f03be095469e8cbf05161a5c5ad883a85171b6c14584e0997f2cdc3f64a45997e13da3c1c2cf148a226c3c14e0580560cf469b4e038cfe19243598e01888a18626ffc649093e1aba6fecc2d06b20e3a6fdc5830b02128427a4dc5887626426e0cdc51b81085e10b827c9bf3020c0174c1b89de006c60d41b182de06c2536c17d00022d3c14f80f714d937de36e823d0dc1232616a88c89beb113c2694df389a6135c2278be4985f0cb46174df18106135a617cc2f171137be3f984610fe137ae41086231045279e4f3882c9a9714c45d2c6310d8d0c7e151829f01ee085418f4af98c8a186a492c4e912491df63268af884ff088c13f45358efa110c490853504262e92681c4b50a8e141c270839b082d33e610b81da994f0eb45788566983712842fb840a980709e42fb89c096a317b45a8478f895e0edc28f84c88ed300a40f98c128c87194460146038896160a2c8c4eb155d019603284ca8a0b31141c443bd81062dc21b5c5d917310a4e1678cf8808b12bc59686c70992085407b844112421bfc01387250ed21e3c282804500d60a4c1b585910d81011600180450779141625784c908820edc1d4864306d601ac02280430d82180c282436b8992110455a836b0de9301600180430a0a1d1c5f3c45d082d2f2e12087f6971b1f9c5c687f6964f0bec17a8125164d2efe1a482f5136f26dc3f24b4394821fda56dc827076e212a4e1c4ad1385291e40c851f1019239601d827a82b7033c653411d820a04740ad483d98560bda414c637177d1726414883d108a14544194591950a163c321436b8ebe0a142c88642826f0da41b58257026d093e242824e892304ac2ad44578e021dbc256895509c21cac00183e288130f941e18406845700bc0b588e48387006c16a853d04f231745f3803d0292070c1138219044a08ac1c986eb0692301456d41c38036024c13c82d518ba2f9c0d581c3029200bc0d184091a960f941e1840708ae340c1c98129020e02da22bc6a71bcd102616a80711bd5070e015802d093a068c1e6865b0b92101a049c2d50036024c60d85ef0a7a3154523802f038609e462e8be7081200f40a480b700e62f2c1f28d4a881312742298685089e1aca0e1c5ef081201cc0e144099836291c01782d5003617bc62a8b4309220b5400d85ef18aa003c204801b0bde13b4277897b08ae2772523c5ef148d37a620f861898ef0cdc16a82791a4d314631a89d69837024c16a807d029e277a5e5c2d5003636c4017801b093a101c5a1c3bf001d102620480931442052400d82d50bde2cfe29e803c89230f9400744098812006c2f783e7081612440178a47832e09cc5f3440985aa01f4159c14f142502a60eb802e8133063419b8c76812702a416a801b0bde14f4049803d07ce0acc0398098812717bc16a801b18aa02a404981290292003c50983e500fa102c204844b11363514017453d835a09b40ef445387ce124420340a98bde02a2199c5150a7a2cfa054c0a903850ace16a801b1426102c204814f0896226c628802e83870b54158801b0386077c1c08a1309de02dc5e5826d04f20acc0c68c9518360ccc01e80931bd2003a199c3e708ae1734338847b0a162d0a0e1c2d5056606341588321192a23f400d81c30666284c27781ad0b8e172c62b800f1bd60d8401e839109221bb4203844f148d0cce00d82d5192a0acc0e1814905620e1419a8c1b06660c8424281ad0b8e172c01e887913d6124422984069bdb002c04c4deb812605244ef4de987ca315a02ec2c5050e01724c9cb9902fa28d42c48993125a319c148831b0d821c3425d8acc9bcf179c2da4b3f929e261c2b283a7167d37961588b830106089c01747c38f8613326f1c6d30d3a1b5a6f0c7e51bbf2b043e74d6585a635926eec5e918351e76325879d0d61376e2f488aa84b3096438a49a788b2269c34a4aeb8c762baa0a0c14106d9340e0a48d029bb317c42514dd7906620c44b6882c972b03340b182ea96ef2c5c5ca8b7682e705cc0d84dd5819a0baa6e9c21903fd37460cd82d3055d373e12f86290d2d373634b869515aa2d7a6e5c5dd0bbe1efa6e1c4891b862122244c5df091134f669e88490bae2092430c82b10c220fa69ec5d11a79313e4cc887693fb27f444c445797d6313a086c529135e251456389550aca159c22b810c87c32e7c3fe434587160e44616889b045204141a2410d821a0274578413589160f8449e81350ad1367e2f78d9e82d3210441f87db02d21f126e4c8250dee2122183c6d3060e1b3a6bacd75105536e613b86b08d531aa46dc4dc7835a371600d81da9b8717643e54dc185b2076261cc5f51871360e67f87ce9a5f179c6c14a2185aa2882584cd2f161136fe0ca85bc9b7b28cc02c4761903a1d8421a4439887e10e42b24cb796ae32da549c19d152536ee49b86c096371c5458d4db9847e186a6dbc19703b536d60178db38cb61acc10f88989b63)) (q (ReplayFast.packedGroup 6 0x5346fe408f811e023442e4c9f8076327a2f0c5e104ba18f449e4e218cfe186a70fcc61195d384e19b8ddf91a60aba544c34d1511152e2a687151642152a6adc06d0002356a461c8c316e305ac041833f16e1230e7098ddf1185384e26d8ddf87a231d20ccc19903b536f6292870c9b53147c3f54cbd84a232f26ccc14d00791b4636885a28a9312d42a4808f09c5011628f804493f70d3c4fd4d85869e3612600c6eb04f2128460049ff8a4a27fa6b5c35901be0bda69dc891049a173259dc6eb11222cec448803d04e21ac269ac18d1075345e44886b29a0b13bc5b14bb18aa22ec2669c6eb11360e341c58153196309dc0174ca98bd6125c35743f789a60fdc64f47058aca159c21e8928804b0094221843b075e2a3c3824703876e175c35d85a70dee060c0c2817d14fe1c0c4908443087a133c1fa80670029326e0888142956b17b413c8b8b0d661bac531454d8a9a0d3c370459d82aa1bac46444c78b3a131a539c94509922ad4539416f82de067a648c5451ad5261628a89848ba705f4541875e88cb119411987148a03174c31c81811551105e20f803e806712bc2818501180a032c019841698db175c5134c658a660192620c5311882253a619cbad1a9624844a18b210dbd0c3e31c830f030a21b443549ad869e26b2605c677069a1b7a5e6c111027d2e6e2a281110acd01160228b2a96cb0a1c03082a295071aec35f8a82875f26ac2d285a302fa0eba592c7f1115717443fa46a9945e22d2163c28b1155091627584d7155e01d209bc2c7026d01de361807681cf1b0c69d40e5848a1aa203dc67f146d003e03d800e819f033c007407180e2003a03ac075001d01ce039800e81c30384007405580aa003a01fc03f001d002e00580e6812b002c04a400980120392082c10501fa2ffa58dc19502e9234e1c98e13071901de03b8c9a849f0d241c64077973e31b44064059849e01dc02c8b25145e188446988010d9224d417f83bd0ff9234e322805904d31fd43f788cb07e62b5c58d424f8c9a1fda03bc64d0fee2c9402c86211922093c592864500b228bc074862100ee026c03f8bcd04d206cc6ef88070fa21fec2ee8541127e1b244af867706260c643c4c52d1b5109a65888cb1100e1fec2a0893f06c623ac03cc6750cee04445784077964a01646868651049e0164592864f0c9a2d9403b818f035616ec0ba83cf0c2a13dc68b4077964a093c03b8059145e003c03c84db11a6135a127c64d00b2188412787e30fb624d43eb424f8c9a1fdc32680590c422c9466941f78116288206bcb7f18c20ac202cc64d0c8a2c9402c80d7084e18540fb803d035e18840ba8195031e32a20fbc0d70ca2302a06bc05901ae341402f803c81af07dc6cc4089986600f202ccb25145e01646888077001e035c03c8dbd0a1d01de21483c91a6901663288b2500b2003c5cd842904d214ec127868b1c421e2404485cc80b319446828a2f01ae143c28886110c9a1914592864f0c42388c5b285af01ae32a403b8c651c3e0162654cde11951388e06b850f0aaa00f429d8e2300ee016404b81510212387e17f85550a761b2470f4e239c4217340d687d919660e9c2568955011605fc02c4e2187ba365a70dcac7106530ce6198d98964b2c9451780d90a2214ec70d4e1f8116025c4aa8c4310653876690803c9c3718544ad82fc9c3312b44664da18786368270bc15509de15fa260c6bb0d8e13042d14e15833a08aa709c243188904366fb810c9c230a2c6ed4e0f961a1e6c5ae86188cfb00c4019867c9c1b22442e64e0b8a821fba704c02b136a31d2703c107044a0ab41a04d71907e2104311884288c31f8423087dc853b0a743cf49978da6265c26b4d4791a21f124d9c9b30fb911863ea84610fad34e60aa86eb072533ee2f88d7099f30f242de4b35904a208c59a8a1e99c71ba436c4897801a225a65fc3c7005d31de13d86b298cb01dc15a4c6180ee003a488c9111afd11ee1fb8c6484fb11ec2ad40a5871a0e4c121827c80df0294053804100dd1a063408683007930e65a582a3169e0a9c143831114d50ebe37c83af10e530be30d861f089210aa606c12d0079049617d82f5024a0d7a440cb9b1102003a5ffc1fb05f513665e2808111360f2c26c4a458dd634e24e1c3cf187126860c58cf919f510161f283c10809094e01e81af18661a2c12948b58b6e16d40ce83d1005d20de33987b083af089c0d0415b859e351c0398a451342351c02d828b012602640ad8a2f07b618841d188b50b8a187c0eb805f19c607e442f41d782ee075c4e188370fd52f6e09580c0906f133459588369343351c039828b012602640ad8a2f07b60b3c5ed82ae906f268441b4bdb844e0634337800f08920e92522c2af031a003a511c1ab02e9244e1ac82f4919f1a24446c68b0079092660682490b830d6401e41d7904e212c419888d1551056e0158029066a01f4630866e8133056c63b80991c0a195204cc2cf066e0ac446786e9059e056c19b828b00fa01cc04c816b055e089c6ac81d711761704603850a8b8330bc07280371445075e6718a511459056e4678bdb0bde007c2f486e90dce0cdc14582cf0b860ac42e082af03ae016c043818d148a14442878449122635642ac8473146600bc3c4815a97b71ba4373833705160b3c1588d67055e016c0438227031a2914288850f0892) (ReplayFast.packedGroup 6 0x290436347979bf230420acc02902b1141601d8c7d0a091dbe03982b0842f08fc10b43e38ede0f8a3aec3371592276a3a7cbd910611d066fb89af194d1c3e11f83888b0b2ec447a4495892a024c1688585178a1c3c3a089070fd62f2c158805b1a3a132a3a0c2d10fea1d043768dde8e830b4447e82af00fa05dc61887f11296276c3f9470f8b0a0d8c0a7870f0fee1d043fa871311b61b623a0c2d10e1e1fdc47e805b092a1fbc2c28bc50fd61d0417187ec8e831614168870f0fee0abc0a4814f0e9e024c70a81770e811d3e0bb80930bce1d063f88bd112961fcc32a8c13142a2232387c131092a1fbc2c28bc50482382c2b345859a4a0cdc3fb849505fe2f2c365449582aa13bc3d58495178a274c44d44958f561d042c286eb0fea177c277874f0fee05541b187eb0f2e1ffc3f689d31136153c2a88e1708fe1254534870f0e2a1d745bb87e506aa35ac36f8a1f007a19c43f98357149622023ffc5470f2f026c1f687968f57026c1f6853b0ae21e5e3f58d1d1c3237dc5d884568b0b13bc0aa858516c61fd22c2c68f0b0a0b44277815501261e5c44d849b0b0d1e5e3cb88d3014a0e34660812d007a11b42c3458589de055404982d10b0a23fc24d889b1bbd1e5e1c9822301491d3e0aa809305a21ba45b18e128e83024c3dc472d82aa341226cc4ed09b1172667285c7819e042227fc5dd124d13966b68a7689bb15043ed40d183f607cc06d80d1083e00ba261c037024912ee70586dc88230e0c1a8c1df03c206ac60e43099c16365a175c635107d0b9e29887fe80332c0c00c42e581aa00ba131c4eb188601fc623425991f2160a105c5f311bd07a61e084d282db2c7413140ef8b8e05d2066c697134e096202cc2d11a71013e16788ee809b01644c0404791b200ba018cd110cb5005e2748b628003000418480170d960a3460b8a570092013426140018612005c36581b30002215c272400195820c2436584430416084c14186ff08221ccc000401786c60c2414186cb0e9e005c29780ef09ca0b9c1a48720802f2b0418486cb0886082c10982830dfe1ccc00b804903661044000c6c1097600c4000816305ca0bac1a980cc8063082c560821306121b2c22187110ea21c343a086ff0e660a0c0c4892d03d2013c0668031022a38ba00bc20b15820c243658443042624843a7801705060a342af86eb02aa013420883510d8229544648349170a23b40b184ff14fe2b3200bc20b02da0c2414180470f66005c56086cb09760b1448c89f909ba084c22186ff0e1a1e5c56640478e5a01240d9804709760c2436186cb0b9212fc02481b31582110c105821305061eac41a82c513f2137437f870d0f2f1e5c3998741125a23a2023c72d00922b04310820b02ee17b42db804691d3062456b8b94808f13e4184872d0d962b041058a410bf6011c20c85a115c214a447487ac95c30c243d482c509ba1e5a023c72d158229042fd84f9009206cc18486cb0886082c1098283097e33fc15084e50dfe1c4420887250ea21b046ad80470f2f2b0418486cb0886082c109816d05060b144fc86ff0e222b345b087330ea205f40f48ad701991cc62c586c08e5b157c18486cb009a33fc261c4e506a30a0c10583090d962b0422184110d82084c2af82a1098612ec566404d84162b0410983090d96110c0b682830f2e013416188ed054213945b0872d09860d4225dc20b1582084c18486cb088612ec6de469f8cfe2be2302c0b7017613bc010435189fe2b32152c49908de1adc50b869e84170a0c18482a5132a05b456086cb088603e41a885950e62082c37f8b610e661c9416286c10c0a0b94175811500862ca4066472d95820a0c360804d0c0a2e12105c28306121b2c570820b0a520d243a7899512461c861468cef14a9082e1418309054a2b0410582eb00862b8408a83490d9603e43a78995051a248c1628a5500da1c8439680cd115a33be3f787e70b3a33fa398c28306120a9436580f915822654261804719de082c57082eb022a13fc06687310e4633da677c047098603e422186ff0e4a33da1a8c28306120a9436580f9132a0d44261804719de33de162806c99df0c243658ac108860a0c39087250e5a1bfc1058ae105d60d4c27f80cc86a30c244ca82c505062b0452085fb06120a941a887f096532cb4036435186121b2c07c8ac108860a0c3cc875f0dfe1c4439987250ea2356c0f4851f06a11d3e3fa816d9c561a3c5608635160a0c244f686cb02da005c67b80ef19de38b40b18b290e9d33de560863506121b2c2218b0513da0a0c37f871108221ccc3a187510d820624716804f02c633da1a8cbab06121b2c56082830986018436080cd022a38a20b6c3090d962b042218b0513da0a0c4ca82a5058a03e437f87110e661c943a88d5b098601843608e2906a20d4c0b68dd49c532e144768e2902d938ae184868f0d962b042218b0513da0a0c59685250dfe1c4438687250ea2005c25d8995054a0b146ad44bb86121b2c2928ac108860a0c25d8e2a9c5f08245c24e2d86120a0c1738cef046a0822715c4110d8115b6418863510590fde2b683f69897147c41644bb89fe12ec0b18cee8823084c62584109c5300c4066459b8bda2e2a208c59b0821389e5a6803c8513163414440a781e603dc0534e25844a041c0174193832600ba711c4d709a601fc32a83c490bb))) (q (q (ReplayFast.packedGroup 6 0x2bbc43989fb069a23a24bfc6450c3625fc30c8a6318b1270e1a58b69019107062ef81c093531aec556443988720eea4d3c6d705fe2bfa4a2c2870df923a6385854310b519f62a2867d0db923860c182308e171c2c36e48c59492297a10bc38d07121b9c10b48bd8a5a2bc42b5473d8c32298c35946f986420ad415882cf0341010602086f8883718cc66f436f847a106a188c7990306248402e8a8518bd008e15f802306222a6403482a70d7e0a1414384cd09960edc1d480f50dea0dbc39e82610311009615f830f076e1c0c11d84cd0992018401285368eff26b4605877e916317d42da45a187fe01a42d08c38915f34ac26643b1928a2d2c266843f0762248437e82871531220e4628b8090bf004c03744d5805613ac03f84d51c460f523ecc2b50562066c68341e983d2339a3bfc4ad175a017a384c1e915f1183671180748ae71ac42b986b28b1f12842f886b68af300b4015857888bb1bac5058b84841709e4105442597622c8442d86dd0dbe106e11a843683e70bd44e881f30c310b96068861883e70bdc068c1f903e6034401e841b084a0b9221bc60b0c1a163c21b845d0e111ad62268e008b830d5c2e0438b84f20b3c1c5468d8bd61aba308c2cf115d141601688e91916134a25ec8bd15f111d60aa84eb0ece36b2217c5e91acd0f3e1f9871516ed074604086c905fe32720e7c2791a7103de07b831c800f001c39d416f8882132207fca5d134d017e4668c4110e901362f388e1009a270c02f8a2f01fe33945f040ff8bce238402f8645079e277430881ce80bf01344e183cf12f6179c45884ed0b7605dc69788e10c422f8402d871b01fe017c672822b02de0bdc17f86c917e61f8a0b7c5e711620f3c026897b17c2270c02f8ce510ee1cd4276871b0a1a256a02fc0ff116213b41e7804d12f634bc02f8be10e36270c4ee8bc3039e05bc4d484750d1a0be207fc0ff009a0f3c4bd89c30bce2384697805f17c222c4276871b0e6a188425e81cf19ca21dc11585110efe1fda0e7c04d0bce0f3c2dd83e51522071c2e640ff8bce22c427683cf009a25ec4708d2f17c21c6c4e187350c4203fc43b822b0a22141207fc04d0bce23841e7805f17c2270c39a85bb1ade05bc67281030da62a4437981d1039e0e2202fc04d13860f3c4bd85e70e6a34bc47086210cae196c0b7842f00be03fc17b85058a0a1fda07fc0ff17c114161018d0480bf179c47086570e6a013432d83cf12f6270c697862116122f842ac8ce510be017c6f087f6885f179c470865b0e5201344e183cf12f622c42768d2f0b762f8467283e513ba141469d842f025a2c22282cc7d084a1ad20b7c10717c101362f388b109da1cd41e785bb02ee238431083ed009a195c394864502de06540b885050d6b136c38d8e2505f5198629d8b0914a114165888d0f0d6905be2f388e1009a196c1e78b930fb101362f388b111c201340b583cf09b6020c52a864d0cc213b400e8a910e6a16ec0bb816f0f9e1bcc613899b110505be04182db0f0a040c712871b05f61414216850d145901362f383cf009a05bc5c986a895231cd41e785e711c210244ee84691ac505be2f383cf0b7606544708d6f09b621dc548404d8bce22c4276801d079e34bc2dd88e102de1f643c2800d009a35bc5ca404d8bce1cd41e788e1009a356c2e683e7185d356e3448d630b8a101a35ac7d1101220143d186b51001341636482ff05ea1dfa5fbc18f0bd22fda67fc67f0d65339e26984d70796339a67bc01b03b6371c0d5803d171701d405c474197361d0252dc6210cb6275c6f0807f029e296c3f642c7858e239461d4ad984f2380c3c1411f84f20e2c45b8b8b023e22424f4c6c9010627a229ac4d709a601fc1e88daa887b26bc2b286c70d962b6421e8c20849b14d436440a98932127c3758cfd113622dc08f8153049a02a2677c63b1b89338e38a8315124106fe16681be998300d43ab46b5858a1b2449f8a07063219ec33c86730d6a123a653cc2b141d286616a8a18992709e46624ba5876e31b235ac52d1749118630d8bf90d6903b623087de819704c405d4043808603b406548af915e25ec1e6889a929f2f0c5ae429d853a1efa28ec3b90a3a253a618cac515092a7e2a68df710b51dee590892088b7116c38a8a9e848f1234013877a82e7091c0b943a1874216d23a6c74d10b521be030806910dd305e1688da697e7360c15342b380fe0aca5eac64d0b6a1e361e8893085870b0c3c642b385aa0aca469c3e7092e102a42ecc930932127c42e803c829719d442d40b982962ff405c457989d6311a2bbc5770af2234a5cac08509b511962328920970b22cc67147638ec6216a286c53b0a1a29425b1c12d17e52ca631188129607236c36b4099866e026436b4af9801e135a570c95d0ca92b065fe8cae952327740074a7581023272472c08117a916e66bf8d5511ca128a111c3d10b710666111819894af00a46d9479381061e4c01742378e2a08da4abc83f12ae1eba0b0c1610f8d16e632c85b8946f062c13981d8809f06340274a15970234824fcc5cf1b6e1ffa4e9c0fb159926060f982d680bf003401b81ff00be136c548841d1856041c6168346923318cc318892091ff065429348ed83e200ba474cdf5005d22363408a369103150440848578cb622d241ac91b101501de03b86c68fff368c53a87c68f57) (ReplayFast.packedGroup 6 0x307400681cb0346265a0e5c03b04a20fac2e641a390a62954136803700760bfc37483730fee094c49687f281830bfc3f8885301821ba437587f7138a1fd2060c0bf002201e43f487f10bae360c52a8853018229b413c82a5007a04b42c183df08fe1fac1db83f481831fd417f87f101161fc442987f5017e29544598339064e03040d18351132e072c115435186920d8450f8b37025a1fcc184c4110a1508ae42987f500f21fa43f885d714aa0ae40ec825514ca1fcc6b981dd8ce61a5a060c853064e1fd452a81ab03ee05dc0ba8a65040102fe17f87f114aa214c15c853d06fe0d4412a827904e60e043fa808b067602fc0d581dd02ee278406087ef03ef214c4a58a650fe503063fa80790fd2175c245894b01821fca05fc8530fe20bfc3fa808b064e0cec03c87e90bae07f405f87ef09161a6c6b980c18d3219c460940bf90a61fc417f87f501160c9c3f2899b116601e43f485d71b060ae405f84eb0fd63474060858308fe1114226850b0a8e28b443e8698818301e43f487cf0a76252436086e1159e01844d58ade817f02fc5ed8580811727143fb40799b06295442982b9003603042f7807901160e041a840799b06129c52a8e0b0bde030440e87f50fde1f3c162885306c6194402687eb02fe2f2c36e856715ea01e20bfc33b045503066c184a71c16214c045814f029204c440e87f50fde295400d82b917b2159c2b487f308fe17bc29e803d07ce276c20584ed179502f650f87f28117360c2538a551c16214c04583dd0612139c27681f68117360c52a85ef103a129c00d82b9011613b406080391aed022e6c184a714aa20743f785ef00360ae43f58d1d017a0aec203808b074e05fc4ef48a9884e186240ecd83094e295440e8abf10a6197432b86211611197645485f704f21974359481d90a629546c188a9057217dc00d8279103a2ef2454c6850385207600d85f71b4a197624b81c2895300043f244a794aa214c15c801b09de24040aa80c10256015c0458b3d0a1d100e373827916d6197446d88b31431032e06c8510817b1fac52a8d830abe11fc5f580bd007212a400d80cb024e2fc428840cb9b06100c045805712e2144a05ec55f17d611fc3f587f51b060ae440e80bd08da129c27887e917e2144c4f28541019623aa253c0bd08da1fac23f855f17d6207452a8d830036100e3f582b917e215042b481311aa2144a05ec7eb08fe157c5f5881d14aa360c42982b9094e12a401e855b005a006c13688a9177a100c05e89e517e2144a454c55f0952129c2258d631162295240ec08b05751d8e25a8b5b1bee2ec45bd8a5d115108d625f83ed0ce61b7c4a6811b18f6162431185a31b1a224c22c881d046a1d8a6b5c6f30da535862e082f69ab703842874243848609442b945c999ae17222a5cdf70a95355e0a6889084171bac1054d2f8bca2cea43bccab10ed34ae06f85530a1d345624c84290b05341e01e8d0581be0bda67bc2db0719339e2f28e0c997f32fc0704cdf949a00f246fc5f30dd609e40a688df1bf92aae069851287470e8c5554cdb8a76143a4f9c1b10b9920ee15882b503360b722fec6c10bfa1b720edc27903b620ea343c5e90d0e06b413785cd0d6611ec2da437b809a1ca42f28cd7185a29bc4f9835906ae22440d88e0d08d611e41bd86ae93e7179453789f319ae2c4c17b80d51169078e0f18ae283cf08d40f34cd7879216d238bc5e90e2d32a63948c6e992b1ca463a4c8b81c232ba630c2b1055e317e043874c9573233455c4c398a7e10f2207c40f0a151d3617d8d210e9930be01b874d1225301633c85430db926662858cdb0a21236654589991a2a143a300c4ed11b114ae29585590a1d031e30080c716412ca640b8b2910292fce6e587cb0bc620925f0c9e710612f0e18186c5102e25b44094aa3862a21ca2ccc51f095e1662536cd830b3a29524cbc2b91546360a0c5cc1b07ce006c250840504ea33dc113818b0d6601d405c88908fdb05442bf426789d6265a0b6c16d04cd15761428a6c823f17b408f410d8a820432263c6bd098d0b1e2f482c685cb2f3c17244f989f21572004c4f90011002e27c800a885713e4215443189f210c22abc4f90aad144628887ec8a1f143c3f640dd81ba1fb2070c0e10fd9155666b87ec8847108c3f645098a121fb2069c0d30fd9036606c87ec81bf037c3f6441d883a1fb22a9c5550fd910a62a987ec884f109c3f6442188521fb2208c4210fd900ce28f8032823f0b3c08f437f86fe10425cac51f18092b663618d7c87ef17dc56c430f88da0fda15fc2bf061d265e3728996808f13a402349fd8be627f20dfc5e3037d240e1668902951b178c5464721857e1c82489c9130985070e2f781c2972700b46ce42b389da0aca469c5eb11a52e163428ca896ef179c6d046518bea3582204c5e7081103460fd80d0898b19446ab447b873e11ea1e1c3c309892da64af88eb0a5e14b45828df702222b0a285c50b0fd9144e28987ec96131fdc57cc2410d8d2bbe0178c61113a32540d041db83b60b5400f4ab993f637dc38a4aad973e275c400449b8936101a172c2e50c350ba66f58824818f031c174474d82e2374a0f3c74d03cd2a463098b2688fb11f401e4a5f97023792502ca05005d183630684d694a305dc5744a4996f20492505c2bf157123a618982bf12361b24297852d0c66)) (q (ReplayFast.packedGroup 6 0x15961e58afc8a7b205c4a5881289c31b4c443832d1331129e20e800e890326dc107447382362eba223c46f0e3614442878447189911be26b84db0ade111c285446d92ea0f4463c445d908220fc4958842888b19a420ac02f09ae041c36b4403805a00ac4ed8655064e02221fac3c113b90f0e288888905f10e2636b89db0ca6036406584730b8220f21c1c9db141e33621aec6cf0da608a4285835d0a1d041624c8a39112a041423985828703003451c8895005610aa0ccc0831bb617a44bd83d1079200bc00781ab03310b8e171884486ff183c305867908290dce61b800e86e3104430e436f85ca219a1b0c32106122d342e08d0686ab2ad430c435188421862044c3090822303c288850b024e022214dc4270b81076614d8d530a15063e0c781ab03b10d160d58d28864705540f985c106760c8c6a2433b82aa092c2088c2d00e200ba125c24b007a154c2854339969a2f3c30c8427084210442e0803d185a27c20a5c67702950c2634488a8854b0a9430c405382aa13bc02942e18c323644152c411005d0a6e66b899f1ab50a6606f868105c90a5e36e89510ac90a3e2d185ab0b1a0844482426d9a2200ba115c01b0bee2ef411381e08417053c038c0d917fe042403884210a21030624584ff0d3619dc4b6852f0a5a1bec10686c880a7006c5098a2117ee014c1f283c281170404287407981a6143a00ac4270a15004652a8011002a1fd42f9885304f201e4060855f041608ac33886b305c2082c52a8011002a1fd42f9885304f208ac33886b308da03042af807914c611fc04587f717be142a115c93f0181082e060808b002200543fa8d8310a618842af87f714b62c22060c08b0fee295400880150fea214c13c87cf1b060ae43f78d39041630b4254408b94aa004400a87f50be6214c13c80790f9e360c1b182b90e26195c201846f01161fbc3908155018234e2045c55f05c1005600a86e10022214c1b187cf058a01e43f4801501161fbc09f87f7143e1fcc45c853b141e142c20888b2827f238c2458b6914022c1436f85450cee22f4561408b802a00443e78a5501161fdc50f86df0dc21fcc338853b0bd200043f285470c86284401780bf81b2143a045c853002a004440780bc802b0044429808b121e004404580790fd217743e782c514aa06cc42983630fde122c705895f11d603d4087813f0e721c1c2f4894d002a1fcc1fa864d1721022e03c87e90bba1f3c1628a550366214c1b187f701161fbc24581cb16d1022e3fb83490f9e360c429836314aa0ae40aa808b00021f9405f838904da253436e8df70fe619d447a810b023200f459e81f3884e0456214850a817f1fdc34780111b06214c17f8c2d0d92188465d80bf0fd62cb42088962817f13ac1918325188d022e3fb87cf160a000408d8a550366214c1b1808b163a05b41aa874b0ea5022e36d87f70f9e00043f2811b0a76360c4298155069201e43f485dd0d1e00441b182b90d2e1a643108cbb090223d4116808b07120bfc61685790fd62cb4184408b88fe1fdc3e780010fca360c429815501160e0c2c1408b811600f434481f281172d6c682401180f21fa43e78d8310a60ae43f885d7002202fc3fa822b02aa0a6c1a4838d07121ba412a87f70c6a1e6404586db0d2d022e3fb86350bae1a6c243808b1bee0a6414b828f06362db42d28921022a046435d805115090a6e6c188530456055405f87f5002201e43f487f10bae295414d86e9198a095436c86210d3611fc12c429b8dc2154405f87f50f9e01e43f487f10fee1e6452a81b310a60d8c36f867711aa1c543a9885b0c6a175c0b6869b090e21cc18d86c8845702fc3fa801100f21fa43f887cf058a29540d9885305721fbc1078131869204c2107ce0b0dc104c624585d706c6072c4af88eb026203d4087838904aa1a6c34c86390c6e19dc46241cb8a8a150c36d8699041e2c740d1ccc102d902fe05f885306c61f3c1628d830572004452a82791a721fbc69387f703ee05240a781a30d02072c3d541f78a7e14643a041a38fe2360c15c801110a6295413c8d270fee068c03c87e90bae1f3c3108a090d921fcc14b8b988397360c15c801110a6295413c8d390fde349c3fb85190fe215d43e78799140224843a5800106c619c434086df0dba1fcc5a1811b06de0d520d1c7f100f2360c15c801110a6295413c8d390fde1f3c69387f7058a28041b185750f3221cc39b8bcd034615a423f88f6834714ec55a850a817f360c15c801110a6295413c8d390fde28741c4401194aa004405f85ed0fe9030637588b306760c9c46d849f18fa2ed4606845c817f0bfc3f88853017e022c19387e500f21fa43e787ef058a214c1b18e0b11d62bcc4658ad707e62bc205fc68f0fe2360c42980bf0dd203045328c0707bd03063e780790fd21fac68e8949053607da05fc7f105fe022a008c7f11b06295442982b9017e03040aa8149029e0e141b883810fde0044448859b13d6236c1a240c1817e1fc46c18a5510a603043f781a3002223241a48a5510a609e417f80790396355445984e0839729544298279131227aa008c0790fd200442eb81cb1b05068e03c87e90022175c6c181a303971fd424583f5074e0edc3f584db0162134a0d1c85307060bfc3e786e70fee000449687e50fe6380c61640c18fe201e452a88530572030413681ad03b2) (ReplayFast.packedGroup 6 0x12d452e80030ec507a604281e885e310841fa41e98052002c518853b09ba2204687850f06962562042c085005207a43f7420f847a1b6c25a89ef08e6233438c876d16f6000e001839b0a0d07a60148b3716b608f436d82df00ea0fb425a8473119a00d43ca81e90bf634c439386f283d31fcc25a87630006104c2834085805201d40f4895b041e002c1788c2b06620f2c30084db0e36021429542f18e8208be06c82f6841f34c437986470dae0a8461541e9801614ec28780d90e8230ac1e58660823b2c344cc407b907e175c40f407580f601d41074107867e2042058c71d0ebe023a03dc07b00ea041c014800b1776191c36b82ff045e0d044ce821b044a07a426d84d300b613dc05880b310f21a840f08b1117de1f4442982a680f700a403a83f909ee041c03d84db161a0cf203dc00b0052214c1fc84d100fe236c51884dd1a1e0a0c4d34075820e00a408e86470dae30ac19882a1166e2d6c1a486711bd201d403d84da80eb292c03a84f709a601ee586807a8543104414c8510823b00a408e82f109ae136c27b83a70136002c4298b3716b61b6c3e787f30fe216243f485d70b4e289c31086d705fe0a8414a8a7085e300a40058853023a2cdc5ad86db00b60bc404d807f0e820bfc15042f180b600a4005811d09ee134c1d38853166e2d6c36d823d0f9e1fc43f387ef0fe62d2c2a587e90a2e19e463689210a361c1208ec00b0052041c13f88db0e82111426b84db09ee2c3440783c50a16047406f80e115ce09f402b82f108df17b420b4445805209fc3a082ff00160c1c04d805b10a6382c150441783561732150c7f30dc21b746fb86790f9e0a8435f82870fce0d3c39584e2860f13dc38d880f09a509fe06c880f1a81041e13f80290de60c1c36986cf0caa041c08084db161a1434518430780160c1a13fc0290de634c42fb80290de634c4603835c84cf151c53c422f820e04040e9c4db161a14420dcc61303f211f2014c02909d606e40e986e50942161c0a888db1149074e0dc802909d6002c008873503a608bc133899b1886016c03f8abb13b5099e3008ae118dd08be00587ce83a700a4275822f037200a42758c430c02134c615844507821b5c113821d03a601d20dcc1b904ce00a20f4cb0d0c3906e601484eb037209fc0f4800b141e2694326859109d6310c20a807503e2320c30d427f837200a4275827f136e28c429d8b37065f2c3c285427f89aa276c61584eb0c1a07ec28241b9805213ac0dc81e9045f17dc1fc41e989a614d41e885ad18dd06e601484eb0bee134c5868c070a1500a60dc84e900521b94250822f107100a6005841704fe06e4274820f09ae1c6c0148107065e02140f4402993b62ffc01481e8882f09fc0dc84e90016135c38d85110a1e109c29d8553007a28c42708d2084ff06e4274800b0bee134c26b871b101d06e60dc86e516ea26dc370853b166e0d720dcc46f04fe06e41078c2b10f62cdc3fa8c3508660b7c2fd84b516b6151c5d88671047a052c6b4875b1a06105c30c41b9801611bc13f86c313b61b4c59b89b701d2157c25f85d50fea135c2bd8109018612d45ad85471762140c0a581b90ee614e22eac71b0adf24cc59b446f8bee09fa1c1c9b5129d09fe005827f0706283c32684e1146226e429d86710a1e186c080821b06810e0e005838309c228c429d850f0a161c6c66a438384fe1b4c4ed846f146214ec28783830a1511be06580d9161a3134287427f8016175413f4447820e040440784da84ff11bc005801f05b21b4c36b844702d6198c305871b01b237cc26d89b70ade0f242d685b30a1610b401d827f03c21fd450f8cdc8c17143c4078c4c88df002c23785d5817a13866158447110e25bc583851088df002c369846f0dad079e0f3889288df111c334821d0cbd0cfe1a58800867b3424285420187f2182c26b41c5811a340a093c34b100d002e100800b065a049c4db88b90fdd049e10081c516e61bcc005833d067e10442858511024e2232100c00b038a0804196820f936e2cda100c33d065a10444cc8200838b002c19689b7038a083a1fcc60f09ad07162ea800b067a0cb44db82ff0dce08040e28b9c8403136c23789b0838b0cf41968e070c1e2664270856f083a143c0078c8f144600dc100400b838a349400541c580161ce43a58de30d46135c26d83f9056a0ac416e81c50b991d2e3a58d6a901f1444545850e8e9713a426b473981061ce43a0cb031ad51ce60058083008e002c27487090322309436b8191043a288a307c99911b2134a0e9c913024a00ec1e941a1856a064415a81971a01002e0d08a0f0dae2dcc32386f30ae2276c04180290056183c26b84db182215ec2b78b0d073e042428581d3001600dc0fe8d9b0e4319c45ad41d394be2e9c68081c503a62a442e64713900212c44bc470781922a9436e46e78dce20544c188168dcf151c59b80c91992260c4034115884604520d0c1a10dae17545b88e09145a14ec2fb850b1112197a05ec9b70179197e5df80bd817a1fd22fbc547145906862fb86d70da61bcc46d80830ace197c0d04699936e22e22fbc6d30bee1bca207c53b081d159604085648ca727245c44643897a00ba307c9db01060ad4158818d05b9182e2088998834302045c784db16ba003470281a1190917de32b8c948af30cb447386d311b61bca2b3c4f709ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c153418796821ff2078c9b911aa1f9c00889ad122a08cc1b487cf06021f92076c5ed08c102f641785891059022e2c1804982ae143a001c049000628c42a3853b0dca0d72024cb75000501063f485d70fe1008e56a82468007012400180410c9a008c4dc8a310ce214ec30c861b0116179c6ae8a1107422d5c01d842a8117193430d86190dae104410d808b005d012602080030c9a008c6f383cd194d010605e85f70046000c02087f5184e1fcc50f834901d9010636b87b51bcd000e00189b90fe21f9c00188ab135a01242fd802307da002c0208547166e03246fb81270ffa19d40e24041801626b43fa86750cee1c54020828d10a61fac256828900c101064d6802300921fd40a5873f0cee19d433883ed0abe0a94078804101d2061c00840418e2a1ddc4148040830f1954109802d18e903c63fa82a5135a008c1f6855f0cee19d438a877702961cfc4db80f10d26010611783b915aa16ac2d1858d030d000e024800304be002c4068817095a0b7c33a86770082161459b40038006097c024400384b60b7c024802307da19d433b82a5095a01042a38ac70a9a2cdc380800307c50a262d08828838b052c3ad854d166e151c0e2425b8092002c643825b04bf2d6c020425b94ba26b42fd8041122a0d3459b41878d36264412f81868093012405e41a18ba602ca034c58910d5012602486c30016157c01180ff1a9e214c5f08b2907da068412d8847154e18a43138b531c32302c43a885b0e2a2b4454c80690e7e1ddc1538285091a229c0c4425b895a18e431b85a10413386460589ad10e90686256884d109218bc316875f14e6168449085370203151c2a540ff85be1fd407f880d102a204c3e984ad14ce14f42e88285030a02ca07fc7f507da1fc42e881a1020212b434b869516a6096c56a80fe8203040441741a19b0e24bc42980618ba20afc25686770cea174c4d6814b0e321c541d8806900c20eba07fc0ff046d01264738049154a205440b881303420d2432940498c42008c02487f50fe61fc44dd87b883432a9436f4049936a0cb4005820900922cbc0d0874d031a00bc6ac85f701c2113c4ee42098bde0b4c64e801b055e31543a6822700e62f941f283bf0935079e3608d131141067e2f485da82e3104463a404185da1da410482130aa610a419880d91c39008e01187e6806b12b438e895512920a240204023804605c401a89b70016079c5ad864d069219c4525861905ca1da465588c715d216d42f4819e82e300d43fa8d3d069a0d3c0058171054a002c17442ed8d160a56344822505290ba63f487f11a3a0edc56783ff05871c544148dcc854b002c3f542258aa600f20b8c6750db6052c38a81710fd5071628e8457038a25520b8c7f10fd234741db894907fe2b144148224806b008c00580350dbe1934338861b0c3232ac574821902e21b8429d8b370c9a0d4410985550a1d00d601a86de84130a543b48208852b1a2c3448283807a037c287426782220db2117c48d16be1a6a01ac00b00461fd43f585fb045e1fc43f480350fc908be3388b370ed223e4104422593561bda109c655054908262858411084230ac0178d5b01b22ffa0f3c64d03e61b5c12584111855008e01187f2806b0edc46a8c0b0bba12b44d683ff099a00d442d871510521d4455486f704121af417689aa80cb1484032402380461fd40b5c673137104064f3882d0fae1624435818502fa02ca012c831109a21242c480248047008c3fa80298bba1fa2011c5f70fe6008c613800b0fea253450f834901da1b5c615843305fe046c33980290fd612b456781010faa202c4298dcf1816216c43983ff00d22aca080c00b0fea008c6138a1f069203b436b8c2b086600a43f58acf0f9e1f9c4a68a1f023619cc0f340ed82d61b341174029804617dc005832d11ce198c0b580d90d5a1d346298ba1055e01f416e402385be157c00586c30052008a056cd3d0b4a251c174402381da214c109802300ea12bc01286bd0b1214742a38e19102a2a7c5058a9910e5009605686c105d2251c14a8948804734f407688530202162440a8823109a20bc0118024842734f40768813108e2084424882d154e27d44d68e1903cf302c0118dcf10e904060568b2905d22f844a383b7042631c425684430b4214da056cd3d0b4a06140be80ad0166208c37b882e8167253450f867308b2046c0f340ad9b9220c203ac82f130620c2024ccc7010e22ea014c7f1005216243f94029801634f43f8832d0dae18842d281770bee0abc5978029180e382419686d700160124056857f089a1294234850a80932e1c6638d5a805302cc27a400b820200a411288110d32040411287f90052002c3e9885300920a0c03a82670cae17cc36b82ff139d099e03a80290de6181c1ae853b0e0d08960148075184e099c37941e9850a2512080c02900ea07a42338177044a099c08089230d322002133c0750cae32a2112c07503d2195c394800b00521f6c63787d1069622e4080c5e50cae335c2338729009a1b5c6d58225088e0404710867f0a1e2b9c24285cc83d300a403a86f30c0e309c0f4834b11a21c4a0f4c801100a201c339897d0dba14ec1ae410788e210aa042c05b058501d60058029010a01d41f681e904ce2cdc5ad8107047a0cfc3fc828306a6261c25a8a5d0d821c643b68abc867f08f436d80c9130e) (q (ReplayFast.packedGroup 6 0x23401a800317aa096c2f384f70fde23441a4809902060804498409989ee193416d800316b619c430d86190f0a2ba467c83d1116610ac20a821700720562046c11d006a01a432680030bd21c5c04681030bb602560bf8a0e811b000c5ad8671142224c2034c64d08da000a028c3a30195010e29f8a2a806b1fd43f8811d006a014408e825b008600442e887ef00d21f943e787eb15360fcc56b88cb0ba62ac41828185132901a612d8043006a1fbc686800306c6026c468806903660b5420188b30262276c15987e880d3232c4cd853f1bee1f9456b84b513de1c6436080c50eda2af457888ea80871fd4021806904b6091a034c043006a000c034812f092a0b44293828111fa05dc02d894b104620bc046894680d3010c01a800305aa01a424a8527050223f40bb87eb00b6252c41180ad011b1aec4a440698ba2010c001832705be00d412d801100d2023404c87eb0fe602543e7409980060b540d983270136234436b8289069204c44da83c3104613b44348df2811b01a416a81b3013625f445c8131041d01a62e88841096235c43ed8a35112601a40b180b280870b7c01a825b0fde02340018363186a010a046c08d0caa31fa046c003064e082a028c75d0005010e29f88b91bee23d408c8970806b1fc43fa8099006a096c51687ef119614fc3f987e5143e03fc3ad8ade806b1fd43f8825b0086370c04c87e50fde1e841f98ad711961c5438c885b0eda01443f58e0b158e347409c803516f620a410d405184b61fbc02180990fca232c56b83f310b61e840018dc31a1a0cdc3698e0b0dae276c31080830562136c1c383a70212168c05880c30d761af4562808d00a102663fa81a10132000c3f887f303c7287c339834903c6224a11cc7c50f9225343398d8d1256188c465853f09fe1d820d0c7f5008602643f8812f8fe610043e740998132151c081409982061fd400182df06c630d43708df70f42152447a40438132096c02180d4812b188c51a81a08087025412d812f07da010c3f787f50fca0fcc56b88cb0e321db42a087eb0f9e1e8468e88c1072a2dea021c5fb012a096c16f87eb0086040a00ac0150505010e3f785150a7e2e6c00580430dba1cbc0a5412f84b6025409787eb0fea37bc6c5412f813204ba0dcc8030ffa1bdc3fd412f84b6025409781b90c42000c36b8403116506e63f581438fe21f3c3d087e900ce2cc2081c003064e040a097c7eb028604bc3d987ad130a1e9a0a1c7db0fc226143ea412f895e2a04430823a812b025408ec25b01ab382c516409581aa025412d8e0b04b61fd400187ef0dba37dc37088cb0bde100c33888b313b60bc43d0811d02be06ac20b89e307ba12dc047411d8aaa33942878a33195d035604c80d5012a0fb412d899b16b62cdc36d87ef0fe212d4398876281ab025412d800301aa047463f87f502861fca08ec25b05be0fb45ad8b37041e12c206ac003064e0354081c389017e276a06ac09516b62cdc338834900060c9c52589db15ca0bdc06883f501a9025611c8099012902c64d585a2812b096c27b80950fea040c5ad8b37186a08f436d87ef0fe21f3c3d087e9096a02c44b8410389a6047426b409584b613dc001832705762d6c59b85570ce20d243b486d71be6134c26b89db1bea2d7417c8b0d020612ac1cf8095025e06e215dc003064e0e2419742398132096c27b84d7047217dc307423998fe134c1c184d681330264001405385aa014a0dfc239037d0a962a3883116b62cdc5638955047a118c08c8914851325342078d8c84bf12b43eb425b800629943fa8171145a14ec00186e906b9050e4a68a1f0a760d2428588691ab1001e00989030146050c04680068427370c4248a27109905c64c187f2827b24ac3f840f18d820a1c53588ae809721bc4d482a2804b0b74630400b895e14fc0b8400381e200940258003001617ec347813d0fd61fbc257851502e32e6c22f413d8a7e1fba078c13d004a012c2fd868f02e226dc078417180960094323867f0c3210441a88299169a2f3c61582f711ae356a09ec0250096191c33f817114f9010e257804280971fcc15280250096195c233897302ee0e9c109813d0fce214c4fd85410dba37dc3e78679057623045b2872a827b084c01286570a82239c518413b8b1218bc09d40438996010c3a3404b8fce1fc4152821304be012a09dc1810b49012e012868f00161fcc09d85890dba37dc4fd86791a3a0aec3608a530096096c39586f7027a116c2b4425f8a82084a030cd331abd009601280030de6181c03042338c9a186c30c878519562ba2030c7e700c2084c15287f50fe2000c2e882330a86120c1b342339c161b8c09d834f069a0b0a030c7f5054a1fc433b86750426018431c86370d2232440a58929150e15aa030c003004a1bcc5b9885300c21f3a10dcabd10fd084e00187ee81ff03fc49542099b0e2f1a012c003004a0df207fc4351b19009600186f3184e084c00186f30016086c47386d9185610cc123823301fe00946b884ad15ea096c42682bf0411096e2a0862f1572248210dc2130006002c31089b504360092123c83f10922f644234233954a33a207fc92f09ba1b72012c2df0f9e1f9c3f8802501fe08be3fa813597b21fca012c4ad1aea34f46c5802514a62bd41f885410269086e00185788427000c005882f0e9e20aa0e2c067057a) (ReplayFast.packedGroup 6 0x274c490870d0a821c740f4823d0b4a30c4151423d927e234411e817d126e2ec45b6424d8d921b1c07d8799049a17643e2823b0aea24843b5825b0b521aec2c58b7a84b705f42cb82911b75093636486c70f3208ec54785a30f8a1aec2ba88d1127e2ec411e8b6c847703ec21f89d30e1a15043b28395087106863cc8363001612fc3108a410c7e19fc19c88011a1e1eec4d785d9034108ce00180351622083c3e783d70f161b746fb86e104661f3435d85891762233448a4233800619c440483630c420ce4427862d0cf20c7c35f8584806b083c3e780350006002c107855f0f9e12fc6e1885119d61f2c0c189930f322c7c42680850c421b1c0cf8acc810b0ce45a68294806b002c25f80ad0ffe047400080850d8e1e6400086eb0abe08cc36482ff13a610cc1da8b1f034a1eec33f8d91005e054c68a8071149a0b6c01a408580161884520867f0c320ce458687bb09b6266c04242338f3200044c987bf10461fec0c18b1f0cfe281c19c8acd12d1083e3f8811d041e1f3a115ca630c31086e5ef87ee842f20542eb8992841f1e644ff820f0d8e148c0f384b516b62cdc239877a841f18ac0f3420b80ce1fa2100c9d70a32188414b41e7896a151c5ad88cd176237dc48a41c58bda1884520867f1615070e25a85470bfe117a0e0c4b502b211cc59b41bb90c61ef20d3c5d90f71068638887570e1a1d943a48183046209940dd81a7000a15742c68a3f0776169a046c5eb094202320cfc0f901f60a9a0c5c4e9094217b400d818b081a0f2c13641858c2a0b5a00bc0171aae300a04ac49902a60252079c0f3184101be009806e82ff25b431a86c901f630d426f8c510a4605fc18e89211816153438a417f8ba2084412e85ab0d3607041f788a282b3019c09acb2116b504c607d85a518ce084456640ad8bd613a43968cf1003a224446986d5138101be439870d0e6e1c8c64d806e80cf12d459b8b5b17622c8c11e891480971284346400b8fd6004400587f0804712b470c802314d204e2005c7cf00160474592804a80c304c432e400b8fd600443f88067026a1f3c0058061009601ec2eb852910690186001882715b6211440c85d700c2174c381894914a6079c35e858b141621ba005c067026a1f3c347811d0002012c03d85d70a522fd43fd87ab0d8e002c0bf404b8f3202b435e804a828700043fe413580221fac00180670d1e04d40a1884b08322eac36587ab0d8e0c642fd8c4116c1050e0338135028605643cc894100971aec2c6804a82ff18840b8c67f067105660a18067026a0fb400188450f1632d45f18e1b1bee1d7c3608e1917620e7404784568097162c173804a8287019c09a86bf050a0a1c08e8799175629ac12084c8826b000c3f187db06ca000c08687e2826309e416a822a81e30364504829881630b145d58ba9122e08ec36083a9050a0a1c0f486f50e1a0c6412640ad8ba61e645d58be9124229fc07840678fd61fc4098811d0f9e0044058867f00ce1e6408786eb015a324c5d9859a815b2eac3cc87ff015a04d409ccbb100bd04d647087b8826304743e780b100ce1fc404d80110d1e01140978799021f310470c8b390fcd02c608e8a410162019c04d868f021e211c2568c410d920c6418d80451c3221cc49084250f55043e08e80b100ce043c0988a410d920bfc18987e705aa073a098ca410ffe36246ca81a4821f2904033810f18360f9c0e186c906261f9a087ca410d920c4c396881512ee1ef2058c06704be000c3f187df0fba38640588bb10faa1cb43e98c73186502ce28584211ab502c600187dd0fc629044d986f6812b0c9404a40678fd61fc43e780b1002204743d0806701662eac3f38d1d021d02ce375867f165604bc059859b0c42050a097c6eb0cfe17ac25089c11bfe1e74138802f02a6291468a822481631f3c3f5811d14820044364831906361eac29889210fe21e840338b4f14fe133426380b0823b000c3fb410f86260712081cd0b0ff1031663980c3935a386461940b380060b043ff8bab14aa02b414e879905ce060c4908bb1119a08c438a40b18d823194142828714d500d62e0803d029a0e32001c003006902b625981831505000e483800281331adc6cf8497007902562e0838e811b13a420640698792155201ac25b01aa000c04c8034808720ac2578884806b047401a80430206266c0088069011a096c04a8b110fa202b4507800305fe22cc14f83cd14a102b608182330b7e176a04ac003012a040c0cf4069808600d408e800300d2283c45983d108221df2021c7f5015a010c05880ad8186031401a80b3006a193412d80c5162202b2062c0c50186023401a8003025e0d8c04d853f021e006c2fa833300e904be05880c5806a023400180c5012b19442fa8094818b096c0618035033e193463f40c38fea030c058808d013600d40018363009a14fc062897c8187030c01a80030c9a2d6c338861b0f0a1e3457440c3818614fc01a8069009a023404d800306c6043e36e80c58cee19d46c788eb12be1b8408780f515e1030e01a80690163096c2588b5a811b1fd412d80d50006023404cc337141e00d2046c08d026a096c3f7408d811a096c588809902061f9204cc0350c9a0264046825b162202c4059c53f0dba19c457b82328163096c056cc7f1001026601a88c3006a013404c825b09ee05c418384d68133))) (q (q (ReplayFast.packedGroup 6 0xc70742898006291a143c00317190a160018bca8507000c6eb425f8006182212dc0031add09360018d3e847b000c1a1423b800617e20fac00303e908e60018a02846b000c3cd423380061e1a118c0030cd508ae00186ee842f000c427420180061bb20f4c0030de1069600187e28347000c4194183800621420bec003068d05c6001866c82d3000c33741198006199207fc0f102e2030614d85108143192415040858a7e080201fc30d168d005e6dc802e8017005c34787cf001607a408e8085036600fc05080c1164a20fc0008b051402200c46582171042122c5dc81a50d8e218c3c440c180161f3c00b81e9023a021401f81b310ca174431a896d01fe1fbc06087e881ff18d4364831b160a174443281b3097e0fb407f85750e221c3443989210eae1d940b689bd0d361a5c0be856102961b8408c893709c503fe31a813102461aec27e869b159e2ec433b81a281431a3c25f824712da0284296852f160a232c013877501fe1fca01fc7f1000607a40b4855f010a06cc08e80170d1e1f3c00584bf10ca174431a896d160a1b24098831b13a6048c219843f09fa1a6c2d586710cee19d40b681770f0e1d4c21084270e2a2a14085803f07a637820b4c00b097e1f3c00b811d0abe1fc4050c5d113261fca042c11d03d2005c34787cf001612242c98b05010a05a40c187c7107e200c50088cb042e20842458a69034a1b1c29680a0834b188431d81a4842f20fc1788c7b1bee1b846b4834901c20bdc17f86cb0d9214b431081a590ea042c01a4183810a1f3c00b811d09122c140f4800b097e219431a896d04be1b244e9831b0e1a21cc3b281830466030427f8311029615145b44183801612fc1f6824c82d3000c04287cf002e04742448b050d1e002c25f8c9702d21eac500852d0e1a1d940c18847046a0bba0c1c8cb14022c1411c8183046226f4050c8750916151461f4085823a002c0f480170f9e12fc2af81a50006157c582868f0b2602144018d2b119e00d431088630d8e1b2440989d30866085a042c0030abe1224582868f0b2618d44b680a10d92274c219843b163e1a543dd8671010a085e3c3866f084e170443441a580061224582868f001612fc64b8a250f560c6c4e98123087e1a540d28aa6841f14643f741df93fe2c140ed81de83d3005c08e81db0f9e2c144ff81df896a151c6fb828283b718ec0dec5230d8d06ee59b8473030b37dc47a40178fe2005c3fa409d9a5600d61848e26802f000c04e8017041e1f3c00584bf0bda047401a86f10376061433f819f0c421fa43f785750479067e11586ae830b002c25f8a41030a067a081c001020506ee25f83ed0002062c0cf81bb0c42282436480cb01b20bfc5b341bb85e219fc5c282e105ca2f3c2878ce5092232ba0cfc79914821eac36488630636204440a823b0aea162451385a904b624820c5cd0f146100d62f687cf033e34ac448818b037600d450480cb084e06dc01e8d3b0ccd06ee2af800b097e29043648313042e1fa20c5c00b1a5622442f6818b09d212840248429007a06b41378d9f12120b640ef83fb1899067e00587cf1942067c4db899b11f2142c5868afe83432904364419f831613a425089b711f20126024857e813b000c00b820f0f9e027442588491026218c001884b033e1bc40bc419f8006212c5208621006a0004401409d8006005c10787cf001612fc04e8dc310a21f2c40b81830626218c36586410c7e067c436829f04622b3438685a703d231ac1ca409d8006005c005820f0f9e12fc04e86f1023a05e4126818590c61b1c408852d047905e63108a410cfe186c30c80e50bd6298c691846081cb186c3ce86b1047e09ea04ec55f0f9e002c25f811d013a02842ec81ba81431b1c43187990d921ef458f89d2813b002c2af84bf0c422904320863f006a32844cd86cb13ee2b32030c67f0c3617ac250804b0d6603945fc40358cfe0c241a88b4d179e08946ad40178fe200d410787cf023a1fd400b800b097e00043cc809d014215d4030817882e305c43248a09019603640c24179847a1fa2030c001013a1b2418d81b307da018400c8e0b0f421b846fb8ad316d9028600b87ee813b09b43f24017802e1fd2036c4210c3d005e08e800b038a005c03685d70fd101b600b85ed0abe0d8c25f86c700021e6436489930262274c35d843f0b5605dc0ed81ad00da37dc6f087f30a760052036cbb1119a23d461140358006002c10787cf097e00d442588490f8e0684588880304da02842f18003107e212c63d893f0d920c6418d86c71bee14b414189210dfe24dc25c872515da01b424788dd08c6027427340a18006212c424826d107e0d8c25f86c70a5a14bc36483190dfe1c943888757124220fc63d8df704ca0a0c49b84b902f22bb403681bd0142237451f848e85072ec4466887484db18840b88a408343000c3e3884b097e157c37580ad1042000440181a10d8e1b2417f83190636274c091843f151a1ebc0aa83df1a2a293411241a18c420214520403580060d8c10787cf001612fc01a81a11b86214467587cb1086060c22a879904be2804118884d12421c4438687910eae1d9433e81bd0e2a150c36e86710672188413689bc8467364c4de41a1806a2c4410787cf001612fc11981a1049a175c12f823c84db004c561425f8aea2c7c3e2423d8bae1b2436380fb0f32) (ReplayFast.packedGroup 6 0x25840b3805c8047008c0314029828600040058017012201340318219160a00a43f44063802e164c67587bb0f461fec5828acf0026046c09f816d10e60c6c03186cb01ea240a0b6c14b10b61b7c58e81be8237154408d41438016005c048814302da1f842a386dd09be19c449787d11ad2166412287d682db050c0ef821882871f3c00082190286005c5f98b050b2602443f487e50f7200a468e87eb17522ec40c58bab0272052c4908b1d0dbe03340ee83490c4207cc01a833b01be00b44c0414384320244000800b0abe0fb40268b0500a71ee43f585df0031008e00b8ceb0b261eec58285df00160fb40268cb300332eac01140018f9e000400b801903be1fd200cc36303660864048801905422c1400b87e90bba00a43f58d1d03162eac09c816d045a0622014c5dd0abe12fc0cf8cbb0fe61b1c364867313ea274a00cc091001608640d9855f06c60fb40268b050fd6062c5758bab0e6e006464d8d790f4100063e7821903be0864005809100a606cc1b18017031e00043f287eb160a062c0a1802902db1d540b681dd997607743f9418f85aa17a4122818f04e6098a0d2c63d04ba1b241088a3e827f18ec24386c7087e2a32019cbe70065046e56986e08123024408e411193ae1b1c28f882a8123004400b8363001602443ed87e109ba26bc6fb810d0fae01343ea85dd11d604440e5863d0d92083449e409186c6046c3f7800b0546013410c8b05119604fc70587e91bee024209fc7a70a822da208dc363013604fc3f7801700160a8c0268bf30236086209fc09b027e06cc1b182190fd217740d2413f8fde002c1b1804d0545046e3f787b90fd2122c5b4813f14d2046c1054219802e1fd2105cb051402072e465885b163221ca0ddcc3503b621d20d2c7ef0fd2122c5b481cb027d062e5828aeb175621ca0c4cd2b03e600f20a1c2d502aa0c8c517832500e102162a883530dc10176388870d0e86062402e86fc80ff0f4420886b508a1005e008801680a3146441540318cb62754017401780620b7c00b8051023a1fac28f807f12361f3a03fc4b50a8e23340dd4039808a1faa018c01700a21a3c4cd84b50a8e079c01885fd172e0472018c1430fad005e00585e500a202143478729009a005c018807f007203a444c802f0476062c10c84c28317224402687290bca196c44c802f19ae36bc10f8a5708f2126469d8b1280ff002c026872900a21a3c4fe80e900731f3c08e87e9041628ec05f4031802e26dc59b8050802f002c39480850dd601fc0a68031002e237c1ac8c2d19ed005e005808500a201fc018818b05b60474390814d006e00e437587290bca005c0d286210d920bfc1c9838d0d5604b452241a5809a179466b8a6f07d627ca00bc65b002d062e08e80850dd601445ad86710b3618846f040318e5213ac018895d13f900c6275804d0bca0084018826319ae36bc5c5407f810a1bac00587290316069411f8c2d06f6196c0a98a4d00fe00f43558a450a7611dc673817312b60bd211fc1a5001602140c582db010a002c37585e5023a2cec310865b0d92054c17f838d11f60e4a0d2c00b010a014444886eb0bca09e435b8499007a06b470683dd13dd062e44886eb0bca098c0188db882fb110418a8b60817f07040de407f85b60e4a028c00b010a062c695807f00a2007c44881930bca069401e80bf05b20764153823f02fa03642238d20847f143c28580d9189d07660d68d7a834b179424c842903b2143c39480d91b69014625088910bca014400e840919f60a9c52b802f01b2032c137850e80a3013444881a5007a1a1c6cf86450cb6196402841a5983e10a408a81ab1ab501fe695807f034a09fc05fc8910bca00f405f819303b205f406c80cb036e173469d817305f905f62f2865b0ae6090c135823f02fa0bd213fc5e508520766287850b01b221da05fc5e5017e00f40d686871c1a196c0db80ca817f10a42f280bf03b10696448807f0326179425084ef16ee069467d8a57054e00bc3f680cb04df10a421641a589de12842f28c1b00360f9c206803d035a1a1c13785b31b81064e69586eb0bca22440c981530349064e37585e51122064c0d2c65b0d5e1ac424f8cb083271bac1928d1519bd062e0c587ce80ff1ca4275803109ae29bc122807f0325062e254811c810b1fbc08e80850d1e14645cd81c313ad043e33f80e4810b0474005810f054e02143e787f311d21f9a087c18b010a047408787d706ca1f4a087c7eb0a52286c087418b823a002c39489fd009a02140c5829b04fd062e0d28001031506f648c81bd124102163f7811d0016021415382b306c60a641b182bf04822e6c15d42bf821a20ba15dc5410e150ace042800b054e0acc15d89d70c420dea15ec5190a7e1b746fb8b9b075a2454385843c857701341bd827f0cb50ace04284a917f50a9e34f8785152902160428363054704343f54299821a1f5a042c27900161ca44fe800b009a1794042829904fe0a8625487ce8533179433f82988287050c0d1429f8a760a760788513084e358214dc1e912fe19c434186dd0a7614fc00a41a58fa61f6c0d287d11942270c67040bf817e196a081c9b702050a66322873c852f3644502419f9a5607cc467803d0b82199a04ac67f0dd609e42f6859b0d6e025450440ed8cfe2d3430c819f14c603b2001c00305c50a560018d808523)) (q (ReplayFast.packedGroup 6 0x7d2051c265044e00040778621006e12fc026828b052a046417886c7092a027c61486c90abe13a405a8047182203ec269815f040e016c1d38123011f370c36486c70fca1fd456787a10f721fc434d83f3026216ac2c581b5011e028a025c04b0ff903be113800101de01345208037013e13a46f880b509a6011c15483a7042604f43f942a980020b3c2f781ab146d0a9e26f87e48543018c40084df108503be0778265806e050e0a187e481df03bc113c037043f1f9410cc0850fea061e56783cf0fd5046e0cb8aee81df000401b804d05e201e404f84e90f2e1c240f8819101de186a04fc7f501121b1c36480fb0fca2c5c1f9808503961fba044c6350fe101e6016808880c31254000404b89be20c201bc04b044200da02fc53b02360ac201bc079043e012c04f8061006e0b7402f8219019f25cc1d384b5030e033a10cca4104ca0864661405f8002012c10f803700f20b7400e809f00c212842f5805f19f609ec2048b7f146200bc2aa8cda806f027c025807900c2087c2f58037044e09ee6b68000806f000404f84ef009601e4030821f094217ac1138cfb12e629bc5bb802f032a00dc13940cf899232e201bc00102a201cc2bf803704f61acc4488bfd019e02ec1548108806f00ec01b84f884e71554407422780be061c661405f94821b244d1805f0d8d088631081748037000425084ef1aca0b4c00d8db1081a113c0b8407980f218840258175850e1b2203cc001043e012c6ed807914821b244d18cc302ea0a2428f83e082eb012c10f805e8173000425085eb09de0b4c00d8c1b18aa234c1f2817500e602e203cc04b013e12842f5868f0bf628c429d81e719fe09d433f83090c3205d42088079005d087e000804b013e013413982a1043e08e4110801d05ba02341e58d1f02e108860008221044e08a449d422180021594017421f813e012c13984a10bd6082c00e808d124a0f2c10f85c50d65087e000821f000212842f584e9080a01343cb4049800212842f584e91be202d42b884d3008e064416e8049079630945be85530442345a10fc221043e3092150c00109d237c4504806084e7027c02589b90ce2087600084a10bd613a4202804d016a06ac2378c2909a61e5c1fd89a082eb224461e803c813b000425085eb09d215c40248df1016a154c04e8047035622440ba8275043a15ca0f2c4a10bd613a420280b5000201340d5818d185205d40f88796818b154c555405f8d9203ec0628b9f0616203404284ad00be37dc33d81e5086d03163fc87fd018a200a0c3c2890a3e061a0a3c4e909422dbc41c8587028e13e2025c001013e125405684a10096184400e840904e618843638da9053300042f58d6d19f600bc0a986eb015a09fc68a8891007a09c42c74273800217ac6b68cfb005e226c06b8153167629bc0ca82ab0b8d012e000809f092a02b4025836314821eac36480fb05fe04bc00e827306160a34085827f0a3e148c417813512410a362f588911676270411c827104ee00bc01e844f08a509fe375814d0aa637ea139c05d0ffa20143dd880318820dac137c181063904be0008c031aae332a025c6eb015a19fc097804b0c4209ae6d486c6815b0004056828b1801099600088050f76200c2ec8bc084ab2ab44eb881081cf01dc31087e5136e07a4073867f0d6209545188a4f1101027e04f848082671f940f48a31110205e45cf409f86c6027c075c2a30fdd027e000804d092a1f943d083630d1e0fb43f787f11c161e0425d8575026637dc24788730cf2237423187450eaa1fcc273826507ee027c3dc85d901d501ae02e8b2d0a3e1b1c10a84af0ff22eb426586ff004e1c943ba8b9500d5098e28f863d0d8d092e0228830848700045bf89d7115a188417f8cd70edd08fe1758842847700042f98a96845b08b45cb87fc845b1b1c10ccb9f0511082e2b8800083bf01744018d1b063907760ab8582837f23cc000418f80c61fba0c2c06902de196c0c2818b80020f441e485b112cd061600085bd09b61e4c007849f083a044a034c00102a60cd4041810909b62e84034416f90ae00020b6c6df14f6106c3f9416788a2129c26d414389be1fd208dc0870a1d040e157800081f300046b6802e80c7017403140f5842a05bc05840cd8002142c21084110f2e30443258aa1001d032618188bf014e03244e18781173e2cdc31f8acc81930d2c5db40b5800213a438440b180ba2cb407b8b2a814f0c0c45f8bb70a621e0406489791b0a11941b4409d8002065c0c686428123017441f80638a3230e202ec28d000100a65d68c0b027100063e7811d00c6086401483130002214c02e8863016a361460586210fe6082c04e87ee80c70004081405d80520c4c00088530d9614945828d8500a7302c0dd402980021f9a011cc0b0fcd005e327841103e6092a008cd210311000608e80110001004e1a98b44800300043e7400b834a004c03180a70d9603d407c89028003002c0008143002e164c1b181df00331ecc59b84b50a8e15244668184801702442af80010286008c0058595002e00a410c8b0500a62fcc27a805d003202c460a87ea80a72c141f680528163018c3d484ad188204e45d889210cee37dc58e8bb9019a14ec644847f0c421ec4599803480c72b3c009813f023621cc0b640198032206a02ec79f0f7e1f0425980b1118231045d586bd0732) (ReplayFast.packedGroup 6 0x16dc2da8cd7033a06541e880c48217000403c889b0216048c0c58ba10b86020c4768b1a824700043c984da821700042db8cd7098a0654062c00f14ee159a037c81b0bc61f02028c00100a2196c0a986eb066a04cc01080b704fe345401e8271071e0d2447c8dfa80a317942da8cab0189004e02e8001024600340998037014e0d8c0ac805102221b1c36489d70dd6149428f852305fe20bc40d87fd0f82004c185806f037a1ea459082d102aa093c36f4051801a05642f281230d1e0d8c31085b5074e0144697810b1b52070a028c029160201420acc00d006e048c099802102b21b1c36482ff050a1bac05b84f504fe34bc32d81530b02161c29d86ab12b60e3a0acc123006e00342f283630c4216d465580eb018b17942da827b0dd634bc2a9814d018a180c01740f780ba1b2c07b84ce826700042f28d668247000401b800d0e52226c2f2827b005e0ef400087291136179413d802f01062e8453b81231a5e054c2e441238002179413d8729005e020c2b340d380021ca444d85e504f600bc0418ba1030a0ac426b82d109ed029e2f2827b0cfe1a7c54a8a9d090a2d5c64f85cc800f1ffc66787b90f421fa43f883ab06d615240bd80068147017441187b110be1f22006c00d148200dc0518d3d144a1b1c07d80a7134602fc6a18b350ce6253425f825f1746249c34a84fb0245029e051800d014e00dc69e83630432034a066c05d1a7a29045538d871b1e346406640a7814e028c00685f6814f12fc051800d006e34f4512836301a60c2c52086c7014e157c4e984330266050e3c18000814f00040518037001a25941d3822f08b9028e00680370146029c05fca410d92268c05f83031016204c5d2880c817f200c2c481b8814f029c051868f001a290401b86c70a4a1b244d18143173e0c2c05f880a82871fe408083150379029e051800d148200dc36489a30f56029c6a480fd800212fc2c48a2702620e9c2af8964814f029c18180e79016175c40940a381460d8c347800d148200dc0a187ff0f56034c364830d0616039c28f85230026206c0ac892081cf00dc00681430ffe0d8c0698a410d920c2c18687f3010a03f46a58e1901cd02de00086eb05a201640aa827104ee34541c6803d0252154c05b82f300fa2f720afc4190bae2d620a1c0010bda0b3c051800d148200dc36482ff026a1bac0e78ccb0716007c0a68c7d167d04d65208af8814700dc05187ff02860d8c0068a410d8e149429180d30d920c2c4908013026a1fca0a1c0a3026700dc3ff800d148212fc1b186c901a603f60068a410d8e1fcc07e87f0814700040068a410d920bfc5e280a281fb0c2c07d85890262319c56b8c0501cf2484590816c81a729043d586c901f62014401858918ce077a051c001006e007c16785ed04f207840bb800d006e010405140a78ff6175c40140a38fe62e643f8408f8d1e023a04fc7fb0ffa1e3c401400d813e050c006406780ce206a04fc68f001a023e2fd81e68117019c40f4051857a20aa014c51f00a100360478221001a00dc047809f0116028c3fc88070ffa200c6348c730051028e01b8d3d195a028c6a186c9173e2c5c1f980fb10262034260813881472f0c0518849199a058440940a38c6a20c440b8127014d027e0068037011e06cc045821917da034a045c001061208ac03c84a5013e15c4518853b0115027e00081ed12ca19c411a83d4811f003410f8001001a00dc69e80a30c421b1c07386c905fe2f1404f855f097e1f9418589d3087e10cc07d81230fea1a5433882910466136c210805b001e057c04740e78002003401b80a30c4206cc145821901a7017436386c901f634f440387fb0ffa200c57580cd876e0a3a051c00d043e003401b8d3d097e028c0da86710fe21fd44b6863509fa2e8c364843b01f624fc56640a38002017e03c8782801b000405180370d1e039c06680fd02661884364835b05fe17ec00682dd00be084a006c001141207cc0a8807d0212034c00681d70569034e50480d3007a19fc1f58555035e094c35285cc8267028c073867f0612186c5e880550a1e028c684405580020d4430c84110c3604cc017823d03e2015415a413386a2034c676855481fb07a40bc8076819b028c073867f0266342406640e78002028c01b85ed03fa039c518853b01ba188450486c905fe143c69b80fd09ea302206ec67f061218641a881b708de2d440d6803d01ba143a0fec0010cfe07f4504864b0106136c5ae8d9b073e12145a841fd800219fc30c861b06a206dc2378b51001e06b465b8484814717ec01b80af03fa028c5048227006e13d41b1868f042614ec07586eb1215089e56480008147000401b80af03fa19fc34785fb0c32186c1a8841117a2226c05182b5010e336c109c0370fca1b8436e8df70fd21ee43d0835314b224520fec001006e0b3c2f682791c06226c0fa8a090c9607f400f8c5d18aa1214447842115dd07f669b800083eb19fc1aa40af800219fc06481b50c922824325889b01062b242b381f309b61bac60881531b3600340fe8249015d06d600080790c360d445e8889d010623b400740c9800219fc14583548147000444d82d1056e01cc03e88ec806f00dc05189b7019204f61438b9c8193000405180c90442376a064c13d0fe218d4064413d814605d2064c037100e00dc0518849102e049c06440ef8c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x334c0178cbd00fa1812054c5e50dd602a424f86590d5d02a600085e509c901de000800d0096290c24a805708ea05543758021023a026c15c803f00ed015e000804b001a290c24a811d06c61fbc02b80eb0239015e00682b900ae179412180d280af0d8c03180af024d012e000800d057217b413c80570dd602ec08e80e5003e02a435b86b91122012c145814d09ea1d9a072c133038a271c09740bb80021bac13c85ed012611d42ce81cf1136127c4f58891025a0bca02bc133001a0ae404f80e5023a015c3f784f701761fac29481378f561b1c31081f48177000425e814280af04cc072811d04f204dc09e80570ce2224436f8349131a0bfc56c40578266039409b800d057213c409e811d148205140a7844902ce05240a980bb00ae04ac0b04167828a04cc0728137001a0ae4278813d029e112413c85ed13d605ac6f6815302cd05ae00081450266039409b800d057213c409e811d1482053c22482790bda27ac04f807302ce015c088851082cf000405d83851939053e0a282790bda1acc06780e5156a003415c809f026e13c409e802d040600ac099811d1482053c0a481530176015c24881618222144a0a9c11d148204444cc414f8bda00f40d68acb1c1a0d242358bd70a1a1b820a2c0010266039400682b9027a027c2f6889b028a33d40b841458002226c13c86b3094600ec63e82050e3e053c64c802e827b000413c85ed03ea380c504889b1a6d04de09980e5023a0324093ca410002271c5e2411b8002112c4b240e5800204cc00682b9092a04743f780e509e6049c33f811a824f1fbc08e87eb0a521eaa08dc00104f217b4701889b024e046c1f285cd038e0aba08dc2790bda380c04f81330002226c08d82ae824f000413c85ed1c06226c0998c5d03b236c44698485007a00bc0a288b7024e0f9430d83d90d4e1032093c40b0d4e3882090ce1f00010396000809f02660a2c1fb8a410f06000424e83cb13ae059a067c68509261aca04fc001035634d2033c3c712e500fe347809f007e011440d882d00ce07043c081bc818b0114031882a816f1ef43e283650f81029e30c861b01ca10442138dd918b1021626c800080ef01ac69c839111360d2424f825880d7000423a827100aa02dc64682f280ab10a4112404b8002226c67e8ccb18fa09446cc40378be22732009c0011bb60a2c093400d823a00040068055018a00dc025851f0d8e004c3108ddb024218ec3db85fb165a085426f808500d500de01b800d00aa0314009822b014e350c03b86c70d9203ec06789a304122cd433985dd19122e8c58e8068819f28c429d850b000210446a68cab0b0615f45498cd109e9029e000800d0c42376c0628013014d031602a8013018a08b40068055018a004c31080ce818b004c062817480ef004c03b40c5801a00dc02a80130c4225cc655833c80f307a448885b880ab004c02a8079018a1b9a093c0011bb625ec472825b089e007c0178199045220ea062c00100aa004c00680c504aa1b2417f812701022e8412241278026031403c800d018e350c02a84df02a5031e00085e9033627a435440c5800201e4009800d0c42376c053c9b70279021600984df0ff21eec605826110e215340dd407980020154009800d0bca09ec394802f010601e400082550d920bfc3ec40798002003439485e504f600bc04180e900aa00dc34780130c42376c4db80790fb2079c3f282ff16b618cc06381bc80f307a42dc405580f2015405380131a861b240b589a280f301540538079000200340538055002600dc3108ddb0f6e1b146528707166a15c467980850a9e0314312812380161f22062c0c5109a205c3e58633024e04da03cc01306f901560008013001a26dc02a8621145e020c26d85b317a50156000800d002600dc6ed80790612048c1e486df14620fac338853b0c3605cc2e685b100aa143a053c001001a00dc2f2827b014e1ca4017808309b60f24139819517422ecc5374139885e0002034c4ad0271004e00987f500d21f940428186827f2e8c18e41138c422be2034c01300d217dc03485fb054e079a051c0011b7e16d42de84db09a6003c3c982ab055a107c08940698002004c01b800d1c2201a431086c70d92028c2b8855f097e054c185813e82a700dc40387fb0f76002c3d140698002028c2b8800d006e004c70880690abe12fc45a816d02c2054c6df86c70d920f440178207027f274c3dc87a10fea04fc3f4416d8002136c26b85b1113d054e00680a300d2004c0a98cba82c30004007818b19f22abc3c982ab055a1074089c5770225054e00088b500f2048c017818b03e2170c58d40c58c7618c442640a38146004c1b182a08147000401b8013001a38445f984bf06c6054c36386c905fe03ec06281610b5a16bc26d8c17010628bc3f78a2d0a8a14b42b1854301460c2c1068807127a1fea051c05d01450586000805d018a004c01b800d1c22054c36386c901f60bfc25f836302da06545d085bb182e020c22786a904621fbc0b08a2c82db00040ac844f079216cc4b3415992ca0002085c001077a28ba062c00100ba004c01b800d1c22054c36386c901f60bfc25f8363021603140ac81951b7e2e8460b83d101061fbc516802f02c3151429685630a86081c051c70d12420c74391871502da19ec05141598002062c4b241538c42042c06a40c58002) (ReplayFast.packedGroup 6 0x2054c19b0001029e0c6800080870b3c000403985a6000200dc1d10001004608e800d0022000c347809b0086006c01c800101021ca45c087d88037000400885e51ada010c00d823b000601e43108073841e1b1a021c00100360034008823b000617946b6804314de25cc03c8195041632ac030880f019632fa021c0010c8a196c19580d900fa2e8445d402b956e0002014c0010c8a29842628c76803700a4015800d0022018400d402b8022000c0068029000207a46b2801b0c8a00ac0788037014e01cc5608680803700042f88cfb1ada2e0401780d900fa2e843564011823a02a400d8043001a00446d486cb0d8e1eac17f86210cfe0b942b740a586922cda008c00d014a0042054c0010ae2010a052c55f001a018452086c9014a069c3f840a5948201ac3f880030fce31cc042c0c30fe5004600886ca80bf1f042ec882c80231eac17f80f10021010e0218085000607a4006820f0d8e017c3d540438006010c000800d003602143ff800303d2259458681790a221b2436380f101271fc407e87f2810b000c0f4801b008205e457c4075821a2042020cd250001006e08e801b00821a3c04d804500e300042b887ea80b304040de40418082006c02c800303d20034088813500bf1884076405980020b4c51482ff041e1b2a020c01b00531a3c04d80450051006e08e805900360104000800d00c229042b8855f0366000c36487ab00d6017c4098847104226b418a84ad164630ca02fc05d00bd01ae41680bd0261018600080f10a2206242088a148037006c02cc00300b2010e09a8021801a0084015c00101e200aa010c00d01e20084021405980020b4c0068a2905fe2e0405081a080870bec69082f711ae0d7c28981290c2e108430a812105c100ae0fd8bff170219241b84029800234943f540218002003417f8b8101422b62001c00105a2003419080210562016c6e8891d11fe01cc1408029034601640308183000605540158983042d00a600082d1001a0c8401082b100b6374448e88ff00e60a0402c806100520554595807500570004015800d06420abc5178b791bd23114338898a8053000402c8061001a0c8414082d106c6026c01481f70085018600082d1001a0c8401082b111fe01cc03081551a5604542e0803d0e1e2b8a030c00105a200341908021056223fc039891d083a374401683c7074a080405280e302920fa401e405980020084168800d123a0c8415888ff00e60f1c32c8972804304740008021001a0a041b1809b092a0164125806b0fd50166000800d00b21b1c04987aa80b3000402e8061001a008414083630fd601644248aeb1b860b7c2998071144a2a9c09f407180ba00041b1800d0502008403080850fd614cc02c884915d61f1c6e1815505a20c8416f807101521b2418e820715f600bc3388411112a2d52054c001012718841b0405980020084030800d092a0a043f587e900ba370c68c83b706c6003416f80590a66024c5208a2501523622049c05d1a320edc1b1800d05be024c31a86c9155202a6137828e8127000402e8d1906c6003416f87cb06c21884364826f15510216000802100c2370c006828106c6026c16f8495010a02a405780bb012602e205dc05d001a0b7c41f8419109224d424586cb15d603cc2b540b9800201746e18363001a0b7c68c83610c421b2449a86c7155203ec18e81810f8902be412882116b225b2054c05d001a0b7c3e0882d103620ac14188310bc218d42ba852f063a1b22030c0610239024e00682df0222092c31d863d0161018600080210126003414087eb06c6026c030824b00d7147c257800d05be25b426488210766098c05840618002017401080931a7a003414087eb03660d8c16f806114821eac51285330a620c74066821117463624424406180420034000832102b60d8202cc6cb0d8e085400682df0c7e0edc07b404b800212bc00683210eb1008608e8001001a012c14082d10642026c03080210ffe02a40aa86eb00b20e341a48b3700d502a63478363001a0b7c04280c5007d021602e87ab15b210645ac80fb03aa162468d89390639012e000800d05020b44190809b0126073c08e87eb0366012c0af813680971a3c0258045007d012e02e8ad914821eac49a84190a6614c4430828e807f0004006832101e2219c1a4829f0dc10036006804b007e215203bc81705921f2a01fc001001a0ae46ee804b023a00fc3fa87f10c6a05d202bc7c1059a1ea2025c04b007e1f9410c811c8097012c0068a43023a003415c804b007e0214010805704d21f9202bc00102aa25aa025c363007e06cc025855f00ae04743f587e50fea04e43f880770c6a25b42e883ed0d9214cc298830b07e61bec43986970d361de433a848c80ef01743fa87eb023a34f43f8863512da017e36485330a620a3c1db87e880af0004025855f007e003425f82c7023a1fc43f287f50c6a25b4364830d0616137c56684330f05012e1b1811d0fde0a8c08e803f06c6063c06a80010516017a01fc001001a0ae402588551bba0004006804b136e015c42a8c3b023a082c00d82cb057200fc370853b017e03743108a090d9201f4624401b800217b469680b91412006a02bc4810097000400682b90096290c24a805708ea055403b85e504f62dfc0548685112202bc24f865912e60bcc1e3812b00e61812057c00102aa)) (q (ReplayFast.packedGroup 6 0xa5429d8a0d04fa28f4370890d131d01b6006800300ee34ac0c488cf012e07e40c5806d001e322a03bc003001a02840d9800700561b2417f87e70fe201dc1f6815909ee0a441978a0d119d01de36483150d8e03ec03b85750fdd01de25f870d03322b7403b40a1829e065a015c621006a065c5a680df0047005428888d7082200aa003c0070046290406486c90f5603ec05085230512147c18a882f02022482050c023148203243d586c90142008c06481348143157c03580a1021329043648085862a0212002c0fb1482093420c8b990b1208446338921027e1dc4002816306fd0326011800700060324072c2dd0fe204cc3f940c980462904003868f01921b243d585250a461f9c067c315124204040f340c98046290400380c9013a1b2404986c6807b03840d68115007903260d98023015729043f987f10d8e289c2c4843f00ed028600387e68047008c2fd80070042009c3f54021801a0184010408b8cfe13a405a88d3070101f600680030bd6043c16e80e48047001c0478009801a008c0504007801a0b7c1b18007001229043d586c901f601f404580810a4620b441780c90f81022e0018007001201f400e8a410d921eac07d8363001a0b7c045855f1a5601ac2988137041a08441468d890f5e1f1c51f88208117001c004813480fb000c52086c90f5603ec00680c306c60b7c02187eb013e14c409b820701561ab201fc0e311a61702004c5fb000e1fac013803e800f0034061836305be022c520807100fa157c05686c90f5603ec0498523026e081c003805b01ba03340ba8bd10dd6030c3a68c2f02ce2244004835706ea08e442e40079482000c36487ab01f6290c00387f280fb022c0388a4106c6003416f86c90f5603ec03e808b00e2000c00e800d0186033c1a485c106ae041427b88f9065d04162f58c1f11a6125c1f381b1080e134406e40cf801a01c4071816717a205cc0488159074e333a048c0df0bd6307c70683d307ca038203ec9d70a4601f40488841019304ec09b4071801a030c00185ed028609e40a780cf023e1704375807105ed022e00680c30d1e17ec33f809b1b22032408486210c9228240a2808301ba05d407f81b113a20e044eb8c1f06f2041404541099b2206545e785c102ea020c14b40c982f2032207ac0270ad903be07d813681cb19240a240a1814203c408882fb17a204aa03ec0630f8900ce52087ab00fa312a013c4af0a3e003416f80810d96132418b831516561b1c22080270dfe1dd43998117072e00ca055c0870199020628f80810d8d026e1ab81f902cd0206257851f001a0b7c07a86ca80fb149429185a51a3604fc0b28a7080ef1b1c36480fb097e000c68d81990b4a1b44386813f09ee1d9400283ed077501ce0a4817480e3272c0724023801a000c0308131014203c40888143005e0bdc041815c800704740018023010209aa01cc05d0f81006e0c08170800700e400180ef0023177c3dc4003801a006c00180110072215401186c704161b2417f807d01de157c0398aeb01f601c404d831510e61ee44a982610cea01dc0a5409b85be1ef409b820715f600bc00b8aa480fb036403e8151021101ce07d880d0f8233bc18a8acc8047000c00d820b01de1fac31e8c15004601a2038c0ef00e2006c1058011000615b431a863d0efe204a038c07300e200e425686c91c322b445758bb10156000c2568bb115d61b245688e190036157c00682df10261ef409b850104ba2bec34d8677046d01de4a1826680e701c401c801b0416157c001880d0f8220b436386c918e633bc4e940718072006c105855f0006004404d881710621f2c03b86c718821b2429983151c3201a437f8943135a095c0394039807203bc03884ad0d9238645688aeb176202ac00187e680e301c400d4039807205b404480ef80221fd2055cc0b19c50206105801a80e71cec0a040538a9a014a00dc01b0335010607784188037006c039801100362d6c10d86910fe9006e040800d0036136c02083d10b6604b2020c08109ae136c0c083c9021a05840558c8a8037000c008801b001a010404081d301be00d436482ff030e136c5e88b0d024a1564285401b8022003401c816d03060bfc088801b0d9635cc11f8519006a104406f8510806b188401a8d728337000c008817f8fce1fbc3fa87eb050a2e6c58a8c0b175a072a02ec05d02fd00060f18000804b0094000419980ba0a3a0cbc361000106561b7800083230dcc000418f833200020c6c83b0001062e0d48000830f24ec000418591e200020c1ca7500010606441800082f712f4000417987ee00020bbc709000105d637c8000823f047c00041718fb200020b6cddd0001013e027800082d727e4000416795c600020b0cba10001035e06b800082bf1314000415b8d520002007c00f000105566f8800082a7225c000414f851600020a6cddb000105261498000828b297c000413f80ba241209ecb93000104de02e831c82672f04000413199460002096cba7000104ae612800082533064000412780ba3082088cb8100010436514800081fb2e0c00040f7937e0002079c97b000103b6477800081cb1c7c000408381060002040c081000101f603e800081c7219c00040dd856a0002066c2b10001032e1948000818b0cac00040c38642000205fc2ad000102ee0ce80008173064400040af832e) (ReplayFast.packedGroup 6 0x1ea013c043004e000c021800d003e317404f80c301e207d414e80e305f628241ed861514662d8c1d28120805b00340618363025e00b4019c68f00630af43f7402d801a030c097800904da2be2013c00d0186000c0768c5f019900260048027011e1eaa013c00900e21a3c00085250a46009c073808f1482033c36440278a3201c400085cf0006003401387ef09d2128405a821d080a029c0d58685086207bc0a3869d19020154017402783ca1fba004c07100121eac0388003001a002452084bf0002009c00f80e70d920bfc07d83150046037c06c802d0abe2b34219802f04ea05ac0d5803c805b003403880090046037c44880010b9e000c0f484f7065e15642ad8477142e049420b827503fd009e03880010b9e003404e81e90d920bfc01180df1122009c26b80cd01ba136c1fe81cd0d6d009e0068083004e02bc053802f01c210741fa4027801a037c44880010b9e040c04885cb03920262011cd2105ee235c287401b8002173c001800d02be191467d8037022200bc16e80d68033000c0068087006602fc00085cf001a032c0628030802f00d43634015810605ba009c001001a17ec030851f008a2c045968b97002a11042cf821516c10006000811c8017064c00640018002000c00582b902da290a005c017004e004c00580230035002e009800b004e005c00085950d1e00645a4804f00d620ba00cc0411019004e0058027002e0004026802d00260064011cb490046013c42640198006003416f88150f4a1ef44058019102d013e08081bd12322f22005c027002e0d8c00580510037014c0ed800d05be006c4f6891f0ce603ec0274053808220c200dc003001a0b7c42687b1105e076c00d405180160d8c013868f00821faa00cc1db13da247c0d280ee80170004026800d02720d8c013801700060b7c01480191306000c00587b08053003409c80c30bca1ca413d802f010603741bd85b309b5009e0148001002e009c3f387f3151226b43f58bad1c320172013c003009a00b4516853b004e0352016c003001a179402b872904f60b74088802f01060332014c00d06c6005c16f8029005a1fd43f58aeb182a1fcc4f68673009f2e8c09b402d80520004001802d05320142016c02906c603aa014c0010272005c25f804d01a600a42af87f5005a318c005c7c90016208a016c017000633cc3d888370f4e1b1c36489f51746274a014c0031b161fd401487ad00161f12014c00317b2048c3d8401b965a2e5c00a8126802f00042fd800d00c6005c00d802d054a1a7c2f281850cfe05cc54e802908f61732016c00d05be076c011806d1019008e5a480228037000403180170fce2d2400d87f500472c54029401b801a1794322804f02b6020c00d401780060034032807700460b74016817f002e044401780d9006501d603a880c804705343278a2f02220364690802280ef0034001807705ba00b403f80c50106063203fca2f02b600bc2df807e80ef031c310814c80cb17940c2864500c207a408740638002003416f836300e601943fa81db00c601b43f5406380ca0004006836300c61fbc03980a50186042c06182f501c603444e88139014618641e480db119d01960068001032e193c517806501b20302039c1390d3e1794322867f02e62a740cb86190b9a284442c810680db2cb45cb8215016101ae28f8b2d172e05f458040278a1e142c6a6802680cb044417b82f501b2316a02ec71510b6246436386c90a622a8a016c02d017603f202bc0a90be606fc111865b00ab020c096404f801a0a6c3f74041801a0b7c01cc51f095e2cb402286c71602319401ac441024d005625780648003000408e4007801a03fc00440059a560a32000c003000200540038a2505fe0014006804f004900ce69080550a1d009e11581dc802b00140038003000217ec00a802700ae20b401c8830802b00140018001000e00cc16e80350d921b1c17f800d00e60034001850f002a142c0438b4d082204a40b44035800e00040068621006a2d3406f80410d960bfc5068bff016500ce0068005000e030c03b4005800206cc02e87ab000a00cc28f80bc800b0004003805d144a1eac0278a41036600142af806b02121f9a02ec04f000e00042fd805d01ea025a02ec00d00ba000403686c90d8e0bfc0598073941a233c142818903f23484284861e80db003402e80070002188401a8b4d00821b2c17f8a0d016501060c4804080bb029c1a2404f800e000400682df06c61fac040802b144a1eac07d8531026e0834108804f108e2a9c6448848809f2e643f9402b801a026c0cb86210d8e06241424001800200ac00385f6800300ac001804f01ca00ac0038a2514821b1c08c8001001a024c27480b502aa011c05c81eb13b203b402a83768003091c00687f300021fd2027c02b000e046400681b3009e08ac0018a2d0a7602ac285850f02ae160c2c084e91a99013e0618043009e050c039817b0322134420e8451074a0fd4285830f023500ae25f802b00da001c3fa87f10006290c02e87b880db00ac00685fb000e01b404480978d8e149436487f50fce0c5402940898186010c0278143029e01cc0bd819109a2107c6f485c5074901b604481e680570034003802b00da1b2417f809700ef067c1008076812f003400182dd02562f445938a490c3e10440a24077801a000c04d8197002a))) (q (q (ReplayFast.packedGroup 4 0x3400c82dd003e13a4250808d080a0f2c08880fd019a020c00780b9008d007e00f8009000e00043d58519004320fc2ec87c4803f002400c8007148200043ff8dc300921b2417f812b17a21fc45df85d91a8d0066004800109121ffc6e18003003a00341b180c3015a00c400c801f01be008401d8104804300342e083d317a2059a00fc0011b86003406187ff000600740718d21020a170200cc00d02ee00640ba84db027a0f040704019801a00042e7808309a2003c4ee83e518ae108c01785c101c6059c06f888a800f002400084891b86000c003805f0032004c05b80750bb2106463d895680330024000800700be370c2448363002600c40154007801200046e187ff0912000c00e800d000e022c018836303d201f2004c003001a002407b80a9029a03cc2278111025a016c00c808700462cac3f54019801a02a40a680f3089e04b4001804d003e063a004c009164a0002004c0090002173c0548899001a053432c812d00ae000c04380c5030a09ec00c8c530d5900660068009029a188436380a90cb204b402b82410fd62e5c00c40098012009c010803514821eac364851f0512149418a8059105d00d604780218042290401380090d921fac016c0850fcd008601380090041009e00487eb005a009c28f87ab0a3e000400680950096) (ReplayFast.packedGroup 3 0x2a00bc007001201bc0004015801a001403980c306c6001c00085cf001e054c13d80330d5a0364070865b00ce03e2007c015001e001467d800d0222001c00480030049005600085cf000a09ec67d802f01d20d8c00a8007096a003416f87eb0a3e132400b8b2c802b00042e7800504f633ec01780070006002400e800d00160364279803e801f0014004800d00e6006a003c005001200042e78003001a01345f98729002a0444066802905b900160048001000e2904007805f000a00b4364400580120004007805f0006001c52087ff1b86007400689350f56147c00280210001003e00480010ffe370c001801d0b9e)) (q (ReplayFast.packedGroup 1 0x1c00680250fce0bfc3f98bad0d922a243198068800b0024002800b001e00042e7827b000e044c03c400b801e005c3478005001a0b7c1b180150072) (ReplayFast.packedGroup 0 0x23a002400080110fea003c0048003002e002c34780050026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h44 h51 h58 h61 h64 h110 h115 h123 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u91 := (R u123 (R u121 (R u115 Z3040 115) 121) 123)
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u43 := (R (R (R Z4067 u27 27) u91 91) u107 107)
  have u60 := (R (R (R Z4074 u27 27) u91 91) u124 124)
  have u63 := (R (R (R Z4076 u27 27) u91 91) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1054 u69 69),Z1839,Z2704⟩,⟨Z463,(R Z1215 u72 72),Z2017,Z2835⟩,⟨(R u70 Z667 70),Z1482,(R (R Z2297 u61 61) u173 173),Z3328⟩,⟨Z858,Z1627,(R Z2484 u110 110),Z3746⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4106,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),Z1886,Z2753⟩,⟨Z538,(R (R Z1292 u58 58) u154 154),Z2054,Z2890⟩,⟨(R u71 Z721 71),Z1508,Z2336,Z3412⟩,⟨(R Z894 u66 66),(R u65 Z1673 65),Z2560,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4142,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2771⟩,⟨Z579,Z1389,Z2122,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R Z761 u8 8),Z1528,(R u63 (R u43 Z2388 43) 63),Z3491⟩,⟨(R Z977 u148 148),Z1721,(R u123 (R u115 Z2628 115) 123),Z4037⟩⟩,⟨⟨Z431,Z1181,(R u7 Z1976 7),Z2796⟩,⟨Z625,Z1431,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u1 Z795 1),(R (R Z1586 u91 91) u127 127),Z2437,Z3632⟩,⟨Z1003,(R u43 Z1751 43),Z2666,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z1849,(R (R Z2721 u61 61) u181 181)⟩,⟨(R Z472 u66 66),(R u57 Z1234 57),Z2025,(R u115 Z2844 115)⟩,⟨(R Z682 u110 110),Z1488,Z2317,Z3372⟩,⟨(R Z868 u2 2),Z1634,(R u57 Z2493 57),Z3769⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4114,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),Z1895,Z2757⟩,⟨Z557,Z1306,(R Z2062 u72 72),Z2900⟩,⟨(R u71 Z729 71),Z1512,Z2341,Z3425⟩,⟨Z925,Z1695,(R (R Z2566 u58 58) u178 178),Z4021⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4149,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u70 Z1941 70),Z2782⟩,⟨Z599,(R u60 Z1393 60),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z771,Z1534,(R u43 Z2395 43),Z3505⟩,⟨Z982,Z1727,(R u115 Z2639 115),Z4043⟩⟩,⟨⟨Z440,Z1191,(R u71 Z1988 71),Z2802⟩,⟨Z633,(R (R Z1452 u61 61) u157 157),Z2260,Z3306⟩,⟨(R u1 Z804 1),(R (R Z1609 u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨(R Z1027 u5 5),(R u115 Z1784 115),(R u115 Z2677 115),(R (R Z4065 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4094,Z141,Z141⟩,(R u6 Z1074 6),Z1863,Z2729⟩,⟨(R (R Z495 u3 3) u27 27),Z1274,Z2038,Z2862⟩,⟨(R u7 Z695 7),Z1493,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3378⟩,⟨Z876,Z1638,(R u57 Z2506 57),Z3818⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4119,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),(R Z1904 u69 69),Z2761⟩,⟨Z568,(R (R Z1318 u89 89) u122 122),(R u57 Z2072 57),Z2907⟩,⟨Z739,Z1517,Z2346,Z3445⟩,⟨(R (R Z945 u67 67) u91 91),Z1701,Z2583,Z4027⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4163,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1156 71),(R Z1952 u110 110),Z2786⟩,⟨Z609,Z1413,Z2158,(R (R Z3206 u122 122) u125 125)⟩,⟨Z778,(R u63 Z1549 63),(R u63 (R u43 Z2401 43) 63),Z3524⟩,⟨Z991,Z1736,(R u60 Z2658 60),Z4049⟩⟩,⟨⟨Z448,Z1198,(R u71 Z1997 71),Z2806⟩,⟨(R u6 Z644 6),Z1462,(R (R Z2270 u107 107) u124 124),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u65 Z824 65),Z1616,Z2468,Z3661⟩,⟨Z1037,(R (R Z1820 u44 44) u164 164),Z2685,(R (R Z4070 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4100,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1281,Z2045,(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z703 7),Z1499,Z2332,Z3385⟩,⟨Z884,(R u1 Z1650 1),Z2547,Z3854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4135,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u6 Z1918 6),Z2766⟩,⟨Z575,Z1375,(R u57 (R u43 Z2080 43) 57),Z2911⟩,⟨Z752,Z1522,Z2355,Z3471⟩,⟨(R Z972 u148 148),Z1710,(R Z2590 u113 113),(R (R Z4033 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1170,(R u7 Z1967 7),Z2791⟩,⟨Z616,(R (R Z1424 u91 91) u124 124),(R (R Z2167 u105 105) u122 122),(R (R Z3210 u110 110) u122 122)⟩,⟨(R Z787 u72 72),Z1563,(R (R Z2431 u107 107) u127 127),Z3602⟩,⟨Z999,(R Z1744 u66 66),(R u60 Z2662 60),Z4054⟩⟩,⟨⟨Z454,Z1207,(R u71 Z2003 71),(R u63 Z2820 63)⟩,⟨(R u6 Z651 6),(R Z1478 u125 125),Z2276,Z3319⟩,⟨Z847,Z1620,Z2479,Z3690⟩,⟨Z1045,Z1827,(R Z2699 u124 124),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1055 u69 69),Z1842,Z2706⟩,⟨Z466,(R u57 Z1223 57),Z2019,Z2836⟩,⟨(R u70 Z670 70),Z1485,(R (R Z2299 u61 61) u173 173),Z3351⟩,⟨Z860,Z1628,(R Z2485 u110 110),Z3749⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4108,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),Z1889,Z2754⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1293 u58 58) u154 154),(R Z2059 u72 72),Z2896⟩,⟨(R u71 Z723 71),Z1509,Z2337,Z3415⟩,⟨(R Z896 u66 66),(R u65 Z1679 65),(R (R Z2562 u58 58) u178 178),Z4018⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4143,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u6 Z1925 6),Z2776⟩,⟨Z580,(R u60 Z1390 60),Z2124,Z3158⟩,⟨(R Z763 u8 8),Z1531,(R u63 Z2390 63),Z3495⟩,⟨Z978,Z1722,(R u123 (R u115 Z2629 115) 123),Z4039⟩⟩,⟨⟨Z433,(R Z1184 u8 8),(R u7 Z1977 7),Z2797⟩,⟨(R Z627 u69 69),Z1440,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u1 Z798 1),Z1587,Z2439,Z3633⟩,⟨Z1004,(R (R Z1769 u3 3) u51 51),(R u60 Z2667 60),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),Z1850,(R (R Z2722 u61 61) u181 181)⟩,⟨Z474,(R u57 Z1235 57),Z2028,(R u115 Z2845 115)⟩,⟨Z686,Z1490,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3373⟩,⟨Z872,Z1635,(R u57 Z2496 57),Z3773⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4115,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R Z1900 u69 69),Z2758⟩,⟨Z563,Z1309,(R Z2063 u72 72),Z2901⟩,⟨(R u71 Z730 71),Z1513,Z2342,Z3427⟩,⟨(R u115 Z928 115),Z1696,(R (R Z2567 u58 58) u178 178),Z4023⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4151,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R u70 Z1944 70),Z2783⟩,⟨(R Z601 u5 5),(R u60 Z1394 60),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z772,(R u63 Z1538 63),(R u63 Z2396 63),Z3517⟩,⟨Z983,Z1730,(R u123 (R u115 Z2640 115) 123),Z4044⟩⟩,⟨⟨(R Z442 u2 2),Z1193,(R u71 Z1991 71),Z2803⟩,⟨(R u6 Z635 6),(R (R Z1453 u61 61) u157 157),Z2262,Z3310⟩,⟨(R u1 Z808 1),(R (R Z1610 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642⟩,⟨Z1032,(R (R Z1794 u67 67) u107 107),(R u115 Z2679 115),(R (R Z4066 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4095,Z161,Z161⟩,(R u6 Z1076 6),Z1869,Z2730⟩,⟨Z501,Z1275,Z2040,Z2863⟩,⟨(R u7 Z697 7),Z1494,(R (R Z2328 u105 105) u125 125),Z3380⟩,⟨Z878,Z1639,(R Z2511 u51 51),Z3823⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4121,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),Z1905,Z2762⟩,⟨Z569,(R (R Z1319 u89 89) u122 122),(R u57 Z2074 57),Z2908⟩,⟨Z746,Z1518,Z2348,Z3446⟩,⟨Z951,Z1704,Z2586,Z4028⟩⟩,⟨⟨(R u65 Z396 65),Z1158,Z1958,Z2787⟩,⟨Z610,Z1415,(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z781,(R u63 Z1550 63),Z2410,Z3545⟩,⟨Z992,(R Z1741 u66 66),Z2659,Z4050⟩⟩,⟨⟨Z450,Z1200,(R u71 Z1999 71),(R u63 Z2808 63)⟩,⟨(R u6 Z647 6),Z1468,(R (R Z2272 u107 107) u124 124),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u65 Z830 65),Z1617,Z2469,Z3663⟩,⟨Z1039,(R (R Z1824 u44 44) u164 164),Z2686,(R (R Z4072 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4102,Z187,Z187⟩,(R u70 Z1091 70),Z1881,(R (R Z2748 u113 113) u125 125)⟩,⟨Z527,Z1283,Z2048,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z706 7),Z1500,Z2333,Z3386⟩,⟨Z886,(R u1 Z1653 1),Z2548,Z3866⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4136,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u6 Z1920 6),Z2767⟩,⟨Z576,Z1386,(R u57 Z2081 57),(R u57 Z2926 57)⟩,⟨Z755,Z1523,Z2382,Z3472⟩,⟨(R Z973 u148 148),(R Z1715 u2 2),(R (R Z2591 u113 113) u122 122),Z4034⟩⟩,⟨⟨Z421,Z1172,(R u7 Z1968 7),Z2792⟩,⟨Z618,(R (R Z1425 u91 91) u124 124),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u63 Z3231 63)⟩,⟨(R Z789 u72 72),(R (R Z1582 u91 91) u127 127),(R (R Z2433 u107 107) u127 127),Z3606⟩,⟨Z1000,(R Z1745 u66 66),Z2663,Z4055⟩⟩,⟨⟨Z457,(R Z1210 u72 72),(R u71 Z2004 71),(R u63 Z2821 63)⟩,⟨(R u6 Z653 6),(R (R Z1479 u89 89) u125 125),Z2278,Z3320⟩,⟨Z849,Z1622,Z2480,Z3696⟩,⟨Z1048,Z1829,Z2700,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4085,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1056 u69 69),Z1846,Z2707⟩,⟨(R Z468 u66 66),(R u57 Z1225 57),Z2022,(R u115 Z2838 115)⟩,⟨(R u70 Z673 70),Z1486,(R (R Z2301 u61 61) u173 173),Z3352⟩,⟨Z863,Z1629,Z2486,Z3756⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4109,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1100 70),Z1890,Z2755⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1294 u58 58) u154 154),(R Z2060 u72 72),Z2898⟩,⟨(R u71 Z726 71),Z1510,Z2339,Z3417⟩,⟨(R Z897 u66 66),(R (R Z1687 u105 105) u113 113),(R (R Z2563 u58 58) u178 178),Z4019⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4145,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u70 Z1935 70),Z2780⟩,⟨Z590,(R u60 Z1391 60),Z2126,Z3178⟩,⟨Z768,Z1532,(R u63 Z2392 63),Z3500⟩,⟨Z979,Z1724,(R u123 (R u115 Z2637 115) 123),Z4040⟩⟩,⟨⟨Z434,(R Z1187 u8 8),(R u7 Z1978 7),Z2800⟩,⟨(R Z628 u69 69),(R (R Z1450 u61 61) u157 157),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3304⟩,⟨(R u1 Z800 1),Z1590,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨Z1019,(R u115 Z1775 115),(R u115 Z2674 115),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4091,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z1851,(R (R Z2724 u61 61) u181 181)⟩,⟨(R u43 Z478 43),Z1269,(R Z2033 u8 8),(R Z2856 u127 127)⟩,⟨(R u7 Z691 7),Z1491,(R (R Z2324 u105 105) u110 110),Z3375⟩,⟨Z873,Z1636,(R u57 Z2497 57),Z3816⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4116,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R Z1901 u69 69),Z2759⟩,⟨Z565,Z1312,(R u57 (R u43 Z2067 43) 57),Z2903⟩,⟨(R u71 Z732 71),Z1514,Z2343,Z3441⟩,⟨(R u115 Z931 115),Z1698,Z2579,Z4024⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4158,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2784⟩,⟨(R Z602 u5 5),(R u60 Z1395 60),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3199⟩,⟨Z775,(R u63 Z1543 63),(R u63 Z2398 63),Z3519⟩,⟨Z988,Z1731,(R u115 (R Z2643 u113 113) 115),Z4046⟩⟩,⟨⟨(R Z443 u2 2),Z1194,(R u71 Z1993 71),Z2804⟩,⟨(R u6 Z638 6),(R (R Z1454 u61 61) u157 157),Z2264,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u1 Z811 1),(R (R Z1612 u64 64) u160 160),Z2466,Z3645⟩,⟨Z1034,Z1799,(R u115 Z2680 115),(R (R Z4068 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4097,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1077 6),(R Z1874 u5 5),Z2736⟩,⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z1277,Z2042,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u7 Z700 7),Z1496,Z2330,Z3382⟩,⟨Z880,(R u1 Z1644 1),Z2541,Z3824⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4132,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1124 7),(R u6 Z1912 6),Z2764⟩,⟨Z572,(R (R Z1320 u89 89) u122 122),(R u57 (R u43 Z2076 43) 57),Z2909⟩,⟨Z749,Z1519,Z2351,Z3469⟩,⟨Z963,Z1705,(R (R Z2588 u113 113) u122 122),Z4030⟩⟩,⟨⟨(R u65 Z399 65),Z1163,(R u7 Z1962 7),Z2788⟩,⟨Z612,Z1418,(R (R Z2165 u105 105) u110 110),(R (R Z3208 u110 110) u125 125)⟩,⟨Z784,(R Z1555 u27 27),Z2412,Z3546⟩,⟨Z996,(R Z1742 u66 66),Z2660,Z4051⟩⟩,⟨⟨Z451,Z1202,(R u71 Z2000 71),(R u63 Z2814 63)⟩,⟨(R u6 Z648 6),(R (R Z1476 u89 89) u125 125),(R (R Z2273 u107 107) u124 124),Z3317⟩,⟨(R (R Z840 u89 89) u113 113),Z1618,Z2471,Z3670⟩,⟨Z1041,(R (R Z1825 u44 44) u164 164),Z2689,(R (R Z4073 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4104,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨Z528,Z1286,Z2049,Z2887⟩,⟨(R u71 Z714 71),Z1502,Z2334,Z3388⟩,⟨Z889,(R u1 Z1656 1),Z2551,Z3868⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4138,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2768⟩,⟨Z577,Z1387,(R u57 Z2083 57),(R u57 Z2927 57)⟩,⟨Z758,Z1525,(R u43 Z2383 43),Z3488⟩,⟨(R Z975 u148 148),(R Z1716 u2 2),(R (R Z2592 u113 113) u122 122),Z4035⟩⟩,⟨⟨Z424,Z1176,(R u7 Z1973 7),Z2793⟩,⟨Z619,(R (R Z1426 u91 91) u124 124),(R (R Z2169 u110 110) u122 122),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z790 u72 72),(R (R Z1583 u91 91) u127 127),(R (R Z2434 u107 107) u127 127),Z3610⟩,⟨Z1001,Z1746,(R u60 Z2664 60),Z4056⟩⟩,⟨⟨Z459,(R Z1212 u72 72),Z2005,(R Z2829 u51 51)⟩,⟨(R u70 Z661 70),(R (R Z1480 u89 89) u125 125),Z2280,Z3321⟩,⟨Z854,Z1623,(R Z2482 u110 110),Z3742⟩,⟨(R Z1051 u69 69),Z1836,Z2701,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4086,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1057,Z1848,Z2712⟩,⟨(R Z469 u66 66),(R u57 Z1226 57),Z2023,(R u115 Z2839 115)⟩,⟨(R u70 Z676 70),Z1487,(R (R Z2302 u61 61) u173 173),Z3353⟩,⟨(R Z866 u2 2),Z1632,(R Z2487 u110 110),Z3767⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4111,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1102 70),Z1892,Z2756⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1295 u58 58) u154 154),(R Z2061 u72 72),Z2899⟩,⟨(R u71 Z727 71),Z1511,Z2340,Z3422⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),Z1693,(R (R Z2565 u58 58) u178 178),Z4020⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4148,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u70 Z1938 70),Z2781⟩,⟨Z596,Z1392,Z2135,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z769,Z1533,(R u63 (R u43 Z2394 43) 63),Z3501⟩,⟨Z980,Z1725,(R u123 (R u115 Z2638 115) 123),Z4041⟩⟩,⟨⟨Z437,(R Z1189 u8 8),(R Z1979 u167 167),Z2801⟩,⟨(R Z632 u69 69),(R (R Z1451 u61 61) u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3305⟩,⟨(R u1 Z802 1),Z1595,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3637⟩,⟨(R Z1025 u5 5),(R u115 Z1778 115),(R u115 Z2676 115),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4093,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1073 6),Z1852,(R (R Z2725 u61 61) u181 181)⟩,⟨(R u43 Z481 43),Z1270,(R Z2034 u8 8),Z2859⟩,⟨(R u7 Z694 7),Z1492,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3376⟩,⟨Z875,Z1637,(R u57 Z2505 57),Z3817⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4118,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1116 7),(R Z1902 u69 69),Z2760⟩,⟨Z566,(R (R Z1317 u89 89) u122 122),(R u57 Z2070 57),Z2906⟩,⟨Z735,Z1516,Z2345,Z3443⟩,⟨(R u115 Z937 115),Z1699,Z2580,Z4025⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4160,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2785⟩,⟨Z607,Z1412,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z777,(R u63 Z1544 63),(R u63 (R u43 Z2399 43) 63),Z3521⟩,⟨Z989,Z1733,Z2647,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R Z446 u2 2),Z1196,(R u71 Z1994 71),Z2805⟩,⟨(R u6 Z642 6),Z1457,Z2267,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u65 Z821 65),(R (R Z1613 u64 64) u160 160),Z2467,Z3651⟩,⟨Z1035,Z1812,(R u115 Z2683 115),(R (R Z4069 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4098,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1086 70),(R Z1875 u5 5),Z2742⟩,⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1280,Z2043,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z701 7),Z1497,Z2331,Z3384⟩,⟨Z882,(R u1 Z1647 1),Z2545,Z3825⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4133,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),(R u6 Z1914 6),Z2765⟩,⟨Z574,(R Z1321 u122 122),(R u57 (R u43 Z2078 43) 57),Z2910⟩,⟨Z751,Z1520,Z2353,Z3470⟩,⟨Z964,Z1707,(R (R Z2589 u113 113) u122 122),Z4032⟩⟩,⟨⟨(R u65 Z405 65),Z1168,(R u7 Z1965 7),Z2790⟩,⟨Z613,(R (R Z1423 u91 91) u124 124),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z786 u72 72),Z1562,(R (R Z2429 u107 107) u127 127),Z3550⟩,⟨Z998,(R Z1743 u66 66),(R u60 Z2661 60),Z4052⟩⟩,⟨⟨Z453,Z1204,(R u71 Z2002 71),(R u63 Z2815 63)⟩,⟨(R u6 Z650 6),(R (R Z1477 u89 89) u125 125),(R (R Z2274 u107 107) u124 124),Z3318⟩,⟨Z845,Z1619,Z2478,Z3689⟩,⟨Z1043,Z1826,Z2692,(R (R Z4075 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4105,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨Z532,(R (R Z1291 u58 58) u154 154),Z2051,Z2888⟩,⟨(R u71 Z720 71),Z1505,Z2335,Z3390⟩,⟨(R Z892 u66 66),(R u65 Z1670 65),Z2553,Z4015⟩⟩,⟨⟨⟨Z368,Z4140,Z368,Z368⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2770⟩,⟨Z578,(R u60 Z1388 60),Z2117,(R u57 Z2928 57)⟩,⟨(R Z760 u8 8),Z1526,(R u63 Z2385 63),Z3489⟩,⟨(R Z976 u148 148),Z1720,(R u123 (R u115 Z2625 115) 123),Z4036⟩⟩,⟨⟨Z425,Z1178,(R u7 Z1974 7),Z2794⟩,⟨Z622,Z1428,(R u43 Z2188 43),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z792,(R (R Z1585 u91 91) u127 127),Z2435,Z3613⟩,⟨Z1002,(R u43 Z1748 43),(R u60 Z2665 60),Z4058⟩⟩,⟨⟨Z460,(R Z1213 u72 72),Z2011,(R u115 Z2833 115)⟩,⟨(R u70 Z664 70),Z1481,Z2283,Z3323⟩,⟨Z856,Z1626,(R Z2483 u110 110),Z3743⟩,⟨(R Z1053 u69 69),Z1837,Z2703,Z4081⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
