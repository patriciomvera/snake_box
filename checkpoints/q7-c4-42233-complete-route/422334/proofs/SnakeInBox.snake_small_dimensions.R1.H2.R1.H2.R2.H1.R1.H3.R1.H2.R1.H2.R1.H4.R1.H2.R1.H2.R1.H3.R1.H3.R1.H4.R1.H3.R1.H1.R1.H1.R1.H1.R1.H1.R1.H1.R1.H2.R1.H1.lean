import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (lf 12819226795) (lf 12175328513094859710530) (lf 131407546245323)) (node (node (lf 18143619768341) (lf 102264782405656) (lf 18143619768341) (lf 18143619768341)) (lf 3825639449) (lf 123709085573321) (lf 140203773452495)) (node (node (lf 12819095703) (lf 1753174) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 121510733439131) (lf 69826438225983)) (node (lf 1384489) (lf 13624713411) (lf 8265145767599913156766) (lf 3408169))) (node (node (node (lf 13691617436) (lf 3359079) (lf 13691617436) (lf 13691617436)) (lf 106114751783085) (lf 7315497035) (lf 7315742765)) (node (node (lf 50031738724379) (lf 117659019165736) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 14698602707) (lf 16175194321)) (node (node (lf 123708011454621) (lf 126458467762266) (lf 123708011454621) (lf 123708011454621)) (lf 4362592303) (lf 68725718605853) (lf 3219847)) (node (lf 96218878664867) (lf 13423386818) (lf 123709890961569) (lf 3522869))) (node (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (lf 3959840803) (lf 15906611405) (lf 1135039063399416012)) (node (node (lf 6241394717) (lf 128654940913716) (lf 6241394717) (lf 6241394717)) (lf 855787295844221082) (lf 999917878962176198) (lf 1859795)) (node (node (lf 12013854883) (lf 139653681234026) (lf 12013854883) (lf 12013854883)) (lf 140200686117023) (lf 1826911) (lf 3293453)) (node (lf 7315234859) (lf 127007083520195) (lf 15772475619) (lf 3408193))) (node (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 846777897163571364) (lf 14966972619) (lf 61030076833839)) (node (node (lf 2214846487) (lf 1572928) (lf 2214846487) (lf 2214846487)) (lf 68723839311925) (lf 123709622395033) (lf 8255266907)) (node (lf 98967322140834) (lf 106115691389089) (lf 123710025195727) (lf 3424537)) (node (lf 15906349229) (lf 12101460473106039095364) (lf 1612349146650951718) (lf 3490121)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (lf 16040583343) (lf 129206375243971) (lf 129207851638955)) (node (node (lf 101715631349911) (lf 117657945423896) (lf 101715631349911) (lf 101715631349911)) (lf 35737953542185) (lf 1008921229322191048) (lf 8855513644349823500462)) (node (node (lf 35736342749209) (lf 1917034) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 122610245001371) (lf 14093884496544365527102)) (node (lf 10920724719606218145800) (lf 14161600707) (lf 1843297) (lf 3162411))) (node (node (node (lf 1695919) (lf 3506535) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 6241755205) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 128654135607336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94905178124558541550665754) (lf 14698569875) (lf 1085498367919390896)) (node (node (lf 1008911880453079196) (lf 139652607492186) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823350956063) (lf 123709890977997) (lf 3326211)) (node (lf 129204227498147) (lf 47833655337027) (lf 1013431976714698912) (lf 3473719))) (node (node (node (lf 14161240211) (lf 3506545) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 6376005711) (lf 1957999)) (node (node (lf 10805813403) (lf 105565599039546) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 999917328870719638) (lf 1024117)) (node (lf 29139809902627) (lf 1144019871287689390) (lf 53332690034719) (lf 3244303)) (node (lf 4094009381) (lf 127007486173379) (lf 15772442787) (lf 3547567))) (node (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163456660) (lf 16040845519) (lf 132507192090855)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 1794139) (lf 14020088513050675347548)) (node (lf 56628003282983) (lf 869299194305118368) (lf 140202833862871) (lf 3195163)) (node (lf 4228259887) (lf 13490512069) (lf 1071983720075411622) (lf 3178833)))) (node (node (node (node (lf 110512261243017) (lf 3490145) (lf 110512261243017) (lf 110512261243017)) (lf 62125695688745) (lf 129207314800843) (lf 1062978719843958954)) (node (node (lf 119307817394313) (lf 131951596797976) (lf 119307817394313) (lf 119307817394313)) (lf 106115288703145) (lf 1080987069898653896) (lf 1974385)) (node (node (lf 53328528777241) (lf 119861129461846) (lf 53328528777241) (lf 53328528777241)) (lf 9298023808194401632412) (lf 999920078253801626) (lf 17114710238)) (node (lf 6789194545579406164104) (lf 8338874188302428700867) (lf 12986944728738600517664) (lf 3522861))) (node (node (node (lf 1812111379) (lf 3441003) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 13758980293) (lf 110016824881924623630434348)) (node (node (lf 120409073868947) (lf 102266661453876) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559963) (lf 12617996333166656897094) (lf 958515)) (node (node (lf 6644080675) (lf 138553498501216) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 139103053766813) (lf 3482023)) (node (lf 129205167055019) (lf 56630687899719) (lf 843875) (lf 3391803))) (node (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 6375989319) (lf 62129856929839)) (node (node (lf 10805813397) (lf 119859250413626) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 48934106505241) (lf 1769656)) (node (lf 3020234789) (lf 1581121) (lf 69825498701903) (lf 3490067)) (node (lf 11611234469) (lf 1035941177416278210) (lf 1603345246266867748) (lf 3342661))) (node (node (node (lf 10256777031044749778962) (lf 3383707) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1396149973103820838) (lf 62127843434569) (lf 140203907735783)) (node (node (lf 86441664369572614550798358) (lf 139650862661696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187757) (lf 52232909905995) (lf 114852565098911132447113276)) (node (lf 6912598055) (lf 1597507) (lf 122610245099727) (lf 3490079)) (node (lf 4228243495) (lf 14564270277) (lf 1974473) (lf 3408215)))) (node (node (node (node (lf 147339658756124) (lf 3391845) (lf 147339658756124) (lf 147339658756124)) (lf 62126769446957) (lf 1053962173398221003) (lf 68727060930667)) (node (node (lf 7969822190145161576584) (lf 102265856147496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416622745) (lf 5839151123) (lf 13577312605488510795824)) (node (node (lf 123705863954585) (lf 131955757547606) (lf 123705863954585) (lf 123705863954585)) (lf 4362592315) (lf 53332555817037) (lf 140203706269886)) (node (lf 58827831861283) (lf 5167980613) (lf 123710025212113) (lf 3391797))) (node (node (node (lf 82814444134824463330082835) (lf 3342701) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 14832771277) (lf 139104127639757)) (node (node (lf 1946378261) (lf 117659824472116) (lf 1946378261) (lf 1946378261)) (lf 105015911276699) (lf 12617996332616565440534) (lf 811091)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 1008927827197264028) (lf 3178765)) (node (lf 1053944578930204834) (lf 12027664488512367419458) (lf 7181492323) (lf 3277117))) (node (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025198314593337380) (lf 14027448523) (lf 69826572574799)) (node (node (lf 14832345237) (lf 131953878499386) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 15101272279) (lf 8389615675)) (node (lf 99517145063587) (lf 11806208975238779568160) (lf 69825364451359) (lf 3277077)) (node (lf 12685025453) (lf 44535120453701) (lf 1892455) (lf 3342663))) (node (node (node (lf 86871620378770) (lf 3506559) (lf 86871620378770) (lf 86871620378770)) (lf 1396149972701069334) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 14966595743) (lf 126457259802696) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 104576584816600607743361050) (lf 16980476092)) (node (lf 95668787273890) (lf 5570617411) (lf 140202699612319) (lf 3309861)) (node (lf 11879702695) (lf 1663051) (lf 1925227) (lf 3539287))))) (node (node (node (node (node (lf 141841429446674) (lf 3490139) (lf 141841429446674) (lf 141841429446674)) (lf 16040452267) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (lf 4362543145) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 14966579351) (lf 1785946) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 121510733373595) (lf 1720444884832075870)) (node (lf 26940786663461) (lf 14161584323) (lf 9371954918371161194654) (lf 3424553))) (node (node (node (lf 148439304618014) (lf 3408231) (lf 148439304618014) (lf 148439304618014)) (lf 132503030849709) (lf 5436448837) (lf 8389533805)) (node (node (lf 50031738740763) (lf 119858042454056) (lf 50031738740763) (lf 50031738740763)) (lf 864792845361676440) (lf 14430134467) (lf 16175177937)) (node (node (lf 123708011454617) (lf 128657491050586) (lf 123708011454617) (lf 123708011454617)) (lf 4362592287) (lf 68725987057741) (lf 3227907)) (node (lf 102816082665643) (lf 13691822274) (lf 1013431976714764496) (lf 3359031))) (node (node (node (lf 10403111059) (lf 3441009) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 8707854109071898132676) (lf 1135039063399415980)) (node (node (lf 4093878293) (lf 131953475846196) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 999917878962176150) (lf 1859763)) (node (node (lf 15235113123) (lf 138554572243056) (lf 15235113123) (lf 15235113123)) (lf 140200551866543) (lf 53332690034775) (lf 3326221)) (node (lf 3288703013) (lf 118211393167559) (lf 15504007363) (lf 3440961))) (node (node (node (lf 1677910035) (lf 3391869) (lf 1677910035) (lf 1677910035)) (lf 846777897163571348) (lf 16040714443) (lf 69826438291535)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (lf 68723839311917) (lf 15101272217) (lf 8255266875)) (node (lf 98967590600869) (lf 106115557171361) (lf 140202833862875) (lf 3490073)) (node (lf 8707709976289488486564) (lf 12101460469257547055112) (lf 15504007367) (lf 3162443)))) (node (node (node (node (lf 13020446866) (lf 3408225) (lf 13020446866) (lf 13020446866)) (lf 8781505959783715651750) (lf 129207314784459) (lf 1071986469458690250)) (node (node (lf 119307817394325) (lf 119856968712216) (lf 119307817394325) (lf 119307817394325)) (lf 35737953542169) (lf 1080978823360118984) (lf 9372026984762365821102)) (node (node (lf 53328528793625) (lf 1966192) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 120410684874907) (lf 1720444884026638398)) (node (lf 10920724719606218129416) (lf 15235342531) (lf 53332690051153) (lf 3195179))) (node (node (node (lf 13825851550) (lf 3539303) (lf 13825851550) (lf 13825851550)) (lf 864788446912544936) (lf 7315497029) (lf 68727060930605)) (node (node (lf 102814874558611) (lf 131952670539816) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550600218) (lf 981902380672499858) (lf 1007733)) (node (node (lf 1008911880453062808) (lf 126458870415456) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4228341791) (lf 139103322218715) (lf 3350935)) (node (lf 129205167038635) (lf 56629748359235) (lf 1013431976446263456) (lf 3506487))) (node (node (node (lf 7748434236364146507923) (lf 3539313) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 7449747535) (lf 62129856929895)) (node (node (lf 10537361557) (lf 109963645616186) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 1777753) (lf 8389566517)) (node (lf 2751766563) (lf 1144019871287689374) (lf 53332690001999) (lf 3260687)) (node (lf 7315365933) (lf 127008023044291) (lf 1053968771877191842) (lf 3457347))) (node (node (node (lf 5838675991) (lf 3506557) (lf 5838675991) (lf 5838675991)) (lf 3825623079) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 4228112407) (lf 128655746220096) (lf 4228112407) (lf 4228112407)) (lf 95507501207548606221221916) (lf 52233044189259) (lf 14020088513050675347516)) (node (lf 6912548903) (lf 869299194305052832) (lf 123710025162911) (lf 3244315)) (node (lf 7449485359) (lf 14027399367) (lf 1974503) (lf 3211601)))) (node (node (node (node (lf 11275534473) (lf 3514795) (lf 11275534473) (lf 11275534473)) (lf 62126769446959) (lf 129207314768067) (lf 1071985919098699946)) (node (node (lf 6789122479188201341064) (lf 138548666662936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526453) (lf 1728595) (lf 62129856716849)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 9298010295745849426076) (lf 990912328639266970) (lf 17114710206)) (node (lf 1400875) (lf 1613893) (lf 12986944728738600452128) (lf 3178801))) (node (node (node (lf 3422724115) (lf 3457387) (lf 3422724115) (lf 3422724115)) (lf 434227) (lf 14832738507) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 105565196386356) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 12617996333166656897046) (lf 1007715)) (node (node (lf 2886000675) (lf 139653010145376) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 139103322218701) (lf 3514795)) (node (lf 129205167022243) (lf 47834057990211) (lf 876643) (lf 3440955))) (node (node (node (lf 1243008891927830546) (lf 3473779) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 33538661834789) (lf 7449731143) (lf 69826572574823)) (node (node (lf 12684894365) (lf 123157785346106) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 53332287234073) (lf 8523849851)) (node (lf 3557105701) (lf 35738356260913) (lf 69825498701855) (lf 3178773)) (node (lf 12684992683) (lf 1035945575865450695) (lf 1603340847549022244) (lf 3162439))) (node (node (node (lf 118207768879251) (lf 3408255) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973103820822) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 10805829787) (lf 1638472) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 50033349713947) (lf 14020088509751603462204)) (node (lf 10847144907794660253730) (lf 4765294659) (lf 140202699612375) (lf 3277089)) (node (lf 7449468967) (lf 14564335817) (lf 1974441) (lf 3424599)))) (node (node (node (node (lf 1417373) (lf 3424613) (lf 1417373) (lf 1417373)) (lf 62126769446953) (lf 1679437) (lf 62129722712141)) (node (node (lf 7969822190145161560200) (lf 105564391079976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 6107586627) (lf 1657386792661942320)) (node (node (lf 123708011454623) (lf 138552827412566) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244527) (lf 68725987057755) (lf 3162371)) (node (lf 10994520702001000833058) (lf 1459208065542299714) (lf 123710025179297) (lf 3424565))) (node (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 483379) (lf 15906513101) (lf 139104127639725)) (node (node (lf 4093878299) (lf 119858847760436) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 122610110882003) (lf 811059)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 1135030266232520860) (lf 3195149)) (node (lf 1417261) (lf 12027736546106405347394) (lf 6913024067) (lf 3277119))) (node (node (node (lf 85772108734610) (lf 3449251) (lf 85772108734610) (lf 85772108734610)) (lf 93091568025198314593337364) (lf 14027448519) (lf 69826572574767)) (node (node (lf 14832607389) (lf 138550948364346) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 14564384969) (lf 8523833451)) (node (lf 99517413499043) (lf 11806208975238779502624) (lf 69825364418639) (lf 3211543)) (node (lf 15906250925) (lf 48933166964805) (lf 1612349146651181126) (lf 3375433))) (node (node (node (lf 117658348617879) (lf 3539327) (lf 117658348617879) (lf 117658348617879)) (lf 1515577) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 10671579287) (lf 128656283091016) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 122610379350219) (lf 16980345020)) (node (lf 126455112851618) (lf 6644392003) (lf 140202699579599) (lf 3211559)) (node (lf 12819243183) (lf 58829979623499) (lf 109412288176133265261609034) (lf 3211609))))) (node (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 129206509478091) (lf 130307900334251)) (node (node (lf 84628054252200188107210772) (lf 109961363914776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4362543129) (lf 123709085556937) (lf 9372026984762366017742)) (node (node (lf 14966841503) (lf 1835104) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 122610245066955) (lf 1720444884832075838)) (node (lf 10920724719606218145828) (lf 15235326147) (lf 9371954918371161129118) (lf 3457321))) (node (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 6241787981) (lf 7584194637)) (node (node (lf 50031738707987) (lf 123156577386536) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 14430134419) (lf 16175177905)) (node (node (lf 864779649745649816) (lf 131956025983066) (lf 864779649745649816) (lf 864779649745649816)) (lf 8523358271) (lf 68725987057693) (lf 3260675)) (node (lf 129204361732267) (lf 13691846853) (lf 8302034753247350751392) (lf 3408183))) (node (node (node (lf 12013723795) (lf 3457393) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 1695823) (lf 1080994218401956012)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 846779546229620890) (lf 972895731106496662) (lf 1728691)) (node (node (lf 8338730055520019054755) (lf 139654083887216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866527) (lf 53332690034767) (lf 3162383)) (node (lf 4094042157) (lf 127008023060679) (lf 15504007331) (lf 3473729))) (node (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (lf 828761849185206420) (lf 14966972615) (lf 69826438291503)) (node (node (lf 6375612447) (lf 119859653066816) (lf 6375612447) (lf 6375612447)) (lf 68723839311901) (lf 14564270233) (lf 8255135803)) (node (lf 1368103) (lf 106115288670369) (lf 123710025195679) (lf 3522841)) (node (lf 3288719403) (lf 12101460473106039095304) (lf 16040911047) (lf 3244363)))) (node (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 120410416439491) (lf 1071986469458690218)) (node (node (lf 119307280490633) (lf 126454038577176) (lf 119307280490633) (lf 119307280490633)) (lf 31339638497305) (lf 1080987069898670284) (lf 9372026984762097385646)) (node (node (lf 53330676293663) (lf 2064508) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971869) (lf 999920078253867210) (lf 14093884496544365527102)) (node (lf 11879653541) (lf 14161633475) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 1204243) (lf 3359083) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 7315628109) (lf 8389501005)) (node (node (lf 120409073885339) (lf 138549740404776) (lf 120409073885339) (lf 120409073885339)) (lf 94905178115550791936065562) (lf 1761367) (lf 958563)) (node (node (lf 2617548835) (lf 128657893703776) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 123709890977949) (lf 3416479)) (node (lf 102816082649251) (lf 47834058006599) (lf 1013430876934635680) (lf 3522871))) (node (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 5302214727) (lf 69826572574827)) (node (node (lf 12684861595) (lf 1523770) (lf 12684861595) (lf 12684861595)) (lf 35738222026797) (lf 53332287348809) (lf 958517)) (node (lf 3557072931) (lf 1144019871287591070) (lf 69825498701911) (lf 3293455)) (node (lf 90673421238059478307651620) (lf 127008023109831) (lf 7315431461) (lf 3490115))) (node (node (node (lf 5838659603) (lf 3539325) (lf 5838659603) (lf 5838659603)) (lf 4228276263) (lf 1712209) (lf 132507192090831)) (node (node (lf 6375596055) (lf 131954281152576) (lf 6375596055) (lf 6375596055)) (lf 95509714830349899919622172) (lf 52233044189211) (lf 14020088513050675216444)) (node (lf 56628003266595) (lf 869299194036617376) (lf 140202833862863) (lf 3277083)) (node (lf 3154468903) (lf 14564270279) (lf 1892553) (lf 3342675)))) (node (node (node (node (lf 13423018121) (lf 3539297) (lf 13423018121) (lf 13423018121)) (lf 35737416605737) (lf 981897982156300482) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 139648178307096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 6107619411) (lf 1657386792662171728)) (node (node (lf 53330676293657) (lf 126458199326806) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808193998979228) (lf 999919527894007962) (lf 17114579134)) (node (lf 58827831877675) (lf 4899512387) (lf 12986944728738332016672) (lf 3211569))) (node (node (node (lf 1812127763) (lf 3506539) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 15906480331) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 109963242962996) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 12617969311018801217558) (lf 1007699)) (node (node (lf 6644097059) (lf 128658296356966) (lf 6644097059) (lf 6644097059)) (lf 8523341855) (lf 139103322218653) (lf 3547567)) (node (lf 837765199746654370) (lf 56630687883331) (lf 811075) (lf 3522875))) (node (node (node (lf 99516071190675) (lf 3506547) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 7449862223) (lf 62129856897103)) (node (node (lf 14832378013) (lf 126456320278586) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 1549287205854838808) (lf 8389615723)) (node (lf 3557138469) (lf 35738356162593) (lf 69825364451415) (lf 3195157)) (node (lf 15906218155) (lf 1035945575865442498) (lf 1603345245595533348) (lf 3211591))) (node (node (node (lf 118208171548823) (lf 3441023) (lf 118208171548823) (lf 118208171548823)) (lf 1396146674166186006) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 10805829783) (lf 117661166649416) (lf 10805829783) (lf 10805829783)) (lf 139101174472891) (lf 104576584825608357357961290) (lf 139104127525053)) (node (lf 96218610196643) (lf 5033730115) (lf 122610245099679) (lf 3391779)) (node (lf 7449600047) (lf 14027399305) (lf 1646761) (lf 3473751)))) (node (node (node (node (lf 1679517) (lf 3457381) (lf 1679517) (lf 1679517)) (lf 11215908654132681343016) (lf 5436448843) (lf 62129722712109)) (node (node (lf 1269787) (lf 109962437656616) (lf 1269787) (lf 1269787)) (lf 12953526441) (lf 6107586579) (lf 1657386792527724592)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244511) (lf 53332555816989) (lf 3187075)) (node (lf 10994736874783114616866) (lf 112713432342723) (lf 123710025113761) (lf 3473717))) (node (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (lf 417827) (lf 14832738501) (lf 139104396091597)) (node (node (lf 6241361947) (lf 123157382692916) (lf 6241361947) (lf 6241361947)) (lf 102816351084699) (lf 122610110881991) (lf 679987)) (node (node (lf 15235063971) (lf 131957099724906) (lf 15235063971) (lf 15235063971)) (lf 140200686117051) (lf 1135028616763637916) (lf 3244301)) (node (lf 3288703019) (lf 12027736550504854511682) (lf 6913024035) (lf 3350935))) (node (node (node (lf 98966516703378) (lf 3187075) (lf 98966516703378) (lf 98966516703378)) (lf 93091568007182266614972436) (lf 16040730831) (lf 69826438324327)) (node (node (lf 1302559) (lf 139650460008506) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 14564384921) (lf 8523833435)) (node (lf 99517413531813) (lf 11806208975238511067168) (lf 69825364418591) (lf 3227927)) (node (lf 12684992677) (lf 40136939708425) (lf 1612349146651181094) (lf 3408201))) (node (node (node (lf 117658348609682) (lf 92369177608216) (lf 117658348609682) (lf 117658348609682)) (lf 4362543157) (lf 12396644407632502292552) (lf 140203773485263)) (node (node (lf 12819095707) (lf 131954818023496) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 122610379350171) (lf 139104060407996)) (node (lf 126455515512999) (lf 97322144410151951708749891) (lf 140202699579551) (lf 3309863)) (node (lf 16040468655) (lf 58829979639883) (lf 109412288176133265261609002) (lf 3359067))))) (node (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 84628054252200188107210760) (lf 1245208) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825541145) (lf 132506252353741) (lf 9372026984762366017710)) (node (node (lf 1318945) (lf 1884262) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 122610245066907) (lf 1720444884831944766)) (node (lf 10920724715757726105608) (lf 13624729795) (lf 9371954918370892693662) (lf 3522857))) (node (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 7315529805) (lf 7584194605)) (node (node (lf 10404224882845128286226) (lf 126455112319016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94905178124558541550665770) (lf 14698569923) (lf 16174948529)) (node (node (lf 1008894837821505688) (lf 138553095848026) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 69823350956079) (lf 12839366271999406604316) (lf 3293443)) (node (lf 102815948431523) (lf 1630279) (lf 1013431976714764448) (lf 3424567))) (node (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 5436465223) (lf 1135039063399170220)) (node (node (lf 6241624093) (lf 139650057355316) (lf 6241624093) (lf 6241624093)) (lf 855786745484361882) (lf 999917878962077846) (lf 15168323762)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (lf 864796144299262110) (lf 69825498701915) (lf 3211535)) (node (lf 7315267629) (lf 118211393151171) (lf 15772442819) (lf 3522881))) (node (node (node (lf 2080579607) (lf 3441021) (lf 2080579607) (lf 2080579607)) (lf 846776247694688404) (lf 16040714439) (lf 110620845065368920025317422)) (node (node (lf 2080595991) (lf 123158187999296) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 1008925627905540248) (lf 2072701)) (node (lf 56627600613411) (lf 869299194305118384) (lf 123710025162959) (lf 3162395)) (node (lf 3288719399) (lf 12101460473106039078920) (lf 16040911015) (lf 3490127)))) (node (node (node (node (lf 40134926082057) (lf 3473761) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622121) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 101715631349897) (lf 128653061865496) (lf 101715631349897) (lf 101715631349897)) (lf 35737953443865) (lf 1080987069898670280) (lf 9372022478413690945710)) (node (node (lf 35736342732825) (lf 2080894) (lf 35736342732825) (lf 35736342732825)) (lf 7084401006900703232156) (lf 999920078253867162) (lf 140203773386943)) (node (lf 12416524453) (lf 15235375299) (lf 12986944728738600517712) (lf 3309867))) (node (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 1080969475564863656) (lf 14027432139) (lf 8389500973)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124557991190806554) (lf 52232641470487) (lf 958547)) (node (node (lf 2885984291) (lf 131956428636256) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 139103053766861) (lf 3449251)) (node (lf 129204361715875) (lf 56630151028807) (lf 1859683) (lf 3359035))) (node (node (node (lf 29138736029715) (lf 3391859) (lf 29138736029715) (lf 29138736029715)) (lf 837768498751226002) (lf 7449731147) (lf 62129856929871)) (node (node (lf 14832345243) (lf 117660227125306) (lf 14832345243) (lf 14832345243)) (lf 35738222026781) (lf 53332287348761) (lf 1777849)) (node (lf 29140078370853) (lf 1144019321196232862) (lf 53332690001951) (lf 3326223)) (node (lf 11879686315) (lf 963883583378350274) (lf 1603345246266867780) (lf 3178821))) (node (node (node (lf 5838725143) (lf 3359103) (lf 5838725143) (lf 5838725143)) (lf 4228177943) (lf 53331750412361) (lf 132507192090799)) (node (node (lf 6375858207) (lf 138551351017536) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 51133398278171) (lf 14020088513050138345532)) (node (lf 6912532515) (lf 869298094524989600) (lf 140202833862815) (lf 3473695)) (node (lf 7449468971) (lf 14027399365) (lf 1892521) (lf 3359063)))) (node (node (node (node (lf 13423149193) (lf 3375461) (lf 13423149193) (lf 13423149193)) (lf 62125695672361) (lf 1053955576194228418) (lf 7584194667)) (node (node (lf 7969822190145161576596) (lf 98967321215016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622761) (lf 5839151171) (lf 1657386792662171696)) (node (node (lf 10625612834976808796184) (lf 128657222615126) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1564735) (lf 1810525) (lf 140203706269886)) (node (lf 58827831894059) (lf 5167947843) (lf 12986944727638820388896) (lf 3375413))) (node (node (node (lf 5570256915) (lf 3539307) (lf 5570256915) (lf 5570256915)) (lf 3557187619) (lf 14027432133) (lf 132507057873069)) (node (node (lf 1286173) (lf 1474612) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 12617996333166656798742) (lf 1007667)) (node (node (lf 87650737709102135901454371) (lf 131956831289446) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 96114251527134608856825886) (lf 1135030266232520908) (lf 3383707)) (node (lf 1053937981860438178) (lf 56630687948871) (lf 811043) (lf 3178813))) (node (node (node (lf 99516339626131) (lf 3539315) (lf 99516339626131) (lf 99516339626131)) (lf 93089501971846011145191444) (lf 100949364644900102929465414) (lf 62129856897071)) (node (node (lf 12684861589) (lf 128655343566906) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 123709622509769) (lf 8389615707)) (node (lf 10773132750418941878306) (lf 11806208975238779568176) (lf 69825364451407) (lf 3227925)) (node (lf 11879686309) (lf 1646665) (lf 1603345246266621988) (lf 3227975))) (node (node (node (lf 118208171532435) (lf 3473791) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973103722518) (lf 62127843418185) (lf 140203773485287)) (node (node (lf 12819112095) (lf 119860189937736) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 104576584825608357357961242) (lf 16980476124)) (node (lf 127005338427555) (lf 5033746499) (lf 140202699612367) (lf 3227941)) (node (lf 11879702699) (lf 7969930299079227113608) (lf 131956832010408) (lf 3490135)))) (node (node (node (node (lf 1679533) (lf 3539301) (lf 1679533) (lf 1679533)) (lf 11216124835161333678124) (lf 5167996997) (lf 8389501035)) (node (node (lf 50029859676187) (lf 1376296) (lf 50029859676187) (lf 50029859676187)) (lf 12953526425) (lf 12470404365078690807826) (lf 16175194349)) (node (node (lf 123705863938201) (lf 123159932829786) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956091) (lf 68725718605901) (lf 3195139)) (node (lf 10994736881380318609451) (lf 112163609419970) (lf 123709890961617) (lf 3506485))) (node (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (lf 417811) (lf 15906480325) (lf 139104396091565)) (node (node (lf 4093911069) (lf 126455917625396) (lf 4093911069) (lf 4093911069)) (lf 855787295844221098) (lf 122609976631495) (lf 13651140117477859147826)) (node (node (lf 11476983971) (lf 138554169589866) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 1135030266232406172) (lf 3260685)) (node (lf 3020251173) (lf 118210990497987) (lf 7181459523) (lf 3375425))) (node (node (node (lf 98966516727957) (lf 3219847) (lf 98966516727957) (lf 98966516727957)) (lf 93091568025198314593222676) (lf 13893198023) (lf 61030076833871)) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (lf 35738221977629) (lf 15101272265) (lf 8523833403)) (node (lf 94569275629730) (lf 11806208974138999439392) (lf 123710025195735) (lf 3408153)) (node (lf 15906218149) (lf 48933703852101) (lf 1612345298024710182) (lf 3424585))) (node (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (lf 3825639465) (lf 123709085573325) (lf 140203773485231)) (node (node (lf 14966579355) (lf 138551887888456) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 121510733439179) (lf 2089087)) (node (lf 126455515504802) (lf 13356277955) (lf 9371954918371161194702) (lf 3375401)) (node (lf 11745452199) (lf 58829979607107) (lf 109412288167125515646877738) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22da40cc86510312bce11a825880fb026404d803b00f92bc64ca827095df08cc4c54aed8daa187c3744a658da62992575c6d30dd12ba610d869c95cf19dc3884ae58d921ba44a785d095c7216c40d4ae1930a1b1a56fc85b0ec12b6656c88768c13182428a4adb84662b0c13e8ada95bb1b4c3118a0b15521ba23efc85b0fbd2b6e43387a704e51eb63e487ac95b3264c2ed4ad78db61c1256ac609058d2b4e02380b295a3010c1604acf92ce1b1a566c6710e212b2e25885db0feb264c3fa424f849e1b1a564ca0b15061c1a545c4cd15152b1e5418702958b003c0c34ac385c21b2c3764ac1908e211255fc3b108f60f8255ec2490d8d2aee18f87049573185c55b44ab800a00242554ab78b6617424ccc273133209c23a4c74900452ad654282729023204c4084ab38daa18643744a69800e02c453449b1936217f2558c6c5082625a415e8514955f045453a8aab0b212ab636c82d70dd91e1636c878495571fbc4044aa993822182553c695154b21bc551c871107d2a86346860a953f09141604a9d945e1bb254dca2f0e05206640c89bc9533192c2dc85da952f08cc12c47a38f46208413885dd062e19243894a9594f61b1a549c6cd02a626f2514ca290f452a4626e8a3294df1b6c5374a8f83061a5a4e2c9c500452a360b585dc951711ec2c7472d82d61afc2ee872d109d2a261928a27150f09c4542c8750f4f216c3d34a8390ea2a0642d882494ff17043054a7d8fee204c3d54a7b800a001c2e54a798fe221944274a778436062253ac06b096529ce10d869694e30b2412c4a6f8c9a1c0a536c4a90165286e2d986170c9a286c2e84a6b8a561bea534c4170a291f1e2e586c68e6b1cd43e34a678cba176a532c54d0e05298e11d8272929f253c40d4a6188f61a5252fc47b0d39297632e85dc94b70e642e743e3872a0ea41f14a59892e1c6a52bc31904e5295630f86ea94a71b8c11d86be94a3043c02880848e3f217c38f496d92da008a527c06b04e9293611982729497014412d473985960d6238ec73900311c6e38e871a93d30ec4258483d894227a2333c0230cce1d34403883c949327442e84709863e1c223f1c85d0fc5291e1c0843107450116022807893a70c244e94a458e221c541a089b8948710f41d1463d947e18fc31e89810042290618486fa947f1bdc37c8307130128f607a810106d52606298898094771b745134a39865a281a51bc1dd004128d6192870494670a643684737902e194c39b886f0e1928c63748a2f939e2182516c66b0e2128ae2a68a26945321c440b4a27864a1c1a3f9c85b0fe51fbe43887ee944b086c0c54a239382205a3ddc74b10761eea23fc47f0885287e186830b143d28861d885da889711242254a1f8c7a00823a7c24505de0982395c0230e561d3a50ec2d70551286e50887028fb7208443887da94331b0c30649f9894227e250bc6630e05285605882c694270c1437d47878e6a1e1a3c1c85b0f0528464e78816941f283437649f58c7a27d2506c94f0f35282e3298a098b62176a2ebc5b10bbd174e2e986ad0bad281e2a68706940b15ec501c6810e21280638189ff939e20224ebc71313ae1c524fec20500551ede3cc87c08897112c38142ed8f6e0bb24fdc2930da11e66432879893f3157c26149f790ca20624fac63f004127ce4b0877e8ec7204c3b149f18f4621c43df476790ba1d9a4f7c2c906b1115638384550e091d1e01180a90e8e1da642f876893db104c289478585a21bb2398c7310f0927ae35f879710e221324f4c571082214524f3c6710e252796432886293c7273c3cb49e189b215a42d584c3098e128c22d83eb07a1277e4b0879692bb0cf44ae472d8e5a208a4eec5410985276e2b484c293b3104c28a47a18e6a1e824ebc57d13ab19d401549d3860e00824e8c81d0f39273e438886e939b1b0c13049cb8ae6132212fc51b0dd9095e12b86b104bd1f8615387af8e6e1eba399c7330fc127263f9885b10e9271e2b585aa938b1d243ebc8590fad1e363b6883b0f19270e11a82d704b127064388820937f10f401049bd8b6217424d1c4e30da11cbe21989a2810308cc43788750e6e1cbc3cb87bf0f4e096c1ac808104e526ee0f2819a9373119c4d749b78366184a4dac5b30c2e17f24d9c5b30c3e17ea4d8c861105b21c441649af841200aa4abc6cb12ad26b621a81d5004126ae0d682c6935310d428949a784fa1acc10d816b02a617740c289a5904221c43bf49a3886a1bda4d0c6c50566143a4cfc1a3058526761a283430055266e3398710933301bc0368990932f09c42ee89958f52264e4238826932305bc0b8895392a6000a4c7c3450afa1c624c6c0b10a1d2076398881c931701ac139498982d609c24c3c5770055258e001815512c526162548983894e002a4c0c52f004125fe17f895e92fb0bfc17e802092f7092c4bcc24d001525de306861303c210d40104975815a257a4b9c40b004125c633f896f8cfa00aa4b6c7470e770064390c7210e7525ae32585dc8e371c6c00149698b8e104c30849678b8e172400549658006258e00c871b10ba1ce24b0c8710f45257e31d86390041257612282ef0581256e196870492b3188c4abc2e10dd50f161e284c092ab10341c8495380461c7c42f874692a31d1c011494f8e5e219a4a6c3850702182a4a5c4a3094a002a4a4c15904c9) (q (ReplayFast.packedGroup 6 0x8a39fc74b004500663a180188e7b1cf400c47298e7e0062001c72900051c9e39380028e4b1c9400147238e46000a4dbc5c9136d259e358896694371b6c50d40818502020219bc653066d2b963118ae4952b1b3457d4a238b62288a023c047152929a62548a6892b31b244ac4b3d8d962cf2528c28b14a11c2636f870894ab1b2452a4a398dbe28e257cc2a116a12ab63658aac93871b2c4e1495b8dbe256a4ddc6d312ad26ce36a89b28e9f0a4c3a741bd837a26ea567c43115f1259e35d823d02ae1742422c11505160d62412c0db0a7e007c18a481b85ea29aa016c5ef005902165528704805b17cc483890b16ea0a745ad8085005a241440d890d05ea2d6436886fb15ea16840ed836e903716c4042833d121e194c18b86c90da61c1443a887710b6211c40d8825108a173c505886f87b21a52016cb5b067a243c3298339067600ac222831708f62dfc42d88251642282c1d883ab12021a5441f887110de1c2c56b8acf0aa624244b3802d13212b3e19e890f06720cec01583170e0a2b5c36986dd1212243448182f5082220f45678b7896ff210c5ad869496fb10442e086790c152dee53a888696f30aec3094b77930a14325bac5f511e527fe4ff85949067211c41940118022026a5b9c9cf14dd2dc630385128f37216c3cd4b6f8aaa240a417c865105d2db606782c096d703fc16046378c6a18dc0104b6983560afa3a2c74500452d9e0ea81b696c715a438a4b3d8a4a0ba43764b3383ea07cc13847418032201c3a04aa78aaa125425848638d8a0b02410c6190dd51d8628d890287bf11ec5538a64844b2114423880e810b0a743b0890d010a24042fa88f30bde17cc483890b0d920ec4112890f1416208c410886510e2218c41f8b3c844b0ec42d88761121a1b2431187130e2a192451185db104221c441f86950a820ec423d83df120a2b2c2b18b2a810b2ccc2fa88f316c60894487829d0ec224345b388870bde2da448388b7010a241426c86d0810b1b2423d84d301091d8617a86f90df60d9c1b481db0882095606a8020810b0a042d886d30c461a544218841107e216c432887110361d84412886310de174459086eb0dd21c1438182550b1a09bc0424b69853a0bbc3a7818d06cd2d9e14e8b64844b0a741128b6589ba1b42593cb270d292d8e59986490e26243c3298b618bde241a5afc6d30dd51c7e38f80028e43087400c87210f29286650c82be96bb1af453a4b5b8c2a188c4868b5985ea1be25abc61712112d560a0813f057d2d4e552869696a300442728098969f1b5c5a6c51b0dd12d2e03588869693194c4834b478592219443186ea8f7705bc2de85dc866f195432b80230f760cda112c7130e2a11a42be8569160608941b3836d05e6049a5a2c65d0e052d0e0d982be968311a40154b3f8c32242259ec6530da6188c34b86eb041a0b241b34ad1849a2b4259dc5730e312ce6106816503212cde25086c6966b03cc0648126966717cc4854b31887a0e92597c69515472a8c4104b2d881e0e42595c49512052ca634b8b278dd62c964f288408c870b1c15f80cd12ed1906320801f0c852a560248a94959f192418b8971121e1c2c38285410da61b744868903159e257c30080ad0a621442567c6fd130214ac0d5890512d215344bd8901058a12840588ace92e30d144b84b238daa26d23e9c85d0fa52c862d886530bb92c7e11d832d05512c7600e801b0c890d2e28681e1019a1cbc0104349869600941a44b1b90ce203429286ed017e164258cc3350aba1c1a58bcaa712b52c1e03584d109692bd629985350041278600e801f061d275e23d864b0c321a52427c26504c2035c02d4827850608ec18c827087b72c344eb85f30bd6241c586899d119a08ec1ed889e8f47213c35f43db962e0cfc1ed827b05060a1c36884dd11050f6e0b585eb162e07ec33a87110ad22c342f88b070d5218cc53c8541004a0c5c4f082710f461ea44388847102e202441385df15ea18544fa80db074e17c437d851701b222dc479890507b6174c0a3826904ce1b3c14c86c5008a13121edc3db07b2163a4cbc5b9132d2c5e2f98b0d005615f451685eb14f204042f88b1709460f4426384dd0e2219241a0899d062e23344708907110e227c147823b02d6265a58bc57d0e2219240808a2d06822c3418b85eb0be2130c26484dd074e0f441c586c7046217cc53c8907113e2c64470828f162d2c664418283162f05ac57885da93c32c344f08b03162b19d4588c3430e252c362bd899a961708140bc4b098afa15ec01549e193c21be430a85eb0be61a7c38887130af615f401586cd067e08cc58488cd059623824f0cb0b0cea19cc3358b0d13c215cc250852f0e2a00ac07e81010a2a13241c3841693c32c3406d8b0b0ce619d43388b11003e00ac2be871501ee04044f0853896232c3406d8b0b0cea19cc128830f16222c4e2be802a962319cc33a8b0f8e2a0d040154b0d95fe2c2e38987110af615f458285690bd617c42f98b0705920d1c0fd86a90c2a1b341198b09913e09fc57d8906960f1a8c24484390ded2c1619f802a960700ac4ce857d0e292bee0a98afb15252c0608084c895ff1a7c37b4afd8a1e14441c6841694f316c42d9893494a7294c53c8a748e8b21743a24afb93a2096257cc381082d288e2ed8a230b9d2bde35f8a7909612bd637b86fb143e) (ReplayFast.packedGroup 6 0xcb444f82a510ba09fc05445518be2242a054c23505ae02a459e886710c21e6c3d78bbe815313a411a82d70aa21c1c43a88730f361e9c4f287b104e62ab415480e70a4602a22a8c4e9046a15345ef85511202279444384a109ba27722a8c5510aa608d416b8bdf10ce21843cd87af139e096c15482a70e0a013c3a34bdf8aa2154c11a82d7155a1bac29187e10e7625445ef870510ea21cc3cd87b101520aa25efc23505ae07bc15387b30f3620ea3f0c2350fc11d5e3ab80528edb148c5ef40a9846a053c12d872900621db405447e1829e07043f08796981f264c3a64bfb8aa22fea1ddc3bb116d30364618653117d302e460864d11850eee1dd8904981324bc326892c93bb1e9443982730e0e01844ee4c07863223c2602c751102e1742601c81d0ba13006264857100552ffe1e6802a97fb07ac0f98184975309cc5998ba900e12fee225858e97f3194c474478d81521e340ce4b6591d619344764a418a622902169c29f16c9053e169814f15e52fd63db825a97db0b2c086835887770eec36f890e977f096c05c82a8855b1da43c5819d055a00c405443e7801e0f9a312c62508f21a52215c1530b622a4c332842a93c7054c2e943bb87762434487889f13c615344808bed177d1d1e0f78746977f278c2a0854d120212841a589810a6214bc5fa87c310ea2efc4af89f517ef2424485864d12b52efe37c82c913a60764470831f06ae2114382821b110e192448584dd0be21aa45df84c086971bec37b834b0a1d2fd60a98ae30f362bcc16486f90df61854298895f14372adc48449e382a6278c470863d1216286c4848bb7861214bc2988bb697e7257c37c4bf188c22b3a1ddc8b70776241223ac7b510f50eee48783bb08ea227a5d5c6b90ba111d64868bab08ea2fc45d5887088eb11d45f8c54712052a16146888688eb278c542847517db09ec14686d109ba221a23ac15310ea1e6c57982c917da21d43cd8af305a60b5411a825d10f220442db85b517e2132c26e84db11c2242444388f30612013c28b87230b1e11d439e4bf18b6221e440886d111c22424483829f061217ac2f688870a2e242c4798bef88f6134c2c74bed90ea2b8c2e886150df12a160a98a1b12162a145f5c5eb120d20e624e8722885717544a8842b0e7518c6318801910712fa60cc813697cf11ec32686948b7f16fc5f2c49b0f452f8e0b4816712a52f8628c8bdf88ea163a5eec21b06ad2f6e0b58a5c8147127424d80a312a52f6649e847b11f52f5e408858e97ab2424537890a97a71bdc37c872f17a3036c29c4bcf920a13344794bcd8ca6242a5e5c73510f52a16438832d04fe05ac5428b9897930ec45654bc7865a26225e2c21b05120d5a5e1c32d04e52f062dc865d0f4621cc3814bbf88b61222108c2110d352ef6198832f12d91c9602987250eb12eee05289648eaf1d5c39e4bb9820e0db25dbc95f13a61be25dac6e512051fb610d87ec976716c42d989070cee24225d8c2350f452ebe391876a87772eac1dd88b697571b7c3728928877708d4489890f113e2414480890d13c6054c47083bb0996133c44387e5853e1b421ddc903092a2eac4fb87cb0f4616c42da85b70b662424184851709ee13d405180a50e3e1c8c3f283bb09621dd443c87070e060cbc5d6c44f12a10eee22683bb08020e6421085d286131bdc37d830912bd2eae439887097531d743a44ba790e22e963d1887297471cbc1c8843f087a1bda1ddc44d0776000c3ec4ba1920a240c2a18900973f16d45cf49e3863e201c4f18706973f16dc4a948078596201a5cec6df0dba23425cdc6df15f5244e5cd8b9d123e15544894b9d8a8e15344884b9b926624742a18928973308ec13841a5834a183a321c1b30c852e5e23c847312d92e5607c81269727080c1038144972305dc2f44b8f836618dc3064b8d8c6e182a5c5c02908c2184c3fb81b497131b6436a88d6970f04542c94b858dae1b544914a5d8b72297257dc87115f52de65bc8b838c3e25025c0c64b0bf52dfe07f80b296f329544a04b5b94f22d4630f85ce95f7289c4644a558b66173a4b3c6230c3e24f2438c32d0e0d2196234868d10bf00942c345838b92091c363457f8b06009c2bf485d8db21b4c46e485b848e1b1c09e826090b3098c134824702bd215e141828510f92156035888a90a71b5c36c88d090a30b5c36c862310762834375484d803a02ca423c60b0fee191a41dc1531385204e132826303ba057a403c2350512200e0a982588fff0c6414183568ffb104c1c847f78c16075430947ed84760c64141816b04e227c41ab47e782a226f23e6c23312cd1ef636a8a5480331ef400c40038f7a000a011c80700451c9e40387268e7f20ec39f472990761ca2392c83b0e491c8e42c87228eef21643bb475d90b21d723abc8590ead1e2e42f878a8eab217c3aa478990ba1e223b7c85b0edd1e8e43287a2826f219409b47cb90ca1ffa3d8c8650f611d4643887508f9321c43fe41cd8f9207323dac7c90f691d963e4876488af204c22b474b90261d2a078c81301e100e640980388f23204c401477590261fda1bec84706f91afe42b86be8ee3215435f476f90a21afa3a8c84d0d7d1d3642986be893f1fb424f44578fce115a1bec7cb06f91d2e3e6837c839b1e440e641378eea04da078c77101e11d0e3b780f080731d4401c40238e9a))) (q (q (ReplayFast.packedGroup 6 0x169a0c1c2e1064a08cc13e887510f61e6c3d3873504b209c40c18c8185c20d5a2adc23304fa0c8c0378272875b156c1d684b08e7309f418c873898ff193456b4c7d8be60a8a379c6230de521be0b5886e98f71b2c50686ea964719345914c7982f217a2076c33504e603b43834c778c5a278c21486e898eb0cd403382728137138c04d4c738f5a09d2638c29f13451ee603784b285d71ca43dc82ea98df0ec45834c6d8c9616e43964bed83fa08b218ec31d17d931ae1ae80bf06ad31a60a6872298cf084c599869698cb158c38a4c638a862a2a630c1b10c19317e192827095771b7c55d4c5d8da62b0a62dc10501fe0b0a62cc56d1335315e26c89fa98ab1374629c2a10da1314610d87fe989f0ec454c4c4d82a6086c38487c306ad312e2f48c498bda0f3a622c33d0e2930f6545880d10161fcc4f284b10d6a1ba260fcc1f06b104ae09581250b3603dc38a4ab782aa2ada617c4b5184f1fd42ef4add8fb60f92547c3b5076e254a525c30b061a00824dfc6f90dee0c2c18689be92c71eb435f486f9046177219bc2c103a60b1a0f6c2330b622a4c54a816b102e0b844e089610bba09d413880eb066d066e16887ec826707b4099819a8fb32a7c162820116cd1ed636482e10512054c38447958b6619342e7877994e61d064fb88408e571b342d98c3d15711c26571879b0b17174435d825888ef1c245528a72889703e4092441f883e0e6a1eccc3d0b9d08760a6896282af1b24173862f0dd503be36986230d9216c432981570e0a1c0c0778a4b043a176c5118add10462a0421489f713ca210c4de86eb0d2a031c0e4871d08961d1210ec6530da6055c3828a4b0e0616c431186c9043a210c4208ae313ca26f42e786e90dd610a406381c908ed0876369865302ae1c0c22883d90e0a292c07785b10c461b2434a87450e561fa43ec821d0b9e207443486e9084a162c23e421d88a20dcc21183b90a9a11f20abc6530b621b4c31186c910ea21cc43b8ae31502279456089bd0b9e2c8454786e90dd61a5c0e4812d0852079c063873b0e821e543bc821d1376055a1ecc6530b621b4c31186c907b21c0c43a887715c62b0443785ce87b30f6432985b10da6188c3648843108220fc57189e5139e26f42e786e90dd61c140e48399018e292c23bc73b0f690f6632985b10da6188c36486950d2e11dc1ec85cf102e20744e788690e0a1ba43758a4b0f6a031c0e2873a9497194c31181f103d22c845518696943703ec03c496b8b86171400547b588a2155e0778950865f09cc0f8827483df013c11c825a837f0b84145879b15c61b2412b825900a2013c35d82370ba21754316862f072a25920cec5b912d5026e091809a8293155c50b412f8c2a18cc50d40c5818a227a074c12f037e0672062c1ef0152309c485832d04fe031205ec0bd0a4d031616b86df046a162461780c510ce21843cd87af139e270c0a782a705520cbc382814901d2292a062c6df0f6a0312617c6df0aae115451780c48ecb021c3b287f8984f0b5c36f890b065a1c1c43989e50c461baa3dac5590aae0b5c36f8235155a309c276851f0a420aa439d87b512a221ec1974bdd8c461a525eac8610f9213d2156c7b510d907be44f86df046a02a45ea8c45055a250c477831f05960a240f742ad8a820a944858bdd09b2137c61782ad120130be29586f70df627840f0830f019a034c28885a908b2122a5eec90b186230bc3cc87c111c20c7c5ee42ad8dbe08d42ae855b0aaa239418f82cb05122f743e187c10f7e1e6c3d889cf15e6096c0a782a9065e1c140a480b90559311e0f0830e988b3114486439f87d20dfc1cf4c459216311c43a8ae315723112623c95b0c9a311661c8908986309ec3684bd597aa30c2621cbf30a6a1bea618c90b11c20a246184bd58152242c4868c3917aa21d457189091573054c55c4c4189b22402438c6df10e130e61848535187130fe5088a6e83df07bc5ee4c3d903a1d3261dc153030d0cbe36f832f0cb61c1261cc30917e60c1c57a4c378b721e8a61ac6170b9d30ce08d836a98631b7c18f8bdd17961c1a0f7c7c30f821efc3cd87b1139e053c57982a903de0a9a5eec2cb17b930be40388e0985b13341d88c2b8bb61ae42584629984e30a438e85230c521ba2614c52505b61bb2613c2d90c561baa547cb210c462a3c4de4c25851e04541ae4c2382d62e622dec5bd02ce177260fc73510290ea61d48c1e83df1154382814901d207bc525c9510c9a292a610c9e50f492836506825a95b3198c1d78ad9142d307e24b84b0983b0e9c56442ad8c9a0ab44a847d58faa0ee21e2c4db0789306e18f8bc585962f1260cc31f0e0d305e5bf85128e7f1cfc28647738a3a1dca60ac31f18270b2c4224c11899a11ec54580c10b292f7e23b861b0d292f0e2e486c68ee7028427b473f81fe144a08bc1170e7e1dca5dfc7b10f812cf6216873a94971e2c0ce42d5846a0b5452540a9815222da0e0c2d90dd6070415342118cb60842402c46f075a0f923f3c62f0fcd1f8611d8bc286631c1c19783310dda1ba42c78bfb05b2109c4b64489885e12221ddc2d1022a0d62054c90f120a02a415283bb10ba0cb4481851b0a8e2ab45178706815302a448747478b621752054c0a91209031611a82d7155a1bac21687e10a4e02f406282a904b61e6c3d945278a4e1ca440240a98776) (ReplayFast.packedGroup 6 0xc9447644398b4e16ac21c848a87d715a45b1871104120d1c6b480f7098e0fac2d54d9d8ad22d8c38883451372130426384a500f1366e0f081df04d1366617f82fd056200844c0840b0a212ff6592869496d7118c250851513961434237c0cf0085114e0828b6a86a70ebc23783e485db09fc0b585b10d9a054c2ea8817103e27044b087870f4234a42ef827104ea2ff40c2825904ba114c07581c506a6030c3a282ec93b713644ed4d97899a27a26cac70b150634a22e6c6530b9a2c826c9cd91128e1b5c4944d918da61b744934d8f8c22182c10181b49b1b182c6c6860e8eb71d543ad4d8d8b9208040da4d8b8a5e14c45258bf299ab335437b4cf5932621dc41487750ca613342a68cf513d11fd60b585de896f0ec42688c4f0fea12da6c4c45f070e10526c3c24b001503ee3418718808703ec0214d85815a0b12633c65d11811f36171821906ad1dde38e873d0e8a1ddc3e68c6680ef01dc0054d838202012a008c2a100213606196823b04f135fe24585a295371b4c54d8aea9afb167409086370d5135ee55d8a2f1a2d35e626c84c09aef1e8c439870c94470ec432e8a229aeb345c6b9ca2f1831199e32e8d22889f273c3e487070e0613d40fa844f0ccd2d462d98b509ae3104c1e74d6f847622c26b6c433082d295e13e8a569ad7054c44c4d6982020d1a6b3c01b0a7d359631188d88087010c0594d4b8e2a352c3884d638c46242a6b0c5b10b9d332e4618ccb117d357e3b089049abb291c28a850d019e10f429f4af9820e2be26adc6e11ab3303c54c431581ae0c526abc57b1aab19f43884d538cfe1c4a6a8c2090d11353e30a860b12cd35361a08b049a9704044dc4207840e00aa68ac7610dd107b631181ec8c531b643144c4d8d9a31323cac6170f29031637f80c496b709446a54aef850a345255cc5f916b52ade1408aee8d0f188455b46858d9a2ae229dc68500521a1a29bc537003a14ea63bc6cb18ed31361448c4c99c3188c6704d098d923422654c6c91951031612880c483831b640e04d4b8dfe02a25e0c6db1781337e3258cde8e131b343844b5b8d922d6a428c6cd10a12e6e1528b9a99df16cc6774c198dbe3062652c28919491bce36486f2997b1b2465e4c298db230a255bc6cd156d1dce3728772900b133440245bf8dc216fa5c5c4691715299e2dc8a669a7f1b6469f4aed8d922bb2673c65d15ad08de366823682931b740a44b918b8a2e42403c6cd100d2c7e36f8b1e996b1724673441f8cee32d21bac375083d347e22f8d1e997704ec65d4a1b8086286a6a4c2f50df52a5e13e8a969a8f092c36341838d96060a12bc5470a36163a11cc25904ae08e40294d458a9a29ba6a1c6d31455112639d844898f71b6416b8c7a9a830b446284d3f8d960b5c3754ccd864a333269ec14102f134ee639882a9a7304ec0af4d3785f61bf269ac1b30c19272e25089ca9a67001402e4a638632298a2c5c9f70f32162a698c66b1a5f0cf43894d2d846609d2096c5b7025a17424f9c27513e6061a695c2d300f11736541870a8317003c1478115043611ec2ca880d101e1e0c3ef8ac103160f9c2e68a5e9a5316c42ee4d2782c60512692c6c90c3e16cc3de85d10592051c1304d2385060c942d8816b0bba20ac4c987ad10ee317c35b8704810b19340428a729a43146c51d8a2f15d528ee2a38a3a9a3f0e1c1e84cc58426331268ec1651999346e1a6813f058d346625386c68abb01a42ae84b2931b12a44c64a25801e0a3c5124d178db20b443754d15864a262a689c4130a19337e2dc8cde9a23042c2c84d0f87160f42686c0b10589342e30f85d09a13188c67fccff0b9d341e64a83589a0b0e141d14d038162144a680ca830e0933fe40e88690dd133f613f8a9499f71e8c3d2898a99f312545d28c9e99ef2d540bc4cf58d6a1c0a679c517151529260a98a49100d33c617d8245057d33be30b85fa99db23745ed88d699d721ec39a835699d3001c02d4ce783661842672c2f705f20082615c9c10fde30aa671c2970532004a670c6c91651337e2688bc899bb110406d80209073126c41c4cdb99ae14d457a89f519b30bf437c4cd78df61bdc17f89f499ab257c18686fa8c371ab4355861b07f617ea52dc6c90c5a296a3f3c6c90fcd02fe3b6858f0b2211bc05f896c99a728140f58cd1805615f4667c3410e2907ae341833f0e250396382845501ca07ac4a84ccd846609f41384ccb8c962302664cc2304e209cc0b5806b1119331e44b88bf118622cc3f688b09847245461188ce998b08644b64cc381b6033c16141ed84fe07b2660c6dd0aaa1c0a65fc0cd016532f631189bc997707440da4cb9860a035437d4cb781aa049a2abc0cf016911262248556996b17042f44cb384c6099c14b815e996315342c74caf896a11442594bfd82d22ff42ee414b82a2052c4b24237829a08dc12e4cad8b8219ec6304cab8cee1c4a654c6eb0d661742653c5750985329616582351529328624a8ca099470e542da85d4994315542594c9f8dba15543834c9d892a150c2594c9b8a1a11a43054c998cfa15dc38c40e581c603943834b478b5e177415f8b471045325e1ab86eb192b27943e041f183e2079c1ab4c938436324623d869a991f0b7412c8c8d83860d5a4f7c73513dd322e3e089e5158532260d88612990f08241a64c8583620d0c1634c838a2e)) (q (ReplayFast.packedGroup 6 0x2262727c8db128e03144624c0b9816231a611cc23114112de484890111e6241c44384b71215393611a82cb0551392e01483469c930e040054e47815239163648e449ad735ac4584c6798ce22fa511c61f1445391636688c4989b0b8462647ef939e1fbc38386b5120a1b6c47d89351b2e245a63cc5ef18f1390e4c285130162002a720c2b90d8d38fe0b5819c92cf259c71eca4702b2261428980b10572002c1c286c692cf05644b38a471c4e0d3c523802b16ef15dc5bb4967948e05644c2851312ce009421b85ed008e32fc37e4e379c6e1b7c36d88d69c6f2374371894092cf00945238159130a144c21b850d0a820c5c1c98e2d1c6e259c2f685f51c65388601e8e2092cf009421b833f0bda259a5c4cb8911b61b8c49f49679c5a243453c839312ce38ee4708e398b9e207446688691a2d38de01285f1086d30d649f8c35128538d64b386ea96f302a4466484d96f2251a21bc3a1074a001c42643ef87de10dc1d24e2f803a007c18843e987d20dfc1d04b83918e22bc49d88f1170608cc13f82e1152912de03584b69c5317542e986c91c5d37ee4a386c91c49342e3648d0a9a4f06b40a2417d868a00aa0acc159049605f4004831707260e8c52383a1003e32d41f48dfb020a00ac4fe81ad068617b42fa85f11c6a34dc7148d269c6b15047168e33910229e4712870710ea2b8c2e78e3192ce38be49f8617128538a636086fd0562144a6fdccb504960c5c6fd85110a1a38b405782bb0d8200ac4fe820906720d0c0a28b91028e17d42f88e251c3f29e42ea8e29102e24fc70f89389c53175440b89cf1c521e563ca88a69c5303bc673893c8f2b24dc49a879511d138964578947127625044a28b7902d6205c4e0819c9bef2424470890b120e227c3268d22910337dc4404159801200140ac86c10746291c00e8c170a19217642e86df11b50d2610482010c1905660be8e2907de0fa41f8800907260e8c5238e27003a389400f802b0412182c0ac85f502c627ec1a44e139c2622bc4a3893b11ba250447889450436192c1688ce09c272174440ce13128d056600280b30a2200ac0fd8209062e0cfc2b185130d522e4424986f702b217d40b141599c5a05646e388809c5b1b24486488194f2220446d8943127e1b8c30b8e2a910329e44b38b891216173c715881f1192226446988810e6a3092715c23b07b138a600483a09c4b3894713c10501fa1442712c005005627f405982010a261b140a24e2391aa03bc46c4e21819602ca70dc8bf117222f446388c3116a33d470d4e1f939e339a50ec235143938766278aa313ad386e45f88b91182313c45a4e198bd205043634bc5914e23544748bc5117d385e2dc85dc9c2b1284260417d82fa00a40138009000a0e8c523801d01660d3c2bb85109c271b4c36d893e82fb05f40048e118be20e826e1c2971b85383e14b826085db24e445688c504660bb26cac16b1b293836495854d1229382e4a289190a9a24ba704c5c50d8d381e1d889169c0b251449b8a5d1279380e49b83b111f905f60be800907260e8c52383a1086e32d41f485ed1bba380c37b890c9c0729e42a08df70d92259c18b890f0e0e37fe43a8dfd95c6173a6fbc6d30daa25026eeccb50a7611aa0bec0090aee37f419e824b00520c5c1c983a3148e0e8400f8437196a14342888df707e217b42fa86c1057637740be814502c6371c48686c91bfd38064808887099e24126ffc9671216238444389051766227c2e78c250e6a207a6fecdfb080625f437e4dfb8a220ac437e46b392ce1b344fb89e51bf21acc2e74df992ae23826fbc3a3074210dc1f4846a9beb0bfc0104ddd9bba168a5c6c02108162e326f9c2450c1a18d431b8d8599ca3612189c01d003e0c4a6f8c1530512061a6f7c24d058d344e2538d129ab316e46ac4ded861618fc37c4deb8d8609925ddc0a1177537a634286170ef10ab615682a89bcf19d43894de58ada1c426f1c3cb001537861e585e89bbf07ec3544ddd88d204144d74ddb8cf619e40154dd98826363a6ebc21b1651375606981249ba70c0c093425f85a20eec3e089e504bd374606c805a83af075c1164dcf8786131a59ec249048e002a4b9c44112e60dac1b380d5053e00840ea82c3057e2cd4079824d0a5602d24b9c44103b600840678cc3058207dc125822d0c6606da12ac29d06ce0da41148254838f0c0c180802081cb143c28680ad12e5030617086d30f86219c43a8c8106b226ec56181c701ca030459e4c8385c21f0c43383591586041c6414dcd8f4e1dbc2dd89989b970bf436286f903aa155c02482c49b9312a40054dc7946613942fb4dc586ae1edc12c4b6985fa2da2225c5ad0896168a468c6e30dc22342563c68513a220ea157c2af0556090412182db05b2259252ec65d158e2972612c21b1849370e0ac8260943f1bec50f86f693d7201c36685b113d5370600983f6835f06bc0154b058e221c4c082856d160936fe34187129b7b0bcc17880209b770fec4b64db98d8226dc306897f03c236de21a86469b6b16cc3de861f136132361d88af6839307246464db3834e0afa6d8c66d0cde00aa12fc4e910a6097a175c1cb05d5155e16282bf01fa155a6d7c2bf058206ac6d6c0ad004136ae319860e9b5312542a189e89a1716cc6854da7819a02d26d2ca4b0df2368e0ef82669b43150438a4d9f928a) (ReplayFast.packedGroup 6 0x3b5638a87130aee2e4c3444987930e22b2769c32511d13b3e36286c11d9d3b460d982c69d8b290c7624ecf805605d46934ec5836a05645238d031a6e0e4c1d183a1003a17c42fa85ed001632d476282c905de38be53c8e311c5a173c40e89f710d2210471788ad1272250c49f88ef1d93192c5394ec5848a0afc09d8ebc9c5f1ef44844ab99572253c3de4667920e227c4708667121138ae05785650a21388e19288e09a4f349c0154e218af200aa70fccb50015384e3058e990d1906d676281b49543193446b485f8052217a2d2c6531a4506d60da83a10bea17c471682651ca506d61d085ed0bea17c41f883a3003a0fa45238a4304ca169455086c10a1a144c0da804716fd2a861c9801f003a291c7098293121e21745698aa104c60984710815f0276124c308890d1c4629e47188e2d1c552a8642e8e2d05922a847188cff129a1bac43388611502273c4ad8cec95430a4c5508e990c2212a465d8a33109d384e00f801d1c5e38b4764814702be04ec3088e131c3e3a6e19688cc8b4b0e842f685f50be20fc41d1801f003a291c1f78a4304ca056474d8e2f0b4a3b2409e815e9d370fc44fd45a59486291c1d1801f003a38bc1178ec902be04ec09c80050c223a6c2d2853b0ac2082c0154aa19d32326c5504ecd8a8212da765c4e313f53b265698ebd04ce12a471042659d8a0994763c5ed07413b1652186f69d87229c4748807117d399e18c88e884cb0564632839314860e8c1d08a47003a007c1f885f10bea09944fd87150e260c4c2bc8bed06ce0dac14f81269c53233448689071cce242a132c8cd04ca2434483890b194b227c47088b70c463292132ce2f003a2b4c00f82650d823884133813d19650996466801f1c5a1b1c2548265028e057c09d8611171229e448688e11c520b444a78e349d83086c6704ebf979e2402132c01f003a3af4717829313f61c4c132884f01162fb41b64ebd84ce098414c805a95a71b14289873f15a535ce6b987849d770f44263482782d6209a75cc6ed1cd622c456188c89d6f385459d846707a12afe49c891b128624c455f88fe9d5739ac75588b09cab1b7c60c8bf90e0533fe72a8a8319fd3ad6353836c9d67235c06288c0980f301c46e4eb191aa0c7c4744eaf8aca144407985a89d5b03245694c9b8822326a110c22103c5381e0d78e0697f32fe44764e63819a2b4a703c60d040e398a1f0c93511f62f6470383e0959f143c2898577159d380e48a8a751119224647e88911c062c1a755c2e111913aa64c987f49d4f233c47183191845365e4838901120a365c4794ea58d8a2e4c4c24ea39d3200aa750c31911d93a7e0158b9100153a7618c88e09d3715942d24e998c16080c3084e979d2e194c43888d89d2f21c446a41b594860e8c523801d003e144c39f804316fe001426288650b0e183c01481b49a7f19fc0d24b518c4634fa2d2c5110b4a03cc0594a1194222d4274ac32511913a4e23a82a6807700ec0054e418b9206bc30641a98b9206a43084e218a1a38842894d6f846635ba710c0ff1c4138961da84b09bf72a0c3864b51865a2d42426c941128e21344a78aec99ff236c49c893f0cba256a5a8cb5111ad261e0a988c4929b2534329864d1269253649b865d12791cde149826282b31cdc749894d094e37ec1c2838102b210f41c983a50be217d42f684a7130e390428b8e951c5a38944408e3114f233fc73088231ca93a565ac82fd069a2d0474486c69c830c5c4c080211c5a02b428a85411c65261e25389871c813a4e52181589d1309147444b41840207ec0f1494d870a0e0425386110692253415d8515020a2d02748c5cf103a27dc43488410d2e250c576893c930f0d0c4c34e419c821452747c1ab0c213a3648b854d125937ee0828dfa9d1725ec3634e8984960582734c6c30b9239a270ac5731c293a1e1a481ab0c1a1844208868c9d0b04040154e8389f6182c234868c9d0327c46124e7f84c209a4124805a9c77129c00384131c7539f64798905121639ee5f788869cf314b40104e77820a15c44fe802b041217a2739c9091ce6243a73ac8c315662302739cce7120d39c606c80db04cd0d3e013834e9cdf24fc47f891b1272313c4a14e6d84121c421b0c3610b55398e0a2800a92cf08ec63647378e6e056473184fb1cbe041421e8a431a0a00244b34e6b85ae0b444594e698096002a733c6d90b6234226efc2091bbd399604a82a29cc338c47304e3b9c7a14526fdc02701fa2b3c28a473782b210f45218d051bf61cda1a7c029069d37ee2538009000e1be4525824e8e6f056421e83a51a0a290c1f783e9148e0e4c71d8e630a822e247168517062e17c42fa85ed1bf629e47328943186a1cdc49c4e659c622e247168cfe9cc705645238a43000e38f4253851499ff29e467f4dfd9bfa219a71dce2d000e38f42538515020a1c3c2bb89fd005617a40fd833f14f21aa47188e3b121939864fb89e50dd230d271ec0cf01fa02ca6c6c98d0015060e45588ed0306230a5c5c183144d056671e815892cf2e2c015415992ce05645238e271cbe00ac4c2850d171611a4682801f1b19397e10481a51b1939765418ce69cb72634724850c9cb300ac2308d038952340a729ce53121d395e43a8a811212241c5ed889e9cab24fc49c8bdb1159394e45b80c51199394626484c109ba286a676c8d519da)))) (q (q (ReplayFast.packedGroup 6 0xfc41f78a47036a357428a852d016603cc2d5439f837210f41d285f5157238b41d184a707de3414523839f036a145c0ac83931aba145429680af00423a3c29d846b0056068c3ca8c1714a91e5629d8e31110229e44268e61129a1e5441185dd02ca082c1068e909c9315344804e43804e38ce07a84389c5f228448a891702d6385a714c6c50a020cda702c90508f623ca6fecce5048a3af2567c16b113d28462d88a20937f153448b43818a2a0e0419b824d1c910dfe2f683a4836b06e427e84fb0a8210f40ac8393159e06d42af85730ae215d470285f50bda34140158e1306fe38dc5088a3f137e37dc6fe4a119c5a28421bfc37f086e26021bfc5170a7e035406d8cc306fe07dc1b54e05966206e26ffc9051cf623ca6fec93b115e250447888dd1c7e265441349bf915624dc0b58e04870b2b0c47042659b7a0b0a0dacacf037210f40ac81b5070a260451f89bf0df21c4c17e81d30c9209944b483a50bea2fb64858b7f913e24244708b359bd222da1c2c1b50af215dc0ac8c65159e06e427e84fb087a145c1c9853f0036035406d8d05074a17d42f6802b17da3a64714837f9c5a38c453c85cf103a21a415282c1048a38bc1768e7505c22bb447541b5959e06e421e837f130214ac0da885f070a0e942fa85ed1d0628fc4bccdf7121d219636688b686ff2b3c0dc8541087a25e442f83a31a0a0e942f688651d060dfa0dac1b909fa05640da4979959e06e427d8541087a145c1c98a43070a1f6c1d28e2d1d3217b44268a79110236b47308872836b06d41c08979066d2b3e0dc843d157317c41d24a23840607fc2f4499f821a254221bc2fd133d0fa64a78d0a87c31ed443343818496069c16341b987d2001c2538381070a08bc0dc850c845f1bf4289873f0d8e0acc65f41b994460fa41c083851572129c004800702b20e4c1f08437159e15dc2bc8b7f197e00ac00d80c903722cd42fa85ed17da08bc7168a791c62173c4fb884102f6082c32488e1121638e453988ac97db0dac5f68712966b2b3c5bf801d074910de1f08a230a820fa41c083851572129c1c98b351c5a10dc2fa85ed142328444874cff80b6204a508cb891c6633fc5088dac886f009421b8512966b15043ee837e93c715c42ba802a8fbb11a434547db8ac21ace2b2802a87c32cd41f48381094e144c056873f14460e1455c8159072637fc4f185770ae600ac72185f50bde0f8476d88b687c33afc3ed86b30fba37f448286d507c137f675f87db14f238b47188dfd1bf1390e7168e310726390c1ce85ed004229e471781a30b9e0b2415f89f71d1221040f18907041a242c34b8e5b8c962422721cdbf0bed3846077890c9bff0fa41c084a70a2602b439f8a2302b2278c2bb802b182e36fc0168a55801205842fb839d0441278e1f48381094e288c2a0838515720e4c4408e311c5a278c2f78a5493c738b4718838507261b1c122890f1216278c40b89cf14de24221bfc38506fe002463c890f11020e4c6d6887515c638c47168a790b9d305e12282ef05262dca59ac3e907020e1455c815918ca288c59a4a5594f2243c6ff8dac93c7278c52a88c083f307f40fc85e8966b2cd448749e394aa278c4544b73857e07dc1b34b359c5a38c42a083931212295440b8b73121508866de82210041288e1f48381144617c42538007074a007460b4a238dee396c2f585f30be20fa41c28381094e05641c985130e7e2ae47628e110d8e0acc367890f1446137459a83690ccd38461f484a707021cfc762838515720e4c72185eb0be6384476dc2450d8d390e2f585f107d20e041c28ab9094e1cfc762837f000e0e4c7218d2b09893b162bb8b1500553a8e1598e8903c5396e37b83e907020e142b2856100563a640ac8c650bd6157c2f883931c87243c511ce2d14462422708c2a50cce2e0c1764a4f949e221a703c36b044e00aa6d9c8b71b1b054c44f4c9b85e2088261ac70717e229bc6cf422183460882511c90d120223cc511890697e3289c4754ab9894e1cfc64d8ea28863002c1788b4287d30fa42188a470a1910c637b81b508620fa46c68bf10e7e0a9476283931d8e2ae42bb802b186a0e842fa82ed0daa242261aca79162a38c472282c9054a0e4c1d085f505da37f471a4ab98862363476282c91d8e15041c98e111c8a220453c8ab9129a1c0c43a887315c6279471a8c34886336341f481b502b2381c72d8431049636ca703ce0704960afc0a186c69c0f2fc47214d8d87d206d46c68edb131a143428780e5134202bc0ee8411001617247034edb82b206d476d8a471c8536360da8159168636340ac81b51686390c284897905813b6e65a85091da12b56361850915a92d0e1258b429db30ad43084ed184963b4276bc579049a02c46428e589dab08ac3544ab992822ae44a34dad929a1c0a218c50d0a1e10c46d64e6f864a23aa70fc0af058d349e13f800f00d627ca5a9ca6f0c9a2d4a55fc46508d217a24d8c24b0b8a349c0bb802a87d306d42548a471c3e1bdc7638abf14f20e8c00f8ec5074217d40b185f107d2291c1f784a90d8a124c0da81591c62002c440890d1cde0b0405789b09cdf391416486eb10ce1dbc6eec233116d2afe1d085f50be20e8c00f8ec71d8a05640b184a90d8a1b0476a800a93631b1436082c116aa141c6ee8d2690431b5430c89b110411f6e55f87db1cdd) (q (ReplayFast.packedGroup 6 0x9e46a6890f12de3766485889f033623824b7c7150e220cfc1a0896e9a9b384413cc9071a9a28b413c890e86232c1c03582871df61fe213ccd4d062228b442e8e2d04f127e63ba877084f323342f889f90be609e2693c89f159e22dc6d98d27110d02662f885f3002e0a7c09184e3013216ac03e81011d6909e613c88f295071344443427984f2240251cc12309c6026403e810106d109e62d883b1113e3a6c3fa882b13261eb443b827910e10c4618888cd139b17c447989050b6217cc44f8901076228e454187f4862338b46a68a2d0be617c46ec8deb0d9e2de425085831eba347c28a850d019e0e7c31b831102be27346c74deb89423d642614dd99c5a353451685f30be22de425082930b063d7468f85150a1a033c1cf863702be37646c7800b007a37aa7aec4a10b0635742648e510ffa11bc287803b08160e7c29f80db10b135ee5108d25104535364838d4d1af624347168f5d1a9a17cc4668909113e243c32e80a9052634944118bda9ec3219c5af4d7b9c5a243447088cd1212243c32e861f1af53d7e00380789ebb35342f985f113f2240448384af1eb73a6c48749f989b212844fc8f598982347c23744af94f22e24716890f0cba23cc510882b13261eb443b870d04f32334567823b04f212bc3a64f5794f228844c988771ce53d5663388c68cbb242432e890e9e5f009c00e8529080629b246dc8db11fe22b479788ee9a9b398478f87151a9a29e42f985f11202241c4668f5391c223cc797889e96d71c4438a8b6b1aa111be286846f0a293d4639a86be89ff1e9c4c541a9930213fc31d81a89e9f20b441f42ad84761b641688d1706320ab2670c2130cae33827a6c463082d3d2e49b8f4991da209c4554f47926a23ac41388a89e8b245c4c5888e9e8714ac3888f3b1e8612a45358715197e3d146a84f438e2214ac7a14f4588c614427a1c50d08c6354438a4f41922a192c48c4f3f9e7e241a725c90713322402206c0271c9502ce0138007081a02cc28a4f3f8c9633ba3c6c319131507961ab835903ca037c3c64ee588523b9279ec5b1117d39d623384631ce93cee01380250d112dae2338b6a970316e45c047f788221fda79ccaa91a513cde38a820909423c744dc8b6b00553cd64bb81d306213cce37486ed1aca188c16888ec9e6300742208a6c9e5f0ec4796c827132a1fd2795c34500163b9e2548ee69e5303dc1a34f2788661452792c8cd159e2e62741c6d91d0533f611d82d719f93c8e0378a8e9e43241c4808a1111e52bfe57f87109e3f12842b98f111cc21c5433a802b1e3b15cc08080fd0f26145278dc8cd1212187c68b88e08f270fb43c94f198ac614b409085a89e2f0d0c78ac6430015182636080b10c123432789c60d0d860b1a788c5730e211ff625387fc9e1f01cc00541e793262b0432b8d2903ce1a5a786c95f0a623c2e4bf86fa9e1306ac6864ef3930208a41b34bb18dbe2ec2148c1dd03b206420bfc291060a26040ae82291de60984123817f040a0d9a5b8c0ad16e23612783c291060a26042988e7f82ba39fa6c5cd8b19a93c1606880d304c53c0e29484850b453846708890a89131aa4244860e9b0718d46c14f0182be04f409d8a469dff092c1624ef18d463bc44fa4efd84020b026bec2270cde35f2536c50d14da144277dc7ad04ed3be631b866f03493bde6de833906d53bd6002805a9de70a440ae819094f729ec774c24d0d8d2d1636d8b449dc70b64774494f890e3b8a0abc687129e055a291c5230c5a2baa16cc62f05b22d7a6ecc0090b8e376214dc29b02460dba73dc0ad109a39ec778c0d30b51360e2058cb498c309346308d830055291e6c2840b0c2114ee2e384130a76291c0da4d85848a36140104eef8d8213fc7474eed894202c41268c61107a0b1c2ba81b10055190e2e4824b0c853b9e1268c609beb198c1db85da9b5f1f9c4a78ee6888f111c2ed4b699b5e2da46fa4eeb94961bf2774cc2917793b8e31a81591dc53b9e31782e316bd1ff62e387fc82d305a43328d289dcb10b42e74ee38c6a102c29484429a73260407241d183a234e2692cd250d8a3362692c9f713ca3492770c0f301930324092442b8cc610aa76fc1531a15336641789e515da33644d94bd9927a24b45ec86949dbb08ec7268a5701ce00d44c84ec59c0a1a52748c0270aca2bf2746c83310ed375e1688dd680b30164134449f8b76176a001c003093d0fb626483ed09853a0e16b8235054d043e087896c9cf7039428886c50c0e0b1273cc7070e06367c3298ed295b71b5456d4e758722002a730c5771335384e0158e0d8572103428a4ce782d62f6c119899518bd1fbe4e787ef1c1a339c7464d0d849a3432518ca310e09359e253850f0a1a02b4203802099b3145c1fc850c98c302c44c683370582145442680db086614fa1f9c5a907e6169a52ac6c5058d291e3378c60909b14a473c47939a3e132229dc4110cda182a21ec2e70dd9087e3a28793043d0e8e206802a873f007c6b341b98942145405881a70346002c1e381b482b306e421e837f02b106d6253802b015e14520acc1b502b21c541cf8a3f036a06e421e83a50746129c2fa8ab9148e145429880071a0a14ec05980271c2625e23cac667121d14ee0dc839f07e333644c0439f837210f41d184a7036a05641cf8c651ab90e7e1cf81b9087a0e941d184a7000e) (ReplayFast.packedGroup 6 0x241448088e1121e22dc443831f182a2f2c50343bb9d3a23844438285120a24044708887077627c43c64c7b89422ec626c84c31a9635e258cc361090200aa4d2c7a719051e3611d82850f1921462d887a50f521e9c3d1899310ea125c24c8df50bae2c644c841c184fa0a0444140bd838202f41544551916e242c428889e87db233448288e1116e242c65286d912b20a844368e9d07da221a246cd7b120d0ab63b780c085232ec4439421d807a032c02d40cd8fc222ba059c8cd120216c47a940939c8e233200ac21d002a1544049852b14d61bdc0f08ef1069e0c3c7a180cd1349024e2a8821d002a1c4438a8209062e192404985f50be60ab40598eb5068e03f44d2853113022fcc45b890712160a4415088cd120a2384790888710560fb639a8c12852316c475f88f3120238144708f2107622b74415800d0f5a347414840b3812617cc00a85f5055a154410e87150e22192451f829d176e0d046b786d114f23544273846307da3cc44c086f515fa08a40ef8e3d06de145404884930322059445b86cd120e177441188cd0f461b8c48440938aa2087400a87110e2a082418b80930bee02cc6b78eb5068e03f44ef89a50a622fcc164848d198e139447088570d9a227c5e2c21b02a63712246c21d002a024c0598eb50e2a1c44104834701fa12344d2c7110dee1804288448d843a0054368827b0aa2024c05987110bee3cdc4ef8715081a3ad46b783170c9214bc2988e3b091a2fcc1ea8a4305920fdc663800d0d9a269444c8d6b18f623224d2ccc713be26945e287b71d8526964d287ed113d269644d85b102d6054c0c389a51519277e45588d9126e230c47689df1e91339e44c88b1119237a446b4aff8c2e230257ec04715f902ce04985f7002a087438a8711147e29145208bb706823544231845d07da260437a81db15fe1b3c14f801307ee290c25380b295ff1b441b784e5024d024e2a8821d002a1c4438a82090be20f6c516863d002e2bfc2978531068e35a407b80fd15fa017404986cf1cc9024e368809309cd2bf600384a91e9a14522a8c015043a35346c58551011a3ad22a8c21d002a35346c58e391d690fb638a86f7163a0fb2237c52f1302292c22cc1df0df10fce06680d315fa144422c85a880870a0c6734015843a010c00a852b14d61bdc77881e1069e27841878645019a034c28885a908220fcc245434f94d614ac52089d30e5e10ec7578a6c802b010c10e846f1b2a17d42f98f1d1bd61b3c26e8015069e242c4838865121e194c46688b711c23a74443895b059602021a7c9810a5e28fc4e9822903be3bcc0c8836f069e03dc4fe446f8aa217d42f9890708de242a2a8c0430aa221943488e528aa3154410e85f71b2a29ac2958ef10ded365602185a590ca2de2021c21d02fe375c02185f51b2a11bc48340438086241a0bfc52b14d61bdc525843508763abc798408d852e28fc5098f0702fe2604519808d1b3511be48786530b4a233c465846f11a5169632985a512b5365614b85f5043a3c746f5852f0a62260426e8a4b1cfd169643a8a811e4111be67a8a1087db389c5364043843a35342fb8d95121638e476e85a509420fb426d846f09820e1c22f8417003a14bc021850e9dbb137c5358f03149538e66a68a3f052629041828a131302371c611c1df1b36308c1304dd7843a35344854d959b1608722d2cd9511ba22642d288c89b2b3654473c933114a16944734d959b2a227c0b588270f52264c590890e9b2b23c4471889b17f20cb42a68d949a9b37b44c08a1e843b08744834c7b84363712611c03f00b5303e717899518452cfe59f8d4c935f138c091829f0872009c03e486f981e288213cc3191db907960a681e4843b09e46eb821d055b12844d7421d90de09e410e82ad1219277e4ef8806855b17d44858623119a22dc67e889e843b24344378e4504f23c6448588cd0b621b6473586231ade22dc47088f312b209f415688671c721c2463d803101720e541cc821c9e33233413c886f1c8a375c38886491216188c38a8341067e3d64587846308ba3c6453685170db222dc79082d7104627943784f59921625bc6e04ca5921632944664f2f9d7e39144808b399672233278ec4a10a1e143468f8e509df711043234eb58e2a1c4470ec40d1aa1370648488f31acb241470e89009a4b381458b4add95ba176a616c07b00952dae54087f3120a24042a68c2c90df24344378d25094209e44d7c71516d61c4478e8d57135d21be486886f04f2359432081591bae31943888f3b1aa226e4797845d08c6370414b86d1081a071c78c802114da08a42d0836e9b8317dc6e384df1b81375e13c8d7b9c22243a6b2ce2d04f235942fa8d250e22192433f867d161e242c31188cd11c23c845548d169acb16c44378e2d04f217dc26f8d2513f61c443248d7b11b2359444c88c9154729cc5518a8c9af7242c3118d4c97fb2ff43744d4d8db2227c6eb88e09a4b09e448580ef121d21be48688cd10de17d414b8d4d121e3ad453c87110c9224244798d7b120121be13c8d4d121e3ad47188b891c5a21bc4858909113e23843258dd690df29e414987110c92242444f8d2510dd3ad66a682791d6a17d4466890f1d7e0a5c716896f12022ce6482890b11e6238423d86230762345c433886915c61f7c5408ac1197a0f942eb8a5f028e003459c4eb5919a))) (q (q (ReplayFast.packedGroup 6 0x114c19b831500951496487890110ca241c2d888e105c2241440c82331a860c9415680810a4a21d424b84990f361c924eac7070e060c5c3248642855b1b4c119832504fa0ab24e6c5c71a312096480890711c2197447983251ead105e01280af0a1e14542198825073e14fc16280d918c2236c20b8009036d236e20981b300152066480890511c224344878d43145e3172257c09102fb2c547308e21162a05f438a4311802a158c18888db120d0c4648380150aca158404685630be20a4c015890f12023a6c2f984af0622005c6be807d89c601f2059c0b3119911de1418c5e8167241c45b80150ac615044708901121e1b7c18f80b31a9a14ac37b890b0c2a194c564847707622dd444f40b3802a158c48780b31c211e7636f823b174d02460088091120e22dc3ce881911b702346bd4819919a1e744e6890e8f3b023400a85770af21e7440c408d811a38e2410c8230fe920664fd829300562434485833f0e2619fc0fe8dc106da0d9c2728dd28f3b1e7400a4091920e16c44838091119913fe71f889a877729d453e878c863b08ec4fc8a74817b236c48d4091802222dc00a8541012224346a6890b1b1624243258617017a2384551830f8bea227a05ec9011d7e23cc70283b11491024604886c912020eec6ec80bd052a3afc59c40bd8bea3762048c9010be617c47a94011840e241c46680150122158c2a08235017a14ac37b86fb00222edc31e89d3087638dc480890f0cba0c3c26f84e3096d0c3e2d68e9b02461c344438875050213fa008c52b0dee1bec0f08251061e034c06b831d11c22404487890b0dbe0c7c329870d10ea21ec3d38a810e6a306c44f8011144223ca008c0111bd10c7629586fb04a21bdc0f0830f016e0b243198e370d9a08d44708901121e197418f870d10ea1e6c3d3876f04fa262c24b84990e4902f600a80910ac615942a080bd121e38442f8831d02460a7c27185f3085b005c03e431d8be60c4205ec58909d20944722823511c2243c48682cb0dbe35cc18f8d75183210b443989e50f6202f2048c091040f16c448341d38bea365a048c907002a074c048831d0a822334485890f0dbe194c381887516d623cc12886cd0bea394a048c5790aee0c740484191867e354a023c513008e32fa048c8cd005608d419f87130c92081c0fe867f104228fc52086cd0c2a2754093829f0da213940488f210bee06444118147103127561b6836b04f60a741648a95113d208648486e3046a240448582511c8a243416b88210c32359471a819910ce21a4571876f106629647568b80863b2334128863d1c8a0c743cec5770af200ac1f6c33f1bcd074e46681d307da0052148c2911ca90fb62a0825111c2242c1f6890f0dbe0c7c72a8bcb10ea21ec39a8a5687db0fb44868541156e01fc48086cd13aa381475f88f3076229244848be30dee18544af80b7120223cc1d88ebf11c208d474e827d0f3a365c56587f10ff219544fb87ad0b9e0e544cc479d859608d435a849709321c943ce8797132625843d78c2b0bbe195413c472584fa2a5c12d814d0e492f8e2bc85770a6213ec4c0895f1a7e00aa524c64b0c2e1a54615883e93ab23842fa87ed8fda227a0e9c8cd002a0fb448681d304a21b3418ec5f30151074e2bc8577120a240447082350a821b342f88ebf11e60ec42f9889f100e2924144879d0f2e1e6430a899318561f0437b86f913aa175c18e84fb1302074c5f18dab12112f8e3718ea915ee126432f8be2956f094474e8ab687db02cc12886e707da32942fa8f2e9d5b1f3c1ba85ce816717cc2f880b29d53125c1da8af6869f0d3c51f44e189c204642d346278c4e05544de47ed85961fb273bc6c91dc5097e152825e810b185c0424cf98dba33e20c5c4d3031536be3648dae94bb1b6c52e46f58dea2d62734c3cb1ced37b62e38e6893fb19dc78885c119562814388857d13f9287e6f68af5143d39ee33b87110ac617042b68713020a27f64fe85e9005608043098349086a3622227c6dd089d2d1e3618b4688571b3421542af8db20aba1f5c4d707d530f62668c3c96e32dc40104c358dfe30d2630c0b118c1356e2dc8d5a810b1b6c0424e19803639ea58bc6df162d11d636f847496e70ce45b94db98b8a38624b9c1b31b711bd637a89729b4b007c6d24a498d9a29223ecc2450fb1055e36a815685b31b2416c4c178672305a73bc5c31ced39a63608e689b6b1b546da4ea580363be273fc67f1e2d39962b78cce9cc73b5c4c64e599cb2263271dce3b1a25287636c8a1c9b87091c6e14da9899a36a25c7c5c9171d331e1a88cc698f7157c63d4e478d823a9271ec2b31cc5217637f885c9beb03cc7564cdd83c233720b6c73b0e3a254438d865702da177257cc65512a1198633081711c2d11d618f8abb08ea393252bc7a71ade238445b83f316d6295c39c88f300c22be26f5c8750f4e37a648088e10f1a221a6ebc4350c890fce47088b704fa3c920bfc52b02fe29ac37b81e1069e27841f9830e9b2b21947294d81865a243a55bc9051202238445b8887182627c455b4b4b969624026b5c99517b50c4646689071202243c4438e9b11e6227c567806b0762360418887a90d723aa252cc49914b12dae3298b6a802313940084d1d8b721d42064c5a901921442663c1c1050a21fa65dc6150d29320e02a8262982b3a6465d86109797) (ReplayFast.packedGroup 6 0x128453d82450d8e0fcc1c585cb027a1b3c427438b871e0e2c4a243798a82395c1bc460981820244564804309420914001852511ce273430485410ae215d454e890f0da624144708887052200ac0058115064a289c0d8887b13de343254eca9d001600ac32481b11a1a339431a840b0c1d03060488ac900860a643ca82450942239c4e680551025010e4878ac900862b244288b45121a238444388f3116e36cc1488325037e03025a2c00310a2024425088e7159224343698b450a82238444f8b8b116d01ce03984c4968b024426e84a11e3a1304261839f1a3e01cc03a8db1001614542e380ad17192b262f98002943738b45af89ff8c3e24224a2c4a11ca21452304c245139a12842c186c70c12002a49dc9e513b9239e1258bc291bb3364486437986f23b4c383489591e6134c44343f3894213042618d1f14350de65a28bf0800732fc00183f311ce0de446e8c07127623c44a288af112a3a04413437980060fcc65f80150a820de443a887b0f4e1cd44a685cd125623a475888a7184a22324a6cf4b11b1173674d8acf0b990fce487809109ba28cc65f8003002a15041bc88750f4e241c74d83f2800717d4001470b84e61f8474a43799d2e2e6c74a870a8523238414288868007241465f8003002a150448788e11216221c70288f3119a045443884d313fd000e65f80150a82024426e80031c6e243c4a6890b1212233430b8d24806f238452688b68007128425684e90006160c487890709423a6c4858e05119a194c58b86df0c2a2b240ac83a7098a1ff47874003921e238443289071d36242c45b88cd0b62173432986df052205bc23a8ac906f200dc0014d038826002a021c90711c2242444f8043116d335e28a8d6d0a1d1246286846b0a5e124255bc94d156e21d443b8a81158228244748ca51269299e4848e5d14cd32fe5f1890711c2242c48789090cba185c6fb83251ce621dc2fa8ac11d89329649b88a70c2e29ca64cc27d0506225a642c6fd088625f257fcaff1185293613e8a4c9857035c02f4ab7956e3b4c55b8b451cdd08be11786fd080e25f250dca1b0a292f8e428848c965f07740b14a8f83be058a543c4a10982347c28649a983c226a2506c43f0749214678683f08c7b2a3c747409181222402237ca870e09074e50686ec8123074c048846f10a209143a782ef0c7a0cf42f98a6583a20afa31ec90710a2074c048824505de1d3c237863d005a2414486889f121e07442d886d3057e0c5c2f88a0711e621d41d88a810fe92146237809102fa241c23781d30c7a38b4048802d116e243444f890f0be208cc482854d0da609fc2d88ebf11e63aa41d88ad910a21fd4725882313262a0419a89f710ee2c6c3f3842b14c911be0e98091165e1d3c177829308de0cf460b8367031a075a597c1d3012211bc59782a5120e00b445b890b121a07b444f4b2f867a0bd46a4852f0f6b095437a446f920a074c04887b5120e00b423747b583a602445db87b503a629765db848c88df2424487854d08a72b3c52e41d39202024422981d308de05f43ca446f8be6074e2298a790122074c2378e31165e241c470890b1212227c3258aa2965f074c229809108de17d45974b71847e1c8a237c24505f61be437d8b1d130211bc0ea8d0d1d792dae00285311302056c75e4b3991c2242c4878ad59212021444f48e79256239c4974ab7929a1c2a229c09103a62dc4515817d08a528ae12285c903662ddc6f9866d005602bc1628d8319c9114e0e98091048a2ce455b860910be2dc404881d3048a353459c8ab71c5a114c0588be288a718241228453020a0b2456a8d030a2e28aa304c0b10d8218245b5851497c70d3472c82c10a2e0b245154a9d927223bc4a38d23115928ae48288e1121e24343698a9d14552dde33781b11be52dc65b881d30122362c3da4b718122074c5bb86c10b8e17245b8848c979707440af81dd1a192dc617d8b71174f3c240054b71930234dc31c8b7096ef02440e98b39091a06cc002824505f633c46e182c5015a257c75e8e871e012ce60488b3903a52dae2058ce49353191c77d89a89673091436389cd1b912cbe483890b1b82243255bc9cd0015015602a800a951f140c161469b866e06da109c32104260d7224fc47b198a1a6a1dac3b5093d29662bc83450e29295e44f8289159e08cc62f4111822216424cfc73b133e16523bcc779152512be325847b165e313a0e9c1d301220fc47868615095e241c48589090c96295c5bf88430d2a17d470243f187e21bda52bca8112022424627864b11e617d45bf41d3916e12bc246890d095e21940e947b594922674379802b0e4b1ed412680b119091bce0578ed1004a15e479586d5882606d20e9c091120e238448582e10e4a1b544848a49133a074c43386f30a2e398c3da802b0af202bc6898a208f6b19fc0d88e7f0b8e1ad6209861283a7241c39286d512121ad431185b115c61fcc54087b50b9e227c1c981d2949315dc64c84110cfa26dc4c28b770a2a0e7c77d82bb0c1d074e4838091133a074c38c8ee70c9219fc2ed802b074e02bc3fe8a219da2002a0e9c54103a51c9617085b112022564670886715c632f40a6872493f30e7c77d472595021e9c119855b0ede125c24c8a8f0e46176c32a8748895f0244257852599ae14bc298897d13ea1be2257c8b7095e14944864315849a)) (q (ReplayFast.packedGroup 6 0x14ee19c833b1631034e04985f101a5122607b85aa87df16e42fe43d3928e250c47788ad010a24fa115c13d1a1a361a105c2331749034e246809310a217d44bc40b3985604f204cc24d1429024e0018011000602cc0498099048a1d3c177829304c6034c10e82c50be60742069c4890be6005a04cc0b30006024c2f98017013222dc11980d282f708cc43740d39202241c69388f2813302642b2807c812702cc115820b0166000c115809301a608041e9817a856333941588cdd086a14421e9cb771456253c2e38ce51a1a002a069c02907a6034a111c245153e0afc05680b103a23af2049c22b0166024c105c66f02f5024e30480b30006336c049854104160c5c486890f0da61c1c43a87a7120e238452b88b6841708ac01483d30166034e001817b0362253c0698ab91e2602c429d40d38c6a18dc1d280ad1bde14ea049c22b0c1202cc0018cdb01260c5c486890f01a60fbc35188250da600a41e98025000639043fe800b131a167c368827b120e238445b89a514ad034e48780d31bbd024e115802907a61824059800319b63b9c04983ef0a7605ee412890e81270094049884d0346088c354820b19ba2d540bd453b8c861ff4005422b8c1202cc0018cdb0fb619b4122822b0d4214ec1a68ee7012614a42968ce514ca37f229dc69f02b21a84013861f07a61a3c07b8a2b129e1ff42d48ce500163c24426422b800602cc304866d0fb608ac24384830d4600ac6728245015e1c94162852d109a07440d58a691d7908ae1228cdb045614ec1a68ee70daa024c35485290a5a21340ef8dfc8a770914013853b01ee16a42d585290a5a213427186cf14d237f40ad8cfe8a7702bc12286d5153e0cdc16386a905f221344d68e2a845728ac4a786f519ca1aa429d8ba7045519b600180b319b61f6c33686f30d421a7c1a6802701ee1a3c2d485ab00ae14b442684e300be3bbc473879398c2002a379c66d000602cc3ed834d121e02bc07b87930b521bcc42681db03b2073c16286c30c1a20923c9c0b30006336c3ed890f0cda0d3408080af090e1a8c3928517109a209448686d31c5a06ac30686c31bda0b1402682c911c2024445b4725815e26347158e910a1e236c360860c8de7243c39280028cdb000c0598cdb0fb61bcc30f890f005619b441246f38166182448786f30f2608ac0ed81d9039e2864412479380061e4c241802a8f27000c3ed87258d52034e37a88248127024c06946f59c3218da379c6090166000c66d87db121a02344128b828dab08ac0e781d9057d187e013808d0d1d18262f980b28b9721346b34311844e295428742ad8b620ab2069c5a91dc2049428780d310c5089e4c681ad0346359c00540b38006089c008c01101660c4445b407d853e048c03e44bd81a20dba244c29f1471089e113854117c6000c25b845389c6314c2fb43f18db62422183ca73113d0bfe3cb8a96844f000c0e9c047091906d642680e48127138c2d14091846609f40e9408d80ae02bc7738a2080af009401386d4808f14ac53583f11a920bfc4be843b0e5e16a42d18e2b09c60492001c0910942000c2b9804709b638546a584c2808f02440018573002a311478f8091000615cc00a8057012629242508a7b011a3c7428b82271c2a0fcc02381b51a3e0f1c14c885b0a2a0ac475b422789ba01e47888467139506d62b984a11c2a130c1e380611d6e0c5c060c8e11212243456d88b6812702440018573002a015c0468f1d094200ac1a18725167638c453c86490406241c661853f086625141d385db10462a0442188dd17b10236013898f068a1bcc79d40578ae61c44428871514b235444dc84631289011e2b984a11c2a0fcc26183c71e1d000e02b80c1002a150400185f30369000e02b8091018200542ba80030942123451f808d14820b4c4328b95008e260466e81db06de0a7472940478df60c1c6eb804680af000c5db845300062edc04880c1002a15d42b884a10b9617cc16980930526160c4fd84bd0056015c36182490016104c3fe8e99087e2ae202bc9cd102619bc113800b00ae18dc5ca848904020db22e5ca5d0005149600e801b0c8d030629280c088a717c4246438b95022a320a1c65d120d030630480c1028615040dac90f120e114c4844143800627bc4f180911e3a0e7c060860909420b4c53d81b504961b1c0a1838b062e0cec03c84c9074e21721c5c90d1c5a220448389090cba2b3c30f8b46836b0b4c250800b07161b1c0da833b0672384a0dac4a1001606d465b80790f26132428a83c71c7a381a060c0c10a4b17c44f740c193c6000c04884a113de149406085cb11ce002a2e5c5750ae21bd47764525812212842e588e70a4a18d429d800a93df278c2464525812212842928f1c93c7024400182d30c12079419d84a1176e29ec03c833913c60e9c60049e3800618240f28317176e21764838a67121d213e2f9848c907b0cec37ac339005518260168002836b009c01280af001606d40db843304c9172e77680b106760ce441e802a8a4b14fc0568d030a29079637a8d4880872bcc6478e4d03ca0a9a001c043002a150400185251a9a2b24487890710ba2bec43a87a71d36238444f82831e49149602180030be616921bcc8951209010e00185f1008504f677e82c48183171c20989e30cde3222021c90f00061494304888101822b2402183790122) (ReplayFast.packedGroup 6 0x1d3c0ad813902760b146c2850b0a020e8a304ce451102243c48589090b66193456b820b116d10c620884308a6306a4281c24b1c12004215cc5b30c9a0ae2248ce3111023914487890d0dd221844e787050e0e392430444318cf226da20bc1a904961b1c1d28d490a020d221d2c0e5002a0e86014802706990d26125852f130225f415dc1a7058906a60728015130a05f43638e0d0015005600880150d821704218866f016203267938a68802b039441e80110bde039418b8b39002217b42f780c904960024002801501ca06cc0d484a10d4602bc16289730bce05140ee81630562291a0d4c24b00223b6c0d4802b13622a3c65641a99db6105a064c0e5107a261400886f5130a005407280c901620aec0058d1313f225a2064c01501ca14542878433082627e429f834901b21e4a00ac0110192039418b801102fa0054004824b1c122cdc0d483370bde17b41e78e9f06762ce219bc2090d150ae636d85fb1d1a2b5a0d4c24b1b3206a40d986fd12ea0b1200ac17d130605f436382b90a1e1454298801500160e1c3368209040a17a200ac015001505f62548ee881cb00442f5801102fa089c77380e509420cdc01383cd0982132426e8078866f004407284a10cfa00440be822701ca3b9c21883a1094235741d283370a1d0e862508ee700221c944fc850d1a26180478a40e5802205f41138ee7086203941d0881b0922092c1c082c10a021b1a1c0c381121d12462188011130a002c6ae848f87922552218c96b00210e861d0801102fa089c0728e311c5a145c2f68ebf121e2434575886b10222404482890b1c0a32c21d0c0e5002205f411389f90e49089e2f781e481cb05f4008898d0cde039436a88190016089c28880ad0bda3524320897b121e0e841c08b55057e069c01083a38886117422d85e8870324341648a1b10c2273c48089051216351448442278052118c201845f0bde36f467b85e881cb00442f6817d1a92089c32080e5094e263424783cf0621089e072817d1a922634008808d0d9e260a072c17d131a004428780af01ca00ac113897b1c12002a113c2271a92359c17885ef057e3a243208c9a81cb05f44c68d13086203920bec01102fa12841d183811dce27e46ae896b0a062df4248467d84963822281c01102fa12841c08ee712d635741d189f90e4a12466a383a5873e002c6f18391086614fc6618a23036d0e06008817d07461284297897d07020f3426084c909b62b444b583a4870314bc1c085c10cf90e064c0852f0942074c59b8a69049625ec19b8de30702140a1d1c4a1131a143c4b583378d8e092c6f18e5082fb00440be86c30b86171400580b11dce263419b898082fb00442f6817d00221bcc28b881b074a3b9c71688811c62243c4868aeb10d2218441989cf07460f24005897b1c1214041638193186a382c591890887470e9471680111036243c4868e310a2e2bac4348ac11dce00a40138491094e0e8c6ae8390892325ec00586c70a020b0416382c9032604fc2f486491b6a2f621d2c0110052009c2978981074a38a4363824b049a25ec73a83c90746124240dcb7d03a627e2379c17d00221b5440c897b07421bcc36384931036243c48686411c62220400885ef04460b246728a1b0806110c434886108da2b044e78c351c161a54304864d137d206e008817d0daa38b44868e31110200442f78bed181608cc6fc88670ede16cc48448198052009c25383a30a191bce00885ef0de60bec11146f382fa004437986d5931a19e46898f1482fb00440be8ee712d600442f6817d0daa27e428b8ee71036209440c83ce904b145c00888251033129c3638245103222da412c97b00161b1c30f850113561a2a40dc0110e4b0234656802a8dab00442f686d5079e0e1c253850c8dab123c0be86d50c823b9c0088311094e1bd636382450de717bc2944311802225ec00583a10d8e187c3458311044e391c056850b057e110c51b46d59dce00440468d1300161b3e34786428d470f3c34fce9f0d1f19ec015417d802203240be467d94d225aa337c011131a25aa281c9811c52074c1c88503086e19b63458c7882fb05f40e980c10a5e25f411185288c7b19344844609981224ca0bec0110bda00440be898d0182123c30486c5094e0f3c1d0800b0c3e1a2c18882271c8e142c6428cf1151d187e2f48e9f027e387a304c6c7048a14a65f6890907e7242c326890e83a714bc4be89810a62257c0d5863c82fb05f43628b690c72102c37e8ed90a2105f63638d39134218ec37e40c98b8225ac534852f131903062f78010802b257c55840118022000c2b1801518ca0d1438889b9188a011c06084df0da217c44ce84810cfa168c2d586410a5a0564092808f07ed030600180110ac600540be80030022158c00a80471c5a1c443248c65068a311463d84530182267433e846308ba29e471880c911c2243428b85290a5a21344858afd1bfa051c0ae81d315c617420e9c84310ce29cc55988a88183158c3888345062e267433e846308ba032428b8b4b0181034e14c89a28127007c29480e48023000c008855f002a034c04941b982b6002a069c55f094213642618d790be21b445438d1f0be6213428a81b907e602242d584830d461a9c6878ea30d8d024e00180110abe074c00a40118006004404985f101a5167e10e82c481a7000c069881b0919))))) (q (q (q (ReplayFast.packedGroup 6 0xd3402f4047802217ac0234057804a024a023c01500ae02bc082808d1da2261400a8057020a02bc0468ed10022011c11385650bda1b1c126800b0826026439f85e5073e3bec305409988260e44598873e811b005402b8575008e00440468027001231240d1408d8022011c00a8057020a089c07c85750aca00941c08c5b06d6073c0db4057802a004402b808d094e12a42508099001610c42c340998a0e128425386c5002215840818984811b011c02b8bb7002a00440468099086200aa04cc011002a011c02b8bb7011a00ac5db808d0bde02b202bc047002a004402b82271a920ce427e802b0fba0d242328c7880af005400880570d8a129c25484a10a0e002c0818abf0ac204fc1c082c480af004433e80110c8205642f78881008e00542a08099121e243402b897b001602c40638571005604f4164815b943621844e781a90e05031e2c3885f015b05e455f4057800e123c01580571bc6161a04cc0110bde3b6c0b086410bda011c00a855f0ac200ac19c8c9b015a002c1e78a23013102b64268047002200542b0802b067219040ac8e310a82015c1c38513015a0084221859d0d8e38f41b5890b041a24245a9890e80af0ce451183910a12101c1324047802217ac00a8011008e05f402b80090496382459b8507020600940828ed10d16312430f405782fa260c008805702fa011c00a8541018e009405781050016069c3458c79070e056c39f41a783a627b20adc52f12fa316c0c9890f07e230d4439882f1216242432689b4818f004400a817d0d8e002c015815b0b0e378c7348a23034e10dc1618981018e25f20d3c01102fa13f4284822f0722060e21f837e82b714ac535897d1c7a031e203851280af011c00a801100ae1b1425384a10a0e031c0818025020a0b1c768813f0d16312a081c02b035a0b1c10485ed01cb0f3c5c840c7930a015e008867d00223b6c023801501ca015c046802b015e031c00584130e7e27e430581590bca1ff2072c011008e005402b86b3011b32b433d81b10c26142420989a90455015e00a80110bde3b6c2a080571186231c46088b3112e0c940424057811a220402b8e311bf1032604680570dd5031e08181050629024e4bd805f8d360b1a02bc861139e30d44874047802a00440148abf0bde011c69e86c6808f00a401386c5130a141c68d4015802217ac00a801100ae17042e285c30d861b0402385ef012600440138183001602c44c68bcb0a5a1d3c2f68017135e017c61640478022015c2e086c1008e024e064896a808f0054023801100ae17142e180270052002c1a68ee680af00442f58011002a015c049804709d2056c00481dd01ca3b1c32081a7062e38c47168881121a242c487863d0b1228c4382887310ee27945608e350d2a1a5c0638425038a149a0d3c1e303f236f40d341e39c522132072c1dd02b60024008801500ae024c0148027008e17bc763864103c603940fc8ce5069a088a0fcc40308fd0396008801500ae009c014815b03ba078c02380930c82002476385ef04960d3407281a7165e051415a851108be118c2f441a784960afc16081a7015a142c23f802081cb03945aa41e3909a0d3471440e5859238b47188881011a2ce43758861139e03945f641dd8a06056a0d4c63d1215060e1e68d7882b7004402b8985002a024c023864102b2123c7454139949e2402049c431082219e43fb8985109a143202bc0110bd6004402b80930012056c25081830bde17b41e781a3005626c460b8b2f0271068e1258009000a009419d868b0c3d060e0ad84a10126092c0048057002217b41e781a3027226c401280af0d160b1409f85e88273092c09c813b030617a20d1c15b0942024c00480110bda0f3c02b85ef049600140d189b1004a1a2c30f83171671068e164815b0942024c00480110bda0f3c00a804700ae19047188e2d0bde0014440813903ba17a44268649066e0c44236808d0dd621a456086951b3e2ce20c1c337057d056e2818093930a00540238057002219042f78edb0192058400580930b96326c178802b015e060a049c015008e004402b80c9001617bc76d81610c8238c4716888101261b1c0468183015e0af401581a30a2e213437481e310da083439a815b1b3e230c47688ab050632020adc6e910c2273c4348ac102b61a5a0d1cd670a1a078c1c381f88307032400585ef1db6058402386410a2a143c1c3884d0cda068c5a082c28127005402380111db6015c71685ef11020b2436382b31342145428b83f9011a1bb443488611066273c0ad8093136639bc4a0408d811a251a0adcb3901cb243c3808c34811b23bc19283d280af004402b8005001217b433e84a1079e1a7c008801500ae19f42f78047011a06cc12580af06760b1416489730c92179c072814505620bdc78040e5862e00442f78e2d121a024e48786d30e0a21cc0c189e50c462d7a046c08d0d9d015e4c28011002a011c04981b500ae03944c68f090056337465640e58d1e002c209884680af015c774800a819302c4064898c802b00442f58011002a00a40ad86c10b8617142e0800b0162263428a843301ca0e7c29f81b701b63432072c01502b61b0400885c50b86002c0588515131a10cc2e08029004e03944be8d0d16ce2d641a6415b802a039418b8011035200241258417074a14c424984a108623b1c32083810c12) (q (ReplayFast.packedGroup 6 0x41458045c3963a308c322442f885e182a2cfc4231842345a2cec6df0dca247404c89108b2f2354474878d1119073e0e7822c8a0f15a438b42378a0e168a061cc9f13923282000c14d0d9a000411b825901861d5a2c8c6df0dca23c404c88e483eb1c0c0fa87068b0f17ac2f780c48b0311ec28d8bfc8af339940c88577805615b46aa45759e5210e22b9c8e5100e228a2b8ce5b1215158e206871308d21c522abc4c309b6343a2a8c4cf155d0bee13181d10b3d075625184c282770754025813a83ab0bec37c86fb0882091400281d517e600843ec803d1b49075600d80d9196504ee17d86f90df61104122855703aa008418880d9027632ca2a7c29304560c144fd8a131b8e153c26f85f68a9f153c1b4871501aa2e522a7c341067e32dc1b781db0459152e3648623169d14fe08a84d30b2d14c62a38c18865f15a4197452d86161be2294c61711f506d60d581b488a3285c33184510bc1101e3708c36822f2fec08b859087170bf44bf8406814b05ac382846f10ea1aec1c54039846a12540528065009e07bc01c879e8a4f08d44f544998a9a12621aec7a70f860d7228acddb0d6914461d88cf51415143e06d853c8a1b284c115850b963a0e02284c5a30b56141e06a81248a070ff432f85fa8a032f5c43c44fd8322355c66844b18d961c247b0449f8c46313224cc4cf093103ee24a80fa8933350c43a87a70fe62d745774497806a2ea2248ce01155d123e487847f813210da21fc2c5057e03f4643443796562402218cc071b023a52214c855122110963828703084a15544804425864a2392211cd811731107e11982cb083d02ee3698aeb0dda108405d82ea818f289c19280c710e9107e5fa87388577256c74a87048497092c15d44178d9a096a208c06b099e3272203c6fb0c762bd2201c1530c461c221f8c3ab075e254a1dac233102e207c4b087870f4234b40c3808304b9044628e81108767357c48643a58ace373a17ec6f90dee0bf457a43a383ba163a1acc90f1d362ce2087c35706b2083c087439f8d861b141c8438f8b0202642c34381888214e2129c9f71a16053434389e50b662bb43de8ee504a60ba43d1873d1072149a1a4c6f7087616b219bc45d08d216aa115c3050df105fe37c86f702e714cc52540fb8b1212b449489130a362aba011c1730ef61df438f8023092e152c1d984b081c70b8410d8c8b06ad02ce07180e104e502660bf80fb0ac60044059822b013200aa0bfc0fb0096158c00883370e22192473d817f159a17bc7168314866f012c466432f9cda2d8a178ce6b1161069e2f68ebe81f7069c0088ae701f50af62a888cc845f2434466890b113e0b446a08c950ddd03ee00885ed009603ec15e81a70e2a004438886711c621924117851705e2389a117c011034e1c44338822e862b242c59f890c862339c475e422f81f61924718822e85e30fe40b0422f80962e24716890d121607745fe40fb802217b400881a70e2219dc38a82bd159a192404c80fb0d8a12a4253800b0bde012c48488cd11c2242c0ee8bed113e185c34a816110960fe439a8e2718a20b245b540fb834e1c5415e80fd0132004438886770c92280c566804b045e0d2c07d851513020fe418586f90c2a17b40b0c909119a242c0ee86e302c233ba15ec011034e280c117802a856b3a7415a42658cae099209fc13f02f10ad648288e1116e304c443424d8e7a1c74391824d00da0cba159c3b513210ac610c861d0d2d09960b88d28849f185c3718651032e29cc7a789b4849b1d1438d806d195d08be0d3801104571a0c38842058a9e1ee2100cbdf093d069e2bb85790056069c0088cab0022170433f85770ae60814100841f0c2617b46b841a7834e07ac00841a7834e088e2f58010834f242c02580110ae615044808909119a069c2f68bce834f1b8c2d9861711c224140d381f98bda23ca0d3c23b120211ec2f7889f15d2210c424884b0fe6204439a83a91516304462881a70a2e0b2437d8e2c834f2b8c3b785d10b9e12640d3814a83c717bc44f41dd9c0a242a0bec6fb02fa1bda0e9c901121623cc6278906838b33746d141b7941224e20d3c4290846163a0d1c5b3127d060e0868cc482fb2c7462341619e9e1a520adc80713a21a120acc11306b104a62e186c681230b84048410395c632f207dc3470e1e03f428a8cd7000e00241c7824e81f323a444188e311be02bc44d40bd817a24e2064cec311a902ce2bb8a02816302bc1d886b9160d02be1d8816b050e01ac69d87f4813315e466740938022060c0ac408d8cf6184a025c01514b2012a03ec8e1113e23cc03dc18b110d012e00a804b0aee0044015805f8d062c4202bcf050251012e00880150096280c015404b868603ea023ca03133900560088015008e170c2e285c1009602bc0828056809700442f5808d0022011c2e086c3002a1504025857112d602c40158339027a089c1648881121e056c486404b802217bc025808d008e17042e285c30d86005442f800b016239645e5805f0a2e1d3c18b8491147e0bd45b38d0c8097023400880470b8a1b0c36080150abe15842f785ed002e01f403d896b01622f2c015804b0e9e02ca046c011008e25ac05885c10b8a1b0c046813d0592004402385ef0b8200542a0809305f60262063c7a71499026600880470bde17042944093910238b471880c8811b) (ReplayFast.packedGroup 6 0x108c23b890501d6124426d84e5027112464fd886481d703ac09585f688ef2194149847709be1b4223bc477121e00444818c5712021554075890b120e036448486af11e6337c765888688ef04ac0758e2d0a9e2192211c0eb121604ac44f890701b2242471f8a8110862384483890b12122d5c76441e98e2a1c4c79d81c388d20e3a0c4c9b9098d058644f8acf08ed03ae71688650256241c0c480eb0022240c5198a1f02c10626075812b113e241c06c89090da209ec716886507b604ec4878acf119a2f6c4ca842281d712bc095889f120e036448480eb17b6243c1ed8e2c81d704ac44f84af09ba221c1438907159e1244479800f09b2241426586910d6220a441587330f0e1eb41a98189030e262413a81e903860c5c075821f0632317c466890f162a2c2438a44af892223cc095889f0022240c48386b10d5a24041d880af0fea221c41484e30e11124609580111206241c26f84e509b605864828139910e04e444f412b8be6219471680d9052e241c00885f50da205840958c4082c3132c479890b16ae15c409d8903121224140ee850d02c212bc34a88e11202212426e8811110e19f408a84eb0b290d765528a6e854f2d6447040d981b238b209ccacf050e221c3588901027229f420840d181a2091e1b4836f03f608b206cc24710ca04ec5258cd5119a1be45f98c430c2a18cc153824710ca33545258bf301aa036437c863b028e0d74149818d10b10d76123886514961be4319890b1b16335409d88cd17e6310c31d835d11e6077406c861511c2124444f885915d20a6442188870f062892248c24710ca292c37c8633188623844858d8b19aa04ec4668bf30c760d744798905016e185428b86b10d5a17bc48386ef1d3a24045488887052219f4406880f15c61e9c5408ac10ba609cc52f84470732019c662435d92160364432835d01b20a4c2fa885886bb21942f68907120a238424885f51522227c42c8887043609ec08a8e9d06ba1d5a248c9050a2e240c43286af1202150c2fa88590532124444342a79216241406c826905260a5c14c8e9d11c2227c443821b184a1f0c3e287a71582209c52f81f9120d091e43282a71c5a18e4123801104561dec44f82970276233474e817f120a238447985f30dee1be4368890b0a2e0b24375890109ba221c14881150efb307c33e477b9c5a18e40bf89050456238409d88cd054e23cc12380111206241c35688271e5a1ea43d383b1132621d44808a8d14761924487871116121cbc72f8712854f38b431c8865045604ec4668247120e1ac435686ab1d3a1d5c3d287a90f62264c37b84330bea1be444f82c9151a0a9c32481930c1d1d5e4708827061d1cfe397860a8e4b15bc01547098eea1c066d489048dfb204412b42479c5a219439782468deb38142ca42478c7208ac470813b119a170400f801d0d621aac6c78c150c22182c00282471d7a064c32486770592243c18f8e930e0903ee49484cf01f51bce5ea86e8888f195422386948987252c261426784fe099a1cbc71f072e1cea133c233152628a44c441a5848a0b120afc995151900f611d8963173100ee3798245007a00ec2e086c7129606cc37a403d848a00a40d882bf041200f4133855711ce1b1c0af81df0b8e007c0d2804b0829155e36084a3094218343098435082900f6122821d027900ee37982450dea07440d9826712961b1c2e3800b007600f416086fd005604142ab85c48dfb009c6ab834c8deb0afc16286d501fa355c01546f3848a1d3c177829305f5082e1058a268ddf362c66a86eb8a2e17bc48289070be612b4481890b0a861a6a371c5ef0be60a5c095817399aa05cc621412b89c604ac57a85350616308c296412b895a004427186e30dee284c37d8b1d149604ac21d8ecd0b511b8e256890f16de12da2e1c5330b851b5616282bf01fa0d32137c5f304dd1b3e43a8a3a8d6b1e943f88e2513311ace2558e088d472c7437c4539940a14e2137c5ef04dd1a3e502899d0a731c546df8b1284df012c34785f51216145c483826f0a721a6e4798903120a240421b8ebf18c62aac4f4453980961a3c01688e10bea240c482851718aa37fc40489cf1476243c22bcd57133a1c54389867f161109be025853702761a3c01688e1120e29e422b83170ae2242c2fa88f3120a22dc28b83250646243c38a871308d23cec344838f040631546618887112a37fc29c880d101e106c56f8a81158217742ed8c9104de0ebc5288cc488af15c4484890b1206241434d83fd08e62dd41d784571052176a34fc2250b1d1a6e48186e1116e08cc34d88870bea315475f88f310ca240421b8c8c8d37145c2fa807f120a23cc6ff880d101e20543d38ac10e6a29346488bdf108a019c16f8cc48d1f00b402585370276145c2a088b711c2241448185450a8e15242a1890f12021c4438a899d0bea31541ed8d570c920c5c47988871216242433e880f102a2b0439a820105be2112345c8c310fe22f445988b50cfb11ec29f466f9b7a1ed2336c5471535095617a8d4916b2079431c82548cbf1fcc31ec4371b2d095e48789051206077412b461f9e0a049a30ec4a713b118260d98efe8bcf146c5ea8b4e8b7716ec5f245e195ea168c66a86f7087619122ccca430b320fda056c0ad0055077e0ef815e8b97151c48243a38746241219dc33b057d06360c6836e8b8b))) (q (q (ReplayFast.packedGroup 6 0x1b4414e827b094212944a586c50bee11742b3838488bb1294250894b0d8a0f341c2c02b031e0af615e890c835b009c08d856b0871063e0d68339058e369c15f4175870a159c2b5802b09b2252c36286c10a9e17bc2f981750afa1b440c781451d9e06bc0d08af502f90e1626c845d0af6136425284a30be60e142638e4300f115f60c8848c8af713642f7845c8a9f136422ec2a30da10f3601383cc846f0cdc22e8236897b12f4285c0f708710bc646182f11d82225a25ec439097a04921c2c3d108b6009c2844191894606442ea857d070a136419785691b3a35a42068eba8977142c0be43858baa0e142be84bb133a355c2bd87110c92014403284a10926242c0ee8903116e29e448482330dc21d4441f8b570d2912ee0c885d50942241c249857d062e01946b788e1120a221c48188b7119a304c37285b11ea10e1624984a1032217542be8385161a267434584bb145a153c483468b98fa1b421c2c1910baa15f4250890707660194249868b070a20344338d570d1e26744298eb88d1722dc0328233121a1a2c351c5b10edd1a2e36b89028afb15f42bd8714870b0ecc40688670d161a3c5c283848d1f250c4778893126219f447f454f876601946b7854f121a3ae44308d1d121115f62be87148b031b5c2c0457d8322252c36286c1097615f401587130da22e4c0c782a28c63252c0d78556879b0f3403c84c68bab06442f782a30da212ec0c889fd0e222b3432483db8bde2fb21d6c17d0a1604ba0c8ccd30942124c1d684bb0afa15ec368802b053a06441f68903121222dc370823307310eb638a8341067e00ac6ab87110ce6311432481890942124c483854f1ade0d440328399030229e4319876f0ea2208c4208831102e1e5c2ee88cd02e2242445b890300ca242c5ab8f3f110e077434383fb05021a6416a8720831312947328b6309b215a45828d2b03110e66032890b113e24246368906856b014448541c1998e0704459424f920e0fbc48442238522019447088b7119a0b2c15a87b715e5072e1fe8dba820b32ac57381050ac60e3a0c5c5411459059e36682350ee102be1d88c2713d101460288beb015e088c2f885f311e6240c44f88e10b62059c48083db1522243c45b861b14ad059e1d887f51e5a20a4466877519b61c02028cbeb015e014411185f10bd617cc169806511e6240c44f89010b620ec43fa882310521dd46d4890519b630e40698d6f0c6502be2f5890702ce04ec02882230be217cc03288f31206227c44388cd159e16c414386e5047602bc01e890107b63d6a0b3c051044617c42f585f300ca23cc481889f120e221c45b8db3159e16c4146800f0466061c4f9878116961e8c1ed86dd121d058605788b8825f1be44f0824e81d70c6401e40518bd6088c48385f111e610dc1ed85f301d623840288db305260c141d686f881d7240c44f890f0d7a1ae40b081670f52186c4828993116e03ac54640518be617ac1118907159e17c4479889f086e1abc1698887050e003c0c3878113ee0144097822b116d059e0c5816080a3088c48185f3113e054c14685eb120e17c447986bd0d721abc34886e713ee1e6454985d504b209741cc812f039601445ac88cd0d7a1ae4318873d1072059c5f4463f8d7a1ae424a88f71146222c05789208c6729e42a787a28c371b343d489930e621e944fb85b102d61fd40a98df107ba1d1a2f2c9030dca172a293c8cf1172238c45085271229174e45a88cb113a237c29388f88b97233444f8907116e149c470447791ae22a423b888e8b871afc3d68de88aeb172c481455d8e260414388454f91a2235c3728922882f1e8c4398e9b0e1903266b780c91312105c44b45018ad21c442f284c6897b10e400e80d51afd0a5644f8db315890a1608a82850ef9016614a8058895f19244bb43818df60e0437c430d861a1a8a248c501183111de035828714ea29f43f0414182821aca1f1c64312950eb618289f50c7e1a9425e8858849f1bdc5e886f883171e9c36740eb921e194c50f890a80cb03ac03281398bd6242a095c56d0e4903662f68b6309b215a4197868f140a15d2032c12b121e0264481806511c203ac06c89090bda17bc4798e2d10ca2d5c44f813b0436233412783ad0c92193c388854107c6241452f818b1092212c44388110e6a2a4475f8be102720b340ca815103990f8e095890f0e22150409d88cd00ca238435780d30ad2221c4808a8307750eb606c890901d6019447085ef113e38b4432813b119a093c10d812b121e2d5c2f688f30132240c35886ab14e6210c420884910961e0c3d3882f10221cd430d8cef136a0ffc1fe8195027224140698887051e289474e827300c631ac0a5413991e60264481858908f604e44808ebf18c6150c28e899e827314e45488317184a221a095c06511c203ac06c89090c9a04ac43b8ac10bde2d5c183412b80ca238406c89090c9a1aac51a40658272240406c89090d2204ac487864d01d61abc3558e2d10ca2d5c09d83050bde27ec46685ed113e132c4798423120a29ac2718903110e15540078e9b0e1a21d443987df0fe620bc1f183ad096615744da80650332065c4a944239a8a2a945f3413981b22424348812b121e19340758e2d10ca2d5c09d8c570bda23347028b168257036404c8e2d10ca14340698293060a284c2e1822a81d7004448389030256) (ReplayFast.packedGroup 6 0x23342b883148697380c25989e900d622120cdc19b123108be470890d10a608ba196c85711060a1c44d419b9236245446788a10336238a188c30b068a0d0c2bb430b8e2a1c4c33f812a84bf01944868903119a221c470825f12090bfe26883ba83af0dbc0eb8368835f15942b08505005606bc046429589ae0e920fdc4ad0b12150c14a8e0a83af07ec0eb42a1876212542dc840710410a5604c8924843f146c336418582d61e043d2882310e60614076816908a2087a13bc16b04fe30ea124c5b1193e33e443a823d047e1e9c54082771e46175a105c6dd0415078611981530ea20bfa0dec23302a630120dcc5c10cee32ac73d8ae7020a15741a180ad071e11844db417d89c60a7c09185ed0bde3994216415d941e0962094c7cf0fa21e243a2871b003206f42a4849d0ee501d64a0894707d21ef202dc4a109ba01d4653401580b626040948015061605f40ae82971c1e09a41248dd082fb0a54094805b0a5e14ac4c08a3f13a6076c0be8293002b016c29580110bde026400a85a482fb0dbc1b380f7196d04a602d852f0a5626040088099002a05f40948a3f0da2274c0ed85ef06de022c6cd85a4825305f402d8981002204a418581b90d86320c4b541b980b62604094830b002205f40dc885b03c21b1c55e8b3d16620a8426e8de3098213ec1cf42a180b6026400a80510a2e14ac0f082a083731b1425384a903720c42150c90f1d7e238448081dd119a24142a684908253016c29581e100a2004404c80150bde04a20bec05b0a56078404c801500a20a7c1508299025310c403280a9065a243a039c96b0bc601ca02dc0510132005402d812909c61b44519829f02f904a604c801500a207844858b5702510cb646b88d311b2232444c88cb0c9a31fc5528c92855b026448741e18bda00420d0cbbf06b5016e02880110132016c00a85ef06b104a646680e59216243c0ee81a9162d016e02d84a900a2004404c8015147e185458e86fb14260d2c16489d30e5e144c569809d0d8e150448788cd0b5e17bc0b18065113e0cb458f87b30f622b8c439870d0ba2054c605405b80a2004404c8015034225ac02d8a3f0bde2c7437d8a1315a62cbc36384a7001617b42d286c7094e2cdc1a787db0ac22e4c072405b80a2026400a817d034201440088099002a0ab402d8ad3052a078409442ad803a2c7477541298016129c094429581320054028835883c30a5c4a441a18dee014421a864503c21bea0b1c1630132012c71b4047808e1c520bbc21b02d609f435b8176832335245ac833d088219ba0b1c19102c6248a0c8c6e11211063e2fa845282ef054c4d381850c921dfc3898961062e26220b1c6e11205046644b8c6d118103660a282d3028a137462980d90bb2046402885f6823303640b18905121617640a284dd00ca124c3688177023222bc44b88ad055a226a08cc8e102d612842ec81771b2609ec03284a31296124c08c88c71e7a0c94691803d0c92319c4588b8f0c8626dc00e83a10829046625085d902ee364c13d8493046606440c78db10d4204644e3418f892609ec2ec81770942364c11981910946063c1e8863100ea15ac263418f892609ec2ec81770942364c11981911296159c1d0818f0c86174a0c8c16b0bb2019453c87a30f4a317c5c1890c831f176425084a3031e131c1e8845b0052119c2d585a3023e14f400f84411da9063e0b5827b00c2186c6964177894631642b4832f07a200ac03a84c682c71a4406c85d9028a114c48240a58bb222cc44b88c7181a0c9405240d996c2058c482817700a2242c44f80d9031e238206cc05101b217da0c7c8b7028a1374368827b09420144032890f04660c940628bc50592310c37d8af51b962a846734177920a058c45b889f028a2fac485818f11c21bfc2508d9104fe01944a586c504360c940ba8e4f02a605dc16483d3168606cc1d0843f0aad063e483890f0bd613742b489a30a022814044843882ef08cc1928dc482eb0a244ac82e10806219a0b1c2d3028b05144828191121e124c4a584a102c622dc44a8175028a242c0bb86490352194c483818f0a2e0c241d9418f92061b742ba806509260e8c40587cb09ea0fe44db8587119905de48186dd0aea077444a817714020e8a0bbc90b0aea019428b83b31a92233418486f7046a242430a8bc1120e17bc6d985b30d2a1d042e8417582c605140c884a102ea225448788e1110e07744818575022a165440489cf147505d60a2890482c722dc2f98145032216945f584a10be6240c0a280510322364c4a589050bb2243c2a3816310ea1e0c44388f3159e0a0414a4163920e243c4ea865d0e0505160c8806509421294251894b0d8a124c26c81750da209ec14e817700a217ac6c9890f121a06841e883650a8215ac015818f1ade05140a38163003e10547528a790c661afc3d288230f4233b44e188bf178e225a0a2cd6f00560194250894b0d8a124c3608b930c6218cc53c882310e61dbc67687b3065a00f438681651eaa05140c98e8286cb014426c84a1094a131c69580f50b4e16ac24386a70a1e28f20d0c4a1094a009c2b3848300f2131c2d585a308ce0d94090853d08821aa20bbc17509b21b4414e84a5070a17dc22c81770ace0f320bbc1ad12961b14360802b02ee051451181a1097e2bd421c83630df511660b18b2f08b10e1626c8175035a)) (q (ReplayFast.packedGroup 6 0x14418c80bd0d92214c08c88a310fa228424a8cfa82330b4442986c9063216c42ec823b02d6332422c87a50f5218fc4fb87b10e62244447a888914b60aa424d849d001e02840a540eb8e2605f402f804713f61b4414b85f10bda034c075827b007a233404c823b0232248448a8597127212543d2817300ca18ca08cc5f1121616c40be805f13f61b4414b85f10bda034c075827b007a0c5c08c817312190466466823b0132058c08c88a310fa228424a806519f504660b188cd0476026466487a9132638fc4918917092a0e62075c17d07d500f604c88530d92233401e83171cce3a8418583191136239447188eb092a259a01ec8530d9203ac44d88e511d2238c0b584950b6200f2075c8530d921b9c0cd80eb023224944558937092a16c422c41198d92188c68b40eb85a2219c43687a70e6a25341ab821b085221f2023c047120e046402f86d104f6078c023817d119a02642d880eb18e20a742fb805106823914185850702c6056c0b088a1123627fc67e41618b6218fc0b3874d0ea21dd44c9879702c2227441d88fe82c30ec458387f510f9056e45a887f02c2225a075c5b10232017c368827b02fa233404c80eb117622d4459834b02b601442f98e45112e3cb422c83a70762124c1e988b882b722cc08c88b5013222ec023817d119a017c229887f033a15042b488b9092a0bfa075c11900be078c023817d0132056c2f9818f033a15042b48437119a16c436681f300be1b4413d8099063203ac47a88f7110a0d2c67d40eb8d9a16c402f86d104f60acc1d783b1075616743b787a301d61ecc3d2827885671b342d882b30b3a170a159c09905661b9417f888a85671b345418af683e7164446f88830ee21dd463788e2833b1c5c20684bc82b7046402f86d104f6078c023817d013216242fb819d02b615a406c850713b628b418b80610d9a18cc3d28272833b02640be88cd03e6017c368827b092a067428383171e4a227c470861b11e507ce47b88a311ca186c413419d91ea3a9c471861b1141056e2d885f700a202f442986cd119a149c3b7874d0f461d442e987b3103a264c3d28797076221bc52d8573138620ec0f9814d02aa226c18c855b1c9a02845dd873b072a2eb41be41198bea1c4c2ae8de500560cfc02387110ad205f446680990dfe123c2f2403982c639142fa805f0be21b4413d88cd0132056c638811908ba38c453c8e45092a1d443b7874d102e20c44c985d102a6261c453887d115622a416b8cfb0c9606741ac803906560aca08cc8bf1176230c24a811882b738c453c8e4505e2056c46242f185e2125422ec45d11450bc648582f1126a24e456388a685e31d4440b88610ba22a4c4c389591135078e6b7817d8e261c441a1812a82b722cc66582f0808f011c466815b046a22da0adc1e302fa128402388cd1cf617ac0d18917123237942ae815b005607ac47144a19172068e2b4871082fb060425681a31932128413f817d1165068e45b84ad0e2639ec0b186ff03460144485848f09071cac48441a3862e12b402388cd1cf6058c04c85eb1c62117424a81bd034616cc41d893d0f2e127c4b088eb02fa3d1222ec927124a2b1c4914341867e0d04015812b13350d2e0b186e5062223320bdc13b00be27ec2b1817f00a2034c0958711097a17842f6863b0d11017e26c84e300be0c5c0bd88cd069639ec0b185ef08b71bfc247806512122404443889f0b6608ec1438cfa885308ec4c5434b89b22404483809909b2019437f848f02f623342d8823b06962ed43d1434b8996136427184df0dfe123c214834b0a82208c4798a110c921c42214c5b10ff21eb43f8817b119a1bfc26c848f00ca138c04c823b0f4618cc372857911161e34472417b8622011c53c842900be0d0c09587110c92058c37f84d9091e019426f8c41121a04ec45b890702f623ca214c05f068a0d0c015812b0e2219cc1888163008e1bfc26c848f09be138c2658099096e116c41188290eea24044f2845d120e20bc2418619170223cc22e8065076212d421484eb15651176448891888b7137c02384d900be0d141a1802b02561c44339831103a7074c484405f89b2137c271830b08b6011c02f845c8947227c250c27f050e21fa24cc11b06d20db4180822c890723ec637888e88b7114422d86910616136426f84e308bb3b3438a445b92160c2c484845b13ce241a22dcc410616058c26c84df09c6132c2dc85d9119a1bfc247806504761dc43ba8da1069511660b580ea80bf2c5402f44519b7e017e0958714808f011c02f812a888f29cc5528cc087c3227446f83e1116907ce2ef81f30bb510fe68386ec8297052c0c34439962a2c3458143ed87da2c34668442d93fe0144486441f8ab20ca438344078c32108a201c9890d762a321f4c4e50fc90f861f0895687a715a426043d18aa634421aec6190c9a151c1ae8a60815f16c405743318da60cc2087c28f021d094e366825283370d440cd41e18d9a07820dec6cd03790ed614383b4879b1bfc73c434b895a0d2a0aec6cb02b90e962d88446870b16c455140fb893203ea071c28901c50d9613e841e81231b2c048435b80ca34521acc5b90a050d3e4288014815719dc53f405d976e0052005c0ab001500fe01f800a8093012400540418082002a003c00700b902d600380b4800b001405a4079800a01e218ac065120e) (ReplayFast.packedGroup 6 0x3942f7889f0b660364479804707e6001c072816301da242c48289030a36152c572886b02a6204463188b7110e2a4448040ed8c92242c3278651120634bc46680f900ca03b207cc0070996134c4fd80f9117903b600385d901da241207cc28d158d03b6007847b0a362acc433886b0fbe20441f283e718c62fbc1b980ed077903ae326890a808f242c07589090c9a011a075c90b01ca03642f78905113e38c40b1890d01d62382076c549138903ae1ad88691582381457440e58ae2241a06cc90b121217b432589068193202c1d140bd88c2184a052c61917cd025637e886a8127136426d80931abe17bc00140939abe012c466800300ca02a42f5890b011e242430c80e4811f170459b8b3d08260f2c049839e811319a4306407f8db6193467740758a3610f2039c7110e260d0c584405f8dba00f202dc995131100f637f803c8083339401d403f807e1364519403f85a6242c03f84d9095a001c2c480d9007e1b442298c5504f601cc0238065008223346b784310dbe016c45988970436277404287b11d66310c16487ff05521f0c3df87a7139e1c2c0768abb08aa125a02dc8cd009b01942c3404189b20bf41a78a0d07163a2c1e584c117460102023c007121d01061c88567083100fe169803f0bde001c246403f9c8a242c003803f119a10c4727804111e2231c24f88ae8083391406288b6807f1364368803f000e13642c480d90bee01cc026890b11e2231c45782e102a605d403a8d931d16157c02d81b50a2900fe13d800709b2162406c85f700e6013448586d300be38c41f08041064a00fc023889680831b4c44d88b316ca23ac0a9823302ae1a1402084b080bf09ec26c8e8b0d8e0f2c11884c10a8215ac6ed85e902ca2a24470404d928e23144778e8b0796130426285410abe01846c980c6808f0214460404185d2205c4fb89cf1082277461a869517be0ccc224403f84661b4c192893b12ad00f645988bf1932029201cc9171e82303a009c65715f1001e003804700be004c33886830d021144095802b004e142a009c04700be004c38a8209007219cc3508489005500e602f86d1000e011c22985f7053a12f401382368027001c023812b0cea114c05e867f1d99001e05e80470132001c095867f0d06058c00985f5007200fc01e88bb117212542e5403d807e233402f86d104f617d40098047000e04ac33f868314f2058c33a856d0ade02f4324809901a6338c01e847f01d605fc18680650c2a049402686fb15ea14cc20c804119d2071436186c504621d343d183d913261e941c98e2f129a3d1c1c88597074e3562026ca4b19ba0d2201fc05f0da2004c02380070256080c341870f0ada15bc05e8099007e034c6718245057e0b1c67282f91baa02d424285ad00830f542cc403f808e001c0958683007217d4009867f0cea192445988bf1186225c57f8384807302f404c84370bea004c0238007025619fc3418163007209442e540398072011c003812b0cfe1a0c53c81630cea06f430a82fd1c6100e636685f5008e001c095867f0d0629e40b18675017a026445088a3115222ac24a861704661d346c68c02803b08cc3b7401380be17d44fd8047000e04ac33f868302c619d405e8013032211fc6b78398802702f4023800702561a0c02f86d104f631c42fa89fb0cfe058c10181fd0cea1c3c2b7864901321bfc7188641002635bc01c803f1171004e0098a79008208c44bd8e89009a00740908ef6809b391405a8221058612141ce82c906c616b41fb8517074e123c3a687511326218437881b680830afc16382f3016a001402487c6807f245c48c89151236228456381ec800f011c02f800712de1b442f885ed0e2a0d842408d50800f011c38a8209062e022405e805f01321bfc36885f10bda17d413d80f902f6023c4668e1d18860d1c15182c901ee277c27085ab0a6a0fd4032848f012a01340038d33007e010436385af01921b942c88921114605dc45d40c99ade1e8c3a887a50f2e0322047c715008e082407c817b00be17d42f685f10da202f404c86ff06220d1417e81631aa229e415189b90c2a01942478481066e168c0478af50a660fdc6e58d0507261b1c11883d881f3017c2fa85ed0be21b4438a804701f20a94188899d068a058c53c8481066e119c2d18509011e145c069890b07ee0e4c68482ec81f3017c368827b0bea17b42f880470e2a082405e8649013223341a380f70b5611b407586c910a600f4069890b1d56188c59340eb91de24e445685b102be209a044c04701121c541048e848113011c02f802709020cdc28480890da102f6023805f0ad21b4407580bd004e0f0c2408295066e130404481890a1102f60758569017a276c38a8189133a0faa05ec0eb0bda017c02380bd01f20cbc01540f99e76040418540eb80be011c05e856901d61a0c34085011c6600aa075c05f008e02f436885690b1217dc14b80d9176102f62b486750ce61a8401585ab01ee2d8a023c1a301d6011c02f86d1052e09ec06989fb02fa233404c80bd01f239ec2f5819d0a82046446f88e51106238c47584d1092a16cc0328a528233011c069817d119a0c6402f80eb13f61b4414b809904f602f407c8e7b02c6116a07cc8cd047602642fb892111f22454474888d00a212543c684d112721e941dd86c9031618ca05ec8cd047617642d885f701f2)))) (q (q (q (ReplayFast.packedGroup 6 0x16e30b86850e56205c24a849b093a27044168a090b7a0d640ff40398bea001c487803900b60c5c0f28e9a80b701442f684df000e17d4368827b007227ec61c8907121e016c49e88ab11862f6c0b5823315e1016e02885ed09be004400382170bea1b4413d803913f630e4483801d121e016c45488c102d608cc237405b80a217b426f8011000e085c2fa86d104f600e44fd8c39120e007453c8903121e016c44b887d03f608cc30b80cd0e1a35dc0c5887510e6126c24e817102de1e9c417871f18ea0d644a840cd8bea185c44b823303f617b40088007042e241c53c8903121e01a440b8db3137901a6416875109e201fa02dc0510bda137c0088007042e17d4368827b13f630e4483801d121e016c0b58d6f031607942a0853a8073001c2f684df0da209ec2fa8011042e240c1eb890f0b120144151813b02e62334218801d058e00e4034854105b203344538937010a24d2066c43105b2033449e8f491ad622aa066c431157621d43d38a8114163d1c1d38085098e018406642d991d623b4474889b0476016a034c70d10ea21cc43b88790f4e2a04417894d1e8e01a427f88e880d32b046528ab700fe185c042806910f90b1e53c84950aaa01943ce42bb806213da158c73913e2298a0ffc71f0fa9079e2d887a30e9a356c3b883d91046210441981e706e61e443dd83a5056204a209fc1ff027d025e4a580970b8e3b6a159cb3d1c7618746fa836883e707cc4974295852a2412156c92b051a2452154c8a5051a228214dc92d051a245a14ac901051b15342a18279921e02644814259878e2cb2094c6e10c962e041f786250d2e04a41ba41678df22c741c0414b800e057c0b3412b8b9204aa07fc293000e2574622814b01fe34ba11bc1530d9208cc13f8259152a1e643178184844b1b24311821b192d088616482f9095e2ca2002c24504c609840e881a5024a08740658005016a015210cc24505260bbc3a78ecb05f5085e48781631b260e2c5ce4193851a1b2435d85b703250816364852281cb039459282d882bf0144149830502be335406a838080f301e47af87c6840712ac2c141cb832e06540e541098d561b3401e405b80b638fa078c22514c1027e62d858480d30ddc2268ac10ca61a5c0f386950432107423e87e90fd61f4c3a2873b0772027c084832900d203c20fec6cd116507ee366889683e707ec48c41e388f61a7c53040fb871e00ac73687148177125403580fb099e02ec64e407589a60a04365823310ea21cc43c87a713ca204463a80750dda02fc1998b3302e211ba0ecc65314022fba08bc49519f21e8c3b783350fe2202c4398411022d02ee3f980ba839f01945a741c5921e244c1e68875086e0194103876e838723841928036836f0dec5d7415985be05620dac5b11229048e14f81230536055a0d4c9c112c2100a05dc80110ce21d427b84f510e202ea0d1c5f101f9066e44f88871202066c479419d827622da02fc05f1175066e1d8816b00d613441438b07185e1fe435d8c728327054c4fb89e50f3231dc12e818f8e7a013c391418b9bf634a20c4c2ef067505fe4ff86e8801332d4219800881ff03fc0e1417d8da2136c2fb417b87c63b6a0b3c0990a190586466857510e1025e02a8f0f012d057e182824702ae14b20adc1f7039d045e0fa8b1b022d055e1b781db048d052e1778245188a2dcc584412b92ee06cc79a4127847a2dc2092c0250da904666c488468127109402582ba8113005c1568017121e001c37383b313ca2ab200bc01700222794044401793ca005c044cb510271005e48380890dfe1b64365823501de16c43d188e1120627944858aad086e1ec43cc86d905ae1b2c373823504a20a941d984ef01260aa42f983171b66227c00b8a8515e502263d889e50db21b2c11a89bb063e317430a8e83143a064c09289ff0112241c00885b10232240a044c5c1011104964f286d912b2242a08cc4ef0f45040e00f801b0a79040623985450b1d03de78586f6801300242e480f681fb17b424640f99e6628bc57d40db82d219941938d0081af2dbc480409b8a96040c433402181fa001200bc29f02460db41b4831303b2008406d80d70b5a026c1fa801681ef18343088463082903b6149830506ce0dbc07b8cb9024d03ae30c8b4c81cb085c3158a5e80f71d94650401d83520072023c007002a143200ec0e50bda23cc324890f0e22007458481eb11c219244878711003a011c2f7854112162a44003890500f6227a06cc21b113d011e0238649121e1c4400e8b0903d601cc0038015075900762f685ef008e1924487855d0e22001c00a8163071e03ac06c801d1215036647e88f711f6227447a8529116a125406c40eb800e0054075401d921e001c32480470aba1c441c78015003a03ae09d850d0ac5007602385ef002a058c00e8923114622ec30b85b3091e06f200ec047121e19242ae87110bde001c1c78029088a240424a8163002a03ac23280ed1152230400e85af18f212ac6dc401d8d9a011c324890f0e2215040b181bd003a18544068cf30ded03b624a84cd0c921c442a086510c2e16cc07688970d9a08cc3b8875107b21dd440b8395040a12cc2e8874900da31a2076c5b30c2e12540de88b681d7247c452892d117a125430b80d98b6606f2023c047055a03ac023809901b1011e023890881b306a44a04047921a) (ReplayFast.packedGroup 6 0x3074235402792be03dc067897f00a21b140308603058608244b88073013e009c23484670089027e301860112f6012c346809f039901ce025890300c2257c07b80cf12fe180c1618971121e082418b860112f608c406a826f0c7218ec03981a7032e071a039c04b122610dc481890f0dba19240288065037e1a3412384451aee1c3413d81b510ea373448340618462257c07b826f001225fc00580510096018403980b7037e1c4c38882b7017a267205bc97b03ca0adc41e840f0c2501ce030897b001225fc07b826f12be033c05b800b0276014402585e9070e184c0d882b7044e1c4c07a406192f600244bf80f704de257c06780b7001601cc6f08060816f04fc58582c280c325ec07b826f00a201841df85f680c308c4362895f016e185409d8051009601840be80dd0b8a09540e0417d8d8a1614022406180a203dc137817d04f6012c481890f0dba25ec11886c5001225fc4af800b016e185409d8027081e09640228613141a150415b84db04aa13140e083cd00c20cd455a41cd8d8a0f2c1e28a0d073d071e1bf839e80171b0c00541c1921e15d448186dd00ca0f3443a887715c61e9c560890b120a22dc470890704fa047c3138bcd172e1a5207ac90f120603d46ee81be81eb31e41d383c11d7e240471180f4837f240c48786dd0389011626084c909ba0112004c00912fe257c30480cf01ed002602581b300121bda0d7c4410866183a0d6c9e5039d068661f8ede832f0e9c48080f581ea327a0cacb6d0701062e4be897f0e7d002e2e3860500160b120bfc90f1206151c73e409381260afa0b9ccc504fa0d7c10982dd12d905460b989510e7618840ca8151042a073441b85fe82e70c6c0cb820f03420aaa0b6c2df04b500ce2e48d34805f00cc017415783d6280c587415588e2195434a4149887610ba026c6e10f46090c02641418da6203443388751636163c37486ed0662109c17541218b823b6a08fc171064209c2084c0d1007d03d64e48aa681a3001c373848d0be61b9c003848d0022240c068851f0a42243c48388e105c21b4c3658251113e36cc2f8828901b636bc47987290e3a1d6407a88750f3606fc11c40f5883e05243a240d1800e241c47086e7091a001c4878c5d10ce1e9c2f98a5680d717c4479404f802217bc02589fb1d960a4c035804f03ae04842cd82b30e6e3bd4570406b8602071c181884d08162b4c363806b14da00947138498809f09a4130804f167900be0178272819b0334013856b0b5603d40ea8eba819b00ac2b38508818b007479c817e81270084162401b80360bdc010824a810b050458540838c321602040c0310172029a03fc08f0021001614c800480bf0b6c5de404f99d2006c0684043916e221c16581c100862414479890b1d3a147414240438dca0a946b7837900ca241411188f312163a7408a8155108a0a142d8836505621f0c3e08519009e020c03387df150216ec1a9816c807f243402f80c5010a010c066803f116d01ae4c285c1035d00fe003817300a2007448788cd0dbe0d4401f806b0da213646f5809280d70a5c0038173121e233418f8ad480870314042890d00be03344668007121e0144021801d002a240c0358a7900ca08d436f8abb08ea21d4439876f105e13cc03f890880d7014400e825106a217bc5bf4043919a02042fc8065000e243c1658235063e1b7c1a8803f110e23cc480828b150637a43d287ab0f4e01ac3cc87b10ec61f0c0618a5103de010a040c007121e00fc26c86d1110e01941658251063e0d4415180810bde2d2455d40cd856a2432042c0c506a2243402f803f000e243c028813b07160bf40258163003a019430a8903038222dc48583250e0a242419288750f4e08cc43d87350f36323c43b8ac115c6221c04282b9010231d41fe83fb05be1dda062c90d00be033409d8ddd05fa04ec01f8051018a09ec0e086d105ea35242d08af506de08a40ab40c5809603144708437005a0422062c38b02c604ec47080c5116d0426028838b003a058c09d803f09b205142fb86d1054607940d6831706722ffc08440cd921a017c06688e082131364003890f1af213142a08061156a1c32066c05d120630e446680cd13f6315c21b823b1202001c265806500a2007448788cd0dbe00fc2aa86e308ee16cc20b40cd800e017448180511872007448788cd0dbe019448588b712122d5c11a85b3018a10dc26c86d11d360a746d985d1102e273c034870c818b30e448485b300a2242c032872b0f46227c411829d0bde1b4426c81d2809b20b43a885fb0bfa09041ff83fb032a259201fc007121e014427180d3007e242c62986d104f60a7c0628903042e01340fe889b1166238c1198153092a155439588eb18860e2c16488cd08622bcc3cb89cf12c21d44386870b0cb61964037806d173d031627186d1053e034c028852b002a0d3c53586f713c2257c08f85a70b5a1584245404d80a2242c22984e30da20a7c13d803f18a6034c026838b003a2dfa026c0071206243c4668431009a225c06688b9043623046218c9f059233aa02fc90d00a20f5c2f684df0da217d40c580d3053e242c0288007121e004402f8109113e1b4413d82171206054c0628bf911d205ac1198b2100b6208c475879914e2310a062c007121e014406288cd07160bf400e89070c2a1de20c5c039121903363268b351165)) (q (ReplayFast.packedGroup 6 0x10ac69440018096240c03285f9054a002448683b30dae24140028351005a227c0068acf001616c445b8db3046609fc0f6890b1a62243c2ba823705d20b9c0c289f713ca1e642dd87a30e8e081424e871d00321e2438d87d1026e00041cd819f00ea07d2006c04b0012243400289070026243c2ba890512061b5c00d800d0066275430a81ad10e5003648380050026003200dc0650035004e33b8d2e801b00244868907000a00b4009802502f2008414a804b086e227c00588b704fe08cc6d9835112061b5c1d985f9121e057417382e90bda0032010c5c1000a002448689050096240c03284fd1296243c7458de1003719243348d63043d004e2e08005005a012c00984fd12961b1c74583cb02fa011401480ac8027002448685ed11e61704002802d120a012c48186d70766019421b82951202004c0d88cad011a18541fc86f280271704032802b02f219e42f485eb074e117c4858d4f1879003648089050dae01944798ebf022e16dc2da800d06660cd405f880b101227942a5844e801b1b5c38380c310ea21cc03787a70fe62794102824c80170014016804b048a0bbc3a7873703a2069415f8189043a032c05a802100a90016004804b000a002c21c800d0026241c2e081210cee05ec4a58033136e006c6db401380260b24006824500122434002800b0872242c482804b1206026c0a382611c1e0a6401d4013801a0914004890d000a002c21c890b11c2241402589030dae0ecc03286ed10d22b0401389070c46026c0a3801304f60a0c1488261113e13742fa82f911e62984324898f0256015c04b401380122434002800b004e241c02589030dae0ecc03286ed10d22b0421c890b10ce2a0431183a515c63584482809b04ca2384009823d047e00c4191826d0e92175c1b9812680631bb44368735087e07240868113005f0e5c4a84027800a27f400540138096240c004890d0dae0ecc03286ed10d620444348ac110ce2a043d38005001610e448584ad11c2241408f80270b62188c3b783a5093612743a489910eba1f5c2eb8275077219f4038400d80122434002800b0872242c25688e1120a012c48186d70766019415288b704662b0c170827d0122219c434886110d621b40ae87a715022b043e488110e6a0034483811f004e00bc18b80130a82151438c874912a219243b48081006200d43dd8838806b1dbc27c813106f61c8a018c2330dae127435140138026127415d401384fa00c40098b87022a11e423981728027004c0294031822602e42c9835f09ee11cc34986b9093626442ee40138ea61d543a287fb0026040423984d50b260d54648402f91c222dc13e803702b200bc42280530eb601c2013c0b3064610fa006c5ef1b65002e004890d11c2012c48186d7076601941528437052a240400588b704662b0c170827d0122219c430815d0f4e1dbc3e4855b026213dc27a8031036e0202005c009121a012c21b890511c20ecc14a89010aa2221c48186d700ca0914101829900160b2437688670fe6003402a88130bea17bc6cb400d809610dc48180090766243414a86d700ca002c16486ed10c21f2427a83f910d620444348ac110ce1e0c67282f9000a14dc2e38edb07120e0c48288e1052a24042a88887001a182c22186490cd611b45ee890a801b18dc21d890b18c623cc2f684e50bea241c1fb889f159e00341418a7680170024486804b086e241447083b3052a24042a888870532080c122800512061b5c131826100aa171c76d8389071a002c43388610f9213dc04e82c1027a25c43058c7903be17d432f400b800a002448689050096240c0328b4f0c2a182c335800a800b002448688e1120a012c48186d7076601942fc82a5121e15d46908a2710ea21cc3f989e50f961bb456182c905c60b9445b8245000a10dc101890109ee13d405d809d0842221c160813d0e3a0a641a687670fc6098c06e8055014e0dc40368401089a12e2002c009121a012c1d989030dae23844878575144e21cc4f28ac3116e019437682c9004e17cc02580050075009e48689050017152c4854009806a012c481800b08ae243c36e800916b204ec02880f70df209bc1648027079a1c0c2e086490315009e032887510f61e6c39a890b004e22cc44d823304fe200a013c325004d00d62a08035007a243a01ac04b0ae9002e005851701ed009e64c80d906ad008e48789030dba008c45e82330bde0712011c1811206240421b890f0dba238451388750fe61e9c0e1806d00de21ec39a879b00ca22dc1198a9704fa082c66685f5004e04c40f88ebf0045002e005826f01ed002e004804b001600d44838bd3015500d60ce8061009610dc4818065054a243c01a8009054d00d636e823304fa289c063820b151221d443981350f361f2c27b84f5006a039c1bd87230ed602040b680a68017012c0048b59027622dc37c82c9001501860258541122600f638889710e29002e028890b046610dc01388e10016227a013c5d9037d002e2d8817703c10026028813b01ee145c004897f12be002c01386c7129618ec13780d5019e012c0ca813d058a180c303803d1a5e06e448383170c2a22dc133889e807b012c481890f0dba018441e80f500e631e401e8233037d01ce62483d480c3240c48786dd122615fc18b890b0742091c14f8e01120a1c1c43c881102fe163c2f6846d120e) (ReplayFast.packedGroup 6 0x4e2005c03f113e000446688e105a2001c487831f0db2034c443828f00160894485400b807e227c47080d3110e0a3c00088cd05a2001c487831f00ca1b642f58011120e240c7928d2302d636bc3d386630b3e1f0c43a862d083e043a004c16f02e216e4031806707e2264454c849b07fe0e543a58828800b0d641a98733106900060048901001a227c00289070026002c013890d0d9608cc000804b12062424150806a8017006c013890d00160082013c021001a006c0098233000a0024000816300a200540c881e5003a240c4878913062e1c3443a8a811c5e12540328a791aed0036006802d11c1009614e86d08037004c01f86cb000a03440038233001200040b1804b005a10dc53c8143120e1cb444f4013801a23840098c71007e1b9c00380050012012c0168437120e068c0cd40138026008445b85f300a2243400480050002091407f874f05de0a4c4fd890f028e1cdc53c89ff03a217c436485d1102e1fbc18b8369058603cc00d4021801a2382009c00d11c2000400e8009000a004c4878021002a04ec48188b9117a386c66083e910ea21fc3f9841080432434005c00102c6002400282950026243c6d6887313ca00040b1804b1212002c481401f831a075a00dc08b0c3d004e004800500020cf40f4400d8096240c004843700ca001400081631212241c00986e700a204ec01f801d121622dc4828b57046600340f340138012001448380011212012c481843700ca29e40b1890d13fe004c00e890b091a001c4828ba10766002c00681ad0bce079c68480c510d221843e0884107fa0ffc11e826d04d605c441987c90f9a04a2009c5f3009601941a880050002058c009801b000e241c56788f3003e24341d985f10189007e0008051027600745f6401b800200141a8879480270d4400280010f2a001c00d8905000e012c4818001001a0144009890d1b5227fc0d687f0801b0f5c006401b80122402009c005120d0026000800900a224344ff80050872243c0098a7902c60194025814312062424483889f043e2a3433389051046315c12988b68013006c00980050002002400389788013012c48180650026001400081631216007c4868909120e227c0048904803f242c00d8001003a004c09d8b7e8037000400d86e7002a0bd401f81668037004c00282a5121a242c2468907113e03fc0f688b6802700140098019800e00fc373884e802700b4470804b1206019448280130bea0036000890b16ae0074482804b12060194479800d116e160409d890c802700040288439121a243c4ff8d20801b08cc002890700022424025890300ca29e40b182a5003a242c0ee8b570d2a210c4208ae315021dbc41785bf0c4e34a43dd849d049e1c9c3c781328017242c482806501d500260758aa91c7d00160008009121a014400e800502760f6a004c00511c20004484804b120601940b18009000e24142f5801d12161864075858110d223cc5608a73061d002648785eb000a23841928001121200744858ad70c3221dc56085ef060d00162f580050016243c2f6802d113e0004484804b120601940b1890b001200fc62b88b704661a140d085b300d2205a004c8f303ba0022005c33d0a710026482890b00020074484804b1206058c2ba835d0e06243443b8b59158232ea002c0050be200b40028009116e08cc0258437113e000448481630e56242a004c13b01fe17ac07e40059202012c21b8001121223cc002813b01fe17ac486890f1216035c2038a6f120a21d44fd8ecb0fe6132c5bd4005809610dc016889f000224240b188b7046616cc39581bd085a242a000c0010716001c002884f0bde0016000803f113e012c00289070bd6242c31185c1000e085c03280090cf219ec015800b001a091410c88e1024a086c110400d8056000401f889f009617ac4858623000e243c10b838b116e36cc13f817509622384164883d0236316c1b5822d0bda007c081848b0b51002e000803f000a241c004867b0cf200ac44f804b0bd6242c3118007121e170410b815b00163b6c45b8db304fe05d425888e1059220f4619400b8096000401f8005120e17ac0ad81b3001219ec33c802b0c92227c4858623000e243c481894b1202111c66088e110ea21cc10c883d02362b8c4f28db306d60b2465440098096000400289070bd6170444f8007121e0e2c4818009036606ac0d88c79023217b40a488f30016182c77d800d12960e2448083cf08ca16a42d181070996138c4438b4b050e003c03d400d809600042f5815b036200fc44f890b0c46001c48785c1042e3b6c45b8db304fe05d425888e105923a2c36383c9056e30cc015400b880a1024015807300ee15ac26c84c28013000401f889f0096001448385eb1216188c003890f0b82085c1c580650c1a184c29284351b1225dc32385ed0bd206ec0ed88f302ca002413f817502a62384258812305d2221c00783b5030e328c2e881930f01002602588b7048a04840d28093071a0122002c001007e227c003890f0096085c1c5890300ca17645678e11000a034447085f1116e0c9469180db0506034c1248649120200ec26c804105f218d4243844b0d5203340fb81ae800b000401f838b000e243c70880ef113e2b3c025821700ca0d4410c85f1116e31c46d988f3046609fc11b888705d20b9c00783b504ee27cc3bf80671382))) (q (q (ReplayFast.packedGroup 6 0x162400983d7121e095c2f9800a803700044668235120e019400983d7003210dc4808ebf174227a43f882070f45005e4058c62802b24144838015007e1b9c00386910919005600088cd007e22dc16b8007121e000c1a88019121617cc11b889e802723cc0018015000e17d42f685f10026006c4fd8dc709960a5400b401b802a004c2f885ed0bea000c011802107d2001c70080650dfe123c00b8001119a08ec001854112de006a011c4a309ca30c2009c00307d2136c36880150be2000c27e801d0bda136c4fd85f50002233411d80991206006413d8013113e22dc485805b1211008600082bc803701440038003003215040f982a90536055c63682ac802b17b400a8003002217c424683e9007238044898017802210dc0328019000223344808887040e0c7200ac5f1000617b426d80650002233424683e9004a27ec01c80a88027007400c8001119a24dc44688bf114e24d40a986cd0d0a205c40f882d0f4233bc4da814f04ba0b541ff83fb0332063a005c6cb16b5000e47080170bde004c48780010036005446680991206000c010800b0ac603ec2ae86490632008c24a828d04fa005c6b780190bea01945e78907040e2b2c3d183b70d69008e01089008027008448080150002233400d80130596000c14686ff002e008400585ef0022008a00cc001119a1b9436f8278802f00840018001119a019401486ff0132240c24786e50b96005c00c890c802f01940148099002e240a00cc0650052026401080130006002c0008019037212ea010c0270bb2008400985f718aa238400580030002233401385d90022240c01080130085009e4838065002617bc48580270053000c005800116f1009e4fe8026802f005c47040278132240c01080130006006c0058001075a009a010c8e10bea17b40018001119a004c4ef89070fda22da00bc001119a0c6437280130006006c28d890b116e038c44f4015800622da009c5eb0025000e00a8003002717cc00b4003802a000c0108013003a000c00a800b0022241c53c8a9111e63afc21b890117422f22013c065003a2434718858111e5000e013801300520304481801514f2007400181630036000446688e1005a15142a4802f0a3a23cc484890b0c2e08047a7802a805f002c00980030052006c470801d11e607744848887121614fc30b80f0805b009c00180290026030400d8895005a0074005802f0a2e1bdc0ee88871216185434a81151092204437a402f800600a4009801b112a007447989091216185c0f1402d9206006c005890d1c620ecc0d680c8805317cc013c015002e009c009801500020c52013c0030026005400d832d120e238400088cd0476014400e8319113e05ac0d48997107e23ec649893c8007000c00a89068007000c0138902800700540058002804f17d444f8001119a3a741968001119a08ec2748013002a26243d48993005229e4028801d1519004e00a801b000223340098011005a0144013802f120e2384443890b1d3a17d444f8e811e4900be0098290804f004c00d8015002200b40288001119a08ec48186e500ca002c48388e1110e242c4798e9d0522009c142867d05920b34167880d101e202410386f915c61e9c56087510c2a298c5cc811f093a055409685cf00ce00ba016c2910051009e28b8cd50765004e00a80130be200862fa8dc68027008404c85f9002a002c009805112162a4466a8517120e2e8434d401380ca0004466809912061b9400a801b001624341d9890711c223cc168878510ce21a4430886b15c62b043d78811002617cc48581dd040e32f46708bdd0c46342452d86490caa297c1ca80270b2615042a4871912a2331418b878b014203a415740278226060a010c001119a243c36f80150036008400889030a8e2bec43a87f30036243c00a80111206151c2fa829900161b4426e863c8043000448780150036005c48580111206151c2e68906802b0084028890b004e2a44013802100a2006c0058001119a17b40188163002a240c2f7802d121e14e40b383170592292c20d88e100fa15043888033110e0a144794033920615242a2851d09da13ac2c6889f17660544484402d8bda00b400d40318bde009c04789030bda006c4fe890f005b151c03e402b8bfa072c2fd4021804224042f58001121a00ac487802d006201940478f1a806300044668861139e256c047801c805b243c00088cd0db2006c481851b0a8e1b2407c402b8bde17ac486801b00020264481851b1216188c1174029801600044668e9d04bd009e48080218036002c00088cd00ca009c4818021121a0ecc2f588e112161e14435881118c607e2010c8e1095a17bc00585ed1d7e01444858027086e240c00d828d0002233401486f5101620243e589cf0ee614c40158021121d00a625685ef00a2242c2f68027086e240c00d8113005200ae0328001119a007444f88f312122d5c64985b31082013441f4029801612b42f68ebf00a2242c00d828d0002233466a80210a2e243c7028490804f006c14680990bd6009c485890f00ca0004466890d11c2188c6ba40279b160052010c9fd0209006e00589048033002c000812e802f241c028890d0027002c00088cd00ca2384482889f00221d843c288670f4e209a005c00b001b17bc00c400b80022334003890f007e238444f800b116e042400b87c11836) (ReplayFast.packedGroup 5 0x2404003829500260f5c75f890b0c46077448280650032000446686ff07be196c3268659001a030444f80e5001e2d7c314820500be1e243a28a0710ea21cc43c8ae30fe61ec440883a90b2a037c07082af096603a45d5400f8026006400088cd10c221ac4e788110e0e30443b68bbc801b001c00983d700163afc485890d0c46241400c809506b5002e00482d30005002600983d7000e0de40328003000a09441a88019000223344828887001201442f985eb121a081c44f8011120e357c481800b121e15d456c814115c62a0452d87e702d20034430886b139e204438381111779003600c8001119a30a473b873b0e0e254443c881107a1002e004800700260f5c001800513f60fb42734009800e2414032800500260f5c001890b0012243c04c890313f6139c27e801d1212020c023890c8013004c1eb800703ba242c002800300020024486805d01da08340b0887715821a7430a822a8013001c37f801307ae0de4000800904ae20244e781608013001c00983d703ba242c443890506f2019400088cd0022002443a887310ee21e43ef89e515822044314800b052a24042ca85ef0216227c007880504221d12005c007120a0014009807f014a2422004c00500022334004807f17ed00260038001002a2332003c003000a004c00088cd000e315c4fd8ecb121e24042658887001a227c7ad823b16960a1c13987ab0f4e1dd443a80b11942241c48185eb121631fc48485c1009d0016000800b000e002400285ef1b29002e03280050002233400585ef0151005614a8870801700046b78005000617bc04c80090032334c21b890b0016000c002815719a617bc04c85c10cee32ac2ae8085157e03ea005c8b70906227a004c5eb000b004400983d70006240c00a8589116e006c00480050a82151c48784fd0016291438882d31e76051402280790991002e1f680028013005400184cb00260f5c3f28894800b00542c488b70036241c009800300022334002890d0112210400484fd1212275c1f6890a801322dc486800b002900162c4801b120e004c001801900a20b4c4858887000a13f4184890f0a2e0762002c05112162d5c00e89090b12006c00182d3110e004c1eb81dd120e081c00088cd046a019448181670592274c140841b152a227c14e80050012356c2ed849b0042208a004c28100260004466823500320ebc1d583dd00420f642e78823093a207470b87bb0cc20fc400480a302160cac3a140058502004c00088cd046a000c00c800515ba0eac010875f0f4a208c4208e170d3200241068273010e0c5c5dc402193ee1e642c5868703de0b540a689648017000446680891016)) (q (ReplayFast.packedGroup 2 0x17ac54884cb00220a5421b8901120e2b3c05740018016243c0048003000a0004169805d1216001c00989051202144448385ef02be2d5c21189088017000c0028001060a017400480070526052c1c0811d003e0162000c90b000e004c48689050c46002c4808001121e026448183b3035a005a000c90d0016) (ReplayFast.packedGroup 0 0xc0028013000e002400085f313f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h59 h60 h64 h91 h106 h114 h116 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u27 := (R (R (R Z4066 u42 42) u91 91) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1150 71),(R Z1875 u5 5),Z2729⟩,⟨⟨Z528,Z4018,Z528,Z528⟩,(R u27 Z1378 27),Z2042,Z2849⟩,⟨⟨(R u71 Z729 71),(R (R Z4113 u42 42) u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,Z2309,Z3231⟩,⟨Z951,(R u65 Z1673 65),Z2430,Z3509⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3784,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1191,(R u6 Z1915 6),(R u50 Z2760 50)⟩,⟨⟨Z590,Z4038,Z590,Z590⟩,(R u124 Z1421 124),(R u121 Z2102 121),(R u116 Z2891 116)⟩,⟨⟨Z781,Z4134,Z781,Z781⟩,(R u27 Z1539 27),Z2339,Z3320⟩,⟨Z1031,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2474,Z3570⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3827,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1234 57),(R u70 Z1951 70),(R Z2800 u114 114)⟩,⟨⟨(R u6 Z648 6),Z4058,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1477 u125 125),(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z832 65),Z4161,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1570,Z2382,Z3378⟩,⟨(R u6 Z1067 6),Z1775,(R u121 Z2525 121),Z3615⟩⟩,⟨⟨⟨Z474,Z3873,Z474,Z474⟩,(R Z1317 u122 122),(R u71 Z1999 71),Z2819⟩,⟨⟨(R u7 Z691 7),(R (R Z4091 u42 42) u106 106),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1494,Z2267,(R u57 Z3122 57)⟩,⟨(R (R Z895 u66 66) u114 114),Z1619,Z2410,Z3434⟩,⟨(R u70 Z1103 70),(R Z1820 u52 52),(R (R Z2619 u52 52) u59 59),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1156 71),Z1884,Z2745⟩,⟨⟨Z559,Z4022,Z559,Z559⟩,Z1386,(R Z2059 u72 72),Z2855⟩,⟨⟨Z745,(R (R Z4118 u42 42) u106 106),Z745,Z745⟩,Z1523,Z2317,(R Z3235 u64 64)⟩,⟨(R Z976 u52 52),(R u65 Z1681 65),Z2435,Z3517⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3791,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1200,(R u6 Z1923 6),Z2767⟩,⟨⟨(R Z602 u5 5),Z4043,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1451,(R u121 Z2109 121),(R Z2909 u128 128)⟩,⟨⟨(R Z789 u72 72),Z4139,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1544,Z2357,Z3327⟩,⟨Z1037,Z1748,(R Z2485 u128 128),Z3577⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3831,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1252 121),(R u7 Z1967 7),Z2806⟩,⟨⟨(R u70 Z661 70),Z4077,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,(R Z2222 u123 123),(R u57 (R u50 Z2951 50) 57)⟩,⟨Z847,(R Z1582 u91 91),Z2386,Z3385⟩,⟨(R u6 Z1074 6),Z1784,(R u121 Z2532 121),Z3620⟩⟩,⟨⟨⟨Z481,Z3877,Z481,Z481⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2833⟩,⟨⟨(R u7 Z701 7),Z4096,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,Z2276,(R Z3179 u64 64)⟩,⟨Z905,(R Z1636 u128 128),Z2414,Z3443⟩,⟨(R u7 Z1118 7),(R u116 Z1828 116),(R Z2646 u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨Z187,Z3762,Z187,Z187⟩,Z1170,Z1892,(R Z2751 u125 125)⟩,⟨⟨Z571,Z4028,Z571,Z571⟩,Z1412,(R Z2063 u72 72),Z2859⟩,⟨⟨Z752,Z4123,Z752,Z752⟩,Z1531,(R Z2326 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z998,Z1687,(R Z2458 u64 64),Z3534⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3805,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1216,(R u70 Z1938 70),Z2777⟩,⟨⟨Z625,Z4049,Z625,Z625⟩,Z1457,(R Z2191 u59 59),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z802 1),Z4145,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2365,Z3335⟩,⟨Z1045,Z1754,(R u57 (R u50 Z2490 50) 57),Z3591⟩⟩,⟨⟨⟨Z433,Z3837,Z433,Z433⟩,Z1269,(R u7 Z1976 7),Z2810⟩,⟨⟨(R u70 Z670 70),Z4081,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,Z2232,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u50 Z858 50),Z1587,Z2390,Z3408⟩,⟨(R u70 Z1089 70),(R Z1795 u67 67),(R (R u50 Z2563 50) u52 52),Z3641⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3881,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R u27 Z1344 27) u59 59),Z2017,Z2837⟩,⟨⟨Z709,Z4101,Z709,Z709⟩,Z1509,Z2287,Z3183⟩,⟨(R u27 Z916 27),Z1640,Z2419,Z3465⟩,⟨(R u7 Z1127 7),(R u116 Z1839 116),(R u124 (R u116 Z2690 116) 124),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3776,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1178,(R Z1902 u69 69),Z2755⟩,⟨⟨Z578,Z4034,Z578,Z578⟩,(R u124 Z1417 124),(R u57 Z2080 57),(R Z2882 u52 52)⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,(R u27 Z1535 27),Z2331,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1022,(R u50 Z1705 50),Z2463,Z3564⟩⟩,⟨⟨⟨Z391,Z3817,Z391,Z391⟩,(R u57 Z1226 57),(R u70 Z1946 70),Z2787⟩,⟨⟨(R u6 Z638 6),Z4053,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1466,(R Z2196 u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z4156,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,(R Z2377 u106 106),Z3372⟩,⟨(R Z1055 u69 69),(R Z1768 u3 3),(R u57 Z2499 57),Z3602⟩⟩,⟨⟨⟨Z459,Z3854,Z459,Z459⟩,Z1291,(R u71 Z1988 71),Z2814⟩,⟨⟨(R u70 Z677 70),Z4086,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,(R u124 Z2255 124),(R u57 Z3112 57)⟩,⟨Z873,(R Z1610 u64 64),Z2398,Z3417⟩,⟨(R u70 Z1097 70),Z1800,Z2594,Z3651⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z3885,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R u27 Z1348 27) u59 59),Z2025,Z2844⟩,⟨⟨(R u71 Z721 71),Z4107,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2301,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R Z945 u67 67) u91 91),(R u1 Z1655 1),Z2424,Z3495⟩,⟨(R u71 Z1142 71),Z1852,Z2700,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3739,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1152 71),Z1880,Z2730⟩,⟨⟨Z529,Z4019,Z529,Z529⟩,(R u27 Z1380 27),Z2045,Z2850⟩,⟨⟨(R u71 Z730 71),(R (R Z4114 u42 42) u106 106),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,Z2311,(R (R Z3232 u59 59) u64 64)⟩,⟨Z952,(R u65 Z1675 65),Z2431,Z3510⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3786,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1193,(R u6 Z1918 6),(R u50 Z2764 50)⟩,⟨⟨Z596,Z4039,Z596,Z596⟩,(R Z1422 u91 91),(R u121 Z2104 121),(R u116 Z2897 116)⟩,⟨⟨Z784,Z4135,Z784,Z784⟩,(R u27 Z1540 27),Z2343,Z3321⟩,⟨Z1032,(R (R (R Z1744 u66 66) u106 106) u114 114),(R Z2482 u128 128),Z3572⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3828,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1235 57),Z1952,(R Z2801 u114 114)⟩,⟨⟨(R u6 Z650 6),Z4059,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R Z2219 u123 123),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z837 65),Z4163,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1575,Z2383,Z3380⟩,⟨(R u6 Z1069 6),Z1777,(R u121 Z2528 121),Z3616⟩⟩,⟨⟨⟨(R u27 Z477 27),Z3874,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1318 u122 122),(R u71 Z2000 71),Z2823⟩,⟨⟨(R u7 Z694 7),Z4092,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1496,(R u124 Z2268 124),(R u57 Z3123 57)⟩,⟨(R (R Z897 u66 66) u114 114),Z1625,Z2411,Z3437⟩,⟨Z1105,(R Z1823 u52 52),(R u116 Z2623 116),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3759,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1158,Z1886,(R Z2747 u125 125)⟩,⟨⟨Z566,Z4023,Z566,Z566⟩,Z1387,(R Z2060 u72 72),Z2856⟩,⟨⟨Z746,(R (R Z4119 u42 42) u106 106),Z746,Z746⟩,Z1525,Z2320,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z977 u52 52),(R u65 Z1682 65),Z2437,Z3519⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3792,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1210 u72 72),(R u6 Z1924 6),Z2768⟩,⟨⟨Z612,Z4044,Z612,Z612⟩,Z1452,(R Z2112 u106 106),(R u57 Z2915 57)⟩,⟨⟨(R Z791 u72 72),Z4141,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u27 Z1546 27),Z2358,Z3328⟩,⟨Z1039,Z1749,(R Z2486 u128 128),Z3578⟩⟩,⟨⟨⟨Z417,Z3832,Z417,Z417⟩,(R u121 Z1260 121),(R u7 Z1968 7),Z2807⟩,⟨⟨(R u70 Z664 70),Z4078,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1482,Z2223,(R u57 Z2953 57)⟩,⟨(R u50 Z849 50),(R Z1583 u91 91),Z2387,Z3386⟩,⟨(R u6 Z1077 6),Z1786,(R Z2537 u114 114),Z3627⟩⟩,⟨⟨⟨(R u27 Z484 27),Z3878,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1324 27),Z2005,Z2834⟩,⟨⟨(R u7 Z703 7),Z4097,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1502,Z2278,(R Z3180 u64 64)⟩,⟨(R u27 Z907 27),(R Z1637 u128 128),Z2415,Z3445⟩,⟨(R u7 Z1120 7),(R u116 Z1831 116),(R u124 (R u116 Z2678 116) 124),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3763,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1172,Z1895,(R Z2752 u125 125)⟩,⟨⟨Z574,Z4030,Z574,Z574⟩,(R u124 Z1414 124),Z2064,Z2869⟩,⟨⟨Z755,Z4124,Z755,Z755⟩,Z1532,(R Z2327 u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z1004,Z1693,(R Z2459 u64 64),Z3545⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3806,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1940 70),Z2781⟩,⟨⟨(R Z627 u69 69),Z4050,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,(R Z2193 u59 59),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z804 1),Z4146,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1552 27),Z2369,Z3337⟩,⟨Z1048,Z1757,(R u57 (R u50 Z2493 50) 57),Z3593⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3839,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,Z1274,(R u7 Z1977 7),Z2811⟩,⟨⟨(R u70 Z673 70),Z4082,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,Z2241,(R u57 Z3106 57)⟩,⟨(R u50 Z860 50),Z1589,Z2392,Z3412⟩,⟨(R u70 Z1091 70),(R Z1797 u67 67),(R (R u50 Z2564 50) u52 52),Z3642⟩⟩,⟨⟨⟨Z504,Z3882,Z504,Z504⟩,(R (R u27 Z1345 27) u59 59),Z2019,Z2840⟩,⟨⟨(R u71 Z714 71),(R (R Z4102 u42 42) u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2294,(R Z3184 u64 64)⟩,⟨(R Z921 u3 3),(R u1 Z1644 1),Z2420,Z3472⟩,⟨(R u7 Z1129 7),(R u116 Z1842 116),(R u124 (R u116 Z2691 116) 124),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3778,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1181,Z1905,Z2756⟩,⟨⟨Z579,Z4035,Z579,Z579⟩,Z1418,(R u57 Z2081 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z775,Z4130,Z775,Z775⟩,Z1536,Z2332,Z3317⟩,⟨(R Z1025 u5 5),(R (R Z1715 u2 2) u42 42),Z2468,Z3566⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3823,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1947 70),Z2788⟩,⟨⟨(R u6 Z641 6),Z4054,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,Z2197,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z4157,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,(R Z2378 u106 106),Z3373⟩,⟨Z1057,(R Z1769 u3 3),(R u57 Z2502 57),Z3610⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3861,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1292,(R u71 Z1991 71),Z2815⟩,⟨⟨(R u70 Z679 70),Z4088,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,(R u124 Z2257 124),(R u57 Z3116 57)⟩,⟨Z876,(R Z1611 u64 64),Z2399,Z3424⟩,⟨(R u70 Z1099 70),Z1801,(R (R Z2615 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z3886,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1375,Z2028,Z2845⟩,⟨⟨(R u71 Z723 71),Z4108,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2304,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R (R Z948 u67 67) u91 91),(R u1 Z1659 1),Z2425,Z3500⟩,⟨(R u71 Z1144 71),Z1860,Z2721,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1153 71),Z1881,Z2733⟩,⟨⟨Z550,Z4020,Z550,Z550⟩,(R u27 Z1381 27),Z2048,Z2853⟩,⟨⟨(R u71 Z732 71),(R (R Z4115 u42 42) u106 106),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,Z2313,(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z973 u52 52),(R u65 Z1676 65),Z2432,Z3512⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3787,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,(R u6 Z1920 6),(R u50 Z2765 50)⟩,⟨⟨Z599,Z4040,Z599,Z599⟩,Z1428,(R u121 Z2106 121),(R u116 Z2898 116)⟩,⟨⟨(R Z786 u72 72),Z4136,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u27 Z1541 27),Z2345,Z3323⟩,⟨Z1034,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2483,Z3574⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3829,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1249 121),Z1958,(R Z2802 u114 114)⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1479 u125 125),(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z840,Z4164,Z840,Z840⟩,Z1576,Z2384,Z3382⟩,⟨(R u6 Z1071 6),Z1780,(R u121 Z2529 121),Z3617⟩⟩,⟨⟨⟨Z478,Z3875,Z478,Z478⟩,(R Z1319 u122 122),(R u71 Z2002 71),Z2824⟩,⟨⟨(R u7 Z695 7),Z4093,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1497,(R u124 Z2269 124),(R u57 Z3124 57)⟩,⟨Z898,Z1630,Z2412,Z3439⟩,⟨(R u7 Z1113 7),(R Z1824 u52 52),(R u116 Z2626 116),Z3665⟩⟩⟩,⟨⟨⟨⟨Z141,Z3760,Z141,Z141⟩,Z1163,Z1889,(R Z2748 u125 125)⟩,⟨⟨Z568,Z4026,Z568,Z568⟩,Z1389,(R Z2061 u72 72),Z2857⟩,⟨⟨Z749,(R (R Z4121 u42 42) u106 106),Z749,Z749⟩,Z1526,(R Z2323 u125 125),(R Z3237 u59 59)⟩,⟨(R u116 Z990 116),(R u65 Z1684 65),Z2439,Z3522⟩⟩,⟨⟨⟨Z368,Z3801,Z368,Z368⟩,(R Z1212 u72 72),(R u6 Z1925 6),(R u50 Z2770 50)⟩,⟨⟨Z616,Z4046,Z616,Z616⟩,Z1453,Z2170,(R u57 Z2916 57)⟩,⟨⟨(R u1 Z795 1),Z4142,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1547 27),Z2359,Z3331⟩,⟨Z1041,Z1751,(R Z2487 u128 128),Z3579⟩⟩,⟨⟨⟨Z421,Z3833,Z421,Z421⟩,(R u121 Z1261 121),(R u7 Z1971 7),Z2808⟩,⟨⟨(R u70 Z667 70),(R (R Z4079 u42 42) u106 106),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1483,Z2228,(R u57 (R u50 Z2955 50) 57)⟩,⟨(R u50 Z854 50),(R Z1585 u91 91),Z2388,Z3388⟩,⟨Z1079,Z1789,(R u50 Z2560 50),Z3629⟩⟩,⟨⟨⟨(R u27 Z490 27),Z3879,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1333 27),Z2011,Z2835⟩,⟨⟨(R u7 Z704 7),Z4098,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1505,Z2280,(R Z3181 u64 64)⟩,⟨Z911,(R Z1638 u128 128),Z2416,Z3446⟩,⟨(R u7 Z1122 7),(R u116 Z1833 116),(R u124 (R u116 Z2681 116) 124),Z3706⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3764,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1174,(R Z1900 u69 69),Z2753⟩,⟨⟨Z575,Z4031,Z575,Z575⟩,Z1415,(R u57 Z2076 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z758,Z4126,Z758,Z758⟩,Z1533,(R Z2328 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z1013,(R u50 Z1696 50),(R Z2460 u64 64),Z3546⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3808,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2782⟩,⟨⟨(R Z628 u69 69),Z4051,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,(R Z2194 u59 59),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z808 1),Z4153,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1553 27),Z2371,Z3339⟩,⟨(R Z1051 u69 69),Z1760,(R u57 (R u50 Z2496 50) 57),Z3596⟩⟩,⟨⟨⟨Z450,Z3840,Z450,Z450⟩,Z1286,(R u7 Z1978 7),Z2812⟩,⟨⟨(R u70 Z674 70),Z4084,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,(R (R Z2247 u42 42) u60 60),(R u57 Z3110 57)⟩,⟨(R u50 Z863 50),Z1595,Z2394,Z3413⟩,⟨(R u70 Z1093 70),(R Z1798 u67 67),(R (R u50 Z2565 50) u52 52),Z3644⟩⟩,⟨⟨⟨Z507,Z3883,Z507,Z507⟩,(R (R u27 Z1346 27) u59 59),Z2022,Z2841⟩,⟨⟨(R u71 Z717 71),Z4103,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1511,Z2297,Z3204⟩,⟨Z925,(R u1 Z1647 1),Z2421,Z3479⟩,⟨(R u7 Z1130 7),(R u116 Z1844 116),(R u124 (R u116 Z2693 116) 124),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3780,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1184 u8 8),(R u6 Z1909 6),Z2757⟩,⟨⟨Z580,Z4036,Z580,Z580⟩,(R u124 Z1419 124),(R u57 Z2083 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1537,Z2333,Z3318⟩,⟨(R Z1027 u5 5),Z1720,Z2470,Z3568⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3824,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1949 70),Z2793⟩,⟨⟨(R u6 Z642 6),Z4055,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1471,Z2201,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z828 65),Z4158,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1564,(R Z2380 u106 106),Z3375⟩,⟨(R u6 Z1060 6),(R Z1772 u3 3),(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3866,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1293,(R u71 Z1994 71),Z2817⟩,⟨⟨Z686,Z4089,Z686,Z686⟩,Z1492,(R u124 Z2259 124),(R u57 Z3117 57)⟩,⟨Z882,(R Z1612 u64 64),Z2401,Z3425⟩,⟨(R u70 Z1100 70),Z1803,(R (R Z2616 u52 52) u59 59),Z3653⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u91 91),Z4015,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u27 Z1376 27),(R Z2033 u8 8),Z2846⟩,⟨⟨(R u71 Z726 71),Z4109,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2306,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z949 u67 67) u91 91),Z1661,Z2427,Z3505⟩,⟨(R u71 Z1146 71),Z1866,Z2722,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1155 71),Z1883,Z2736⟩,⟨⟨Z552,(R (R Z4021 u42 42) u106 106),Z552,Z552⟩,(R u27 Z1383 27),Z2051,Z2854⟩,⟨⟨Z739,(R (R Z4117 u42 42) u106 106),Z739,Z739⟩,Z1522,Z2315,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z975 u52 52),(R u65 Z1679 65),Z2433,Z3515⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3789,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1198,(R u6 Z1921 6),(R u50 Z2766 50)⟩,⟨⟨(R Z601 u5 5),Z4042,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1450,(R u121 Z2107 121),(R u116 Z2904 116)⟩,⟨⟨(R Z787 u72 72),Z4138,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1543,(R Z2351 u42 42),Z3325⟩,⟨Z1035,Z1746,(R Z2484 u128 128),Z3575⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3830,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),(R u7 Z1965 7),(R Z2805 u114 114)⟩,⟨⟨(R u6 Z653 6),Z4062,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1480 u125 125),(R Z2221 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z845,Z4167,Z845,Z845⟩,(R Z1581 u91 91),Z2385,Z3384⟩,⟨(R u6 Z1073 6),Z1783,(R u121 Z2531 121),Z3619⟩⟩,⟨⟨⟨(R u27 Z480 27),Z3876,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1320 u122 122),(R u71 Z2003 71),Z2829⟩,⟨⟨(R u7 Z697 7),Z4094,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,(R Z2271 u106 106),Z3158⟩,⟨Z902,(R Z1635 u128 128),Z2413,Z3441⟩,⟨(R u7 Z1116 7),(R Z1825 u52 52),(R u116 Z2627 116),Z3686⟩⟩⟩,⟨⟨⟨⟨Z161,Z3761,Z161,Z161⟩,Z1168,Z1890,(R Z2750 u125 125)⟩,⟨⟨Z570,Z4027,Z570,Z570⟩,Z1392,(R Z2062 u72 72),Z2858⟩,⟨⟨Z751,(R (R Z4122 u42 42) u106 106),Z751,Z751⟩,Z1528,(R Z2325 u125 125),Z3257⟩,⟨(R u116 Z992 116),(R u65 Z1685 65),(R Z2456 u64 64),Z3524⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1215 u72 72),(R u70 Z1935 70),(R u50 Z2771 50)⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,Z1454,Z2183,(R u57 Z2917 57)⟩,⟨⟨(R u1 Z798 1),Z4143,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2363,Z3333⟩,⟨Z1043,Z1752,Z2488,Z3589⟩⟩,⟨⟨⟨Z424,Z3835,Z424,Z424⟩,(R Z1263 u91 91),(R u7 Z1974 7),Z2809⟩,⟨⟨(R u70 Z668 70),Z4080,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1484,Z2230,(R u124 (R u116 Z3098 116) 124)⟩,⟨Z856,(R Z1586 u91 91),Z2389,Z3390⟩,⟨(R u70 Z1086 70),(R Z1794 u67 67),(R (R u50 Z2562 50) u52 52),Z3632⟩⟩,⟨⟨⟨(R u27 Z493 27),Z3880,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1339 27),Z2016,Z2836⟩,⟨⟨(R u7 Z706 7),Z4100,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1508,Z2283,(R Z3182 u64 64)⟩,⟨(R u27 Z913 27),(R Z1639 u128 128),Z2418,Z3464⟩,⟨(R u7 Z1126 7),(R u116 Z1837 116),(R u124 (R u116 Z2682 116) 124),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3775,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1176,(R Z1901 u69 69),(R u50 Z2754 50)⟩,⟨⟨Z576,Z4032,Z576,Z576⟩,(R u124 Z1416 124),(R u57 Z2078 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z760 u8 8),Z4127,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1534,Z2329,(R (R Z3262 u123 123) u128 128)⟩,⟨Z1019,(R u50 Z1699 50),(R Z2461 u64 64),Z3563⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3809,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1225 57),(R u70 Z1944 70),Z2783⟩,⟨⟨Z633,(R (R Z4052 u42 42) u106 106),Z633,Z633⟩,Z1465,(R Z2195 u59 59),(R u57 Z2925 57)⟩,⟨⟨Z814,Z4154,Z814,Z814⟩,Z1558,(R Z2376 u106 106),Z3341⟩,⟨(R Z1053 u69 69),Z1763,(R u57 (R u50 Z2497 50) 57),Z3598⟩⟩,⟨⟨⟨Z453,Z3841,Z453,Z453⟩,Z1290,Z1979,Z2813⟩,⟨⟨(R u70 Z676 70),Z4085,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,Z2254,(R u57 Z3111 57)⟩,⟨(R Z866 u2 2),(R Z1609 u64 64),Z2396,Z3415⟩,⟨(R u70 Z1095 70),Z1799,(R (R u50 Z2567 50) u52 52),Z3645⟩⟩,⟨⟨⟨Z513,Z3884,Z513,Z513⟩,(R (R u27 Z1347 27) u59 59),Z2023,Z2843⟩,⟨⟨(R u71 Z720 71),Z4104,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2299,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z937,(R u1 Z1653 1),Z2422,Z3491⟩,⟨(R u71 Z1139 71),Z1847,(R u116 (R Z2696 u114 114) 116),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3783,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1187 u8 8),(R u6 Z1912 6),(R u50 Z2758 50)⟩,⟨⟨Z584,(R (R Z4037 u42 42) u106 106),Z584,Z584⟩,(R u124 Z1420 124),(R Z2086 u42 42),(R u116 Z2886 116)⟩,⟨⟨Z778,Z4132,Z778,Z778⟩,Z1538,Z2337,Z3319⟩,⟨(R Z1028 u5 5),(R (R Z1742 u66 66) u114 114),Z2472,Z3569⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3826,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1950 70),Z2794⟩,⟨⟨(R u6 Z647 6),Z4057,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1476 u125 125),Z2207,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u65 Z830 65),Z4160,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,(R Z2381 u106 106),Z3376⟩,⟨(R u6 Z1063 6),Z1774,(R u57 Z2505 57),Z3614⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3868,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1295,(R u71 Z1997 71),Z2818⟩,⟨⟨(R u7 Z688 7),Z4090,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1493,(R u124 Z2266 124),(R u57 Z3118 57)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1613 u64 64),Z2409,Z3433⟩,⟨(R u70 Z1102 70),Z1810,(R (R Z2618 u52 52) u59 59),Z3654⟩⟩,⟨⟨⟨Z527,Z4016,Z527,Z527⟩,(R u27 Z1377 27),Z2039,Z2847⟩,⟨⟨(R u71 Z727 71),Z4111,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2307,Z3211⟩,⟨(R (R Z950 u67 67) u91 91),(R u65 Z1670 65),Z2429,Z3508⟩,⟨(R u71 Z1148 71),Z1869,Z2725,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
