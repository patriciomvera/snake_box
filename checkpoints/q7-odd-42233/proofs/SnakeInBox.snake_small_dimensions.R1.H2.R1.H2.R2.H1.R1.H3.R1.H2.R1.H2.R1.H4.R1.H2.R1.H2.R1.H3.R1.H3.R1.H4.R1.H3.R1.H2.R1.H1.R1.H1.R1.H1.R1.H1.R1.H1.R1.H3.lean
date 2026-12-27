import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1808310 : Store4 := (node (node (node (node (node (lf 1335443) (lf 140200686117039) (lf 139104396091565) (lf 1335443)) (node (lf 10805813403) (lf 8560262138234951729288) (lf 16980345020) (lf 10805813403)) (node (lf 1053937981860438178) (lf 14564368585) (lf 3539327) (lf 1053937981860438178)) (node (lf 35737953558581) (lf 15772442819) (lf 1867876) (lf 35737953558581))) (node (node (lf 1695919) (lf 11806208975238511067168) (lf 140203907735787) (lf 1695919)) (node (lf 14966579355) (lf 14027432133) (lf 3260687) (lf 14966579355)) (node (lf 16040468655) (lf 999920078253867162) (lf 119858847760436) (lf 16040468655)) (node (lf 105016045559963) (lf 1062977070777794724) (lf 139653278580836) (lf 105016045559963))) (node (node (lf 117108525703317) (lf 14161584323) (lf 132507192107185) (lf 117108525703317)) (node (lf 15235080355) (lf 62128917192783) (lf 3522881) (lf 15235080355)) (node (lf 12550840499) (lf 139103322218701) (lf 105565599039546) (lf 12550840499)) (node (lf 95509714830349899919622172) (lf 15638241481) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 101715631349897) (lf 1026932878649893058) (lf 15571026104) (lf 101715631349897)) (node (lf 100617059360931) (lf 1531274456747122708) (lf 3424615) (lf 100617059360931)) (node (lf 846777897163571364) (lf 1008928926708908190) (lf 131954281152576) (lf 846777897163571364)) (node (lf 9298023808194401697964) (lf 1071985919098699946) (lf 9298023808194401697964) (lf 9298023808194401697964)))) (node (node (node (lf 1122313) (lf 140200551866551) (lf 9298240007368016167084) (lf 1122313)) (node (lf 10805813397) (lf 120410416455883) (lf 140203773386943) (lf 10805813397)) (node (lf 12684992683) (lf 15101272217) (lf 116558433779736) (lf 12684992683)) (node (lf 35737953542169) (lf 1603340847951945796) (lf 2080894) (lf 35737953542169))) (node (node (lf 12013707411) (lf 106115691421857) (lf 140203773485263) (lf 12013707411)) (node (lf 53330676293663) (lf 15906480325) (lf 3522857) (lf 53330676293663)) (node (lf 12819226791) (lf 1810525) (lf 139650057355316) (lf 12819226791)) (node (lf 105015911276699) (lf 1908841) (lf 138554572243056) (lf 105015911276699))) (node (node (lf 954862087519248530) (lf 14161633475) (lf 1085498367919587504) (lf 954862087519248530)) (node (lf 1351717) (lf 123709085573321) (lf 3424597) (lf 1351717)) (node (lf 12282388643) (lf 8265136760400524181660) (lf 123157785346106) (lf 12282388643)) (node (lf 139101174472891) (lf 131407546245347) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 7969822190145161560200) (lf 1630279) (lf 1024059) (lf 7969822190145161560200)) (node (lf 10920940896786177097736) (lf 119311307415701) (lf 3375473) (lf 10920940896786177097736)) (node (lf 846777897163456660) (lf 12986944728738332016672) (lf 119860189937736) (lf 846777897163456660)) (node (lf 35738356244535) (lf 68726792478821) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 147339658756124) (lf 140200551833759) (lf 9298240007367613317292) (lf 147339658756124)) (node (lf 14832345237) (lf 129206509461699) (lf 140203706269886) (lf 14832345237)) (node (lf 12684992677) (lf 122610379350219) (lf 128653061865496) (lf 12684992677)) (node (lf 12953526455) (lf 130307497681093) (lf 139652607492186) (lf 12953526455))) (node (node (lf 12013756563) (lf 106115557171377) (lf 1080995317913600174) (lf 12013756563)) (node (lf 1008894837821505688) (lf 14966989007) (lf 3522869) (lf 1008894837821505688)) (node (lf 7583834161) (lf 123709890977997) (lf 1490998) (lf 7583834161)) (node (lf 855787295844155546) (lf 7584161865) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 86871620378770) (lf 112713432342723) (lf 1859795) (lf 86871620378770)) (node (lf 125906229436579) (lf 14698586323) (lf 3473761) (lf 125906229436579)) (node (lf 6863008549520194945170) (lf 69825498701915) (lf 138550948364346) (lf 6863008549520194945170)) (node (lf 139100906021037) (lf 130307900137643) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 120407194820755) (lf 99135754527527676485861384) (lf 876635) (lf 120407194820755)) (node (lf 102815948431523) (lf 972894631594852500) (lf 3482023) (lf 102815948431523)) (node (lf 105015777091751) (lf 8302034753247350751392) (lf 1736788) (lf 105015777091751)) (node (lf 96114251527134608856825886) (lf 139104127639781) (lf 96114251527134608856825886) (lf 96114251527134608856825886)))) (node (node (node (lf 13691617436) (lf 9371806279240076607646) (lf 8523751535) (lf 13691617436)) (node (lf 12819112095) (lf 1053955576194228418) (lf 3547567) (lf 12819112095)) (node (lf 7449485359) (lf 122610245066955) (lf 100067638165556) (lf 7449485359)) (node (lf 12953526425) (lf 1062977070778040516) (lf 139653010145376) (lf 12953526425))) (node (node (lf 117108257235091) (lf 869299194036617376) (lf 13577312605488510992432) (lf 117108257235091)) (node (lf 12013838499) (lf 14966972615) (lf 3178813) (lf 12013838499)) (node (lf 105564995961004) (lf 139103053766869) (lf 128655075131446) (lf 105564995961004)) (node (lf 35738222026805) (lf 7584161893) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 101715094462613) (lf 125908377182403) (lf 15638143161) (lf 101715094462613)) (node (lf 125356406513826) (lf 14698569875) (lf 3457381) (lf 125356406513826)) (node (lf 1387139475112755220) (lf 140202833862863) (lf 1572928) (lf 1387139475112755220)) (node (lf 139101174472861) (lf 1071986469458690250) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 981871590655615122) (lf 128107668906181) (lf 1711436585126035516) (lf 981871590655615122)) (node (lf 129204361715875) (lf 53332287332377) (lf 3441021) (lf 129204361715875)) (node (lf 828762948696850582) (lf 1013430876934635680) (lf 131955623329876) (lf 828762948696850582)) (node (lf 140200686117051) (lf 139104127639725) (lf 140200686117051) (lf 140200686117051))))) (node (node (node (node (lf 1597587) (lf 140200686117023) (lf 139104127590605) (lf 1597587)) (node (lf 10537361557) (lf 8560262142083443769480) (lf 139104060407996) (lf 10537361557)) (node (lf 1053944579064430763) (lf 119311307448473) (lf 100065759117336) (lf 1053944579064430763)) (node (lf 3825655861) (lf 15772442787) (lf 1917034) (lf 3825655861))) (node (node (lf 13825851550) (lf 11806208974138999439392) (lf 132507192090831) (lf 13825851550)) (node (lf 12819095703) (lf 14832771277) (lf 3424537) (lf 12819095703)) (node (lf 11745452199) (lf 999920078253801626) (lf 128654940913716) (lf 11745452199)) (node (lf 103916399648923) (lf 196819964198982) (lf 131957099724906) (lf 103916399648923))) (node (node (lf 117110136348821) (lf 15235326147) (lf 132507057856721) (lf 117110136348821)) (node (lf 12013887651) (lf 62128917192781) (lf 3547567) (lf 12013887651)) (node (lf 12148170915) (lf 139103322218653) (lf 116560715481146) (lf 12148170915)) (node (lf 106115557187765) (lf 16175145161) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 6789122479188201341064) (lf 1026937276696404162) (lf 1040509) (lf 6789122479188201341064)) (node (lf 11678310562) (lf 1531272257522401300) (lf 3457383) (lf 11678310562)) (node (lf 846777897163571348) (lf 1144037465621381278) (lf 138551351017536) (lf 846777897163571348)) (node (lf 9298023808194401697948) (lf 1941613) (lf 9298023808194401697948) (lf 9298023808194401697948)))) (node (node (node (lf 4899151881) (lf 140200551866543) (lf 8855504637150434525356) (lf 4899151881)) (node (lf 12684894365) (lf 120410282221763) (lf 17114710238) (lf 12684894365)) (node (lf 15906218155) (lf 14564270233) (lf 1245208) (lf 15906218155)) (node (lf 4362543129) (lf 1603340847951945764) (lf 125358956118106) (lf 4362543129))) (node (node (lf 10403111059) (lf 106115691389105) (lf 140203773485231) (lf 10403111059)) (node (lf 53330676293657) (lf 15906611405) (lf 3375413) (lf 53330676293657)) (node (lf 16040452263) (lf 53332555817045) (lf 102266795671606) (lf 16040452263)) (node (lf 105015911211163) (lf 7584161893) (lf 139654083887216) (lf 105015911211163))) (node (node (lf 954862087519273109) (lf 8338874188302428700867) (lf 1085498367919390896) (lf 954862087519273109)) (node (lf 6778429477) (lf 123709085556937) (lf 3473749) (lf 6778429477)) (node (lf 12282388627) (lf 9298167940976811278492) (lf 125356808634426) (lf 12282388627)) (node (lf 103916399665325) (lf 131407546245323) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 102814874558611) (lf 113812943986883) (lf 1040491) (lf 102814874558611)) (node (lf 10920940896786848186376) (lf 121510330671253) (lf 3408241) (lf 10920940896786848186376)) (node (lf 1396149973103861798) (lf 123710025212065) (lf 128656283091016) (lf 1396149973103861798)) (node (lf 69823350956091) (lf 68727060930661) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1417373) (lf 7084410014100092207262) (lf 1957999) (lf 1417373)) (node (lf 14832607389) (lf 129207314800843) (lf 3219847) (lf 14832607389)) (node (lf 15906218149) (lf 122610379350171) (lf 131951596797976) (lf 15906218149)) (node (lf 12416639129) (lf 130307766132933) (lf 128657893703776) (lf 12416639129))) (node (node (lf 14161240211) (lf 869299194305118384) (lf 1144046262788145326) (lf 14161240211)) (node (lf 1008911880453079196) (lf 16040730831) (lf 3359031) (lf 1008911880453079196)) (node (lf 106114751783085) (lf 139103322218715) (lf 119858981978166) (lf 106114751783085)) (node (lf 846779546229620890) (lf 925801) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 100066162573463) (lf 117111478853827) (lf 1859763) (lf 100066162573463)) (node (lf 125906229502117) (lf 14295916739) (lf 3375461) (lf 125906229502117)) (node (lf 1482805) (lf 123710025195727) (lf 139650460008506) (lf 1482805)) (node (lf 139100906021021) (lf 131407411962059) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 120409073901723) (lf 128106595147973) (lf 876603) (lf 120409073901723)) (node (lf 129204227498147) (lf 990909030104334484) (lf 3449251) (lf 129204227498147)) (node (lf 105015777091735) (lf 1013431976714764448) (lf 119860995244116) (lf 105015777091735)) (node (lf 106115691405495) (lf 130307900350669) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 148439304618014) (lf 35738356260913) (lf 7584211023) (lf 148439304618014)) (node (lf 14966595743) (lf 13758980293) (lf 3195149) (lf 14966595743)) (node (lf 7449468967) (lf 122610245066907) (lf 102266661453876) (lf 7449468967)) (node (lf 864792845495992472) (lf 1062977070778040484) (lf 128658162139236) (lf 864792845495992472))) (node (node (lf 117108525670547) (lf 869298094524989600) (lf 13577312605488242360368) (lf 117108525670547)) (node (lf 15235063971) (lf 16040714439) (lf 3277119) (lf 15235063971)) (node (lf 131953275027628) (lf 121510733455517) (lf 131953610063926) (lf 131953275027628)) (node (lf 35738222026797) (lf 7047258185) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 119307280507029) (lf 117111747322053) (lf 1900760) (lf 119307280507029)) (node (lf 125356406571173) (lf 981901281160872082) (lf 3539301) (lf 125356406571173)) (node (lf 101716973740197) (lf 140202833862815) (lf 123158187999296) (lf 101716973740197)) (node (lf 139100905971885) (lf 1071986469458690218) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 981886983818403986) (lf 128106595131529) (lf 139104127525053) (lf 981886983818403986)) (node (lf 129205167055019) (lf 48933972287513) (lf 3473789) (lf 129205167055019)) (node (lf 855785096552431766) (lf 15772459235) (lf 139652204838996) (lf 855785096552431766)) (node (lf 106115691372719) (lf 139104396091621) (lf 106115691372719) (lf 106115691372719))))) (node (node (node (node (lf 1597603) (lf 105015911309487) (lf 139104127590573) (lf 1597603)) (node (lf 12684861595) (lf 8560262142083443753096) (lf 139104060407996) (lf 12684861595)) (node (lf 4094042157) (lf 14564368537) (lf 102264782405656) (lf 4094042157)) (node (lf 4362543159) (lf 1053967672365564066) (lf 1966192) (lf 4362543159))) (node (node (lf 10134659219) (lf 106115691421881) (lf 140203907735759) (lf 10134659219)) (node (lf 14966579351) (lf 15906513101) (lf 3375401) (lf 14966579351)) (node (lf 12819226795) (lf 990912328639266970) (lf 131953475846196) (lf 12819226795)) (node (lf 103916399583387) (lf 196819964198950) (lf 138554169589866) (lf 103916399583387))) (node (node (lf 810733705035423890) (lf 14161600707) (lf 132507057856689) (lf 810733705035423890)) (node (lf 15235113123) (lf 62128917192777) (lf 3424585) (lf 15235113123)) (node (lf 12148170899) (lf 139103053717709) (lf 1523770) (lf 12148170899)) (node (lf 106115557187757) (lf 131957033566408) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 7969714099905612644488) (lf 1026937276964839618) (lf 1024107) (lf 7969714099905612644488)) (node (lf 12215238823) (lf 121510599237829) (lf 3539303) (lf 12215238823)) (node (lf 828761849185206420) (lf 12986944728738600517712) (lf 139650862661696) (lf 828761849185206420)) (node (lf 9298023808193998979228) (lf 62129722712165) (lf 9298023808193998979228) (lf 9298023808193998979228)))) (node (node (node (lf 1245321) (lf 140200551866527) (lf 9298240007368015970476) (lf 1245321)) (node (lf 14832378013) (lf 129207314784459) (lf 17114710206) (lf 14832378013)) (node (lf 12685025453) (lf 1008925627771322520) (lf 119856968712216) (lf 12685025453)) (node (lf 101717107974297) (lf 1603338648727093284) (lf 128657491050586) (lf 101717107974297))) (node (node (lf 12013723795) (lf 106115691389089) (lf 1144046262788374734) (lf 12013723795)) (node (lf 106113677893785) (lf 7449731143) (lf 3391797) (lf 106113677893785)) (node (lf 16040583343) (lf 68725987057749) (lf 105565330604086) (lf 16040583343)) (node (lf 855787295844221098) (lf 7047258185) (lf 139654889193596) (lf 855787295844221098))) (node (node (lf 1237015) (lf 1613893) (lf 1085498367650955440) (lf 1237015)) (node (lf 99517413499043) (lf 1008921229322191048) (lf 3408225) (lf 99517413499043)) (node (lf 12550824099) (lf 9298167940976408625308) (lf 128655343566906) (lf 12550824099)) (node (lf 103916399665309) (lf 131407546245291) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 120409073885339) (lf 13826064583) (lf 1040475) (lf 120409073885339)) (node (lf 102816082665643) (lf 990910679573217476) (lf 3441009) (lf 102816082665643)) (node (lf 1396146674501730326) (lf 123709890961617) (lf 131954818023496) (lf 1396146674501730326)) (node (lf 35738356211743) (lf 62129722662989) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 1679517) (lf 9371810785588751483038) (lf 7584211051) (lf 1679517)) (node (lf 4228112407) (lf 129207314768067) (lf 3449251) (lf 4228112407)) (node (lf 15906349229) (lf 121510733439131) (lf 138548666662936) (lf 15906349229)) (node (lf 12953526453) (lf 128108474179749) (lf 131956428636256) (lf 12953526453))) (node (node (lf 7748434236364146507923) (lf 869299194305118368) (lf 1974385) (lf 7748434236364146507923)) (node (lf 11208532131) (lf 14966972619) (lf 3473719) (lf 11208532131)) (node (lf 132504104607919) (lf 123709890977949) (lf 123157516910646) (lf 132504104607919)) (node (lf 855786745484361882) (lf 860233) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 100066162565266) (lf 117111747289283) (lf 1728691) (lf 100066162565266)) (node (lf 98967590576290) (lf 14295916691) (lf 3391845) (lf 98967590576290)) (node (lf 1387141674337476644) (lf 140202833862875) (lf 109964048269376) (lf 1387141674337476644)) (node (lf 139101174472885) (lf 131407411962027) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 120409073868947) (lf 119311039013061) (lf 745531) (lf 120409073868947)) (node (lf 129205167038635) (lf 1777753) (lf 3187075) (lf 129205167038635)) (node (lf 855785096552530086) (lf 1013431976714698912) (lf 123159530176596) (lf 855785096552530086)) (node (lf 106115691405487) (lf 130307900350637) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 1433759) (lf 11806208975238779568176) (lf 7584210991) (lf 1433759)) (node (lf 10671579287) (lf 14832738507) (lf 3162383) (lf 10671579287)) (node (lf 11879702699) (lf 122610245001371) (lf 105565196386356) (lf 11879702699)) (node (lf 1531963) (lf 1044961022799544484) (lf 131956697071716) (lf 1531963))) (node (node (lf 117110136283283) (lf 13356277955) (lf 13577312604388730732592) (lf 117110136283283)) (node (lf 11476983971) (lf 16040845519) (lf 3375425) (lf 11476983971)) (node (lf 131954281685166) (lf 139103053766861) (lf 138550679928886) (lf 131954281685166)) (node (lf 68723839311931) (lf 16175145189) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 119307817394327) (lf 125908377215173) (lf 1900728) (lf 119307817394327)) (node (lf 385063) (lf 1744981) (lf 3359079) (lf 385063)) (node (lf 101716973740181) (lf 140202699612367) (lf 125357211287616) (lf 101716973740181)) (node (lf 139100905971869) (lf 1071986469458493610) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 4093911069) (lf 7969930299079227113608) (lf 16980476124) (lf 4093911069)) (node (lf 129205167022243) (lf 53332287234073) (lf 3383707) (lf 129205167022243)) (node (lf 855784546461073558) (lf 15369789635) (lf 1785946) (lf 855784546461073558)) (node (lf 106115691372703) (lf 132507057823917) (lf 106115691372703) (lf 106115691372703))))) (node (node (node (node (lf 13020446866) (lf 105015911309471) (lf 9298240007368016167116) (lf 13020446866)) (node (lf 14832345243) (lf 113813212455107) (lf 1720444884026638398) (lf 14832345243)) (node (lf 11611234469) (lf 15101272265) (lf 109961363914776) (lf 11611234469)) (node (lf 4362543157) (lf 59930162274341) (lf 2064508) (lf 4362543157))) (node (node (lf 10403094675) (lf 106115691421873) (lf 140203907735727) (lf 10403094675)) (node (lf 14966841503) (lf 14832738501) (lf 3424553) (lf 14966841503)) (node (lf 16040452267) (lf 999919527894007962) (lf 138550545711156) (lf 16040452267)) (node (lf 105015911276715) (lf 196819561267238) (lf 139653681234026) (lf 105015911276715))) (node (node (lf 954848893111279762) (lf 15235342531) (lf 1085498367919587536) (lf 954848893111279762)) (node (lf 8338730055520019054755) (lf 114912858317001) (lf 3391829) (lf 8338730055520019054755)) (node (lf 12550856883) (lf 139103053717661) (lf 119859250413626) (lf 12550856883)) (node (lf 106115557187741) (lf 1925227) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7969822190145161576584) (lf 1026937276964864197) (lf 1024091) (lf 7969822190145161576584)) (node (lf 10920940896786848202788) (lf 121510599237781) (lf 3285391) (lf 10920940896786848202788)) (node (lf 846776247694688404) (lf 12986944728738600517664) (lf 1638472) (lf 846776247694688404)) (node (lf 1564735) (lf 68727060930667) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1638537) (lf 140200551833775) (lf 9298226494919463764140) (lf 1638537)) (node (lf 12684861589) (lf 120410416439491) (lf 17114579134) (lf 12684861589)) (node (lf 15906250925) (lf 122610379350227) (lf 125354526933016) (lf 15906250925)) (node (lf 12416639157) (lf 128108474425541) (lf 138553095848026) (lf 12416639157))) (node (node (lf 14161207443) (lf 106115691323553) (lf 1144046262788374702) (lf 14161207443)) (node (lf 864779649745649816) (lf 14027448519) (lf 3473717) (lf 864779649745649816)) (node (lf 8781505959783715651750) (lf 123709890978005) (lf 109963377180726) (lf 8781505959783715651750)) (node (lf 855787295844221082) (lf 860261) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 100615985504407) (lf 55531042054213) (lf 1085497268139327664) (lf 100615985504407)) (node (lf 125905692565667) (lf 1080987069898670284) (lf 3440993) (lf 125905692565667)) (node (lf 12550824083) (lf 1826911) (lf 131953878499386) (lf 12550824083)) (node (lf 139100906021045) (lf 130307900334251) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 102815008776339) (lf 13826056386) (lf 1040443) (lf 102815008776339)) (node (lf 129204361732267) (lf 990910679573217428) (lf 3457393) (lf 129204361732267)) (node (lf 105015777091763) (lf 1013431976714764496) (lf 139651399532616) (lf 105015777091763)) (node (lf 69823350956087) (lf 139104396091627) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 1679533) (lf 9371810785588483047582) (lf 69826572574827) (lf 1679533)) (node (lf 10805829787) (lf 981897982156300482) (lf 3482023) (lf 10805829787)) (node (lf 8707709976289488486564) (lf 121510733373595) (lf 139648178307096) (lf 8707709976289488486564)) (node (lf 12416622745) (lf 130307497435301) (lf 138553498501216) (lf 12416622745))) (node (node (lf 46732801155093) (lf 869299194305052832) (lf 13577312605488510992464) (lf 46732801155093)) (node (lf 11476967587) (lf 16040714443) (lf 3522871) (lf 11476967587)) (node (lf 132504104607917) (lf 121510733455565) (lf 125356540198966) (lf 132504104607917)) (node (lf 1548349) (lf 62129454227529) (lf 1548349) (lf 1548349))) (node (node (lf 84628054252200188107210772) (lf 125907840311491) (lf 15168323762) (lf 84628054252200188107210772)) (node (lf 125355869642914) (lf 14698569923) (lf 3424613) (lf 125355869642914)) (node (lf 1387141674337476628) (lf 123710025195679) (lf 116561118134336) (lf 1387141674337476628)) (node (lf 139101174472877) (lf 129207851638955) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 837756402579759250) (lf 128107132035269) (lf 2072701) (lf 837756402579759250)) (node (lf 102816082649251) (lf 53332287332425) (lf 3416479) (lf 102816082649251)) (node (lf 855785096552530070) (lf 1013431976446263456) (lf 128657088397396) (lf 855785096552530070)) (node (lf 106115691405471) (lf 139104127639757) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 1695903) (lf 11806208975238779568160) (lf 8523735147) (lf 1695903)) (node (lf 12819095707) (lf 15906480331) (lf 3211535) (lf 12819095707)) (node (lf 12819243183) (lf 999920078253867210) (lf 1474612) (lf 12819243183)) (node (lf 105016045559987) (lf 1062975421309026468) (lf 138553766936676) (lf 105016045559987))) (node (node (lf 99516339658901) (lf 13624713411) (lf 132507192107241) (lf 99516339658901)) (node (lf 12013854883) (lf 8781650092566125297862) (lf 3408193) (lf 12013854883)) (node (lf 12282405043) (lf 139103053766813) (lf 139650191573046) (lf 12282405043)) (node (lf 68723839311925) (lf 132506789388489) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 101715094446217) (lf 954875284611965122) (lf 1769656) (lf 101715094446217)) (node (lf 450599) (lf 1531274456747122756) (lf 3408231) (lf 450599)) (node (lf 103916265447573) (lf 140202699612319) (lf 128655746220096) (lf 103916265447573)) (node (lf 7084401006900703232156) (lf 1062978719843958954) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 4093878293) (lf 8560226109437932765320) (lf 16980476092) (lf 4093878293)) (node (lf 837765199746654370) (lf 15101272277) (lf 3441023) (lf 837765199746654370)) (node (lf 1515577) (lf 15369789603) (lf 1835104) (lf 1515577)) (node (lf 140200686117047) (lf 139104396091597) (lf 140200686117047) (lf 140200686117047))))))
set_option maxRecDepth 524288 in
private def p1808310 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b0610f85b50c391afe0dc815682370c2c30f41198232046c07346bd8b0a105c2c1461f8782116a10fc33f0c3d055e01b821f095a055a35dc37b07ea0e7a138c00b04e11ade0ec84d90bc20aa419286b705e519a6240847d0cd20c82335c5b508fd13d619c848108fa0454168866b09ea0fc42018019010a023c19282f30d730ad427944f58672120423e811505a219ac27a808f0032178419286b7804e1a8227ac11505a20ce417782f306020aa41308019047e13d231bc2f90c6d0e6623f8481068e16d206ac39d0732044c06a42238262088a315c3f10c5610dc23e462b880a0dec23f811102120e7c1ed83df04b20adc31546b581260d22359c2d304b2092a358c3050d5f064c22f4689860a1a22356c30b08bd1aae23a857c83d304c40f446a78d4e1512354c19308b91a9e23784750b211a960a480e28d13066422f440983721a221a8c46f08da151a161c5890afe0d442be40ef81de0f72160c0fd081107b616182c103d91a8e093812b018d19fe01082b507c219fc07f4053814a014a15cc2b904dd1a7e34f85a707d21682350c0a100ed1a7e1c485a087cf0f9c2d183e90b391a7615e8433003a0d8a34dc3830286115a34cc46908c6154a34bc2d30702115a34ac0a500a11a4e0b181690286035a281c18b030a140a1f3c3e707d6166a348c2f101220bb2347c14505aa115a346c3370d19095611f825507b219fc208467d816e19f2346c311067619fc00c468b82ca058c08880d68d13061c06581548d0f05240a580068d0b0dec16882590d070a5412546818782118233fc3d902160f82111c0ab0316088a33ec10701a907a60f4818501be05ac32bc4bd043919061d786568bd30e0c2f441f1883207c2319c3bb0c810eb61d68632806700c401944bb875e12ea0e1c195038513ce14d84f2843f02ac0c4821e8cf7005c0f2467985260c7a24ec49d04750ac615e82b1089919de22482b3089d19d62e6831e8ce70a4c15f467187a20c92337c0810469181e04381ae893b11fc30384808037127400d464982160402037c06f000d12860e4847e817f02fc05e81ac8837041c0d641f18836107400d84a103e1170607e81ac89d3025c04080b089bb13a426e4409836a06b404285c0880f101c00b8408806700cc324466d877210e2205c0150026102a335c2d1067212043178669863e045404285e10031199e10385ea8ccb049c0804437868e0d1400c434186820d0c00c43b1858a10541d883e7086d198e0b281610cc3023c023465f8a9a06f42af465d854a0b3232dc18503d205aa31fc4270416123217bc2f70c7d0e861de83a08cb30a8c22546578196195c25d424986420c8c124829889eb0214192449d89ea127232bc4af02a913ce11f829889af023c30644c989e61322262c4f309ad128e27984a287af0f5c19344c389e6131225bc4c3096d19561eb81b48ca700c403b44f182a2115a21dc43b09df13c4277465187ca0e2a16dc001000a0b6a27ec459047113a627e84e88c9f10cc1ec464d828206ba325c1e7091919261c284568977032c1c544b3897612ca323c0ab06cd191601b81588c87037c1d2436585ee0b141b244e189e61382320c0cb02aa12bc2f843858002000c1c24439826210e231fc24f05bd18f605d84568c770b6403b463986661202260c38508ad126624c84c0892b125426b4493858a10f20f6c493003502a605481ed044118de01b82e08c6b093c1c44633849e0e2426582de8c6312bc1c541e3847e0a6c13241e183c6004c0f0462f85a20c82316c48108fe0d1c30644d983b21362315c5e1052d18a6245848f040617aa207c2ab00320d0c2074627854e097a312c3070afd15b61538264876b0ed41d9856c8c43187420184050c41188e30e840107fe18862e580190c3f0764240461d88fa11fc0eb85cb867e172a30dc1ff091d181e04682ab0c0d186608880188c2f065c22f4615832e1172273c421091512ee27e84d28943128427384ba8c270dec22b44f785d6059a0e1c14103860582266c075064d131e26384f70999184603a81b48c1f075424044a9893212a2253c4f3094d18361ff86068c0707cc301460b828e08240d744bf8252008a25cc18f08bd12b625684be838312e40e04609832a117a256c4f70959135627b84d48c0f100400c46058786116a25ec4b309fa12f2301c14702ed180609f818f02ed17fe14983268bfb101400c44ab8b6e12aa258c499096113660eb801885c70b8c265c4d909e2132a257c497095d17ee1f8847e8bf30c0422d45f7832a11722fac4fd09b917ce15380188be3093c1c645ef81260d2c14e82ab07bd17b6184845e8bc30a742f043fd873a0e6c15483fd003117ae15d85e68bd303f41f045e7825a008a2f2c181075604c406f80cb074a039c2f1c4dd09fa12922f0c29f08f9177e22a81a306411776106820b0045176e1bf84568bb3109424545d7896a138e27884e28bab024c0d745d380ea0c8224bc49709b1174606f816a8b9f0d7401145cd85b20b5c00345cb867a00622e4c1d30b69171e0e981d1003117160a685c3829e001a2e0c3db07c2045414f80188b7f0a3400c449f8856126e21480228927127c008c0110926126a2dec415074916ee1c0829507bd16e61c08383000d16de27e84b28b6b0fe41fb80188b67127c00d4495892a13e22d8c243047e0f622d7c0830031) (q (ReplayFast.packedGroup 6 0xbe62bf857105f2142a26dc49909b51d162328582871b1c74144838c8e3b0c8c0d084828dd314bc29d8539076214d2139c31f05a2099413182a104e60afa36ec4a906dd1a4613a82a104bd19460e5876a8147028c04e81b48c6f0b5c3a241fb83f608e20edc1db080211fa30ac2d1016613cc19245e786720b44362847d07e217f4042808f01660c9427982f2828b051400345bf8ca20f9437645b3865618da2c8c42709191456058823889df084401144b185e21a44022405b85e6016c17644ad83e606ba254c2bd014e179a09dc20909210476155811d046e08cc04681990032042c0d881ad09d2025c0a7833300f10476155810f0032021c39481af023a053409d83ef020103fe1ee83d9018a03fa0b1c63f091a1094011403f88f6058c01f860c887b0c8418f806d0b7d107616c8006843b185430b830b0789055610e84ad02a90fb60c9800c87d30de4374836e877311cc2388546875b04c436e43a7890211f41ff86f4838f174429840f981f2008a0e2c1c7038a00621c6c5c709050ab60e8843684e307cc0ba421b80f2006404f81d103db03c40d641c1891a123c09381bb857a008a0b6c03904e105ae0d981ad013e1c720b4c1ad035e03d40acc06d0031041619d83370031037637a847f0226059a054c3e907590256246842d02f901fe08a811302d101f604387568037060c06f83af01960e3426984db0bea16dc25484b1074a0e9c0b5816d01ba039c0aa8159055a0254082821b00fe006c0e0401182621b7428a8197077208740db80df002215440a081610192039c25285b702d50046054821d00fa05ac0dd84b509de138c1d383a5055a10740f685b3087a0fb4008458f8b1e16b423385908b1f118c236858e8ee707743bb83f108f616d41fc808701221dcc0a081b301fa1c6a3b9c7730a891dde3b9847f039e15123bac3df07b2049c07f477187b21dc41ee477383ba1dbc35547718706049407f476f867a0cfc37a866a83bb077423e476d800601423abc09d0ead1dae03681b28ed3084410780228ecf0804011476586be008a3b1c3530045107e20f874a8ec30a7414c475f8196152a28ec51d0a3606f4395475d8146084a3adc327063e021c03b475980260d323abc02b00ed1d561d783a286cf078c193831f010e0a9c1a640ab85f202ac1b3863680af00dc0c480568ea7023c0f24751836a02f4071474f814a10b23a1c20f0e291c66214848a8e2b10ac246442f825a10c2216c12b004507c61f581f084af0e0412b4287885a00842174257850e095a12ac24304a91b9e0c387148cff0af433f41cd87060732359c1470dcd0e461be86b280d30e44034466380561c62261c1c90901129e0f780df0e5d124e0a684568777051c1048174870f04fc3318743000205e21b4c0b701ad0c0e0e7848284e30c0c177418b83f21232075c6890c120112005c3bb0016062c0558131058a0da426784d1094e130c27780eb04e20e1c249474d81b6031a372c13f0dc91d2e0c283af0dfb037c1d284e5096e1bf23a4c3ef08f9095612c825488c3064c23046a582ee1a940bd474785ae115a2e9c2d90ba51d1614a831e8e8705940128662848f091c137474180ea06ca31ac24304c90ede1db86348e7f01d4192472784860982034c2430e4d019e0348067004a015212bc3f304ae0f6415d824a8c630eec065863108111c360e7814103591b662d886d882f305e43868176839b03f41ef41cb8396073400c473d832e003231ac3e50c691cee1bf839e8e730aac049801886871cdc1a183410c1a074423f4737890211f40e9860c83bb16d40ee84808e6b080c247473386fa0dfc00340b385a202cc3174731805e1a52397c18102d50abe22a817502f2028c0284285850a0abc140472d811e0112395c5190a4a14740f4851a8e53024c04381b083e3060c0f8472785520982392c30300891c8e04280768e43022411b471f811a02c238ec08700f11c6e06b8166823306fc23c40dd81ba04641d2471787861c5a171c03705c51c6604e805085c7093c17185f08e2f0c1c22d471583721902384c0e302561c2202bc0ab00ad1c4e18f82bd07b11c46214870f86ba1242386c12901c51c2e07d81b48e13048c1ed4707825a085a382c0fb041606d2381c19b08bd17c606583bb0be11c0616882f286e708b41b94221824204ea03ec22100fa087237fc355091d1bf60f7816a8df70d642ec4367898e0d9a37cc1f9091d02ce15a83248137026c05946f787ea0fcc00c42af848a0abc13746f583b6077400c45f388fe11f40ed81dd0be5186623f847d0736024c30c46f389ea0ce4240847d03a2074c15480188de306bc08481b483e30eac25d864101be134c0df85f50b6e0e940b6816b012a07c2377c1bd03d1192632681b3024a1922376c66d0dd7135427546e9813602ba373c20903591b960c78174847b09cc11e82608ca30ee406586508dc711ac2c1461f860e187a370c2ff08bd17f620185fc8dbf075c1a046dd831602ac11046db847e1b6614d82608daf0b4419c82ee8dab0c2c34046d387360e7c1e0825e8d7f062435f42d585aa001a350c6a106491b2e365831e8cfb0e7c33e83de82970b640a584568da30524367c38308ad1b3614a80068d97028419246c98106009c02246c78322117a35bc33908fa120416886b70cd11b16240847f080a172a361c46f0b11) (ReplayFast.packedGroup 6 0x3bc05384f106721de405385ce89e30a9c2b68635000a19e213dc0110cea0ce43bc8011042a13c433a825305d609dc13d8279054e08f43ba820304021a823bac2d10eea122c09682130eba117c04c809f00ca066c193869b07a61e46347800680ab06e402a477f806a001a3bac211041e1a8624d8673004519d60f1856d00060b5c11644f1854e099c16886db04c2000c11642158022085419c85da89b7094c1e240558aa214f42b181e90b5100b622b80550d1e00b42544055800e01540a184a980ca066a144c23f045b00ec1934229803e027c2798326842b004415381e30ada18d4133800305ae09e401d85db06660c9c053822906c6008410a422985ae0014001835d0ed211fc37a84f083c30ddc116845e8077021c04f80768023004433a81e100760e3c3c1822904b2136c36c8791000d08a601d83c10eea078433a878d095105b60e5816680771a8426d81e10eea00ec3c8867500221dfc36d84a880771dd435084db05a2078433a8011004204b40fa820b04520a2436d827904ee05b4177803b07d20d8a0e1c1c30b551dd60f0867500221d3631b86d98ba6001a350c6a103c112a625482888cff0f0c219428987b20f7422881ab064908a609685b1000d078611484db0cea07841c787830022096433c87830512001a114c67503c20e3c3c180110452029c33cc67f004508a633a81e1071e004431b83c104510a2616c86790045097e04f800705b20c82114c78d0e9a097a0f0c1e1002219d43ca84db05a208a43ba8003004602cc15e808305121b623bac0110cea1e5426d82d10eea1dfe12980068eeb1b6c1928077002a004c39387748db31b643bf826084530b4418f83210db6020c14441e1802219d43ca84db05a200840968125023e03bc2d886d9051a001c13c827702da0bbc041803d007618bc00c81e106c6036408b822907d1078601e811f024a080423e80d903c11e560f1827301de008c2e6831f0cfe0af431a877f802e1dc23a6c0170ee903be09680ef0ee119d600886750efe1d3412c87810c291d3600886750efe0e3c1e0878d0e7e001c16b874c8f27174c3c7831e8f23008c15a873f85b21cfa3c6c29b047e097a0f0c03d0076078408b80188d3f008410946758cea1e34008861500ea06a4168869e8f1f08fc003478d88fa17d22ccc5ad0b3216aa3c5c13f02c91d7e3af851a8f1300f4003478789e60c7a3c2c5cd064a1e0603a80068e9b0c9438ec1a908ad19d633a86a183c600442e6832500ea06a434fc0070486115a33ac0110d3e11f40f182730ef2078c011837986ba19d2114c22906f11a7e0f180110b9a0c942fa801d00661c8c241463d8c7a11bc235854c8c7b154c23985a68107009c04145f58b0e12fe2348544877f118c2c34219803a00841b1412984ee0a841334011802204a426d8023097e0864008812909b6008c10586150342120c3bb4219802204a426d8023024a04b41df837f072a0f6c27986150432021424185da89b7029c04f862e87cf0f9c31e859e877f0efc25fc3830f050efe00e812905a20014000861500ee020c00a828904c104a6008800509b612fc1bf83950bba03dc0118073014e0c8c279828d01fa097c1ed83bf086503de0a6812901ee031a269c20d004512fe26d814d00220014126826503c6098c00b81cd09a6029c01184bf01ee082c3bb83030bea1d3231ec5a507ca16a22fac4510906068419244d3839a0ea438e832300e6008c1058205078618f426945bd88d6166a269c5ad0b4e16ac29f869f01be134c2fa85bc89b7001400084db08a20e3c13281e3002a1a8418f44db8022136c1e087808f0704b409283da8f0300440f18273004604b41ec877e8d331a6431e85ac8eff11f42edc7450aa211cc2d244db800a098c12f837f072a005414d8219843209ce053809f064508660008023097e01dc092832508aa031a008c01104e6086413c801f05a2000405982ef0107020c03b42198022136c13982190bb5040e009810284330b4400f802104320dfc0a484568bb7007c0088273000a0004130801500ee02ca26dc27305a20d7426d428984f20bba139c00504e60dfc1ca85db05121b4a3bec54f0ac214942ca86bf0a25176e00885db0ef71b0c2a247798d32161a2edc273072a0dfc008801f000a00040338077002a1b4a139c0110042007c002800104ca078c131801504f201dc033821584321b1c10a406786ba0c8a008c14d04e60b442ed8273016606842418011000a0f0c130829b039a019c3bbc5890c7b118c23585a484e7004400283c3077a098a033c35d084a09ca008c14d00220b442ed814d00220b4405981a100da06ac00083c504f209ec12d82ef00ce00622ccc5990ade169c34f86eb0761019e31e80668ed7167c29e801b0a4d08be2c2858708c6070e2d0852903e214fa033c021003e045c09e822b045e07cc0e180670089004600280110782097c14d81cd08fa1b763a285868b2f039406340118022078c0e6859708fa161a2cbc46308ca169a008c14d00420014104835d00220dfc1e0839508ae039416880c704be06ac14d832280230d7400882d109b70c7c1c6c2b709150046002835d071a07e4104814d0042079c12683a904ca078c13180170542073418f832304e609e422881ab0dba039422f80c702fe036c3a285a90ac614f42d2859f0b2e0f941c484db0021))) (q (ReplayFast.packedGroup 6 0x1b721c6c043062600441c643d980860c442d883dd01ea1c82016c25b00860c440168243037614ac3bb425b83e2010c188838f04b61a741ec87768837010c189801104b204141c6c72104c7068c2e186f084b70e3c0f8804306220d4c110c5af0eed07c6008871d00860ef415383c304ce0ce43bb8043077a0a9c1e18267020a19e42dd80f50ef5068e0a680f10369010e021800305ae08fc12181f109060c94365845703461c8a10ac237044212320f8c043047e090c06286dc82b31b8c2c440eb811e03aa07cc1cb0359031616b86cb042a13ca021c25b0e42004407c80c5008605640e8838d0eed010e23e804280b3107c20d40438e42031412d80f90d720c940d1806d0d961cfc0ce80430022093427584fb06ba008c31f876308ae030402c826504c6005c13c81e50d8e1d143b54059849a0f1413c82ef0e5a01643b584650a46166c29c81f10b4513ee07c877683db14742cb40c581f2096c3908011018a1e4c0ac814d03d913ae35c8784818b1ae43c2814d035a031422b40f984b61c8427d84eb0ba60c7c190843d0bbe01cc0888293000e0e0c07c44eb80221c84275878500221c84275825b092e170c22b44fb8e42004414d86d900221c8414d8785063a170c0d744eb839a0c740b2449788a60c7432a429b829a17020b2c14d02c9056618f8321053605620f7c53903de157a174c0f1018d096e39082d105b20ba40f186a108fa096a20dc5a10a52006c29f425b8eee0b4417482630786099400b80430022036c16c845508a2096c00342e985a20b6439083c10f1a1a8423e8011083a1ddc1de839508aa114412dc48f091a0d74351843082cb03f40da40438e4200440a0849700860a9c17581050396106c0b64043892e0b44390814109d6010c13c82e908b21b6c0b284570e7e02ec00340438e42125c16884eb00220bbc02186db04b5107e20f85bc84b70b44177803d0e05010e01e80430282096c0e5801903da001a275c1410ec5125e2a5856d0782189a1c4c3e709820e2424b84d509f613ac3ca85a90b4a158c20a866c8f2b119423c857f065a15da260c4c10b3d107e2ac8583083e14c23c5c07306ae0c8a2a5c7210022152c39f870386061b74350c1cd000d16be1ec852b0865152e0a0829b03c6072c1ca81ad0c9a05b403a85af01e21e3a20bc6c30d421c0c2a5851b0a82105c2df4599877e16623bac59f0b52158c29e84190e951d9e2af81e90a71193e29582150c9d1d8e1c784568ce719cc02847218bea13d423e847f054e15b42e58111071e1b4a24ac49507111c76246835f06ba109c011468b827e063c3c5845701761a2a389c42b004511a6234858680ab01542b1470f82ce05840cb80468ca7115419286cb0ca5196e06f865a80b305d402c817c8e0711bc2a746a188de1532343c02b000d19ce052809d064510b61ab8323012e0dd210ac2930e2503e607c83db085a08522abc42d02f514260118673000d088e28482230aad19be042866e8ce71154070817c811f023c39044f38a56008a130c4f304c21c3a012c025000d14ae1ec812707bd133600e843280e301c4003438d89220c7c130c2b709e506ee1ab876281e70e0c07983de822f0c7c08b8324827b05d400380e10045045e050808281df1b6c13082a7063d036619c856c819b04d4225402d865e15b2008c011005a033416b823f048606ec11480d9072a1474077813d022e085c2508776822f045c0e8877681b300b406681bb05ae08a4121823f00220b5c077813d0eee147425081d1042e045c06c8456827b172c3bb40ef85ae19cc29540cd805a00441538679019a04f41c783950da60b4408280ef04f504f60668011054e19e4016819d049a08f4132826105a20ce4082827701ea04f413d845307060e3414983170366072c266867f840e081401144cd8ed6118c0e1438d87ba04b433f82bd099a001a09ec20b041a0e3401140cd80220a9c01680cd071e0e5436982d10b8a115a077c20b03f204f40778456819b00441538679005a0674194824d0752099416882eb067204141f380cd0eee08240fc876b0d0e19d423281190abd1a1e27c84c507121306232859a819b05040b680cd098103660a080d88cf30ef41e18260822f049408f81168377090c11f82d707be1e0c2d881ab064e029c0dd46738416173a295c71d064d14760a38456897b03d41ef4229814e08a206cc14d01b10eb622983830efd0e361ae84290ce505b60a0816c84f71e0c07a825d87b60f7c1498432833f074436240ef834e067c08b402d805a1dea032c31107b20af4219402d805a03bc1c78783072a0044153827b045a0f04369800f05a20cec17582e508ae1a1c0a2806504060972032c2130eba02640328702861f1524295854f0a8214140c185d1097a0eb2144c51d0a4d09ee188848907b1097632985ff004508b616b822c828b115c34d8144845b000c14a822c805b00b43bd416f8d86154a04dc335003100b6077802d000a000c1448011061e0e3c1ae84570ed205442f986dc805b1dec008827b05ca0bac19d80ef04ba0cbc14480a7061e0e3c1ae845f001e1d9c22b816f014e026c016428980220e3400182d7051119d6232852289e302440498166871b1dec008827b067603bc168838f0452115c3298327071a13ca13dc0ef072a0e3c00882a70da50856063800681df0854008827b0622) (q (ReplayFast.packedGroup 6 0x2662c0851f0ab216fc2c140338066152a03fc77d0af101de02483c50ef617d4247848b0c3a18a410f86c1040610bc15b82b300fe172c23d810f013211640cc800d04fa15b416b80768133117c11d830b0161012629a85f50ef6122c247812d0786139c31185d9001e0c5c19e833f0ed2084c3ae8099013e152c024806308b212a2031c45f00c60c322a5c00305b20f6419345358bea1dec27980d70916123c21782b700fe10b410e804709b6144e0c7838680ff123c23e840b00fd10b619e85cb0dea044c23f43b78d8a0c7c37a42878c720ccc10f84d90bc20a94216828683d707ac35f427386161aba0b0c3b70acd01fe1398286808f13cc30e8195043e075430785cb043a044c03f804702c113ee2d383e50cda1bac1c544f383b6172c1d341c782620552023c029008d067e0cf85d7038d13ae32b872e80ab01542a844e989561022272c5a9083216b2266c01f09991376155841089b7123c245838d085d134635e84150b4d12f6247848b0e8610a427744b7882e161a256c2d1065e0bfc17644958a6a1bbc2ad4485860e12e2221c4dd0c8510ee270819e883f156428f81870c65106e18486ae855f0b6416b8387055e02d40034395872a139c3bd4025831e1a6c09f868b08ae05e41c08024882f118c2c443958ef60ea424782210916104c21380230422080c2a28587033e139425b84650729100e16883390cd10c7e201833d08f901f618f807d064d0f6615b829887af158432d853a872b157c32d853887270ccc2458167072a0b6431c848f0e460e4c2174395866619a21c9c2b70645015e2ca85790ac2149402b8512871f10542c2438d803e1a7a03bc01f00060a3c03b83268577197c3b3422f85760adc1174167803e007421840f3822a059a038c32701e601c21c4c12d09dd0da600a82ab050d0d9e1068007026f0b6409b40838c5e1c0404f8082869b11942c3433b8412058a18bc48b087e11f2175c20b04ba001a062c381052a0312174c45100ea0f5c10a425b85ae096a08bc33905a2120423e81cf0dea0aa414f81170e010b162da833f0583172424040f581ea08520eec06d0ce2098a06bc76f03b902ee06b80bb016e099215fc14d05d1022e221808b0c190a2e09281ae850f0c7c31d832281db03b40d64279867218b43a4847d0c1a135c04286150e01075e20081d7090907160e281f5046d09de16882ec8117022c1ba4267851a0732132c263051a0f7a131c1410ca2006212ec383029a0b0209bc14f026d05a60a081cb02d1096e1c08682820f041c1b44097812e020604080ae807b00f43804249803e0d5c124424b8e12092c070825c849702f4384423d87260042119c147095908be125800684430d742ec421983a2172a10ac14f0e81078e18180d30b9501660a0807500b2174a0b7c2d706420c7c036828b003104de03a85d30de206bc19381050136024c14e834c82530b4408282f30e4a0bb204dc331013503e600b875880b30c9c14e81cb008719340d98125020100b616b802300e60c9a008c02d0022123c094861d005a03e402182a7026e099416b821503c60c9c19f80030c6a004402c875700ee007c2d7816f0c0208620d1c5bd0b41016607c8043054e04dc13282d7025218740f185cb08ee18d4126819d097a147422b814100b104a602182a701f204dc13282d7005a004409486ff06cd04a60d180f900860a9c09b826704ca0b5c00182790252078c0168367064e0cd403b809706ed068e07c8043054e04dc13282d70c6a078c0168367066a006425e8776826f00b4008848f00860a9c01680f9026e1c8416b823f042a000c1c78327010e01dc00f85af0c79067e3218530826f00b4008848f026d05b622a83150de104de1ca838f01f200b402182a707821b4c3c682d7064e021c00c84bd033e1dda097c1cb02821c3a07cc02d0022123c0168043026e0ce419d82d101f21c84001823f04860c9c03b801f044103e60168043054e05b411e832f026e0ce408282eb05a2004412683a9033a03e411982870b32068c13b825300ea0c5c0398007057e05340788023045e06b4070810d025d08ce082826301ea16ea0b6c04306720414008838f04b21c8412d8776826f00b402182a7077a0f0c39386db065e0ce408282d100220c9c16286990a3a04dc10c40f982da050408380f8826f04dc0e282370466066427442c5877a0f0c36d8043054e1c9c19c8105097a1de2131c10504b6114c1c187810de1096e25e831704c5068e19381a30de2053c3c74215877a0f0c13341f182120f7a016c1f100860d3c1538329002200b437f82150b960ce430e85f308fe12340db81d10212104c39085bb04b6099c13c845f02fe160c2c285810a3e0f94320425b87520f042c285710afe159c2ac8365058a04c421d84d0842b00b41af835d00221bfc0f8804306260c44153824d0752096c1a68013011a024c1c686350046085429585f5033a06bc0a0814707121dac33a81bf08ca157a1c6c043005a0d7c1ae8311071e008c29586dc84b707c4016841b008604141af835d00220c4c188832904b6136c390425b8de2114c25e824d0752008c07681b1036e0f9c2c38581092a11e210cc41f0b1105be20b816e805b010c01681f10666172c1c68243043201940ac402d83e2010c153825b005a08641ec863500ca1dda1ecc02d008604140f8869d07b2) (ReplayFast.packedGroup 6 0x168c2b5800b0a21068e0fc81a30d7a1d2c28c85390a5a16fc29d41ef860611ac0f741f988d6157a0c4c0fd049607341ed8175052604b4219411d8226036a08ac11503c9035e162821881330dec32780d70649011e0238099023a07e424780f9063e0d742c38465053104762c48099077e1b0437140f983f202ee08e84c280cb02ec03240d780da1bda032c5cd00c902ee1f982668133011c04c80bb053a062406b8583042a0d3206bc29d01ae03e414a41e3863e008a0c4c047017602641db833e8177162437185890132011c1df80bb04ae0e040c440bb83c613cc1c180ba8313001c16c8188867b158c2d2853d082a0b8a10ac141039e11fc240840b0b9610b408582150e1d0c0e35e848685d301d422882e905520c9a0c4c1cf031203d400341898b960c0c1fb8188862f1dd42d640bb81fa00040a081cf0e1a06cc03685b50e1e09ec05d42a9851a072a12bc14108ae0bec20e415f85f6001a029c01500a501661cd839d055204bc029c013081900d60a0805900ea014c021815f006901961bd83f3051a14ac2d7864f00ca095c19380750d41078e1bd83f103c60e7c008839a8133011c04c833d062e0cfe2c3802d0e890cf62c483bf01320c5c023432d80460d7c247402d805a1774087c35d0e3100b60878711005a008a191c6f1020105d60a38174863f0d7c106848e862f1b14166c31f0b8d06ae37684ba813306ac0238219058a0b342c28583071e026210cc47d043211fa0d5c51f096e161c0d58580852b17740168023021f043c0a780750e0900b60398165005906ae1668571008e16141f581ab09f215fc232832d08f204640db855f01f2177414d802d004603ec10a810e805b00741af802d06cd06ae1f584c5097500b614a802c821f10ac07d810f07020a541f040f986ba1c4414984290bd217341bc832701f213740d583dc861f059400342cd808e0b3439b833d067e171c306847e85fb051c3a8817c859b161c166841685f70e043a342cd853a011a157c29501fa001a14ec63f04421d9431f84d3091d071e231853c816302c42a2418f860e1a02058c2cd0075011e0c780b10a3e071c0238778838f011c01d835d06be071c14e83c70bb5011e3108046831f063c2a2421d86ba0d7c17d418f81620bf4234830f0a3e0edc06b813f031e08741c382af085a115c3458481070a1982187c51f0ab2161429880d7076e160c2c0841507ca0b8a17ec46909e6147a17dc02305d7083c2c842e38756110c33640b18a8a00ec05882cd86aa1b0a14ec2870a990a662c1828784de008a13bc44d0cba1122058c03b01621dec2a2835d06be071e0118201091a10ac0e3426f84021c520f4c023037308042c840b1816215120abc4090956196a058c6c3007602c41ae835f0b0a156401181b903d214c43a181c682a707a429740b18a8a1b0c25f81530162161a0a9c03b0ae2054c0ab80710ab2160412fc5670372107a0abc35f06ba15640dc857f0046142c0ab84270c9502c61de80b108b501c61e1807083db05340f6407b800201ea005c2fd0015047608e84a083bf0e040ef422d886a1342114c5e70c5507760ed8341074d06260ee801882af06240ab421b830213aa03dc21b00f5010e0a08042823b11ec08e40dd802e0372112c1410c91087e053825e83bf11441d6417985f60b8a087c42b05d50426116863681d30ce413b40d9822a1ce2058c6c507f605e423e837d0b96044408683a10d22113a01dc03b0ef501c6185845a8093113c33b82cc807717d4004845d03be00ec06b8195031e136a01dc03b097a17d4247803b00121aa430d81df03ce0e4c024403b8bea00240ef845d02fe122c247812d03ce00ec3608213013e03a419e833f0b9608b433585b5036e042403883d30c3202c43958545021e156201dc5f50012116c0ef845d091e122c1c984db085e059c310861d033218a411282b3056e0da4006830d090209fc019803b01b20b5c19341df89ce15140e3c4730b0505e618f83fb0c31056e2cd86330ad50556004848f091611740f3817f082616141d9819e81030dd404083228207065c36a408b891e002422e848b084a109c27380e50116114422a82d905ae001c06883fd0206031a045c09f04520c84193829d05320df422b815b073901fe004845a80fb12542ca40678556019a03bc3af0b01019e151844e801317d427a85f50ef600241de8067066601da033c31f0d8a123c245866908fa0b5c1f885fd07b210bc042806680ef00241de877b0bea1b141db8621047a123c0f3848b0b9611ec08886bb0e760e7c21784db0b9a114c15b807d02f2064c024c51f0a8a15c42bf85590d7e142a004c5f50ef614d400483330c7211f408a808b050e077c1c9808501d1002629a85f50ef6122c247812d03ce01241e2807700fe136c109809f016203a419f866b036e0024395830b061e1564281810e801317d43bd804900ee01fc26d848f091604b4109809f001203a6245847d07960c8a004c5f50ef6117c0bf8535009201dc03f848b078a02c4247838d09b6079c20983a9067a0cfc11682cf0cd609bc06c81b704fa1cac00480e90ebe071c2a040e98e5602c4074810f83d204c429b80cb02a901c6038845107bd03a62ae852d01be032c07485e30c8502c62a7859d0a4a158427483d680ff1dec24584130a6a012403b83c504e612f424781e700fe)))) (q (q (ReplayFast.packedGroup 6 0x43c011402985a2115c04080af00620304014835d0166122c19b854a80530b4404080af08ae00c4060814f09ea00a40a5868f0006025c3448023042a08041aa848d08260484062845b060202a406a82e50c29031616880c5047a031e2038010818b0bcc178871f09f90306137802306ba17fa057c08105a202bc1ae8007051e1be43ad40af81021a240588287015d02c6040861b03fe064424686950aad02be1688457012e020434480230402001c37f848f091a104c090809904da026c2fb815101f202a412c80d48153161c1da858107ce147c05484bb0dd61ba2054c6430a3e137c26a84ba81370b441e28391047a0c4417982ed011e116428a40998d12094c18086090961025e040822103d102061af87348017002c2af40758aea088c2bc407385460b3a030c5e10e7d016600e85c500770c8c0da4015802a19ea01bc0f1036500d62bd856f0a52145c0bc85a0806700d4023835500761bfc106848b0bd61be410c8033060e116c22f83c107861774164842906de0ddc2038335002202bc030827c8067011c01a835500760a74023803506aa00ec10c80590916104c37f820d0df20b1401b85dd08520adc15983e70102156419883350b0a00cc09780c900ee01cc262838b0b0101ce2768438806f0d54245820d0bba10a415b82b307ce02042ac858706520cd428f80af06ee046417a84f9099215c4170803701510166023803506aa00ec37f807300b208842ee4073806a011c1aa803b0dfe083410586f9091601b401182b7056602040328331066a026c16c80d280db065c2f64059808e00d41aa803b04321bfc10686f90916016418485dd08520adc15980810136019422a82d70b9a0c5431380cf01e21cec0f781b280cb0c9c03a81a90e66115a02cc3550dfe0824105848b08b608f407285dd05660dbc04d805908a2173406782be80b30adc14a832700ea1ccc1174035808e02c4023803501320c1c02c81f703ea008c1a982c903c1016601a80bb096d00d60238099060e1814023806d012e00d402c87770666073c2404059808e035c032805900e6072c208801301ea04ca039c331051a1e2c39f8707042e17a4092800707020f8202cc14100b20e0c1c0800700ea0ba41a9835700461c1c0928257051501961bd806500b20fd404d826301f60f443c5821680b31e0c13d807304ca085c04d82d9055e1e2a01ac09700da0504023803502c2073c0e5877706620c5c0e3828d0e7e01641f184630b5615942d082e3082609740af4059851a1cfc13380c5000d00d604b806d013203041e08141008e040c0c7805900020b6403a86f100690166023816f02821ccc22b85cd01a20162060c06502d1025e0368047090a0262039c78304f6085c04d8357087901b60ce804700da01cc063809701b6030409b81c281b70ccc240847d037607442e381a1053e036c192845101ee173204bc073018e067406b8096818f01cc03681e7008e05bc06084630b56159429f8529037e04c406f821a818316b42d4853d0506139425a83b301be138c1d2407380da011c04c8207040a04f4039816d00460d4c060813703f1030610382050046051c17d82990526030422882d90b9a05c435080fd023a031a0b6c047013204f40398307001a01b410282070782063c0b88777028e0dec30982fb02960a141bd8023000e0a4c07e80c7072e073209ec41b008d04de1f386bd08c602d2060c299052611442e685e90312104c1f180b508c616ac2b285a1035614a205ac59f0b52158c0d5852680db01b4124819d012e01b412480470666120423e80d7036e0f8c0d185650b4214fc29481850c81025e18b83bf038501b6023809900da106c0398777003a00840a380fb05f606d403a813d0496001a039c307066612040e985c705960fa2036c307028e106c0dd807300460d4c164813700a20bf40be806d012e038c05f80b5017a07941b880c102da07b20ddc1bb043101ce1ab80728493026430f804683df014c08a41c5829e18420b7c3330549026602380990161041e08381b282c3050432681ad00da01d4083870e8267044c09740998132011c1a184b68133011c058804702de0d4c1ab809902c20dac198809b004604cc0e241618132130c25b4089811208ea04cc04701320ccc25b409982de0d3c1548589049202642c0816109fe07ba0b0c571098a160c0b08584858b0c241e2845a8553035c25b4249849205620adc46b0aee056c2914249828e011c0b7835305f619fc124849707061e1204cc047054a05bc1ab82a901321dda154c2a50eee0dec12442a5859a120204cc2a50c26092c04c814f0d990a9616b82d906360c6400385e90e0e0592124c04702de0d4c0a3851d02960bec18d8248854307dc0fa802281a7034c0974299828e0bec125800700ea04dc19382930cfd04f622a813d0a12064c33142498cfe0c3a0e3c1c70a7d05be0238219096d01ce039801d028e081c17e81b50de204dc0d7804f013605bc3398007055e02f412486e5002a079210cc3330c72086426181d30b8e0a942f0837506de1e2c18480ae852b0dfc249428b851606ca141c5270ac6129c29e4281889e111c090813884af0aa41ee424b829a1b3a054c5070a2202a4287422d85060a0415082ce809702440254215864e1d8419041f98aca16842d585a7045a0eac2df84fb0a520324289400b8b26) (q (ReplayFast.packedGroup 6 0x116c00c860d009212040ec83a70e6e0f8c06e83010a3e16042a285590c62159a024c019080201242208071091a1174115811f027101c600c83ef02b1019e24680a709150126024845d01ba00641f78401081e019c061809900e2023406cc0230102109c245408d880210dc1f7860d011a021c2e5840f01b20f8c070819b0c1603962c080e50a86039428d85490a8e141425d84cb0b65039628f86e70ab1038610182368133019c0618019080203741f7840f01b2183413b84270046172c04c848f041a011a04cc0a70132011a061c2b10bb102660438729035e030c080406780320fbc20085cb01321622024c0190802172c1f78027008f0ee42a684750b19006623e847f0126116c0338019021a113c1b680490602011c06d406788ba005c03382a304620a0206ec3bd07f6037422e847d08fe024c086823100320a8c14040dd87f60ef4227845b08fa11fc1b680670126012400c827502220e8205ac13503f501fe240807f08fd025e04b80b4811307543068401088a022434940db88fa1ad423f40d586b2035206bc2bd010102d61bd83f10bf611f40498019022202d4369409787ee11f42f082a7012d03561ad802281a7060c25d84b30ba10346102870a819f171c1a28736815702ac28540c98196060c32284af0be1031e23784750b120316004857c8183142c2b3857102f2160205bc4670af9024601183590e31017e1c6848d057a123a013c1cf0902009c02f8043867200ca013c1cf08fe1204155804302820004048866b0032089401380dc8123004c048871a80bf073c23f84810556010c0a0816b021610dc00c805f012202dc38d40b9898e0d92021c141039e11fc24085fb0bfa101404384f101a2010a04bc3f106f619f2045c08b0b92025a05ac0d901260e041cf82a7047e07c400c40b180260d2a057c1410e6e073c23f860d09e2021c08340a9861a116a04fc50b0afe191c2ac409b8de21d4c0d7409988d611b42c64037829a00da04bc48107f20d02045c47f08fa07441a0408386560b7a03ec251004609ac03e408186c200241b1407f85560d2203ec2c704fd01de16982d480d3075423f400b8856002a032c209091d017e278870e80ab1764277402d827e013c016405384be147a004c0090065011610780e1029205f2020c167013e124201ec20b01d900b60c681768053198c0be400b841e1242004c00b00121d0c014848f0e221d92014c743042200a424d848a805308442e740098016002406b802c802310a42ee400980120bfc1aa807e801300a4004804109ea0a2425f80548013002c01e800900221cf4356800c807b123c246871106be1c4a004c2d100161a6c27a804100520e34008830108b600241af84890426049401e82ed05de09543c4403d820a0cdc188868d059e0f74229824704fa036408984f6802300a41c682d100161a6c136801106f61a143c840118082002c01482d1078a116c008848b021210ac07782130eba020c0a2809f05ce077a008c2d10d3600a41af848904260494022803d0db600441ee403d84b600f40034045820a0c4434682e707ba114c08980f280830a7413c85f480231b6c03483e0801700a4168800b06ba0884247848b056e0044104806508060f9c3a285a9067a167a008c00b06ba100c2ed400b8016004421887650915004614e8011060a116c13c800b0eca0e52008c00b002213bc10e848e8023002c0f180290016004402083bd08ba066c19682130912022a020c02900160044209807700460d7c247800903ce11740bf819e8023122c246835f0425002e008800b04f218fc2ed401185a20cbc25683550f0d002e005848d041601f2005c029082604b4093848f00160c1400880318de603a2008c3050062010401c845f00be1ac430b845b05a2011422b805302360f9c20380b500220bb4194833706260b3c13e8269057200140a881b1036e130423c84f909c21d52029c2d104da0f1411e82ed06220e44003814d0bb501161238733080e0f14008812904fa005c167403188b60b4436b82f100a6031a005c127025a0b44040808f0016115c02283010062116c22f8407002212c40ae82f0808b0b440058457082604b40938081011e09b402281470bb501161688457011e123c01482d1008a05040a680a9000e0e4412c831d06220bcc39681b0801704b40938081011e123c014824705a20034399840700160c04116801104fa01cc176408f85a20ce408b84810de61cb4179400b869e161c399858108ca002a040c1c500fb13d42ed405385a2116c11e82f0808b15142c385850ab206f415d83b500fa10ec27683b102a61552014c09700520d7437c861b02a900a6014808f0102008c100826f038207142ed4031878217e2014c08105a200a41ae86f9008900a60298029011e00c404b80810d1202c40118201091a00342098121048e0264003837f01360c0411680eb0189026e1e280ae813300a43448081012e014c05880230402123c123848d0242104c018808f05a20df404c809b015f17dc054408f81f21ada029c5b9005100c619782ff06aa1bfc1b986e0805302041688457005200040a6803100460d74022c48b056e1d6a018c081005200c41688457029a13d405c81430292000404b868904021bfc246841302420114062845b060202a41cd839d00a609841728652808b023c022403184de) (ReplayFast.packedGroup 6 0x5d40c980a8805711dc018800f006615f41048046801b00cc025804d01c6007c01a8147011e0034015802f08ae081c3338023056609fc120856d00c10136102804e80570f241c0801f011e003423b803105f2104c019804b006a00ac007857d01c600bc0f382070412199c011858905860acc243827f09fe1404126856d09921264241857f036e020c03a402f828e00bc0be404b85b61b42017c033009e007c047800d001e051c331808b02ca06bc1ea85c708ae00bc398807d00ca1332023c2c30b0a15fc2c08571008e159c05c82f68087181c03f401f803e0e041c18451001e00d41e284770062009c019814701120184194804b00e61a1c02681af03a6010a026c477006200cc0158027041205cc161845f00c61892021c06108ee00c401983490546007c22883830702009c01a800f0112012c039804d0ada0ca400682f9078a0ea40158147011602441ea8459091a09f41618269008611dc018800f0946138402b8071074501ce03081470efe021c2da866b069206840d285e102fa0f7402780e2803f00cc2be814708ae0b6c00f806100e6025610480c080e7051c0be870901c616d407d8728803f00cc16d800f006a0f1423b8031005e091412080950122064c22c83ed0eda09f4030801f00e5025601982db005e00d4007820701121db2048c033028e022c0ba80fb01c5001e1c083cf000e06ca009c061002501e603c85868027003c0094037868e00da00ec0a1003901ee03d81b4811706b40da81d30005013e0a381270256013c0d6807b02f9020602c82ef05e20a9c1a580870ba9001607e829b002a001203cc033016d019e045806680db01e4032406785ba11dc033406b83160644032806d0c060af43a7402b8056072403540318b0e00640188080811f0c2c230408d84120972010c0210921007600e820d007501ee0428002806f0d1421b83390b8e01ec01b408b88ce0312044c273078a1aa2035c1910c0607cc035823281031624016858f01160d4203cc20905d60cec05280a105f90086010801d010101c62098419091a162200bc017016100a610480290c1501be19c84b680ab16242ac858500aa147a018c03305fe00c2023c0470ae101b60a3827080d719bc001406980c20ab41cc4061858211f2002c00507060182033c0330b1d018e2ac85710156147a01cc03905dd00d6114803480c30f6c1ef82b7052d00c6018803280bf051c17d82d10a3a1b443a68781009e0c940598023043e125a02ec2b507c10166364809a8033006401fc0c70a89006601f80090031000e001809d0001000e343809d0005015620c83b3030e1bf2029c07708ad004e004801280830284020405180de0162027c14701a1001e0358006807300e4003402f805e001a001c00300f10006000807880930004028400b80420074040800a8087133c04f403f807e08341058090807f123c246842b01a900d63b98096805b006400481588057010c019803109020c142e38061011d006e09880df0766060400d4019805600642c6402b88e2160a00dc0cb0bca039c20984a5091a16dc0f385d0803311c42be4013828e0824032848d057a059c2188095024e1acc0da81d3005601e2007c00f0026151404c86aa802702342b8400f805a006400d8099001e066400984a10d4d003e06e8019078600fc01682dd006a003c04c846d00e100fe00c801b01ba065401f4047865615fa007c01b03220064009847f08fa1b7c007401387fe111426c849c801f026416e801b00260644363801907860c34024800f00ba011c02783ff088a136411d40478036064405a8019013202ec11a823909b211142f080ff008d003e024801b03220b7404c800f08fa036c02782a3019a1a92007c01b0d8e00641e182dd061a18340568019088a006c0c882dd0786003c03184d70475013e00d82dd013211fc23e80db044e1962024c01b0d8e00641e182dd061a02640c8843f0942013c0248423008d013e096812b016a01740bd40498046013c0fe86a4807f0224034402d803603e404c81b9005a008c212848d05ba1bec00985d9056a029c023402d803603e404c803e803702640648053005a017c00d81dd00cd00b606482eb005a0154247402d81920bac01682dd00320f0c06e80d5061a12e40244053805a0b7400c83c301ba02bc024402d8192037401680af019e006a016c01907860374016858100a61512016c0c905ba0264036802d00be019e06c803f80ce1084023402d83b60e9c0cb806d013204fc175803f0272036c151844b084a03641c4802c819f01940c98147041205dc052816281930264061c57d018311b42c44013802e004c1a481d6814f0fbc3b8401b81ba160400d808d0a8a147c2ac81570a61006e2b880190786159c06e8581014e067423b824f0a62006c28f40a7813200641e180dd0a8a029c23a8572814f1604029c0530ab1026613c803280e301c4299408d819e18b2038c58b0ad2148428680c90ae50126060851e8033006430680490e6e0e9c24081d908b601c40468717061602642b8851f0a8a15fc28581eb0ab1026602483a70032183424081d908b60234185871700e21cdc1f180dd0b120024072408d80321834024848103b20e9c39b83ef07c6037404680990a5216842a985650c6215ba04cc009008d023622e817f009212040db83a700320fbc06e815b00e3))) (q (ReplayFast.packedGroup 4 0xa8414883e0800f114c003400980aa14c2002c00300660b6c1254003800615f403484670b0d000e004858900d20efa000c00d00020024016806f00bd000600f8209001a051c002800100061234032843700d20af400e81d1007a008a001c001000a007c104806b0032051c00b80130126005437286010006002c0da40138412051c359860b010e000c0be800b8246038a000c005003e01b4104806b003200340a38037002e002c00980150c1601040438000802b024c0f24013803e08240a386e5005e1802005c29b070603f42f74005803e0824035814700260084005808d0536059407e849f010a028c30081150009002e006801f028e008434b8013041201ac00c807700a600ac309802500b20204179830100161c9c07180150051008600f8209003200340a3803900a6011403b80210d0e198c121805a804306d4378803b0cca0082022c01f001a051c02980770026082403580190c0205dc0c9805905e6090c032848d00a2035a01cc01f00da08240a3803902fa011405f82fd010a01040004039803e01b41048147005e0eec0c9804902ce029409d402f817a01ec05f402b80ee0c1401c401f801a105c2c380690059003603c802d006615f4006801f091a030200fc033012a15f2006c0330096007c01a847700620134071800d0056) (q (ReplayFast.packedGroup 2 0x19c00185708003001425080270002147c0078035001216142c0853100361562002c0010a62000c01380610b9200141f880330086079c1f1858101a6147a002c003000a16d403080870b920f340d880110066030a002c5b5000a17240038027001e00040058009091a122c0d3805d0bb9002e2e280bb034e) (ReplayFast.packedGroup 0 0x7e00b400080030061000600085870007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1808310 : (runProg 5 (evenMask 217) (s1808310,get4 s1808310 0) p1808310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h60 h61 h64 h84 h107 h115 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u51 := (R (R (R Z4126 u43 43) u107 107) u115 115)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have good : Claims4 f s1808310 := ⟨⟨⟨⟨⟨(R u65 Z31 65),Z1569,Z2794,(R u65 Z31 65)⟩,⟨(R u70 Z661 70),Z1849,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z661 70)⟩,⟨(R Z1053 u69 69),(R u124 Z2263 124),Z3886,(R Z1053 u69 69)⟩,⟨Z1376,(R u121 Z2531 121),(R (R Z4125 u43 43) u107 107),Z1376⟩⟩,⟨⟨(R u71 Z313 71),(R Z1612 u64 64),Z2834,(R u71 Z313 71)⟩,⟨(R u71 Z727 71),(R u70 Z1944 70),Z3386,(R u71 Z727 71)⟩,⟨(R u71 Z1146 71),(R Z2325 u125 125),Z4054,(R u71 Z1146 71)⟩,⟨Z1457,(R Z2593 u122 122),Z4152,Z1457⟩⟩,⟨⟨Z460,(R u65 Z1675 65),Z2889,Z460⟩,⟨(R u65 Z834 65),Z2019,Z3619,(R u65 Z834 65)⟩,⟨(R u121 Z1249 121),Z2369,Z4077,(R u121 Z1249 121)⟩,⟨Z1505,(R u124 Z2687 124),Z1505,Z1505⟩⟩,⟨⟨Z570,(R Z1742 u66 66),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z570⟩,⟨Z935,(R (R Z2140 u41 41) u58 58),Z3787,Z935⟩,⟨(R Z1317 u122 122),(R Z2430 u107 107),Z4098,(R Z1317 u122 122)⟩,⟨Z1529,(R Z2752 u125 125),Z1529,Z1529⟩⟩⟩,⟨⟨⟨Z141,Z1573,Z2801,Z141⟩,⟨(R u70 Z670 70),Z1880,Z3257,(R u70 Z670 70)⟩,⟨(R u70 Z1091 70),(R u124 Z2268 124),Z4021,(R u70 Z1091 70)⟩,⟨Z1387,(R (R Z2562 u49 49) u58 58),(R (R Z4131 u43 43) u107 107),Z1387⟩⟩,⟨⟨(R u65 Z402 65),Z1616,Z2846,(R u65 Z402 65)⟩,⟨Z749,(R u70 Z1950 70),Z3515,Z749⟩,⟨(R u71 Z1153 71),Z2329,Z4062,(R u71 Z1153 71)⟩,⟨Z1466,Z2647,Z4163,Z1466⟩⟩,⟨⟨(R Z472 u66 66),(R u65 Z1684 65),(R Z2907 u128 128),(R Z472 u66 66)⟩,⟨Z845,Z2042,Z3710,Z845⟩,⟨(R u121 Z1257 121),Z2377,Z4082,(R u121 Z1257 121)⟩,⟨Z1511,Z2727,Z1511,Z1511⟩⟩,⟨⟨Z579,Z1746,(R u61 (R u57 Z3112 57) 61),Z579⟩,⟨(R u20 Z975 20),Z2158,Z3826,(R u20 Z975 20)⟩,⟨(R Z1321 u122 122),(R Z2460 u64 64),Z4104,(R Z1321 u122 122)⟩,⟨Z1535,Z2758,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1579,Z2805,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z677 70),Z1890,(R (R Z3263 u123 123) u125 125),(R u70 Z677 70)⟩,⟨(R u70 Z1100 70),Z2304,Z4027,(R u70 Z1100 70)⟩,⟨(R u124 Z1408 124),Z2573,Z4139,(R u124 Z1408 124)⟩⟩,⟨⟨(R u65 Z411 65),Z1624,(R Z2855 u115 115),(R u65 Z411 65)⟩,⟨(R Z787 u72 72),(R u71 Z1993 71),Z3570,(R Z787 u72 72)⟩,⟨(R u20 Z1181 20),Z2357,(R (R Z4067 u43 43) u107 107),(R u20 Z1181 20)⟩,⟨(R Z1478 u125 125),(R u51 Z2653 51),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1720,(R u121 Z2942 121),(R (R Z522 u67 67) u107 107)⟩,⟨Z880,(R u121 Z2096 121),Z3761,Z880⟩,⟨Z1263,Z2385,Z4088,Z1263⟩,⟨Z1516,Z2736,Z1516,Z1516⟩⟩,⟨⟨Z619,Z1825,(R u61 (R u57 Z3122 57) 61),Z619⟩,⟨Z1035,(R Z2167 u122 122),Z3830,Z1035⟩,⟨Z1353,Z2483,(R (R Z4113 u43 43) u107 107),Z1353⟩,⟨Z1558,Z2784,Z1558,Z1558⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1586,(R u51 Z2811 51),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z720 71),(R Z1901 u69 69),Z3339,(R u71 Z720 71)⟩,⟨(R u7 Z1120 7),Z2313,Z4048,(R u7 Z1120 7)⟩,⟨(R u124 Z1420 124),(R Z2588 u122 122),Z4146,(R u124 Z1420 124)⟩⟩,⟨⟨Z451,(R Z1638 u128 128),(R Z2881 u64 64),Z451⟩,⟨(R u65 Z826 65),(R u71 Z2002 71),Z3598,(R u65 Z826 65)⟩,⟨(R (R Z1210 u72 72) u84 84),Z2361,Z4072,(R (R Z1210 u72 72) u84 84)⟩,⟨Z1482,(R u20 Z2660 20),Z1482,Z1482⟩⟩,⟨⟨Z556,Z1727,(R u124 Z3098 124),Z556⟩,⟨(R (R Z895 u66 66) u84 84),(R u121 Z2109 121),Z3780,(R (R Z895 u66 66) u84 84)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2416,(R (R Z4092 u43 43) u107 107),(R (R Z1293 u25 25) u58 58)⟩,⟨Z1523,(R Z2747 u125 125),Z1523,Z1523⟩⟩,⟨⟨(R Z628 u69 69),Z1839,(R (R Z3184 u58 58) u64 64),(R Z628 u69 69)⟩,⟨Z1043,Z2236,Z3876,Z1043⟩,⟨(R Z1372 u123 123),(R Z2487 u128 128),Z4119,(R Z1372 u123 123)⟩,⟨Z1564,Z2788,Z1564,Z1564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1570,Z2796,(R u65 Z32 65)⟩,⟨(R u70 Z664 70),Z1850,(R (R Z3209 u122 122) u125 125),(R u70 Z664 70)⟩,⟨(R Z1054 u69 69),Z2264,Z4017,(R Z1054 u69 69)⟩,⟨(R u20 Z1377 20),(R u121 Z2532 121),(R (R Z4127 u43 43) u107 107),(R u20 Z1377 20)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1613 u64 64),Z2835,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u71 Z729 71),(R u70 Z1946 70),Z3434,(R u71 Z729 71)⟩,⟨(R u71 Z1148 71),(R Z2326 u125 125),Z4058,(R u71 Z1148 71)⟩,⟨Z1460,(R (R u51 (R Z2615 u49 49) 51) u59 59),Z4158,Z1460⟩⟩,⟨⟨Z466,(R u65 Z1676 65),Z2897,Z466⟩,⟨(R u65 Z835 65),Z2025,Z3620,(R u65 Z835 65)⟩,⟨(R u121 Z1251 121),Z2371,Z4079,(R u121 Z1251 121)⟩,⟨Z1508,(R u124 Z2690 124),Z1508,Z1508⟩⟩,⟨⟨Z574,(R Z1743 u66 66),(R u61 (R u57 Z3106 57) 61),Z574⟩,⟨(R (R (R Z947 u67 67) u84 84) u115 115),(R (R Z2141 u41 41) u58 58),Z3789,(R (R (R Z947 u67 67) u84 84) u115 115)⟩,⟨(R Z1318 u122 122),(R Z2433 u107 107),Z4100,(R Z1318 u122 122)⟩,⟨Z1530,Z2753,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z1575,Z2802,(R u20 Z161 20)⟩,⟨(R u70 Z673 70),Z1883,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z673 70)⟩,⟨(R u70 Z1093 70),(R u124 Z2269 124),(R (R Z4022 u43 43) u107 107),(R u70 Z1093 70)⟩,⟨(R u20 Z1392 20),(R (R Z2563 u49 49) u58 58),Z4133,(R u20 Z1392 20)⟩⟩,⟨⟨(R u65 Z405 65),Z1618,Z2847,(R u65 Z405 65)⟩,⟨Z758,(R u70 Z1951 70),Z3563,Z758⟩,⟨(R u71 Z1155 71),Z2330,Z4063,(R u71 Z1155 71)⟩,⟨Z1468,(R u51 Z2648 51),Z4164,Z1468⟩⟩,⟨⟨(R Z473 u66 66),Z1687,(R Z2909 u128 128),(R Z473 u66 66)⟩,⟨(R u20 Z860 20),Z2048,Z3712,(R u20 Z860 20)⟩,⟨(R u121 Z1258 121),Z2379,Z4083,(R u121 Z1258 121)⟩,⟨Z1512,Z2729,Z1512,Z1512⟩⟩,⟨⟨Z612,Z1773,(R u61 (R u57 Z3116 57) 61),Z612⟩,⟨(R u20 Z977 20),Z2161,Z3827,(R u20 Z977 20)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2465,Z4108,(R (R Z1344 u25 25) u59 59)⟩,⟨Z1538,Z2764,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1581,Z2806,(R u70 Z277 70)⟩,⟨(R u70 Z679 70),Z1892,Z3320,(R u70 Z679 70)⟩,⟨(R u70 Z1102 70),Z2306,Z4028,(R u70 Z1102 70)⟩,⟨(R u124 Z1411 124),Z2579,Z4142,(R u124 Z1411 124)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1635 u128 128),(R Z2857 u115 115),(R u65 Z412 65)⟩,⟨(R Z789 u72 72),(R u71 Z1994 71),Z3572,(R Z789 u72 72)⟩,⟨Z1191,Z2358,Z4068,Z1191⟩,⟨(R Z1479 u125 125),(R u51 (R u20 Z2654 20) 51),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1721,(R u121 Z2943 121),(R (R Z525 u67 67) u107 107)⟩,⟨Z889,(R u121 Z2098 121),Z3775,Z889⟩,⟨Z1269,Z2410,Z4089,Z1269⟩,⟨Z1517,Z2738,Z1517,Z1517⟩⟩,⟨⟨Z622,Z1828,(R u61 (R u57 Z3123 57) 61),Z622⟩,⟨Z1037,(R Z2168 u122 122),Z3861,Z1037⟩,⟨Z1354,(R Z2484 u128 128),Z4114,Z1354⟩,⟨Z1561,Z2785,Z1561,Z1561⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1589,(R u51 Z2812 51),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z721 71),(R u70 Z1938 70),Z3373,(R u71 Z721 71)⟩,⟨(R u7 Z1129 7),Z2315,Z4049,(R u7 Z1129 7)⟩,⟨(R Z1422 u84 84),(R Z2589 u122 122),Z4148,(R Z1422 u84 84)⟩⟩,⟨⟨Z454,(R Z1639 u128 128),(R Z2884 u64 64),Z454⟩,⟨(R u65 Z828 65),(R u71 Z2003 71),Z3610,(R u65 Z828 65)⟩,⟨(R (R Z1212 u72 72) u84 84),Z2362,Z4073,(R (R Z1212 u72 72) u84 84)⟩,⟨Z1483,(R u20 Z2663 20),Z1483,Z1483⟩⟩,⟨⟨Z557,Z1730,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z557⟩,⟨(R (R Z897 u66 66) u84 84),(R Z2112 u107 107),Z3783,(R (R Z897 u66 66) u84 84)⟩,⟨Z1297,Z2418,Z4094,Z1297⟩,⟨Z1525,(R Z2748 u125 125),Z1525,Z1525⟩⟩,⟨⟨(R Z631 u69 69),Z1841,Z3204,(R Z631 u69 69)⟩,⟨Z1045,Z2238,Z3877,Z1045⟩,⟨(R Z1373 u123 123),(R u121 Z2519 121),Z4122,(R Z1373 u123 123)⟩,⟨Z1565,Z2790,Z1565,Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1571,Z2797,(R u65 Z33 65)⟩,⟨(R u70 Z667 70),Z1851,(R (R Z3210 u122 122) u128 128),(R u70 Z667 70)⟩,⟨(R u6 Z1071 6),(R u124 Z2265 124),Z4018,(R u6 Z1071 6)⟩,⟨(R u20 Z1380 20),(R Z2537 u115 115),(R (R Z4128 u43 43) u107 107),(R u20 Z1380 20)⟩⟩,⟨⟨(R u65 Z396 65),Z1614,Z2840,(R u65 Z396 65)⟩,⟨(R u71 Z730 71),(R u70 Z1947 70),Z3508,(R u71 Z730 71)⟩,⟨(R u71 Z1150 71),(R Z2327 u125 125),Z4059,(R u71 Z1150 71)⟩,⟨Z1462,(R (R u51 (R Z2616 u49 49) 51) u59 59),Z4160,Z1462⟩⟩,⟨⟨(R Z468 u66 66),(R u65 Z1681 65),Z2898,(R Z468 u66 66)⟩,⟨(R u65 Z837 65),Z2028,Z3654,(R u65 Z837 65)⟩,⟨(R u121 Z1252 121),Z2372,(R (R Z4080 u43 43) u107 107),(R u121 Z1252 121)⟩,⟨Z1509,(R (R Z2696 u84 84) u115 115),Z1509,Z1509⟩⟩,⟨⟨Z575,(R Z1744 u66 66),(R u61 (R u57 Z3110 57) 61),Z575⟩,⟨(R (R (R Z949 u67 67) u84 84) u115 115),Z2154,Z3792,(R (R (R Z949 u67 67) u84 84) u115 115)⟩,⟨(R Z1319 u122 122),(R Z2456 u64 64),Z4101,(R Z1319 u122 122)⟩,⟨Z1533,Z2754,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1576,Z2803,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u70 Z674 70),Z1886,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z674 70)⟩,⟨(R u70 Z1097 70),(R Z2271 u107 107),Z4023,(R u70 Z1097 70)⟩,⟨Z1404,(R (R Z2565 u49 49) u58 58),Z4135,Z1404⟩⟩,⟨⟨(R u65 Z408 65),Z1619,(R Z2853 u115 115),(R u65 Z408 65)⟩,⟨Z777,(R u7 Z1977 7),Z3564,Z777⟩,⟨(R u71 Z1156 71),Z2341,Z4064,(R u71 Z1156 71)⟩,⟨(R Z1476 u125 125),(R u51 Z2650 51),Z4167,(R Z1476 u125 125)⟩⟩,⟨⟨Z474,Z1693,(R Z2910 u128 128),Z474⟩,⟨Z876,(R Z2059 u72 72),Z3759,Z876⟩,⟨(R u121 Z1260 121),Z2381,Z4085,(R u121 Z1260 121)⟩,⟨Z1513,Z2730,Z1513,Z1513⟩⟩,⟨⟨Z616,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u61 (R u57 Z3117 57) 61),Z616⟩,⟨Z1032,(R Z2164 u122 122),Z3828,Z1032⟩,⟨(R (R Z1346 u25 25) u59 59),Z2472,Z4109,(R (R Z1346 u25 25) u59 59)⟩,⟨Z1540,Z2765,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1584,(R u51 Z2807 51),(R u70 Z278 70)⟩,⟨(R u7 Z703 7),Z1895,Z3333,(R u7 Z703 7)⟩,⟨(R u70 Z1103 70),Z2309,Z4030,(R u70 Z1103 70)⟩,⟨(R u124 Z1414 124),Z2583,Z4143,(R u124 Z1414 124)⟩⟩,⟨⟨Z417,(R Z1636 u128 128),Z2859,Z417⟩,⟨(R u65 Z821 65),(R u71 Z1999 71),Z3577,(R u65 Z821 65)⟩,⟨Z1198,Z2359,Z4069,Z1198⟩,⟨(R Z1480 u125 125),(R u51 (R u20 Z2657 20) 51),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1724,(R u121 Z2944 121),(R (R Z526 u67 67) u107 107)⟩,⟨(R (R Z892 u66 66) u84 84),(R u121 Z2100 121),Z3776,(R (R Z892 u66 66) u84 84)⟩,⟨(R (R Z1291 u25 25) u58 58),Z2411,Z4090,(R (R Z1291 u25 25) u58 58)⟩,⟨Z1520,Z2739,Z1520,Z1520⟩⟩,⟨⟨Z625,Z1836,(R u61 (R u57 Z3124 57) 61),Z625⟩,⟨Z1039,Z2223,Z3866,Z1039⟩,⟨(R Z1370 u123 123),(R Z2485 u128 128),Z4115,(R Z1370 u123 123)⟩,⟨Z1562,Z2786,Z1562,Z1562⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1609 u64 64),(R u51 Z2813 51),(R u71 Z311 71)⟩,⟨(R u71 Z723 71),(R u70 Z1940 70),Z3382,(R u71 Z723 71)⟩,⟨(R u71 Z1139 71),Z2317,Z4050,(R u71 Z1139 71)⟩,⟨Z1428,(R Z2591 u122 122),Z4149,Z1428⟩⟩,⟨⟨Z457,(R u65 Z1670 65),(R Z2885 u64 64),Z457⟩,⟨(R u65 Z830 65),(R u71 Z2004 71),Z3614,(R u65 Z830 65)⟩,⟨(R (R Z1214 u72 72) u84 84),Z2363,Z4075,(R (R Z1214 u72 72) u84 84)⟩,⟨Z1485,(R u124 Z2684 124),Z1485,Z1485⟩⟩,⟨⟨Z560,Z1733,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z560⟩,⟨(R u51 (R u20 Z905 20) 51),Z2117,Z3784,(R u51 (R u20 Z905 20) 51)⟩,⟨Z1298,Z2422,Z4095,Z1298⟩,⟨Z1526,(R Z2750 u125 125),Z1526,Z1526⟩⟩,⟨⟨(R u6 Z647 6),Z1847,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 Z647 6)⟩,⟨Z1048,Z2241,Z3881,Z1048⟩,⟨(R Z1374 u123 123),(R u121 Z2522 121),(R (R Z4123 u43 43) u107 107),(R Z1374 u123 123)⟩,⟨Z1566,Z2792,Z1566,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1572,Z2800,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z668 70),Z1879,(R (R Z3236 u59 59) u64 64),(R u70 Z668 70)⟩,⟨(R u70 Z1089 70),(R u124 Z2266 124),Z4020,(R u70 Z1089 70)⟩,⟨(R u20 Z1386 20),Z2560,(R (R Z4130 u43 43) u107 107),(R u20 Z1386 20)⟩⟩,⟨⟨(R u65 Z399 65),Z1615,Z2841,(R u65 Z399 65)⟩,⟨(R u71 Z732 71),(R u70 Z1949 70),Z3510,(R u71 Z732 71)⟩,⟨(R u71 Z1152 71),(R Z2328 u125 125),Z4061,(R u71 Z1152 71)⟩,⟨Z1465,(R (R u51 (R Z2618 u49 49) 51) u59 59),Z4161,Z1465⟩⟩,⟨⟨(R Z469 u66 66),(R u65 Z1682 65),(R Z2906 u128 128),(R Z469 u66 66)⟩,⟨Z840,Z2038,Z3708,Z840⟩,⟨(R u121 Z1255 121),Z2374,Z4081,(R u121 Z1255 121)⟩,⟨Z1510,Z2700,Z1510,Z1510⟩⟩,⟨⟨Z578,(R Z1745 u66 66),(R u61 (R u57 Z3111 57) 61),Z578⟩,⟨(R u20 Z973 20),Z2156,Z3823,(R u20 Z973 20)⟩,⟨(R Z1320 u122 122),(R Z2458 u64 64),(R (R Z4103 u43 43) u107 107),(R Z1320 u122 122)⟩,⟨Z1534,Z2755,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z1578,Z2804,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,⟨(R u70 Z676 70),Z1889,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 Z676 70)⟩,⟨(R u70 Z1099 70),Z2303,Z4025,(R u70 Z1099 70)⟩,⟨(R u124 Z1405 124),Z2570,Z4138,(R u124 Z1405 124)⟩⟩,⟨⟨(R u65 Z409 65),Z1621,(R Z2854 u115 115),(R u65 Z409 65)⟩,⟨(R Z786 u72 72),(R u71 Z1991 71),Z3568,(R Z786 u72 72)⟩,⟨Z1158,Z2356,Z4065,Z1158⟩,⟨(R Z1477 u125 125),(R u51 (R u20 Z2651 20) 51),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨Z506,Z1707,(R Z2911 u128 128),Z506⟩,⟨Z878,(R Z2061 u72 72),Z3760,Z878⟩,⟨(R u121 Z1261 121),Z2382,Z4086,(R u121 Z1261 121)⟩,⟨Z1514,Z2733,Z1514,Z1514⟩⟩,⟨⟨Z618,(R (R (R Z1798 u67 67) u107 107) u115 115),(R u61 (R u57 Z3118 57) 61),Z618⟩,⟨Z1034,(R Z2166 u122 122),Z3829,Z1034⟩,⟨Z1349,(R Z2482 u128 128),Z4112,Z1349⟩,⟨Z1541,Z2781,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1585,Z2808,(R u70 Z279 70)⟩,⟨(R u71 Z714 71),(R Z1900 u69 69),Z3335,(R u71 Z714 71)⟩,⟨Z1105,Z2311,Z4031,Z1105⟩,⟨(R u124 Z1417 124),Z2586,Z4145,(R u124 Z1417 124)⟩⟩,⟨⟨Z437,(R Z1637 u128 128),(R Z2880 u64 64),Z437⟩,⟨(R u65 Z824 65),(R u71 Z2000 71),Z3579,(R u65 Z824 65)⟩,⟨Z1204,Z2360,Z4070,Z1204⟩,⟨Z1481,Z2659,Z1481,Z1481⟩⟩,⟨⟨Z550,Z1725,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z550⟩,⟨(R (R Z894 u66 66) u84 84),(R u121 Z2107 121),Z3778,(R (R Z894 u66 66) u84 84)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2412,Z4091,(R (R Z1292 u25 25) u58 58)⟩,⟨Z1522,Z2745,Z1522,Z1522⟩⟩,⟨⟨(R Z627 u69 69),Z1837,Z3158,(R Z627 u69 69)⟩,⟨Z1041,Z2234,Z3875,Z1041⟩,⟨(R Z1371 u123 123),(R Z2486 u128 128),Z4118,(R Z1371 u123 123)⟩,⟨Z1563,Z2787,Z1563,Z1563⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1610 u64 64),(R u51 Z2817 51),(R u71 Z312 71)⟩,⟨(R u71 Z726 71),(R u70 Z1941 70),Z3384,(R u71 Z726 71)⟩,⟨(R u71 Z1144 71),(R Z2323 u125 125),(R (R Z4053 u43 43) u107 107),(R u71 Z1144 71)⟩,⟨Z1455,(R Z2592 u122 122),Z4151,Z1455⟩⟩,⟨⟨Z459,(R u65 Z1673 65),Z2886,Z459⟩,⟨(R u65 Z832 65),Z2005,Z3615,(R u65 Z832 65)⟩,⟨(R u121 Z1246 121),Z2365,Z4076,(R u121 Z1246 121)⟩,⟨Z1494,Z2685,Z1494,Z1494⟩⟩,⟨⟨Z567,(R Z1741 u66 66),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z567⟩,⟨(R u51 (R u20 Z907 20) 51),(R (R Z2138 u41 41) u58 58),Z3786,(R u51 (R u20 Z907 20) 51)⟩,⟨Z1307,Z2424,Z4097,Z1307⟩,⟨Z1528,(R Z2751 u125 125),Z1528,Z1528⟩⟩,⟨⟨(R u6 Z650 6),Z1848,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u6 Z650 6)⟩,⟨(R Z1051 u69 69),(R u124 Z2261 124),Z3883,(R Z1051 u69 69)⟩,⟨Z1375,(R u121 Z2523 121),(R (R Z4124 u43 43) u107 107),Z1375⟩,⟨Z1567,Z2793,Z1567,Z1567⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1808310 ok1808310)
