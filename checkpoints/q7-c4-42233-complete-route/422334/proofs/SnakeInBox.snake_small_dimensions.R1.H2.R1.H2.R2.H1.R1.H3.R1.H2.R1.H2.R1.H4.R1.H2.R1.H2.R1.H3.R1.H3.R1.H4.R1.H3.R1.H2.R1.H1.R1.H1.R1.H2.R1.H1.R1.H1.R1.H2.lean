import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1813304 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1468229558850871362) (lf 3449251) (lf 141841429446674)) (node (lf 837756402579759250) (lf 14564368537) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 127005875314855) (lf 1908937) (lf 127005875314855) (lf 127005875314855)) (node (lf 3825655849) (lf 3178765) (lf 3825655849) (lf 3825655849))) (node (node (lf 1695903) (lf 120410416439491) (lf 92369177608216) (lf 1695903)) (node (lf 1302559) (lf 121510733455565) (lf 1302559) (lf 1302559)) (node (lf 10994736874783114616866) (lf 7315693613) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1414164371881811994) (lf 3195163) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 46732801187861) (lf 7449862223) (lf 128654135607336) (lf 46732801187861)) (node (lf 1318945) (lf 6913040483) (lf 1318945) (lf 1318945)) (node (lf 7449600047) (lf 131407411994799) (lf 7449600047) (lf 7449600047)) (node (lf 1564735) (lf 3350935) (lf 1564735) (lf 1564735))) (node (node (lf 84628054252200188107210760) (lf 12544200349672429731908) (lf 125356808634426) (lf 84628054252200188107210760)) (node (lf 10773348923201055662114) (lf 1071984270166769830) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1499299) (lf 25502253148) (lf 1499299) (lf 1499299)) (node (lf 111063963566275) (lf 3375457) (lf 111063963566275) (lf 111063963566275)))) (node (node (node (lf 40134926082057) (lf 126457663258823) (lf 3391869) (lf 40134926082057)) (node (lf 6241361947) (lf 12765570287955625001034) (lf 6241361947) (lf 6241361947)) (node (lf 1384489) (lf 61030076801067) (lf 1384489) (lf 1384489)) (node (lf 3825639449) (lf 3293453) (lf 3825639449) (lf 3825639449))) (node (node (lf 5570224147) (lf 1053955576194228418) (lf 116558433779736) (lf 5570224147)) (node (lf 2080595991) (lf 1826911) (lf 2080595991) (lf 2080595991)) (node (lf 837765199746654370) (lf 15906726061) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12550758555) (lf 3309867) (lf 12550758555) (lf 12550758555))) (node (node (lf 99516339658901) (lf 16040714443) (lf 125356405981236) (lf 99516339658901)) (node (lf 10805805208) (lf 13134568226422340206660) (lf 10805805208) (lf 10805805208)) (node (lf 12819226791) (lf 1958065) (lf 12819226791) (lf 12819226791)) (node (lf 4228341815) (lf 3522881) (lf 4228341815) (lf 4228341815))) (node (node (lf 7969714099905612644488) (lf 121510599237829) (lf 1736788) (lf 7969714099905612644488)) (node (lf 99517413531813) (lf 57731139051561) (lf 99517413531813) (lf 99517413531813)) (node (lf 837769598329962642) (lf 210014640652350) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 55531042054213) (lf 3424613) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 147339658756124) (lf 110514274869385) (lf 3506557) (lf 147339658756124)) (node (lf 10537361557) (lf 122060556427418) (lf 10537361557) (lf 10537361557)) (node (lf 128104447385737) (lf 130857723322570) (lf 128104447385737) (lf 128104447385737)) (node (lf 101717107875993) (lf 3244303) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10403111059) (lf 7315628109) (lf 128653061865496) (lf 10403111059)) (node (lf 10805829783) (lf 14967062734) (lf 10805829783) (lf 10805829783)) (node (lf 7315365933) (lf 1957999) (lf 7315365933) (lf 7315365933)) (node (lf 33539064504365) (lf 3522869) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 810733705035423890) (lf 8781650092566125297862) (lf 109963377180726) (lf 810733705035423890)) (node (lf 1351843) (lf 127558718357668) (lf 1351843) (lf 1351843)) (node (lf 3288703017) (lf 974931) (lf 3288703017) (lf 3288703017)) (node (lf 1441185969646010416) (lf 3424585) (lf 1441185969646010416) (lf 1441185969646010416))) (node (node (lf 10404224882845128286226) (lf 120960776315028) (lf 1785946) (lf 10404224882845128286226)) (node (lf 810742502202319010) (lf 128108608659625) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1387141674136010772) (lf 3187075) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 125907571876035) (lf 3391851) (lf 125907571876035) (lf 125907571876035)))) (node (node (node (lf 13691617436) (lf 1663051) (lf 3408255) (lf 13691617436)) (node (lf 12684861589) (lf 761947) (lf 12684861589) (lf 12684861589)) (node (lf 8560118009301034107016) (lf 130857655943338) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12416622745) (lf 3227925) (lf 12416622745) (lf 12416622745))) (node (node (lf 29138736029715) (lf 14832738501) (lf 116559507521576) (lf 29138736029715)) (node (lf 14966579355) (lf 6376071201) (lf 14966579355) (lf 14966579355)) (node (lf 15906349229) (lf 16040943823) (lf 15906349229) (lf 15906349229)) (node (lf 499757) (lf 3359035) (lf 499757) (lf 499757))) (node (node (lf 100065759912082) (lf 6107603027) (lf 126456051843126) (lf 100065759912082)) (node (lf 29139809902627) (lf 131407143297191) (lf 29139809902627) (lf 29139809902627)) (node (lf 1532085) (lf 7986798647) (lf 1532085) (lf 1532085)) (node (lf 5033730115) (lf 3424597) (lf 5033730115) (lf 5033730115))) (node (node (lf 120409073885339) (lf 5973385289) (lf 126459138850916) (lf 120409073885339)) (node (lf 56628540153895) (lf 15638257833) (lf 56628540153895) (lf 56628540153895)) (node (lf 855785096552431766) (lf 3449251) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 125908377247941) (lf 3359091) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 1597587) (lf 127007083520195) (lf 3187075) (lf 1597587)) (node (lf 2214830107) (lf 14564270233) (lf 2214830107) (lf 2214830107)) (node (lf 127005875364007) (lf 1908905) (lf 127005875364007) (lf 127005875364007)) (node (lf 3825655833) (lf 3195149) (lf 3825655833) (lf 3825655833))) (node (node (lf 1695919) (lf 129206509461699) (lf 98966247473176) (lf 1695919)) (node (lf 2214846491) (lf 121510733455517) (lf 2214846491) (lf 2214846491)) (node (lf 129204227498147) (lf 13429720636300764741676) (lf 129204227498147) (lf 129204227498147)) (node (lf 12685107371) (lf 3244315) (lf 12685107371) (lf 12685107371))) (node (node (lf 10182836931263069331474) (lf 14027448519) (lf 100067638165556) (lf 10182836931263069331474)) (node (lf 270361) (lf 7181475939) (lf 270361) (lf 270361)) (node (lf 11879702695) (lf 1958125) (lf 11879702695) (lf 11879702695)) (node (lf 4228341815) (lf 3375425) (lf 4228341815) (lf 4228341815))) (node (node (lf 101715094462613) (lf 12544200349672429731860) (lf 126456320278586) (lf 101715094462613)) (node (lf 99517145063587) (lf 1908841) (lf 99517145063587) (lf 99517145063587)) (node (lf 1499283) (lf 25502253116) (lf 1499283) (lf 1499283)) (node (lf 1613893) (lf 3408225) (lf 1613893) (lf 1613893)))) (node (node (node (lf 13423018121) (lf 99135754527527676485877768) (lf 3416479) (lf 13423018121)) (node (lf 2214830101) (lf 12765570287955625000986) (lf 2214830101) (lf 2214830101)) (node (lf 26940786663461) (lf 13355938164705535475786) (lf 26940786663461) (lf 26940786663461)) (node (lf 31339638497305) (lf 3326221) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 5570256915) (lf 1053962173398221003) (lf 1245208) (lf 5570256915)) (node (lf 4228112411) (lf 778331) (lf 4228112411) (lf 4228112411)) (node (lf 1053937981860438178) (lf 130307900350669) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 855787295844155546) (lf 3375413) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 117108525703317) (lf 14966972615) (lf 126455917625396) (lf 117108525703317)) (node (lf 2885984291) (lf 13134550210374361710628) (lf 2885984291) (lf 2885984291)) (node (lf 16040452263) (lf 1941737) (lf 16040452263) (lf 16040452263)) (node (lf 4228309023) (lf 3547567) (lf 4228309023) (lf 4228309023))) (node (node (lf 7969822186296669536392) (lf 119311307415701) (lf 119860995244116) (lf 7969822186296669536392)) (node (lf 125905692598437) (lf 15638257893) (lf 125905692598437) (lf 125905692598437)) (node (lf 1482805) (lf 210014640521278) (lf 1482805) (lf 1482805)) (node (lf 55531042086981) (lf 3457381) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 1417373) (lf 128107668906181) (lf 3539325) (lf 1417373)) (node (lf 14832345243) (lf 120960977551514) (lf 14832345243) (lf 14832345243)) (node (lf 8560081976655523119240) (lf 130857723322538) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12416639145) (lf 3260687) (lf 12416639145) (lf 12416639145))) (node (node (lf 1237139) (lf 13758980293) (lf 98967321215016) (lf 1237139)) (node (lf 14966595743) (lf 14967062686) (lf 14966595743) (lf 14966595743)) (node (lf 15906218155) (lf 7449960551) (lf 15906218155) (lf 15906218155)) (node (lf 4094124085) (lf 3359031) (lf 4094124085) (lf 4094124085))) (node (node (lf 30238247673875) (lf 5436465225) (lf 116560447045686) (lf 30238247673875)) (node (lf 11476983971) (lf 1892455) (lf 11476983971) (lf 11476983971)) (node (lf 11879702697) (lf 203417570787410) (lf 11879702697) (lf 11879702697)) (node (lf 1441185969646010400) (lf 3211601) (lf 1441185969646010400) (lf 1441185969646010400))) (node (node (lf 10404368998033204142098) (lf 118761551593620) (lf 1867876) (lf 10404368998033204142098)) (node (lf 1026919682631049378) (lf 1908967) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 846777897163456660) (lf 3195139) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117111747289283) (lf 3309933) (lf 117111747289283) (lf 117111747289283)))) (node (node (node (lf 647199) (lf 120410282221763) (lf 3441023) (lf 647199)) (node (lf 14832345237) (lf 761941) (lf 14832345237) (lf 14832345237)) (node (lf 1400875) (lf 1941613) (lf 1400875) (lf 1400875)) (node (lf 12416524441) (lf 3227927) (lf 12416524441) (lf 12416524441))) (node (node (lf 46732801122323) (lf 15906480325) (lf 1376296) (lf 46732801122323)) (node (lf 14966579351) (lf 1585318752055656528) (lf 14966579351) (lf 14966579351)) (node (lf 7449485359) (lf 16040943791) (lf 7449485359) (lf 7449485359)) (node (lf 499741) (lf 3391803) (lf 499741) (lf 499741))) (node (node (lf 100066162565266) (lf 5704933443) (lf 128655075131446) (lf 100066162565266)) (node (lf 55528894275619) (lf 130857454854342) (lf 55528894275619) (lf 55528894275619)) (node (lf 1482915) (lf 1908953) (lf 1482915) (lf 1482915)) (node (lf 13356277955) (lf 3359067) (lf 13356277955) (lf 13356277955))) (node (node (lf 120407194820755) (lf 5973385241) (lf 128658162139236) (lf 120407194820755)) (node (lf 127004935774371) (lf 1908965) (lf 127004935774371) (lf 127004935774371)) (node (lf 1515577) (lf 3482023) (lf 1515577) (lf 1515577)) (node (lf 954875284611965122) (lf 3391859) (lf 954875284611965122) (lf 954875284611965122))))) (node (node (node (node (lf 1597603) (lf 127007486173379) (lf 3219847) (lf 1597603)) (node (lf 1946378261) (lf 119311240331416) (lf 1946378261) (lf 1946378261)) (node (lf 819750800968704162) (lf 15638012073) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 31339772715033) (lf 3244301) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 13825851550) (lf 129207314800843) (lf 100065759117336) (lf 13825851550)) (node (lf 4228128799) (lf 121510666272924) (lf 4228128799) (lf 4228128799)) (node (lf 129205167038635) (lf 15906726117) (lf 129205167038635) (lf 129205167038635)) (node (lf 12819325099) (lf 3277083) (lf 12819325099) (lf 12819325099))) (node (node (lf 10182981046451145187346) (lf 13893198023) (lf 102266661453876) (lf 10182981046451145187346)) (node (lf 88521357631641) (lf 7181492323) (lf 88521357631641) (lf 88521357631641)) (node (lf 11745452199) (lf 1958121) (lf 11745452199) (lf 11745452199)) (node (lf 516155) (lf 3408193) (lf 516155) (lf 516155))) (node (node (lf 119309428007063) (lf 12544200348022960848916) (lf 128655343566906) (lf 119309428007063)) (node (lf 125905424130211) (lf 57731273498697) (lf 125905424130211) (lf 125905424130211)) (node (lf 1532067) (lf 25502122044) (lf 1532067) (lf 1532067)) (node (lf 46734412128323) (lf 3490145) (lf 46734412128323) (lf 46734412128323)))) (node (node (node (lf 13423149193) (lf 99135754527527676485861384) (lf 3441021) (lf 13423149193)) (node (lf 4093911069) (lf 122610379350219) (lf 4093911069) (lf 4093911069)) (node (lf 101716705222823) (lf 130307900137643) (lf 101716705222823) (lf 101716705222823)) (node (lf 3825541145) (lf 3162383) (lf 3825541145) (lf 3825541145))) (node (node (lf 10403094675) (lf 5167996997) (lf 125354526933016) (lf 10403094675)) (node (lf 6375596059) (lf 778319) (lf 6375596059) (lf 6375596059)) (node (lf 7315234859) (lf 15906676941) (lf 7315234859) (lf 7315234859)) (node (lf 4094124085) (lf 3391797) (lf 4094124085) (lf 4094124085))) (node (node (lf 117110136316053) (lf 16040714439) (lf 128654940913716) (lf 117110136316053)) (node (lf 6644129827) (lf 129757943210180) (lf 6644129827) (lf 6644129827)) (node (lf 16040583343) (lf 1941713) (lf 16040583343) (lf 16040583343)) (node (lf 105015844126878) (lf 3178821) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 7969822190145161560200) (lf 121510330671253) (lf 125358553464916) (lf 7969822190145161560200)) (node (lf 125906229469349) (lf 15638257893) (lf 125906229469349) (lf 125906229469349)) (node (lf 1387141674337476644) (lf 1720439936224313406) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 11953940561512800755778) (lf 3424615) (lf 11953940561512800755778) (lf 11953940561512800755778)))) (node (node (node (lf 1679517) (lf 8560262142083443769540) (lf 3359103) (lf 1679517)) (node (lf 10805813397) (lf 122060489179290) (lf 10805813397) (lf 10805813397)) (node (lf 8560118005452542083208) (lf 1071986469458493610) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12416639129) (lf 3293455) (lf 12416639129) (lf 12416639129))) (node (node (lf 1269907) (lf 14832738507) (lf 100066832859176) (lf 1269907)) (node (lf 10671579287) (lf 14966964382) (lf 10671579287) (lf 10671579287)) (node (lf 11879686309) (lf 7449960495) (lf 11879686309) (lf 11879686309)) (node (lf 4094124077) (lf 3408183) (lf 4094124077) (lf 4094124077))) (node (node (lf 1252017190694215698) (lf 5436448841) (lf 1490998) (lf 1252017190694215698)) (node (lf 1368227) (lf 108203214782563847118798886) (lf 1368227) (lf 1368227)) (node (lf 11879686313) (lf 974951) (lf 11879686313) (lf 11879686313)) (node (lf 1441185969377509408) (lf 3375445) (lf 1441185969377509408) (lf 1441185969377509408))) (node (node (lf 102815008792731) (lf 120960574849172) (lf 1884262) (lf 102815008792731)) (node (lf 1368103) (lf 15638257833) (lf 1368103) (lf 1368103)) (node (lf 11437512784544570728486) (lf 3219847) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 125908377182403) (lf 3342701) (lf 125908377182403) (lf 125908377182403)))) (node (node (node (lf 148439304618014) (lf 129206375243971) (lf 3506559) (lf 148439304618014)) (node (lf 14832607389) (lf 761933) (lf 14832607389) (lf 14832607389)) (node (lf 58827831894059) (lf 7315742821) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531963) (lf 3424537) (lf 1531963) (lf 1531963))) (node (node (lf 29139004497941) (lf 15906611405) (lf 125355600674856) (lf 29139004497941)) (node (lf 14966841503) (lf 1585318752055656480) (lf 14966841503) (lf 14966841503)) (node (lf 7449468971) (lf 16040911055) (lf 7449468971) (lf 7449468971)) (node (lf 4094074909) (lf 3440955) (lf 4094074909) (lf 4094074909))) (node (node (lf 1253401) (lf 5704933395) (lf 116560715481146) (lf 1253401)) (node (lf 29140078370853) (lf 130857454854310) (lf 29140078370853) (lf 29140078370853)) (node (lf 1482899) (lf 1777849) (lf 1482899) (lf 1482899)) (node (lf 13624713411) (lf 3391835) (lf 13624713411) (lf 13624713411))) (node (node (lf 120409073901723) (lf 5973286937) (lf 128658296356966) (lf 120409073901723)) (node (lf 100617059377319) (lf 15638241481) (lf 100617059377319) (lf 100617059377319)) (node (lf 3825655861) (lf 3547567) (lf 3825655861) (lf 3825655861)) (node (lf 1026932878649893058) (lf 3424627) (lf 1026932878649893058) (lf 1026932878649893058))))) (node (node (node (node (lf 13020446866) (lf 113263121064130) (lf 3375485) (lf 13020446866)) (node (lf 4093878299) (lf 1794139) (lf 4093878299) (lf 4093878299)) (node (lf 1035927981531652258) (lf 1925227) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 3825639465) (lf 3260685) (lf 3825639465) (lf 3825639465))) (node (node (lf 1812111379) (lf 129207314768067) (lf 102264782405656) (lf 1812111379)) (node (lf 6375612447) (lf 121510263619740) (lf 6375612447) (lf 6375612447)) (node (lf 129205167055019) (lf 15906726093) (lf 129205167055019) (lf 129205167055019)) (node (lf 12819325083) (lf 3309861) (lf 12819325083) (lf 12819325083))) (node (node (lf 117110136283283) (lf 14966972619) (lf 1474612) (lf 117110136283283)) (node (lf 10805821596) (lf 1876069) (lf 10805821596) (lf 10805821596)) (node (lf 16040452267) (lf 1958097) (lf 16040452267) (lf 16040452267)) (node (lf 516151) (lf 3440961) (lf 516151) (lf 516151))) (node (node (lf 6789122479188201341064) (lf 12544200349672429617172) (lf 1638472) (lf 6789122479188201341064)) (node (lf 125906229436579) (lf 57731273498665) (lf 125906229436579) (lf 125906229436579)) (node (lf 1532051) (lf 210014640652382) (lf 1532051) (lf 1532051)) (node (lf 55530505183301) (lf 3514795) (lf 55530505183301) (lf 55530505183301)))) (node (node (node (lf 368669) (lf 114912455614661) (lf 3473789) (lf 368669)) (node (lf 6241394717) (lf 122060556427466) (lf 6241394717) (lf 6241394717)) (node (lf 101716168335497) (lf 131407411765419) (lf 101716168335497) (lf 101716168335497)) (node (lf 12416639157) (lf 3211535) (lf 12416639157) (lf 12416639157))) (node (node (lf 1220755) (lf 7315497035) (lf 126454038577176) (lf 1220755)) (node (lf 10805829787) (lf 778271) (lf 10805829787) (lf 10805829787)) (node (lf 7315267629) (lf 15906676909) (lf 7315267629) (lf 7315267629)) (node (lf 499771) (lf 3424565) (lf 499771) (lf 499771))) (node (node (lf 117110136348821) (lf 16040845519) (lf 102266795671606) (lf 117110136348821)) (node (lf 11208532131) (lf 129757943210148) (lf 11208532131) (lf 11208532131)) (node (lf 3288719401) (lf 1071986469257216176) (lf 3288719401) (lf 3288719401)) (node (lf 105015575691422) (lf 3342663) (lf 105015575691422) (lf 105015575691422))) (node (node (lf 1269787) (lf 120960776315076) (lf 128657088397396) (lf 1269787)) (node (lf 125906229502117) (lf 128108608659657) (lf 125906229502117) (lf 125906229502117)) (node (lf 1387141674337476628) (lf 3162371) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 117111478853827) (lf 3359083) (lf 117111478853827) (lf 117111478853827)))) (node (node (node (lf 1679533) (lf 8560262142083443769480) (lf 3383707) (lf 1679533)) (node (lf 14832378013) (lf 1810525) (lf 14832378013) (lf 14832378013)) (node (lf 8560118009301034123400) (lf 129758144315562) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12416622761) (lf 3195157) (lf 12416622761) (lf 12416622761))) (node (node (lf 1220629) (lf 14832771277) (lf 102265856147496) (lf 1220629)) (node (lf 12819095707) (lf 6376104017) (lf 12819095707) (lf 12819095707)) (node (lf 15906218149) (lf 16040943847) (lf 15906218149) (lf 15906218149)) (node (lf 499765) (lf 3424567) (lf 499765) (lf 499765))) (node (node (lf 100615985504407) (lf 1513254010252525640) (lf 125356540198966) (lf 100615985504407)) (node (lf 1351717) (lf 131407277777095) (lf 1351717) (lf 1351717)) (node (lf 1499317) (lf 974903) (lf 1499317) (lf 1499317)) (node (lf 4765294659) (lf 3391829) (lf 4765294659) (lf 4765294659))) (node (node (lf 120407194837147) (lf 1777753) (lf 1917034) (lf 120407194837147)) (node (lf 30239321546787) (lf 15638257865) (lf 30239321546787) (lf 30239321546787)) (node (lf 11437512784544570728470) (lf 3326211) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 125908377215173) (lf 3285391) (lf 125908377215173) (lf 125908377215173)))) (node (node (node (lf 1433759) (lf 129207314784459) (lf 3539327) (lf 1433759)) (node (lf 8117414157133615939732) (lf 761885) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58827831861283) (lf 7315693645) (lf 58827831861283) (lf 58827831861283)) (node (lf 1414164371881812010) (lf 3162395) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 46732801155093) (lf 7449731147) (lf 126455112319016) (lf 46732801155093)) (node (lf 8191210140627843104918) (lf 1585318751787155488) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7449468967) (lf 16040911023) (lf 7449468967) (lf 7449468967)) (node (lf 103915929829532) (lf 3522875) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 18143619768341) (lf 1744981) (lf 1523770) (lf 18143619768341)) (node (lf 55528894308389) (lf 127558852591782) (lf 55528894308389) (lf 55528894308389)) (node (lf 1532087) (lf 15571026104) (lf 1532087) (lf 1532087)) (node (lf 13624729795) (lf 3318163) (lf 13624729795) (lf 13624729795))) (node (node (lf 120409073868947) (lf 14564368585) (lf 120409073868947) (lf 120409073868947)) (node (lf 127005338443943) (lf 15638241449) (lf 127005338443943) (lf 127005338443943)) (node (lf 31339772813337) (lf 3383707) (lf 31339772813337) (lf 31339772813337)) (node (lf 1026937276964864197) (lf 3252619) (lf 1026937276964864197) (lf 1026937276964864197))))))
set_option maxRecDepth 524288 in
private def p1813304 : Prog := (q (q (ReplayFast.packedGroup 6 0x123422a41d585e60d7a0dec18d04a9062e13e820081b3003c22340cd831a030c0ea40ad83ba08cc0fe408384ae09d2022c1c5019900761d7816e80370a0c17e400f887606cc00d81c5008a11a414d84d5080e0dfc20a81a106d609041b480ad080e0dfc0cf813d034210341d7801d070e12241d483a5001e097412d807301b20dca01ec4b702dd00e614d8468803706cc12f808305560abc0e28039030e06f400d840d080e0ebc1bf816f0736068201cc18b007a0aac01c408384be0714022808306d50bde14182f6857f0afc1474335864a0b32184c1c5035b06b427b4083830e020a15fc0b90525095e048802d00a108360488274840300241058201041906d61188374825b06d41b1812d033d09560e281b1835e033606181d281530a6c235404585320aac26a84c106d5006e0de81b309aa0d8c14b829d072206c41b5841b083210741ce83af07760f940b781a1006e009c138827706ea0e1406683d30732006c05480a304aa01120d8c1b1037b06cc0de4255857e01840048256837b06f42068407075e0dfc281403d837a12dc01e4039855a0abc0d981b1081a101c1d7837f082a05bc0d0819f06d200e41c741b1855a0abc0d984d506c60a741c88375071212241f981b106d2106c20c83af077603340d041b183660cd409e819f06460ef41d783dc82e30a7412a4121850210aa06ec1f704dd03360d8816f06ee009c1d28072801f103420383af06a60dfc0d0819f019a0c24090800f01ba01cc01d8170872306c409683b907550dce0208170827f0e342448381027e0dca12dc25b04ba0dca069c0d3025107960378290827f096c0f2826080ab05dc09f839100a906c60d880dd02d9048e09183128a0705bc04281a08a03002410644ff85d60b3a041c41f06fa10641dd841b075e07140d68082871f04f41c7439b804e0e6a27ec24709cd13ee19b82da89970e4c20f440583d20f64130436f84b609741b7437184f60dc2100c1d70401095612a82ba81e30b44166813701e10f3e07c840487470df420f408382de068427b81d30106009c051839b80e601141cc83a2872f0934103439187360e42000c001079d010e2448397008510d60d683c0882f0aac23843fd88020ff2205c319026604a2202c2c506aa132a200c1c506d50ffe161831d05910ff625f844e85670d5c0e4836a85630acc01082b086970d141a58310817702ec02d43fb87f610d40c1842087f706340c0842487f30a6423843f787be0a9413743df84e6026c13743dd81be128a1edc27f05ef0bdc1af43c1830e037c0b6416382c2058c00342fd85fa0d7a099c31102660c62008c3c1002100061e08000803b0f7c00e438787ee0e1a1bbc3f706ed0e6e1ff839a87330ffc1cc4397880a0e5a1a9c40106a50f2e20583fa877f102c1ee43bb88160eea1c5c41707150e5620b83da87270f2c1df435387fa0d4a1c5c3f906a500761ca801c870f0e4c00e4011871600421c2c38500210dde1c3801080030ddc000417f847a006202fc17f00bd072e1ab81ca89cf08cc27344f985fe0d7a27bc0c30312074a27ac09d054e005c0df44f382da0ebe20083ae87e3102c1f8432b86560c4411982cc864f0c9c1948018871b0e3400e41bd853e06f41b2413f828204fc0ba41cb83960abc1b5403d807a06f40b7438980220f7c1c4446b853211aa1b9c373000113c601b816e89df0a641b044b986660d9a197c32f097113b61ab84548487081c121824d069d073605e81cc89d706bc23244e9830211f60e1817487f70fec1a9440384f209641e44169800600140b442c385820b0c23e438d88060e32273c1dd0451139618e8360896b12d413043d988020f621f4c40107d10e76200839c89c70bec1af43d188020f4201ac0350101138617682dc89bf06dc1b244dd81da0bc416844db838a0da21c8c39100390f9e17582cc87cb0f9c1f244d9844e12440d4829489af07d416bc2cd05ae078226ac1b306c90ec620983b102d9134e260836689a3030c15e44cf88360ede20083b6899b106c1f6c40107d90f260f4826086fb0df41e44487890e0fa2265c33305a9079e0f382c889930c741b1448f84b609742474373880a0dca1c1c38300390e061c0801086e300fc131436f86e20dba263c101022d127619f849c898b0c6c16644c386c2130620a8406897f0d5c25ec1c706d512ee0d981a087af0f5c20583e289730cb400c44b7890e0eba25ac48707b112ce08082dc896310541f04149829200921e1c29905790eb620583ac87670ecc20b83c2873f100c1cf44af860a1292120c36b04820da21c7c01d00e60e3c1d0c405074112b60d783648813102c20444ab86620b72254c22705290ec61be83b0894f102c1eb44a5832e0d7a20ac41708290ee60cf837f86fe0ee2251c1b302d90de60f482ca80bf105420d837f06f20eac1e183b702de074c02f817689430b44167823b065e006224cc24d0931127e1268024893b0cf4012449b866e0c62185c2c3063a0c2a1f7c2c3063a122c1858407082e0fba24cc14d00490fae03f829086f70dec1f5449782ca12560b380068927087c00c4383871e0dd6008837507050dbe1b780008923089c18b448f800200441b78403070112361ab81c906d1122e0db8362844308840f04489871e0072243c379081912160ee8310890703ec16f448182020b7a23fc04d04e5) (q (ReplayFast.packedGroup 6 0x29a05dc01301750b0e01c84ad08bd0aee0d8845e83ef07dc150429f87020dbc1c5404184ce0984020848e84db089c09941bb80f20a52052c2a1014906e615682af09120dd414f81bb06c905460a881b883d707ac18f82c881630fc420484e501620c2a05dc04f017508e60d9819e83ff0a8414841c9882a11d40b8847681f3130c1b440bb854209d2059c291051e01e410d801881630a5c10c828e815f089419c8310802f005c1ff401585e60052018c02500fa0a5200ac031002a08e40594081887203e4229406989be1132018c0b1002a08e417d82c50a5e000c1808303001a02b413682a304d20a5c0f182e3052a07fc15d8031010202bc03481c902ae0b0c27580ba8577057c15d41ff85f60c04056834a81770b1422284c10a6d02ce17d83c88163005417d8239060207fc13682a304d214bc0018303001a0bcc15481e305c602c416a845b02ae02ec059806908f10b56154815f05a902c600a828d0695005600a81dd051e00540ee83cf06020bec058853f03fd02c61ad80b088f307240ab845a816300540ee80a7079e0bec058445b858a124c20d8478879f00540ee815f014e078c179830305f60aa417182d582b20f3c1d2849308360d9c22c845b05a911e629c836688af12fc22b445b836e145222cc4bf08b5029e15f80a70a69112e18e8476887f0ccc23b4015892e00521f6c1c708b10aee15d83cf88ae071c1e7432d853611ba16ac32d090e132215dc475087611dc16a8454802b0bec180852f015a00520e4c2c50392135429b41c98836107c1f483ed06fa0aec220832d08ae07241e7403588f210fc21a844a802b005411c80348a7f005401a453d88ce09e4234403585260afc01a45098a1212b229dc4ad0982136a274c0f909d111161b281af09be1112232c1af036e1112220c465088206f4218453986d613ae27583330a71117614d845c8a730714231453789b6117a053c225014d14d60a380248a67070c22941478622051c18b421380f6001a058c21305e202c41384531838e113a091c07700f600640918006816302e4016406b80da0574058806a83fb02b40fe8239051d13ae0e2846484270a3c109802109cd1186230836509ca13aa297c2fb060207f2296c125062d14a605e852884b706bc12d44d58a3611da12dc4d504b6067a230c4ad08c10b0e06c846508c20c74161452b82ba001a294c021016e139c14a4527806a0a521e4c30103fd0b0e1618361081a101c1f4841505920f241b443eb87d6001a109c28f052202b401682128a4b0fac291828e8577118c15d8436846708cc0ee81fa8a47077400345158a2a112a217c42f080114860ed8206812309e4233407f80fe001a016c02d0121133600f8023056911ee0db8448885f0e8c0de43cf887a11e423d845702e213341e7409181220202109c21304e106b6231844b035a10ba287c0d908bd12d614d846c89270fa423982c305960cb422680df08810f2623d833308f10b161aa847485870b0c23d82c508f109ee234827b08550e9622a835908e90bc612384e705250bbe12c847081c7038c28741e585e20b720e9c351079105e60f484b481bb0bbc06e411384b60682028c27307be014202bc05702f1035625681a1052e0792068c0d501a2044a0dac15d025f056c00340a585220a3c03c8492811f06dc1e3840d08360e940e9848b09be04bc052808f0369147e182827f03260d7a28ec2dd072e0b7a28dc33308e903de0c080f704a50cee19c833b00490a8615182a100311466026809704e107de09c813702e505fe12a83ab03a104a618b8311028e04a206ec1f701ba0b3416883df02fd145e17c82dc816b05940034031816a00c228ac3330899144e1b084c1097d144626d84c103a1143e07d81148207040c16e450d89a61392285c1d10a13130420042d586660b52114c2350451024e14a828f012602021ffc013054d00c60188080870b060c0e181b086e309ec061838506e1052e0a58024875300fc215437b85ca0dea1c9c35707510cb618383fe84a70d5c1c941f9865a07e20b8c33304a5051619f817081a70514069401b832a006a283c17d02d9120e10384828a0b071c1e9437b85820dea281c00300a10fd614d836085cf0a040ea403f831200fa16ac357038e0b0417380f907ea0b5227bc2990986131615584be86c70d840f184c483a306bc1b141b983720742246c227051d11ae1788480881f0eac0e943f5899a0da21bdc29b03d20b241bd840f06c10f7606a810487af013413842bb889e0f3c232425386aa0da20f3c2f9094905c617a80ff81fe0b7209dc31f03cd02360b882bb057a094c0468382814b0da412080a502761222008c01107ea0c8a123c24705210f4e0be8174877b027404981aa847708ec0fe439986820e621b9c2f906e5029e147824f0621029605280a706d50ee61aa80d8875710241e241cf853613520a6c14d039d0ea60db81c702fa106c20f83af076e0df40b681750217042c1d2c1b703a102c6058805a87370be41af403f836e00fc14d816f82de0ebc20684de807b00f41b14399824e0c4a1c9c1c702e90e4605e80b903550e3e16d838785be0cfc08240c780da01ac05880c6870b0f5c15e4247848e0a4a059c0b3018d05fe09b817e86ef03b416743738202064c08a42fd866e0b720fcc1f907cd09f620383950511096e1c984128403) (ReplayFast.packedGroup 6 0x76c003405583b60e3a018c05b00aa005c01480a90062105c23984690856115405784bf0a7a119c202841a80b7015400b80a9082e017413d84ed01860af41f08415097a115202ac05500b602bc215803908be0fec0724055809213b422a843b08be01540c284690536039202ac45508d2117c12e829b058614ec2848181081a0ab415783b700a9016e014804f8a7a11cc01c846908ce05e41614049838a14c2018c2ef08d100a60ad81570a56013c0ed84dd05e60b341a184e1020a03d418d8029009207540bd8199099a016c018846905360fd411b824b0819016e22a84f708e1013e179813304520912024c2f30a56013c014828506ba14f4276800309ba0b34122800d065e0d0c024815909c2041400f84cd00b6019c06080930152105c15e83e1082a0ff2027c1f10406137412240298a560bcc01481f903ea00641ef804f017609dc1408275082e0a5c0ac815709da0ff420e83e5049f1344215424b89da0edc23e845e848b0e1c0994237884a0394227422986860dda01ec1b70079089626d853106d1088622184250612113a10fc0cf0a3900760db801c80db013c0cc82810a3201b20b6c3fd09821112085c1b7038e137c0478413075e0edc1be816d0216094a0e8c1d108bd044e22f811308a904ce17582da81a7089424d81330696034c16e41238202079206ac1af01a9024e0ef8092816f02dc08cc295048a077c01f4077891a0a3c148821f00ee0c9c091408381060a42074c15501d2046203dc07b007d0866241800683ef088401241eb83ea125a0ddc2f104dd06c60ef82da82ef081c16d4153830e10820a5c1b702ed05260d8842a802b0a041eb804d033207dc140819908fe00541af412984fe12ba056c0ad063100d601a8462817b081c14f40af83320bda00bc165003600c417981490552005c19b80af02ce001c11382bf06220a5c18d815f016b130c25f8454815f02d40124017803605640188153003e059c00380af03be0afc00b84f502560e42057c01b0062054c03e80bd02be13b4179815902920aa416d814b06620a4c10c84fd015e0d9c20c840907e204a40f5415385e60ad40a4c24b049e0b6a0a1c4ed09a502d61a0812703760c6203cc12506520c4a018c16500360bcc018833d04920b6c14a820500fd00c6018801b05e602d403e807902b214a414a81670432001c0ef82db066208a4057c2f306860b3203cc01b05e602bc00d80b500fa01e205ac29f0292126416e407983760a52018c16700360bcc018833d05b6081405a403182ca059c00d82f302a6001c141814b03be00c414a833f00f20b741538143047a08dc1a74283851e0a4403e8283053d054e0b38153064e001c03c84a88297005c00d82f305be0b6c19f814b025601f40ac84f503550886102822082a7054c1cc8024853f0b7c0a582da8507077c00342498492091416d424d85ba093416f41c38102070a120c1cb063108a623b844707de11ca0fdc00501e1072e0b281bb844e125209bc2d1026e0b320bbc17d02dd054e24b8041803e008402040fd82a603f408b412985360d8426f8069063a1122076c0ed07da0daa077c1b700bd03b6094845880d70bfc0cb80ec807f0a541148290803701ac0ac801a8053004c07784a0803711a42238475005201ac162803909be06dc20683af007e10ac0bb8331087e0bec09d832506560b3c24281fb01ae006c283845482ef00e426f8407082a0da40e3815f08a904ee17d833481b70a0c182831e8083089c0184029888e0b14234803908ea11cc26f82c1081a101c1f483d9076e105401f842b005211540ca81070a7a119c0f482e506f604ec165832101b60102014c1c702fa06ec0e5817706d2090401480548377071c0be829e820f0a0c180835e815f08940dd80ae81db03b40ad8119022a050c083430b82ae111a12ac385085508ce20c840083870624212412986aa12e2075c35909d1039e0e284db099612ea039c39f00e5039625683ab04a902060be8183084501ae23a845f00d6020418580e501ce11a4162829b087e14ea073c325059a0b3c11980ef01ce04a2072c30b058a0204035845f01b2070c19282cd059e08cc07580e502510c2e22f806b06160ce4141819906bd0ce6185815708d210ac14d84ad08260df41c284548617117c162806b01b20b8c141831e8387070c16142e385c611a2019c03300b10b560ab845483d711b4185846e810307ac162808108e90a7e1a9808e81030204234829b0a1e064c0cd829e810305ec0c7819703320a7c22e829b0101007600e808e83d711d416a806b06be0b1423481eb05060b8a16ac47500720b14035835f05aa0cb60ab829e8387101c20a81c283d707ac22f431f83360d7a14fc29f08bd0b8e1d4844685ab117c14181eb88d207140f540818a6610e42148081076606f214fc1c508aa12b4209842b06fa060c0d841eb88ce11cc17281af03d501ae23a829f06060c0422f8355001a03640ab806b06aa10ec22a842b037a0ecc274406b809a0664140806a853f0bec239830105c6117c2338355035e07140f58468838711dc1998536822706bc0e881c3022504ce1128132810302040ba8452805b0a440168274815f0c9c05741eb85820a6c1b2840d07d207ac203837f07b209e40f4837906f6099c19081a1033e0214065829e8593118422e84b5065a0c740e840a7844e))) (q (q (ReplayFast.packedGroup 6 0x10c06880a1080e018c14080c9017e070407c81c906620bcc16d406380e609ca021c0030502018c02180cc8083125c0208227057e0a84092852d02720e42031c06500c609ca050c0d106c101ce01b807308a90266002801f054204ac13a8391013206fa044c07d003e059404482a103fe0afc0f58275092e086c1138019025602641c8408983d60bec09b4073803a111a01ac32501c900ae0f583e705a20c6c06b80a88053058c0ef834303b60b5a007c3bb0812122c0e2831b0472046c00782c701a2039400d840909160c6c1dd81c50472046c00782c701a203941d6843502d6067401480bb006900a60e283bb0812122c00782c701a200a406a82a9097601bc26f8297048e0a1c18d8239023603940448231025a0eb40d9816b033a0c0c1628401083e0df40618281056a06b405082c107960e04015807281870d7c138817b09e100a620483f909bd003e204848b0776071409684df046212ec04483ad00520e241f98323060e034418d84a301ae13fc11c83a70196038408482c5001d00a60b5817b030e03dc0148439018610f414084e280531024245831b01ee06240be817b060600a407980b308a503ce06d80b308da03cc00d4029884a10a42168121005103de20481ce81e711ac09183e703b60e5a074c303002a002c07440f18a4a13f414940ed88be06cc0b740cd888e1154066843a81bb09fc06e406d832a02ca028c199050201b402840e5866e0c4a067c0f105a20b34067834309c1038e04c81aa81bf0be425940d3881e0d92004c18f001103462258472818f065417b40b98502140a05bc193008502ce140835e815305ac072401d86ae0072047c33701a502361d280ec80ab001402a4031809e00c202cc4d9092d000e001805881030f9415e407b83960a4a034c18101be023c0db84f280cf06dc26f84b70781014602680c6805f146c003c04f008e015c003827f001601441ae82f9005d016e17c819301ed0146023805701ea0404223803d08aa13b412983b7038e023a01ec081084a0624221402f822e0454033815501e5001e0178331008e0be41cd819303ce015c19e849d000e00f416f805b0a3900f6276803d055202e40a18051052e06ea028c36500d2143423d403d81f600f403d82950a46014201ec07d01c5001e01782f907360d1c003810f05b2085a003c2f9008e00bc1a3808d0692127402b81e705be00f403d800700a20844068403d85f2011c017839b068e023424e81930662079c15480b903760a5c24b84ed009202a4222402f808e0e6c0c9817b03ce0be402b803d05ba0b6c07a80fb021a080c003802f041e0d3c18d816703a20124276840d08260edc1be80b2805f001c0178272807b0be407f804705f20e6c0f3805702f60b7416d810d007a0084103805b8a42016a01ec025040a090c18d823b04e600dc01e844680af0a040cd839a808f006c17c80570966005c02382a909da02da023c01700360be40278057008e01bc08c810b05c102de05b83fc821703d427680490592103422a83b707a6111a023c04708e5038e010807b02d2086202bc0e30036005c198833f093a015c2768225016f106420482c880af0be408080570902073405b40f786e6131c09a80f281c7038c171407b8006008403d40e5891606dc0e183b081c7013c00d40cd830e0d5c08540c38186054c21140c38312063421940bb877210da059c1750441015e0c88056815f093416f851d0a4207ea054c407082a0db204ec04b013a09c2049c29904fa13ba046c20303de0852030c10105ea0bf202ec0530119016e001805080a70d9c0a0836a803b071c0be801c809f065c004404386060d7a018c009031e00c2014c19309f100060ac8009031e06640bd8043000200a4179836108c20c6c27d8337036a077c188404388260df4215804905750026004846900b6014c014800103aa002413b816b00c201740578473055e0ab423382c308be013c0f4840d080e07140d7835104ba0f6420a837f09b606840cf8267010a04f4021406180020cb402dc0530012005c20b4053805200040ea800904ee056422f82c30a1210441a883e5009e02bc127400982ae0b9c1ed800b05e6002407180e903aa000402d82a9082e0a8422a812103060394029845e80b7055c0ea82e704ee000422a824f096212fa004c00103aa0b9c0048157082e09dc2388455049e12c4262400985ce0bcc00080290012016c198833702b2055c02484ed06d2106420f840906fa1104272847280b70574097800505b60b740ed82050176016c15a81590a4d016e00f8157020900261ed82f3001206c41248176801300a40ea833702b20022000c15700010026239843b024211dc22f818d063a05fa000c00105e6129400482810071002622a81590011014e05983ea80130024024842b08be060c15d8299078a11c420483bb01a9002627682a9097e0ac41548297005210642048009085a056421381af0a16132418d8431014e06d2004c41f06fa071c0c181590575000614b803100020022023c09308ed0026179827104de056c023805a800300c401484ed05020b4c1fd8455053a09fc13b81c708e610ec090846705d202a415b82ad00020f1c2068151019a053c0dc40018012030c1ce83b707a2018407b820b0a02062c02981d7000102a6217815908bd024e18e811280cf001428e405b871e) (ReplayFast.packedGroup 6 0x57c001809b0096025400d80330061000e0178013092e000c0ee830f077a09d2001c15f005e004c0018281006609dc18b803508e2068c0a3833109da0ac420b8037013e03041b38043083900de134809700c602fc24f4003805e004c24b8317006a09c414b8097000600c615880bf0675000e0ac801302be000c018834506bd00c60cd80cc805b125c0ee852c802700c40d48497005e00d4093812502be004c1888485043a088c00c802507be0a0401982b1017e025c04a82748027125c00981db0062049c01d8025035200bc01a815f007209d41378281006600b401b4039892e004c0ed8031024e00ec01281a9005e00d4092815f047a00e400c8281012e011a009c031024e00ec012830d063606a40d18497005e00d4092815f03c207cc00c8013052e002405a4047806600da009c047018a004a023c4710066011c1388095006d011e13b826b0012027c06084ef0822010e1f283c28077010418d849702be115401d81db04ea0a5c0048512807700c41868035007501060ac815f00e500ee1a682b104a100e613783f7047a08d41884037856202fa01ac127024a001415080250352091a018c241006a00c40178159092e0c640ee826f0502140c12b80e2806b00bc1de8037054900c601a8031006f08f411a8314806300bc01a83bd006100d6138827504fe07ac056403180f20062017c1a7034a00bc18c8343062d00be24b8159005e11c40e0815f08aa077401a826f04e60a5c01b8030806b057c2768277050200241b5841d07ca0a6412740318296111a017c00502be053403d82a104da125a015c0570085009e13780b904e90076124822a8037029c24b4017803a00dc138401188d2002e00582c505e6005c013829b0022002c1a8825f0012111c21d84df06e2019c206842b08e60f64063803b019d005e14d80110016097c18180b704ee0b140308029008e0284238840d08220aac1ec83e508e6093c0e980c708cd002e008829b002e11c415585090015005e008829b04be006c00b803108be036429d80410055009e0ab801189da097c0088471002e006c14d8031001205b2008c02708360f6420c8259002200bc14d825f00720bec14d840906c5009e1558259002200bc14d8035004e024413081e302760232013c02f002200d412c82c704be0a6c276802706360f9c01dc1e3007314f413040278556014c1b3836b04b20a6c2778093080e08fc1ca828b01560e3424483cd07421154159802704ca098c0ec822d04f207b2013c027010a01c201ac2ab04b2097c14d83d507b20e54206836106ca00e41ab8035074900e6098828b010e0a24117836b06ce014c055823f07050046017846708e60a6c017803b08e200e420683d904f2074c12f802f007611c400b8049002200241b5403b80220a6c12c82ab08ae016413c840307aa129c1ec839507c6103414582bd06c20d9401d80a302620e9402e4059898a114201dc25f0536131401a4011853610642048039002211c201ac031006900e612f83650036005c018846480230a6c20c840901420c1c1b2836102620efc12c82ab05120a2c117808700220a6c20d83d90806119a017c25f005e006a01ac4df088500be017825f053600c4066402f805e036c1d4402f84be006c0188446805b0254064402b803601840234029896600a4235400b82be117a004c4170056117c004845509da00d4181800b0002111c00783b50832141410080f506620bf40f2802f08ed002e01a830300121154015845f003601940058447001e0f1412a400b806a0c0c00d8065001213b4015845f0552065c09480e900160a84035803902b612340ff81fd042600b201cc47701a200bc28840358056117c004845509da10ec06c800108ea03ac1da84090776071415480d4801300ac22f81c5055200ec21d803908ee01641798009011e0cdc2238103004a01dc14b825b00ce046c01a847280b30b140ab80d8807300ac22f81c500b200ec21d802b08be07141798009088e00e4007818700da0f140a4403b860600ec00d80610202001c28b802905bd00ee0c983030056117c0e280650a3e002c07e803b00c20b140b0845f0552058c0ab84a9044e111c037840b0662039a01dc30300ca147c00584770076016623a81710832003c185403b83260c0c263834901bd00ae0af801700761154276805908ea0bcc000844700d20194015800680d3111c179843b00d207ac0674069838e01a4239405988aa071c2768017007611dc154833302e21064058847305f6056422a844700fa0e4c059819b087500ee15480a50652016201cc43b002e117c23281c508d2111c01c81cf055e0ab4007818701da034c12d840d078a0544045803b0572047408f83d9027d01f622a81c7088e03bc215404382c2010a032c19b0165018e0f084968047087c167401f8046007c05e405b80460f74126404380b6147c00540418662048a010c4c5099e094a009c04b013d00160ac8041092e0014044807d003e010c154815f0026008420c840900c603c41374063852e0282010c4ed08b202341b3802f00c5004e24b80050082007c021815f09da0aa4044802104fe0a0400982bf052e09a405081e1080e082420a800706ce018e08282f30955004e020849700420a3427382750132004c281404380fa0104044849700420a4414a8119052e0a8c273815f09da)) (q (ReplayFast.packedGroup 4 0x2cc140804d002a00340888173036a027401a400180020b1416a842b0306000c22f81af001201141d184008007057c22a81c7000a0e940018419081200440ac844709be06dc14b805f0242005a001c00502be000c004808c800b057c008800702b2001418d801301ba0bb41f381f5004602bc00f81048027001400180d0800b057c17980070022000c0098471000a059402d82b5003201fc01f40198022057c0098471000a001c179805b00360ad4059849d02b2015416e808301ea0a5c00c83608037057c008800708aa0bcc1ae801b00aa002413782970a25006e0af80070022001400182f302ca016c012807f099a00fa009c15f02b2004c00380cc80270a1c1fc4007809e00440018013000a001c0f5814503ee125a009c0130006057c22a847101a213da00cc40d076e057c01e825308a9004e238801100ae057c22a82f9000607e400e801301ea00f4010401381ba138428e834309ad000e0058469092e000c01781a900260c5c0ee8019077a083200cc0030352004c18b81dd043a006c0ac82a5004d004e1938013000601d419d400380260d0c24b8003008200641398275050200c200cc1f3005a0062018c277003600240af803300260cc4017829709da00c406083670102107201ac27104e607cc152401b806a1242001c02f0026) (ReplayFast.packedGroup 2 0x1845f0002001406c800b08d20d5c22a8005000e0bcc000800308be01b4223843b0856003c1e281bc800b001c179800b000200141ab845508d200a40154007858a00160008009088e000c22f800f046500060008199020e0044000819900a2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1813304 : (runProg 5 (evenMask 217) (s1813304,get4 s1813304 0) p1813304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h43 h58 h60 h61 h105 h107 h113 h120 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u25 := (R u89 Z1216 89)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u32 := (R (R (R Z4092 u43 43) u96 96) u107 107)
  have u48 := (R (R (R Z4124 u43 43) u107 107) u112 112)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have good : Claims4 f s1813304 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1772 u3 3) u43 43),Z3861,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z627 u69 69),(R u124 Z2265 124),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z933,(R u124 (R u120 Z2690 120) 124),Z933,Z933⟩,⟨(R u32 Z1380 32),Z3372,(R u32 Z1380 32),(R u32 Z1380 32)⟩⟩,⟨⟨(R u71 Z312 71),Z1889,Z4015,(R u71 Z312 71)⟩,⟨Z686,Z2360,Z686,Z686⟩,⟨(R Z1027 u5 5),(R u62 Z2771 62),(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R (R Z1451 u25 25) u61 61),Z3443,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z440,(R u7 Z1978 7),Z4043,Z440⟩,⟨Z739,(R u57 Z2490 57),Z739,Z739⟩,⟨(R u7 Z1130 7),Z2845,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1534,Z3613,Z1534,Z1534⟩⟩,⟨⟨Z552,(R Z2138 u58 58),Z4083,Z552⟩,⟨(R Z868 u2 2),(R Z2645 u123 123),(R Z868 u2 2),(R Z868 u2 2)⟩,⟨(R u121 (R u89 Z1257 89) 121),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,⟨(R (R Z1687 u105 105) u113 113),Z3758,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1797 u67 67) u107 107),Z3874,Z161⟩,⟨(R u6 Z642 6),(R Z2297 u61 61),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z951,Z2713,Z951,Z951⟩,⟨(R u32 Z1387 32),Z3378,(R u32 Z1387 32),(R u32 Z1387 32)⟩⟩,⟨⟨(R u1 Z383 1),(R Z1901 u69 69),Z4021,(R u1 Z383 1)⟩,⟨(R u7 Z697 7),Z2382,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1051 u69 69),(R u120 Z2783 120),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u89 Z1471 89),Z3524,(R u89 Z1471 89),(R u89 Z1471 89)⟩⟩,⟨⟨Z459,(R u71 Z2000 71),Z4056,Z459⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z2562 u58 58),(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u71 Z1153 71),(R u128 (R u120 Z2894 120) 128),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R u63 Z1547 63),Z3619,(R u63 Z1547 63),(R u63 Z1547 63)⟩⟩,⟨⟨Z575,Z2154,(R (R Z4113 u43 43) u107 107),Z575⟩,⟨Z882,Z2663,Z882,Z882⟩,⟨(R u89 Z1263 89),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u89 Z1263 89),(R u89 Z1263 89)⟩,⟨Z1707,Z3778,Z1707,Z1707⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1829,Z3878,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z664 70),(R (R Z2325 u105 105) u125 125),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z993,(R (R Z2747 u113 113) u125 125),Z993,Z993⟩,⟨Z1409,Z3385,Z1409,Z1409⟩⟩,⟨⟨(R u65 Z405 65),(R u6 Z1925 6),Z4027,(R u65 Z405 65)⟩,⟨(R u71 Z717 71),(R (R (R Z2429 u107 107) u112 112) u127 127),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u6 Z1077 6),Z2806,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1486,Z3570,Z1486,Z1486⟩⟩,⟨⟨(R Z468 u66 66),Z2005,Z4065,(R Z468 u66 66)⟩,⟨(R u89 (R u65 Z826 65) 89),(R (R Z2591 u113 113) u122 122),(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,⟨(R u32 Z1174 32),(R u57 Z2921 57),(R u32 Z1174 32),(R u32 Z1174 32)⟩,⟨(R (R u32 Z1609 32) u64 64),Z3654,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩⟩,⟨⟨(R Z601 u5 5),(R (R Z2166 u105 105) u122 122),(R (R Z4123 u43 43) u107 107),(R Z601 u5 5)⟩,⟨(R Z892 u66 66),Z2677,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨(R (R Z1294 u25 25) u58 58),Z3318,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,⟨Z1722,Z3803,Z1722,Z1722⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1852,Z3882,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z676 70),(R u62 (R u48 Z2332 48) 62),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1003,(R (R Z2752 u113 113) u125 125),Z1003,Z1003⟩,⟨(R u124 Z1417 124),Z3415,(R u124 Z1417 124),(R u124 Z1417 124)⟩⟩,⟨⟨Z424,(R u70 Z1949 70),Z4037,Z424⟩,⟨(R u71 Z727 71),(R u48 Z2442 48),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u70 Z1103 70),(R u120 Z2835 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u62 (R u32 Z1496 32) 62),Z3589,(R u62 (R u32 Z1496 32) 62),(R u62 (R u32 Z1496 32) 62)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u57 Z2070 57),Z4071,(R (R Z524 u67 67) u107 107)⟩,⟨Z847,Z2639,Z847,Z847⟩,⟨(R u121 (R u89 Z1249 89) 121),(R u57 Z3014 57),(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,⟨(R u1 Z1647 1),Z3710,(R u1 Z1647 1),(R u1 Z1647 1)⟩⟩,⟨⟨Z616,(R u48 Z2234 48),Z4147,Z616⟩,⟨Z907,(R u124 Z2682 124),Z907,Z907⟩,⟨(R Z1373 u123 123),Z3333,(R Z1373 u123 123),(R Z1373 u123 123)⟩,⟨Z1736,Z3833,Z1736,Z1736⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1775,Z3866,(R u65 Z32 65)⟩,⟨(R u6 Z635 6),(R u124 Z2269 124),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z942,(R u124 (R u120 Z2691 120) 124),Z942,Z942⟩,⟨(R u32 Z1381 32),Z3373,(R u32 Z1381 32),(R u32 Z1381 32)⟩⟩,⟨⟨(R u71 Z313 71),Z1890,Z4016,(R u71 Z313 71)⟩,⟨(R u7 Z688 7),Z2362,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1037,(R Z2776 u56 56),Z1037,Z1037⟩,⟨(R u89 Z1459 89),Z3445,(R u89 Z1459 89),(R u89 Z1459 89)⟩⟩,⟨⟨(R Z442 u2 2),(R u71 Z1991 71),Z4048,(R Z442 u2 2)⟩,⟨(R u48 (R u32 Z758 32) 48),(R u57 Z2493 57),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u71 Z1142 71),(R u128 (R u120 Z2887 120) 128),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R u32 Z1535 32),Z3614,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩,⟨⟨Z556,(R Z2140 u58 58),Z4084,Z556⟩,⟨Z873,Z2647,Z873,Z873⟩,⟨(R u121 (R u89 Z1258 89) 121),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,⟨Z1693,Z3759,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1824,Z3875,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z644 6),(R Z2299 u61 61),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z952,(R Z2721 u61 61),Z952,Z952⟩,⟨Z1389,Z3380,Z1389,Z1389⟩⟩,⟨⟨(R u1 Z386 1),(R Z1902 u69 69),(R (R Z4022 u43 43) u107 107),(R u1 Z386 1)⟩,⟨(R u7 Z700 7),(R u63 (R u48 Z2385 48) 63),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1053 u69 69),Z2785,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R Z1478 u125 125),Z3563,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z460,(R u71 Z2002 71),Z4057,Z460⟩,⟨(R u1 Z798 1),(R Z2565 u58 58),(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u71 Z1155 71),(R u128 (R u120 Z2896 120) 128),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u63 Z1553 63),Z3620,(R u63 Z1553 63),(R u63 Z1553 63)⟩⟩,⟨⟨Z577,Z2158,Z4114,Z577⟩,⟨Z884,(R u120 Z2674 120),Z884,Z884⟩,⟨Z1269,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z1269,Z1269⟩,⟨Z1710,Z3780,Z1710,Z1710⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1839,Z3879,(R u70 Z277 70)⟩,⟨(R u70 Z668 70),(R (R Z2327 u105 105) u125 125),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1000,(R (R Z2748 u113 113) u125 125),Z1000,Z1000⟩,⟨(R u124 Z1410 124),Z3386,(R u124 Z1410 124),(R u124 Z1410 124)⟩⟩,⟨⟨(R u89 (R u65 Z408 65) 89),(R u70 Z1938 70),Z4032,(R u89 (R u65 Z408 65) 89)⟩,⟨(R u71 Z721 71),(R (R (R Z2431 u107 107) u112 112) u127 127),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u70 Z1093 70),(R u63 Z2817 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u62 Z1488 62),Z3572,(R u62 Z1488 62),(R u62 Z1488 62)⟩⟩,⟨⟨Z477,(R u48 Z2016 48),Z4066,Z477⟩,⟨(R u65 Z830 65),Z2594,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u120 Z1196 120),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u61 61),(R u120 Z1196 120),(R u120 Z1196 120)⟩,⟨(R (R u32 Z1610 32) u64 64),Z3690,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩⟩,⟨⟨(R Z602 u5 5),(R (R Z2167 u105 105) u122 122),(R (R Z4125 u43 43) u107 107),(R Z602 u5 5)⟩,⟨(R Z896 u66 66),(R u124 (R u120 Z2678 120) 124),(R Z896 u66 66),(R Z896 u66 66)⟩,⟨(R Z1321 u122 122),Z3319,(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1724,Z3816,Z1724,Z1724⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1883,Z3883,(R u7 Z296 7)⟩,⟨(R u70 Z677 70),(R u62 (R u48 Z2341 48) 62),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1004,Z2753,Z1004,Z1004⟩,⟨(R u124 Z1421 124),Z3425,(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨Z431,(R u70 Z1950 70),(R (R Z4038 u43 43) u107 107),Z431⟩,⟨(R u71 Z730 71),(R (R u48 Z2456 48) u64 64),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u7 Z1120 7),(R u120 Z2836 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨(R u62 (R u32 Z1497 32) 62),Z3591,(R u62 (R u32 Z1497 32) 62),(R u62 (R u32 Z1497 32) 62)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u57 Z2072 57),Z4072,(R (R Z526 u67 67) u107 107)⟩,⟨Z854,(R (R Z2641 u113 113) u123 123),Z854,Z854⟩,⟨(R u121 (R u89 Z1251 89) 121),(R u128 (R u124 Z3095 124) 128),(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,⟨(R u65 Z1670 65),Z3733,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨Z619,(R u48 Z2236 48),Z4148,Z619⟩,⟨Z928,(R u124 (R u120 Z2684 120) 124),Z928,Z928⟩,⟨Z1375,Z3335,Z1375,Z1375⟩,⟨(R Z1741 u66 66),Z3835,(R Z1741 u66 66),(R Z1741 u66 66)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1784,Z3868,(R u65 Z33 65)⟩,⟨(R u6 Z638 6),(R (R Z2271 u107 107) u112 112),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z945 u67 67),(R u124 Z2693 124),(R Z945 u67 67),(R Z945 u67 67)⟩,⟨Z1383,Z3375,Z1383,Z1383⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1892,Z4017,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z694 7),(R (R Z2379 u112 112) u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1039,(R u120 Z2780 120),Z1039,Z1039⟩,⟨(R u89 Z1465 89),Z3446,(R u89 Z1465 89),(R u89 Z1465 89)⟩⟩,⟨⟨(R Z443 u2 2),(R u71 Z1997 71),Z4049,(R Z443 u2 2)⟩,⟨Z766,(R u57 Z2499 57),Z766,Z766⟩,⟨(R u71 Z1148 71),(R u128 (R u120 Z2890 120) 128),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R u63 (R u32 Z1538 32) 63),Z3615,(R u63 (R u32 Z1538 32) 63),(R u63 (R u32 Z1538 32) 63)⟩⟩,⟨⟨Z563,(R Z2142 u58 58),Z4085,Z563⟩,⟨Z875,Z2650,Z875,Z875⟩,⟨(R u121 (R u89 Z1260 89) 121),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,⟨Z1698,Z3762,Z1698,Z1698⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1825,Z3876,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z647 6),Z2304,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z982,Z2736,Z982,Z982⟩,⟨(R u32 Z1392 32),Z3382,(R u32 Z1392 32),(R u32 Z1392 32)⟩⟩,⟨⟨(R u65 Z399 65),(R u6 Z1912 6),Z4025,(R u65 Z399 65)⟩,⟨(R u7 Z701 7),(R u63 (R u48 Z2390 48) 63),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u6 Z1067 6),(R u120 Z2791 120),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u32 Z1482 32),Z3564,(R u32 Z1482 32),(R u32 Z1482 32)⟩⟩,⟨⟨Z463,(R u71 Z2003 71),Z4058,Z463⟩,⟨(R u1 Z811 1),(R (R Z2588 u113 113) u122 122),(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u71 Z1156 71),(R u128 (R u120 Z2899 120) 128),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R (R Z1584 u96 96) u127 127),Z3632,(R (R Z1584 u96 96) u127 127),(R (R Z1584 u96 96) u127 127)⟩⟩,⟨⟨Z579,Z2161,Z4116,Z579⟩,⟨Z886,(R u124 Z2675 124),Z886,Z886⟩,⟨(R (R Z1291 u25 25) u58 58),(R u63 (R Z3237 u61 61) 63),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨(R Z1716 u2 2),Z3787,(R Z1716 u2 2),(R Z1716 u2 2)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1846,Z3880,(R u70 Z278 70)⟩,⟨(R u70 Z670 70),(R (R Z2328 u105 105) u125 125),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1001,(R Z2750 u125 125),Z1001,Z1001⟩,⟨(R u124 Z1411 124),Z3388,(R u124 Z1411 124),(R u124 Z1411 124)⟩⟩,⟨⟨(R u89 (R u65 Z411 65) 89),(R u70 Z1940 70),Z4033,(R u89 (R u65 Z411 65) 89)⟩,⟨(R u71 Z723 71),(R (R (R Z2433 u107 107) u112 112) u127 127),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u70 Z1095 70),(R u63 Z2821 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u62 Z1490 62),Z3574,(R u62 Z1490 62),(R u62 Z1490 62)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u48 Z2022 48),(R (R Z4067 u43 43) u107 107),(R (R Z496 u3 3) u43 43)⟩,⟨(R u89 (R u65 Z832 65) 89),Z2616,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,⟨(R u120 Z1202 120),(R u63 (R u57 Z3010 57) 63),(R u120 Z1202 120),(R u120 Z1202 120)⟩,⟨(R (R u32 Z1612 32) u64 64),Z3707,(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩⟩,⟨⟨Z609,(R (R Z2168 u105 105) u122 122),(R (R Z4126 u43 43) u107 107),Z609⟩,⟨Z898,(R u120 Z2680 120),Z898,Z898⟩,⟨(R Z1344 u25 25),Z3320,(R Z1344 u25 25),(R Z1344 u25 25)⟩,⟨Z1727,Z3817,Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1884,Z3885,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z679 70),(R u62 (R u48 Z2343 48) 62),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1019,(R u62 Z2758 62),Z1019,Z1019⟩,⟨Z1428,Z3434,Z1428,Z1428⟩⟩,⟨⟨Z433,(R u70 Z1951 70),Z4041,Z433⟩,⟨(R u71 Z732 71),(R (R u48 Z2458 48) u64 64),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u7 Z1126 7),(R u120 Z2838 120),(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨(R u62 Z1500 62),Z3593,(R u62 Z1500 62),(R u62 Z1500 62)⟩⟩,⟨⟨Z527,(R u57 Z2074 57),Z4079,Z527⟩,⟨Z856,(R (R Z2642 u113 113) u123 123),Z856,Z856⟩,⟨(R u121 (R u89 Z1252 89) 121),(R u128 (R u124 Z3097 124) 128),(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,⟨(R u65 Z1673 65),Z3735,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨Z622,(R u48 Z2241 48),Z4153,Z622⟩,⟨Z929,(R u124 Z2687 124),Z929,Z929⟩,⟨(R u32 Z1376 32),Z3339,(R u32 Z1376 32),(R u32 Z1376 32)⟩,⟨(R Z1742 u66 66),Z3837,(R Z1742 u66 66),(R Z1742 u66 66)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1794 u67 67) u107 107),Z3873,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z641 6),Z2276,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z950 u67 67),Z2700,(R Z950 u67 67),(R Z950 u67 67)⟩,⟨(R u32 Z1386 32),Z3376,(R u32 Z1386 32),(R u32 Z1386 32)⟩⟩,⟨⟨(R u1 Z373 1),Z1895,Z4018,(R u1 Z373 1)⟩,⟨(R u7 Z695 7),(R (R Z2381 u112 112) u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1045,(R u120 Z2782 120),Z1045,Z1045⟩,⟨(R u89 Z1466 89),Z3495,(R u89 Z1466 89),(R u89 Z1466 89)⟩⟩,⟨⟨Z457,(R u71 Z1999 71),(R (R Z4053 u43 43) u107 107),Z457⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z2541,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u71 Z1152 71),(R u128 (R u120 Z2893 120) 128),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u63 (R u32 Z1541 32) 63),Z3616,(R u63 (R u32 Z1541 32) 63),(R u63 (R u32 Z1541 32) 63)⟩⟩,⟨⟨Z574,(R Z2143 u58 58),(R (R Z4103 u43 43) u107 107),Z574⟩,⟨Z880,Z2651,Z880,Z880⟩,⟨(R u121 (R u89 Z1261 89) 121),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,⟨Z1705,Z3763,Z1705,Z1705⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1826,Z3877,(R u6 Z261 6)⟩,⟨(R u6 Z648 6),(R (R Z2323 u105 105) u125 125),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z985,Z2742,Z985,Z985⟩,⟨(R u124 Z1405 124),Z3384,(R u124 Z1405 124),(R u124 Z1405 124)⟩⟩,⟨⟨(R u89 (R u65 Z402 65) 89),(R u6 Z1915 6),Z4026,(R u89 (R u65 Z402 65) 89)⟩,⟨(R u71 Z714 71),(R u63 (R u48 Z2392 48) 63),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u6 Z1073 6),(R u120 Z2792 120),(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u62 (R u32 Z1485 32) 62),Z3566,(R u62 (R u32 Z1485 32) 62),(R u62 (R u32 Z1485 32) 62)⟩⟩,⟨⟨Z466,(R u71 Z2004 71),Z4063,Z466⟩,⟨(R u65 Z821 65),(R (R Z2589 u113 113) u122 122),(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1168 32),(R u120 Z2908 120),(R u32 Z1168 32),(R u32 Z1168 32)⟩,⟨(R (R Z1585 u96 96) u127 127),Z3651,(R (R Z1585 u96 96) u127 127),(R (R Z1585 u96 96) u127 127)⟩⟩,⟨⟨Z580,(R (R Z2164 u105 105) u122 122),Z4118,Z580⟩,⟨Z889,Z2676,Z889,Z889⟩,⟨(R (R Z1292 u25 25) u58 58),Z3317,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨Z1721,Z3801,Z1721,Z1721⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1850,Z3881,(R u70 Z279 70)⟩,⟨(R u70 Z674 70),Z2329,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1002,(R (R Z2751 u113 113) u125 125),Z1002,Z1002⟩,⟨(R u124 Z1416 124),Z3413,(R u124 Z1416 124),(R u124 Z1416 124)⟩⟩,⟨⟨Z421,(R u70 Z1946 70),Z4034,Z421⟩,⟨(R u71 Z726 71),(R u48 Z2437 48),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u70 Z1102 70),(R u120 Z2833 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u62 (R u32 Z1494 32) 62),Z3575,(R u62 (R u32 Z1494 32) 62),(R u62 (R u32 Z1494 32) 62)⟩⟩,⟨⟨Z506,(R (R Z2034 u8 8) u56 56),Z4070,Z506⟩,⟨Z845,Z2626,Z845,Z845⟩,⟨(R u121 (R u89 Z1246 89) 121),(R u63 (R u57 Z3012 57) 63),(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,⟨(R u1 Z1644 1),Z3708,(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨Z610,Z2223,(R (R Z4127 u43 43) u107 107),Z610⟩,⟨Z900,(R u124 Z2681 124),Z900,Z900⟩,⟨(R Z1345 u25 25),Z3327,(R Z1345 u25 25),(R Z1345 u25 25)⟩,⟨Z1733,Z3823,Z1733,Z1733⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1886,Z3886,(R u71 Z311 71)⟩,⟨Z682,(R u62 (R u48 Z2345 48) 62),Z682,Z682⟩,⟨Z1022,(R u62 Z2770 62),Z1022,Z1022⟩,⟨(R (R Z1450 u25 25) u61 61),Z3441,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨Z437,(R u7 Z1974 7),Z4042,Z437⟩,⟨Z735,(R (R u48 Z2460 48) u64 64),Z735,Z735⟩,⟨(R u7 Z1129 7),(R u120 Z2839 120),(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨(R (R Z1533 u96 96) u126 126),Z3596,(R (R Z1533 u96 96) u126 126),(R (R Z1533 u96 96) u126 126)⟩⟩,⟨⟨Z528,Z2117,(R (R Z4080 u43 43) u107 107),Z528⟩,⟨Z860,(R (R Z2644 u113 113) u123 123),Z860,Z860⟩,⟨(R u121 (R u89 Z1255 89) 121),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,⟨(R u65 Z1679 65),Z3756,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨Z625,(R u124 Z2263 124),Z625,Z625⟩,⟨Z931,(R u124 Z2688 124),Z931,Z931⟩,⟨Z1378,Z3341,Z1378,Z1378⟩,⟨(R Z1745 u66 66),Z3854,(R Z1745 u66 66),(R Z1745 u66 66)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1813304 ok1813304)
