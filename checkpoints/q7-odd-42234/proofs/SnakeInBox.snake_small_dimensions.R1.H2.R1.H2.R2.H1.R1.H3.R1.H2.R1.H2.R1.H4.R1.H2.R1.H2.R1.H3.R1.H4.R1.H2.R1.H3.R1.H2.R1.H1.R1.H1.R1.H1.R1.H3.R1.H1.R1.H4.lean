import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2175849 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 15033909344) (lf 1204357) (lf 1204357)) (lf 9076653868811560468630) (lf 1540282755446358038) (lf 9445881521099733975230)) (node (lf 1220629) (lf 35738356211743) (lf 69825364451415) (lf 3424565)) (node (lf 8117414157133615939732) (lf 1459221259950293061) (lf 131407143297191) (lf 3342701)) (node (lf 828759099802173576) (lf 14832771277) (lf 2056419) (lf 12215001142))) (node (node (node (lf 145140366835721) (lf 119860189937736) (lf 145140366835721) (lf 145140366835721)) (lf 106115288719529) (lf 104576584825608357357961242) (lf 17249018049)) (node (lf 152835740385303) (lf 140200551866543) (lf 1144036915530023070) (lf 3178821)) (node (lf 14966579351) (lf 56630687899719) (lf 57731139051561) (lf 3539321)) (node (lf 167129056083984) (lf 13893198023) (lf 206716307046456) (lf 15302008932))) (node (node (node (lf 918828892453732484) (lf 15435874390) (lf 918828892453732484) (lf 918828892453732484)) (lf 9150449853405433594024) (lf 53332555816989) (lf 3383707)) (node (lf 972878685320429704) (lf 11806208975238779502624) (lf 8302034753247350751392) (lf 3490133)) (node (lf 8265006124671624773776) (lf 12101424440460528091144) (lf 1957999) (lf 1523845)) (node (lf 1482805) (lf 15101206733) (lf 2089211) (lf 125355600674856))) (node (node (node (lf 270353) (lf 139653412798566) (lf 270353) (lf 270353)) (lf 106115557187741) (lf 123709890928797) (lf 3227925)) (node (lf 2214830101) (lf 9445602263833815416992) (lf 130307497435301) (lf 3490145)) (node (lf 1384489) (lf 120410282221763) (lf 17248919761) (lf 1523847)) (node (lf 846777897163456660) (lf 1531274456545771588) (lf 2089087) (lf 12483739702)))) (node (node (node (node (lf 1597587) (lf 17047175294) (lf 1597587) (lf 1597587)) (lf 66524279136309) (lf 136904298930389) (lf 17249067257)) (node (lf 12147925139) (lf 106115691405495) (lf 69825364418591) (lf 3359031)) (node (lf 6375612447) (lf 125907571876035) (lf 1071983720075411622) (lf 3391859)) (node (lf 15906250925) (lf 15906611405) (lf 1859763) (lf 12886089792))) (node (node (node (lf 630801) (lf 136352864600136) (lf 630801) (lf 630801)) (lf 136901614297257) (lf 122610379350219) (lf 17249018081)) (node (lf 12282224791) (lf 7084410014100092207262) (lf 1585320401457348640) (lf 3211591)) (node (lf 53330676293663) (lf 113812943986883) (lf 1007727) (lf 3359103)) (node (lf 106114751766697) (lf 16040714439) (lf 141303956299961) (lf 16644186232))) (node (node (node (lf 1302673) (lf 125358956118106) (lf 1302673) (lf 1302673)) (lf 105015911276699) (lf 12839366271999406604316) (lf 3178765)) (node (lf 87421711769747) (lf 106115691389105) (lf 15504023779) (lf 3424599)) (node (lf 125906229502117) (lf 119311039013063) (lf 69826438291535) (lf 1089622)) (node (lf 169328549208084) (lf 5839167571) (lf 17114816699) (lf 100067638165556))) (node (node (lf 1319057) (lf 12685107381) (lf 14832803997) (lf 3162395)) (node (lf 6241361941) (lf 15235326147) (lf 1062975421309026468) (lf 3424613)) (node (lf 1333122668064743432) (lf 5436448843) (lf 140753462198480) (lf 1106006)) (node (lf 1396149973103861782) (lf 121510599237829) (lf 1720444884831944766) (lf 12214517814)))) (node (node (node (node (lf 1351813) (lf 119859653066816) (lf 1351813) (lf 1351813)) (lf 35737953542185) (lf 16711885013) (lf 17249067257)) (node (lf 117110136283283) (lf 106115691372719) (lf 140202833862863) (lf 3506487)) (node (lf 10805829787) (lf 125907840344261) (lf 66527500755045) (lf 3539315)) (node (lf 11879702695) (lf 7449747535) (lf 16712130791) (lf 14228267092))) (node (node (node (lf 1417361) (lf 123159530176596) (lf 1417361) (lf 1417361)) (lf 136902151184565) (lf 8191345281055680184474) (lf 3187075)) (node (lf 14563860629) (lf 1581121) (lf 123710025179297) (lf 3490121)) (node (lf 10805829789) (lf 927851487757353094) (lf 200118431940684) (lf 3506559)) (node (lf 7084346957107568115856) (lf 53331750412361) (lf 140754200477880) (lf 100066832859176))) (node (node (node (lf 1433735) (lf 125359358771296) (lf 1433735) (lf 1433735)) (lf 1126003273486450842) (lf 123709890977949) (lf 3293453)) (node (lf 120409073901723) (lf 106115557105825) (lf 1876069) (lf 3440987)) (node (lf 1026919682631049348) (lf 936859236700815496) (lf 17114718415) (lf 15436128358)) (node (lf 103915996995749) (lf 14295916739) (lf 17248919741) (lf 116560312827956))) (node (node (lf 10403094675) (lf 106115557138589) (lf 69825498701915) (lf 3277089)) (node (lf 12684861595) (lf 14161633475) (lf 1612349146718330950) (lf 3359079)) (node (lf 92919941079177) (lf 6241755205) (lf 140753461969072) (lf 15436144742)) (node (lf 105015642841239) (lf 990910679573217476) (lf 141304358953183) (lf 126456051843126)))) (node (node (node (node (lf 1368199) (lf 136352327729216) (lf 1368199) (lf 1368199)) (lf 106115288719541) (lf 16711885001) (lf 17249067201)) (node (lf 117110136348821) (lf 140200686117023) (lf 1144037465621479630) (lf 3309885)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 66527500754985) (lf 3424633)) (node (lf 16040452263) (lf 14027448523) (lf 16577781943) (lf 14630920282))) (node (node (node (lf 1679493) (lf 139652204838996) (lf 1679493) (lf 1679493)) (lf 12953526441) (lf 9224371956382669815962) (lf 3449251)) (node (lf 14564139157) (lf 35738356162593) (lf 123709890896033) (lf 3375445)) (node (lf 12953329821) (lf 57729259987013) (lf 1941709) (lf 1187973)) (node (lf 12550856883) (lf 123709085573321) (lf 2056315) (lf 116559507521576))) (node (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 173727132655644) (lf 14832853197) (lf 3244303)) (node (lf 981886983952629915) (lf 9445602264933595545776) (lf 1603340847951945796) (lf 3318163)) (node (lf 127005875364007) (lf 1663051) (lf 1144045712428351662) (lf 1187975)) (node (lf 846777897163571364) (lf 981901281160872082) (lf 140754267504828) (lf 125356405981236))) (node (node (lf 14161207443) (lf 12685058221) (lf 53332690001951) (lf 3178801)) (node (lf 14832378013) (lf 46734412161093) (lf 131407143526599) (lf 3506535)) (node (lf 6789194545579406164104) (lf 13758980293) (lf 2056439) (lf 11275477032)) (node (lf 9076653869361651925158) (lf 990910679573102740) (lf 140204310257855) (lf 13423296584))))) (node (node (node (node (node (lf 1597573) (lf 15302344804) (lf 1597573) (lf 1597573)) (lf 1515577) (lf 1540278906820018198) (lf 9445881521099197104318)) (node (lf 46732801187861) (lf 69823350956087) (lf 69825364451407) (lf 3473717)) (node (lf 1302559) (lf 1459221260487196741) (lf 135805189808295) (lf 3285391)) (node (lf 828759099802157192) (lf 15906513101) (lf 2056403) (lf 1523729))) (node (node (node (lf 13490266249) (lf 123158724870216) (lf 13490266249) (lf 13490266249)) (lf 12953526455) (lf 104576584825608357357895706) (lf 2105569)) (node (lf 152837887868951) (lf 140200551866527) (lf 1843297) (lf 3195205)) (node (lf 14966841503) (lf 56630687948871) (lf 66527500509225) (lf 3187075)) (node (lf 106114751783081) (lf 14966972619) (lf 25233924152) (lf 15435874321))) (node (node (node (lf 253969) (lf 16643981398) (lf 253969) (lf 253969)) (lf 105016045559987) (lf 51133398294605) (lf 3178761)) (node (lf 972878685320413320) (lf 11806208974138999439392) (lf 9445746397716005126304) (lf 3539285)) (node (lf 99517413531813) (lf 12101532530700077023240) (lf 8523735143) (lf 12885991488)) (node (lf 1387141674337476628) (lf 15101206729) (lf 2056411) (lf 126455112319016))) (node (node (node (lf 401425) (lf 139654620758136) (lf 401425) (lf 401425)) (lf 12953559227) (lf 15101305037) (lf 3277077)) (node (lf 4093911069) (lf 13356277955) (lf 129757741859012) (lf 3514795)) (node (lf 1333096279248805896) (lf 120410416439491) (lf 17248919729) (lf 12886007872)) (node (lf 1499191) (lf 1531274456545771540) (lf 69826438225983) (lf 105565330604086)))) (node (node (node (node (lf 106662426886276) (lf 109964048269376) (lf 106662426886276) (lf 106662426886276)) (lf 35737953558569) (lf 15101272277) (lf 2105599)) (node (lf 14295408787) (lf 106115691405487) (lf 123710025195727) (lf 3408183)) (node (lf 4228112411) (lf 117111747289283) (lf 1108012517094375590) (lf 3424627)) (node (lf 12684992677) (lf 8707854109071898132676) (lf 1728691) (lf 13422362641))) (node (node (node (lf 630813) (lf 139651399532616) (lf 630813) (lf 630813)) (lf 16711622839) (lf 138003676373211) (lf 17249018049)) (node (lf 100615985488019) (lf 9371810785588751483038) (lf 1585320401457250336) (lf 3227975)) (node (lf 53330676293661) (lf 127007083520195) (lf 1630370142700273738) (lf 3383707)) (node (lf 11879686313) (lf 16040845519) (lf 136905775325369) (lf 17046683665))) (node (node (node (lf 1433745) (lf 126458467762266) (lf 1433745) (lf 1433745)) (lf 1126004373065261234) (lf 12839352759550854397980) (lf 3195149)) (node (lf 120407060603027) (lf 106115691389089) (lf 15369789635) (lf 3473751)) (node (lf 810742502202318980) (lf 114912455614601) (lf 17114718439) (lf 14630821978)) (node (lf 169328817643540) (lf 6107603027) (lf 16846119099) (lf 12483723316))) (node (node (lf 1450129) (lf 12685107373) (lf 8265136760400524181660) (lf 3195163)) (node (lf 6241624093) (lf 13624729795) (lf 129757741613220) (lf 3457381)) (node (lf 10920940896786848227336) (lf 5436448837) (lf 140753462198448) (lf 14630838362)) (node (lf 170428060852246) (lf 121510599237781) (lf 1720444884026638398) (lf 119858981978166)))) (node (node (node (node (lf 1613957) (lf 123158187999296) (lf 1613957) (lf 1613957)) (lf 66524816023605) (lf 136904298930377) (lf 141304358969569)) (node (lf 12147990677) (lf 106115691372703) (lf 140202833862815) (lf 3522871)) (node (lf 10805829783) (lf 125908377215173) (lf 57731273498697) (lf 3252619)) (node (lf 12819243183) (lf 7449731147) (lf 16712130743) (lf 704529))) (node (node (node (lf 1679505) (lf 125358553464916) (lf 1679505) (lf 1679505)) (lf 12416622761) (lf 9224371956933029675162) (lf 3219847)) (node (lf 14563942551) (lf 35738356260913) (lf 123709890961617) (lf 3178833)) (node (lf 12953329823) (lf 1035941177349128326) (lf 1941733) (lf 3539327)) (node (lf 12282405043) (lf 53331750395977) (lf 1153058410315055288) (lf 12483625000))) (node (node (node (lf 1695879) (lf 126458870415456) (lf 1695879) (lf 1695879)) (lf 1126004372998078618) (lf 121510733455565) (lf 3326221)) (node (lf 120409073868947) (lf 141300197728433) (lf 59930430971973) (lf 3490139)) (node (lf 100617059377319) (lf 972888033719779464) (lf 17114718383) (lf 16644087928)) (node (lf 103915996995733) (lf 14295916691) (lf 17248788669) (lf 12080300084))) (node (node (lf 14161191059) (lf 12953559221) (lf 53332690034719) (lf 3424553)) (node (lf 14832345243) (lf 15235375299) (lf 196819964199015) (lf 3408231)) (node (lf 101716705222823) (lf 7315497029) (lf 140753327751344) (lf 16644104312)) (node (lf 105015642742935) (lf 990910679573217428) (lf 141304358953151) (lf 136351656640566)))) (node (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 101717107974313) (lf 1117015867454554312) (lf 141304358772929)) (node (lf 7822230220957683957892) (lf 105015911309487) (lf 1008928926708908190) (lf 3350935)) (node (lf 12819095707) (lf 8412670172895966150788) (lf 57731273269289) (lf 3449251)) (node (lf 16040583343) (lf 14027448519) (lf 1144050661371723958) (lf 15033171985))) (node (node (node (lf 1417373) (lf 14630469718) (lf 1417373) (lf 1417373)) (lf 136902151184553) (lf 1810525) (lf 3482023)) (node (lf 828750302433935496) (lf 35738221944865) (lf 141302345474209) (lf 3391829)) (node (lf 15100813469) (lf 57729796874311) (lf 1941677) (lf 11275378728)) (node (lf 12282388627) (lf 14027448521) (lf 1040507) (lf 11274993704))) (node (node (node (lf 927837191354318982) (lf 136354743648356) (lf 927837191354318982) (lf 927837191354318982)) (lf 173726931255324) (lf 14832853149) (lf 3260687)) (node (lf 2214830107) (lf 9445602264933595545760) (lf 195720049893444) (lf 3375457)) (node (lf 819750800968704134) (lf 6107537483) (lf 17248936173) (lf 11275395112)) (node (lf 846777897163571348) (lf 1744981) (lf 140754267373756) (lf 126455917625396))) (node (node (lf 12013756563) (lf 12685058205) (lf 69825498701903) (lf 3309873)) (node (lf 12684861589) (lf 55531042054213) (lf 131407143526567) (lf 3539303)) (node (lf 828759099802173604) (lf 14832738507) (lf 2023651) (lf 12080021521)) (node (lf 9076653869361651925142) (lf 47834326425623) (lf 140203773386943) (lf 14228602964))))) (node (node (node (node (node (lf 1204359) (lf 15436562534) (lf 1204359) (lf 1204359)) (lf 35737953558581) (lf 1540282755446259734) (lf 9445881518900173848766)) (node (lf 151738242007061) (lf 69823350956063) (lf 69825364451359) (lf 3506485)) (node (lf 2214846487) (lf 112713432342723) (lf 1108016365720846534) (lf 3482023)) (node (lf 11879686309) (lf 14832738501) (lf 2056371) (lf 1523857))) (node (node (node (lf 7379454313395251101828) (lf 125357748158536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 136902151184567) (lf 104576584825607806998102042) (lf 2105537)) (node (lf 10671546515) (lf 140200551833775) (lf 53332690051153) (lf 3260741)) (node (lf 8191210140627843104918) (lf 1468229558850879559) (lf 7449976907) (lf 3219847)) (node (lf 11879702697) (lf 16040714443) (lf 206716307046456) (lf 15436226662))) (node (node (node (lf 647185) (lf 17046683734) (lf 647185) (lf 647185)) (lf 105016045559963) (lf 53332555767885) (lf 3211529)) (node (lf 1269787) (lf 106115691421873) (lf 9445746397715736690848) (lf 3359063)) (node (lf 125905692598437) (lf 12101532530700077006856) (lf 7449927759) (lf 13422862408)) (node (lf 169328817668149) (lf 8265082710607389065360) (lf 2056379) (lf 136350717116456))) (node (node (lf 663569) (lf 103916399665325) (lf 15101304989) (lf 3227927)) (node (lf 6241394717) (lf 13624713411) (lf 129757741858980) (lf 3375461)) (node (lf 1333122668064800809) (lf 113263389532354) (lf 15906513073) (lf 13422878792)) (node (lf 34638441930775) (lf 1531270608053633044) (lf 1720444884832075870) (lf 109963377180726)))) (node (node (node (node (lf 1122437) (lf 116561118134336) (lf 1122437) (lf 1122437)) (lf 66524816023607) (lf 136903762026697) (lf 17249067233)) (node (lf 99516339626131) (lf 106115691405471) (lf 140202833862875) (lf 3424567)) (node (lf 4228112407) (lf 125908377182403) (lf 1108016365720617126) (lf 3473779)) (node (lf 15906218149) (lf 5436465223) (lf 1126035161941164210) (lf 13422960712))) (node (node (node (lf 147339658625040) (lf 14227783764) (lf 147339658625040) (lf 147339658625040)) (lf 106115288703145) (lf 122610379350171) (lf 141303956119745)) (node (lf 819742003734659206) (lf 9371810785588483047582) (lf 1585320401323032608) (lf 3342663)) (node (lf 10625612834976808796176) (lf 127007486189767) (lf 1941613) (lf 3408255)) (node (lf 12953460909) (lf 8781650092566125297862) (lf 141303956054201) (lf 17046839422))) (node (node (node (lf 1695889) (lf 136354072559706) (lf 1695889) (lf 1695889)) (lf 9224227824150620029082) (lf 123709890977997) (lf 3244301)) (node (lf 120409073885339) (lf 141300197744801) (lf 15504007363) (lf 3490135)) (node (lf 1026915284316102788) (lf 119311039013061) (lf 16040911055) (lf 15033475168)) (node (lf 103916265447603) (lf 6107619411) (lf 17249034477) (lf 105565196386356))) (node (node (lf 1712273) (lf 12685107357) (lf 1826911) (lf 3326235)) (node (lf 10805813403) (lf 14161600707) (lf 1892455) (lf 3506533)) (node (lf 10920940896786848227336) (lf 6241787981) (lf 130857723101360) (lf 15033491552)) (node (lf 105015777091763) (lf 119311307415701) (lf 14093884496544365527102) (lf 123157516910646)))) (node (node (node (node (lf 1122439) (lf 125357211287616) (lf 1122439) (lf 1122439)) (lf 66524279119913) (lf 15101272265) (lf 141304358969537)) (node (lf 14295474325) (lf 140200686117047) (lf 140202699612367) (lf 3178813)) (node (lf 12819112095) (lf 125908377247941) (lf 57731273498665) (lf 3375481)) (node (lf 16040468655) (lf 7449731143) (lf 17114783975) (lf 1187926))) (node (node (node (lf 1286277) (lf 126458065109076) (lf 1286277) (lf 1286277)) (lf 136901614280873) (lf 9224371956933029609626) (lf 3350935)) (node (lf 14564139159) (lf 35738356260897) (lf 141302345474265) (lf 3211601)) (node (lf 15100813471) (lf 1646665) (lf 15906676941) (lf 1106053)) (node (lf 12550840499) (lf 12396576851988690042896) (lf 136905708208312) (lf 105564391079976))) (node (node (node (lf 1433759) (lf 136354475212896) (lf 1433759) (lf 1433759)) (lf 1548349) (lf 14832853205) (lf 3162383)) (node (lf 837756402579759250) (lf 141300197728417) (lf 1603340847951945796) (lf 3178845)) (node (lf 127005338443943) (lf 972891882211819656) (lf 140203773452495) (lf 17046741118)) (node (lf 103916265447589) (lf 14698569923) (lf 15906611389) (lf 119858847760436))) (node (node (lf 10403111059) (lf 12953559213) (lf 53332690001999) (lf 3457321)) (node (lf 10805813397) (lf 8338874188302428700867) (lf 196819561537606) (lf 3424615)) (node (lf 97318121824393) (lf 7315628109) (lf 1007699) (lf 17046757502)) (node (lf 135801968320663) (lf 972894631594852500) (lf 141304358887615) (lf 139650191573046)))) (node (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 1794139) (lf 2105593)) (node (lf 1237015) (lf 105015911309471) (lf 1144037465621479582) (lf 3522881)) (node (lf 14966579355) (lf 1630279) (lf 66527500738633) (lf 3473785)) (node (lf 1071961176731410598) (lf 14966989007) (lf 2039929) (lf 15033573472))) (node (node (node (lf 1679517) (lf 15033172054) (lf 1679517) (lf 1679517)) (lf 16711688377) (lf 53332555817045) (lf 3514795)) (node (lf 972865490509791368) (lf 11806208975238779568176) (lf 141302345441441) (lf 3424597)) (node (lf 123708011454621) (lf 57729796874309) (lf 15906676941) (lf 12080685108)) (node (lf 12550824083) (lf 15101206735) (lf 8523833435) (lf 119858042454056))) (node (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 106115557187765) (lf 123709890928845) (lf 3326223)) (node (lf 1946378261) (lf 9445602264933595480224) (lf 195720318328900) (lf 3408225)) (node (lf 1035923583082487942) (lf 6107553867) (lf 16040960209) (lf 12080701492)) (node (lf 828761849185206420) (lf 46734814781461) (lf 137454792966332) (lf 136351522422836))) (node (node (lf 14161240211) (lf 7084401006900703232156) (lf 69825498701855) (lf 3375413)) (node (lf 14832345237) (lf 55531042086981) (lf 127008828350631) (lf 3391851)) (node (lf 792726454291169416) (lf 15906480331) (lf 2023635) (lf 12080783412)) (node (lf 9076626847213796245654) (lf 52232641372183) (lf 9445881521099734106334) (lf 1523798))))) (node (node (node (node (node (lf 1597575) (lf 16644522104) (lf 1597575) (lf 1597575)) (lf 31339772813353) (lf 123709622493385) (lf 9408965512754617893054)) (node (lf 10537312403) (lf 69823216672799) (lf 69825364418639) (lf 3522869)) (node (lf 4228128799) (lf 117111478853827) (lf 1108016365720846502) (lf 3359091)) (node (lf 12685025453) (lf 15906480325) (lf 1859795) (lf 12885426193))) (node (node (node (lf 237585) (lf 126457259802696) (lf 237585) (lf 237585)) (lf 12416639145) (lf 122610379350227) (lf 17248821441)) (node (lf 12282159251) (lf 140200551833759) (lf 1585320401457348688) (lf 3162439)) (node (lf 1318945) (lf 12027736550504854519879) (lf 893003) (lf 3416479)) (node (lf 12953460911) (lf 14966972615) (lf 206716307046456) (lf 16643981329))) (node (node (node (lf 148439304486928) (lf 123159932829786) (lf 148439304486928) (lf 148439304486928)) (lf 103916399648923) (lf 53332555767837) (lf 3227913)) (node (lf 155033153011739) (lf 106115691421857) (lf 9445746396616225063072) (lf 3408215)) (node (lf 125906229469349) (lf 114912455614661) (lf 8523735119) (lf 14228168788)) (node (lf 1387141674337476628) (lf 1728595) (lf 17114816731) (lf 139649252048936))) (node (node (lf 1187977) (lf 103916399665309) (lf 14832804045) (lf 3277079)) (node (lf 4093878293) (lf 14161584323) (lf 125909249589412) (lf 3391845)) (node (lf 1333122667527872520) (lf 1679437) (lf 17248690353) (lf 14228185172)) (node (lf 170428463513655) (lf 1531274456545656852) (lf 1720444884832075838) (lf 116560447045686)))) (node (node (node (node (lf 1220741) (lf 12885606464) (lf 1220741) (lf 1220741)) (lf 66524279136297) (lf 14564368585) (lf 17249067201)) (node (lf 117108525670547) (lf 140200686117051) (lf 123710025195679) (lf 3473719)) (node (lf 6375858207) (lf 117111747322053) (lf 9076870067985174806694) (lf 3506547)) (node (lf 15906349229) (lf 6376005711) (lf 17114800375) (lf 14227767313))) (node (node (node (lf 1286289) (lf 119860995244116) (lf 1286289) (lf 1286289)) (lf 12953526453) (lf 9224371956933029675210) (lf 17248821441)) (node (lf 10805764245) (lf 9371806279240076607646) (lf 123710025212121) (lf 3457353)) (node (lf 10625756950164884652048) (lf 127007486173379) (lf 7315693645) (lf 3441023)) (node (lf 12953460905) (lf 1712209) (lf 140754200477912) (lf 98967321215016))) (node (node (node (lf 1302663) (lf 139652607492186) (lf 1302663) (lf 1302663)) (lf 1126004373065261210) (lf 15101305051) (lf 3260685)) (node (lf 102815008776339) (lf 106115557171377) (lf 126459139875010) (lf 3391835)) (node (lf 1026919682362613892) (lf 7969930299079227113608) (lf 16040911023) (lf 15301910628)) (node (lf 101716973740197) (lf 14698586323) (lf 17248919773) (lf 109963242962996))) (node (node (lf 10134659219) (lf 106115557138605) (lf 53332690034775) (lf 3211553)) (node (lf 10537361557) (lf 15235342531) (lf 61029942616135) (lf 3539301)) (node (lf 97318121824421) (lf 7315529805) (lf 1153052362329948336) (lf 15301927012)) (node (lf 105015777091735) (lf 121510330671253) (lf 141304358953199) (lf 125356540198966)))) (node (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (lf 66524816023593) (lf 16711950553) (lf 17249067233)) (node (lf 14295670933) (lf 140200686117039) (lf 140202699612319) (lf 3277117)) (node (lf 14966595743) (lf 7822338331541218279556) (lf 66527500755017) (lf 3408249)) (node (lf 12819226791) (lf 7449862223) (lf 17114783927) (lf 14630469649))) (node (node (node (lf 1417349) (lf 136353669906516) (lf 1417349) (lf 1417349)) (lf 16711622837) (lf 9224362949183415074970) (lf 3416479)) (node (lf 14563844233) (lf 35738356228129) (lf 123709890961569) (lf 3342673)) (node (lf 123708011454623) (lf 44535120453701) (lf 15906676909) (lf 1089553)) (node (lf 12148170899) (lf 114912858317001) (lf 140754200232120) (lf 109962437656616))) (node (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 35738221977629) (lf 121510733455517) (lf 3211535)) (node (lf 981871590655615122) (lf 7121298999747529801888) (lf 195720318353509) (lf 3342685)) (node (lf 127005875314855) (lf 972891882211803272) (lf 140203773452463) (lf 1105937)) (node (lf 103915996881045) (lf 14698569875) (lf 140754267504860) (lf 123157382692916))) (node (node (lf 12013723795) (lf 12953559197) (lf 69825498701911) (lf 3522857)) (node (lf 12684894365) (lf 1613893) (lf 196819964190790) (lf 3457383)) (node (lf 101716705222821) (lf 14027432139) (lf 24831279186) (lf 11274616849)) (node (lf 7010591510958326464662) (lf 990909030104334484) (lf 141304358756543) (lf 12886425664)))) (node (node (node (node (lf 145138219352073) (lf 13422477384) (lf 145138219352073) (lf 145138219352073)) (lf 136901614297269) (lf 104576584825608357357961290) (lf 17249018081)) (node (lf 47832447049751) (lf 140200551866551) (lf 1144037465621381278) (lf 3547567)) (node (lf 12819095703) (lf 47834058006599) (lf 66527500738601) (lf 3506553)) (node (lf 1450033) (lf 16040730831) (lf 25233924200) (lf 15301640209))) (node (node (node (lf 1679533) (lf 15301640278) (lf 1679533) (lf 1679533)) (lf 16711622825) (lf 53332555817037) (lf 3547567)) (node (lf 972878684649324680) (lf 11806208975238779568160) (lf 9445746397716005191888) (lf 3473749)) (node (lf 15101075617) (lf 12101532530700077023300) (lf 15906676909) (lf 12214902838)) (node (lf 837769598330101906) (lf 14027432137) (lf 1007707) (lf 123156577386536))) (node (node (node (lf 139273) (lf 136354877866086) (lf 139273) (lf 139273)) (lf 106115557187757) (lf 15101305045) (lf 3195157)) (node (lf 6241361947) (lf 9445602264933327044768) (lf 130307497681093) (lf 3440993)) (node (lf 1035927981531652230) (lf 120410416455883) (lf 16040960177) (lf 12214919222)) (node (lf 846776247694688404) (lf 51132995510293) (lf 140753327849660) (lf 139650057355316))) (node (node (lf 7748434236364146507923) (lf 1564735) (lf 52232909938767) (lf 3391797)) (node (lf 14832607389) (lf 1459212463857270853) (lf 135805726941351) (lf 3457387)) (node (lf 828755251310133384) (lf 14027432133) (lf 2023603) (lf 12214255633)) (node (lf 9076653869361651826838) (lf 1540282755446358086) (lf 9445881521099734106302) (lf 14631256154))))))
set_option maxRecDepth 524288 in
private def p2175849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2776095864b8c96011a43ec72b10f9276e2dd85430506179a4ecc235030526960358069042608244d2878893af135c296860b139615ba4eac5a50e2a190437889d38a8613ca4e8c5e5139f11dc3ca49cd80da01ac30588c49397150427949c984c61e124e3c88d0b492716324802c9387226c3c649b988da11c44dc49c18c6e26fe38b85a2937b080c2d149bb8a3a0bec26a49b9885e1e624dbc31d05ee0d424dac5a513671c5c31b89b18dce135a4d7c32107fd26b62cf89ab8e2a26a632089a78e0e15da4d2c99f0f0126864d0871e934714b42b949a18d820f8a4cfc29505bd26761478784910322042d2499b86a21e324ccc2fb132f135447383e0932b0b941bc831a93270f3c21949038c4a26444798539120526462ed85d908d224ca49ac3c11269263e110898d82ae0602479c27711e5262e1c1837f09c517ce2f9898988c614f42eb45f38be6175c2ec846511e5261e1c4898588ca01024c1c385062d26062a7857092ff20ac290885c92fb004400987450a3614844bdc7510e9e25e626484e692eb25d429d8539112201044bbc2770bb525d62eb85d904ea22424b9c973104e14843e149738a2614543db489188b622424b8c551077615c24b7c2950b8218024b6c27303b525ae1968504910703e41c4888292d306bc16c49678426168a4b2c8ad0b3d258e0d2857092c316f44a7495f8e5e24642cf46af8e0a1aba4aec7150b41256e23784a892b3238c38b4957831601024aac2370b65254e11b85b0912b190444a495188ee253e14185e8929b1c6c364494b8e561b124a4c8bb0dc9251e0a384e4928b0c842784391871e0e424a1c22d11f525060da825d03b1197611681af05ad18d602386350cb91b0e3618687038524fe35d87270db924f629a8040927709cc2ed46778c7e19da339c71b0ce523a6474889a92730c4c27149378a7215ca49ac5350ae524ce29c888292630c8427a490d85122432497c1570a0d24b623b85e892570ea42b849298aaa17f2493c5e5124b236c36d4923832e016a31cc6390dbd0e461c885e48d2b1a5412c49218e4e19fa48fc7270dcd24762a184f692370c3c1f849198c721c62334c7230cd1245e2f483970bcd24562e4824c92271c943354911835e0b7a487c269049924360dc81fa921722a427a46758c7619d2484c5770cfa1cac383490786160fc2482c54b0bfd240e23385d69203236c33e48ff8c6e1bca47ec4710bd1235e46b867491f706bc17046878c7e1a1a47cc23b11ef06bc0c048f58a6615ca479c275008123c646e85a291df1c5c476c7270cfe0722475c1b3043607f2360c63d0d8123a61f288e78dd61c1435f48e583921b04371868491c71c9c35d48e1846a16d246fc8a30d05237638a88db8e561ca246cc8bb0e29235e382871c91ab08942d848d38c1e175a468c31306ad233e38e85a48d6318f435848cd86460ffc1cb84f091971b2438d872e919308c431585b08d571c4c35548c78432230a462c54b0ae122ae455867e918709cc17048c18b82183c45fc2730bb122f633e88bb8e561bc245cc3850081226e17d84da913316fc1e5857690ff0dec45f45f589ce13941c385f38a6e01021bec3a906f917be2ab83a900b50df60cd805a86c7163c30885fc849316e4124887f06c617bc12485bb10ae16fc42385b90f3a1db43a6826d04d601041be8433086a15f41af88b90c0d0df6136879d0e9a09ac02083630bde09242dd88570b7e211c2dc876d048a034c303857d085e0d8400543638b7e211c1be80cd0f3a09242dc874d0be609ac02083630a72175a1bec76d0b7e211c3a688930b76215c3a6879d0b7216fc42382490bde1db444c82a106fa10dc2fa85dd04da09ac0208361111e094a2fac5bb10ae16e42df88470eda1e7444c82a10ba2093a1bec89b0bfe175c136826b0afa01041be84368bdf16ec42b85ef0eda1e742df88470aa622622f7c2490b76215c2df88470b721e743b685ef0bea22e41d28435048a176a2f7c2490b76215c2df88470b721e743a688bb0be609b402088bd0afa17bc21788bf86fa175a123c58b048e10ca45ec5bb10ae16e445b48bb84d617ce12485b910fd09262dd88570b7e211c2dc879d0eda1d3422c845b008209ac2f9857f049222e445d83630c0122ee216824e91730a8c150805a86c716ec3058856849317cc0de876d0e9a002c2c5857f0b7e211c2dd88570b7212541b18439049222de30586008be716fc42384590f3a1d3422d804104d616e42f9824a91670f8418e82f705e917ce2df884708b21e743a6845b008209ac2dd88570b721db415182a100b6226445985f3116b14ec2ec48b38b76215c2dc88b18c1622be2a885fc915b1b9c455c7270e2d1a3e34788a98e0a1bda453c081039122960698432914718ec37548a18aea227e17d83e0913b10041f18897912e1b1244dc24d0afe17fa44cc497092a016a44bc6410d71225636283fe91270f5c1ea800a91231164020488f837a002a325c6570c6700b4319864a911b1c5c445c6370cfe0712444c1e7110f1c54442c72b0d11220e29d804091031c5432086f109e521fe2dd88570c16176a43ec6f109e121ee2c4857f10e521e62d1885490ef195c02348758e0e1cac38a487382ae142a438c09707e921be0a384e690db084c3f1486b8fc621a610b87b090cf21943f182130f912196104820d0f99) (q (ReplayFast.packedGroup 6 0x269e39788f58e361bd2472c7310d820f82463c9a90d71223e47a87a08e0f27041f146498b7a269a214c06b00d2012c0248429055e0b722fcc7150c821c1c44c45f180d601a4101820d11861e22214c06b00d2231a04dc1b3121e1e12039c04d009201cc24f844f094101ce03987910f2a0f24236843b009a01243ac87390136126c214842d0c9215ec2bf858f0be2165c2fc87a90f02223c0358069137a0b7c3c488b3841a168a447c7150e2e22cc32086370d8a1aec2008a0d013a020403f800a8c930124026809b093610a43c8879511ca01cc236843b0eb21ce4324858914721ea444781b3036e002c05688b30b4606cc3c0806b00d2019c101820d01761e240e9860f05c1223e3d4858908da10ec3ac87390efa223c3c081bb001622cc4b385a30f12080c30789a4911f1df43d4858908da10ec3ac87390412168c459888f0f0922ce1e487150e2e190431b86c50d7622cc1ff4a398876182426e8a2f8b121e443ca804b0eb210644a9822b047e1e34517815b14721e8451fc53309c928e61e4889705f61e941f0850b0d720c7444a4a2f80621ce40a54a2383721e12324c073145e1634024804d0136126c21688e508da10ec03580690eb21ce4511860f139a28e4265800b0c9228f605c80b500fd28e63d287910f2a11b421d8a38899f00242674a3b8d8e1c9c3844a238b1a288c3d486091476132421387a107d628f251dc7910f2a0f243ac87390f4a28ec265800b08321e3419083ff0d8a190435c8a0d010228f603f80b50b6128ee3d287910f2a28e63d0889714721e3244bc3c906420bec1ff889707c128e60368067146e0bbc1748350946f01b4033804d0eb200cc39c833306360d4251ac6090a2a16c411f877894471e243c8879500d6019c2ce841b146a259c2d1859f0efa080c10b820d0ef21e040c18181028e055c5114a35879201b403387150e2e190431b86c50d7626de1ff89b707c1109e3ac8739099a002a04dc7910f2a10ec0348067095e026c21387a9145a168c38b86370d762834519c081017928c60d984c90b1928be0268049085617042504a2d80d2019c515c2030181289e2b885730a9614cc511c7a50a221e82472c7910f2a109c3d4809b087601a403380c1017a080c0408a228c7318e438c442780ce026c0348427018122763d082f709b5109e04d87950876109c11b877c884f1e44101806900ce02f404088e51419026e04e87910f2a0f24236843b00d2019c04d87a90802109c36280810c821c5431ec9bd0185026e3c8843b08da22740348067005e1ce431e80a70456026c061463d813a1e443ca83c900d2019c02487590f0202b403780c3040607ac348863d0d9a100244ec06900ce227451387a9046e030a513c09d0f2a0f24036806900ce100436286410d721c541f082f70186080c1198a26945301b40338356944f16943bc8523143f0d5c3c6489d813a1e54040842787922272039c7910f2a0f24236843b00da01a4033804d00921d64019802f0e72109c250846b0c1a12bc039809d00f202b400582ed05ce0d3c3c68a1f043a030c040889c943f1e441e4806900ce287c0618203044e08ac3bc87a90a4616942008a2592961c52039c7910afa2894101806d00d2019c3ac8739017a02040398a1f141a002c4aa82330d760bb417387a90ef218dc1a787170f1a148c2d24a2580d2019c0604a23941a27064e086ba94430d543c648e98c8202744744a1f805e1ce4039809a93471904474c6c508011bc647484d70dca190437889a300da01ac30889cd0ae21e942a084f1064210643c649a38f5a16ec4d1879d082610243c6879107922876318889a934718743d685bb08ee23a426b86e50c821ca4036806b1345286e12a81c494330f241f04a1788de129a50ac06b00ce08a44c649a38ae226762a085e48dd710ec25346bf8c3a15c231dc4d70c6326a437244dd8c2216c21f5c08107d61e4431884190f2a1e341e482fb07ca1afc31d86eb09ba23a630e89a28c630fac3c880810f5218c43ce84150f2a1e341e4851d05f623a2318c79509461ea41f58631083519264ce82de8c630cd41f587910792020405c84d100da01ac033875900621ce4318851f0a2227f43bc87a5030227340ab87ad02a21e042dd84770112002c195835105ee0f9435c86bb0c8218dc36287290e2e100449681e50b4518c63c883c900ba167c38a87170c8218dc36287290d761b9c50684d713de10ec223852d005a19244ff86310f5a1a9c2dd84770bca0ffc2a3854306490fae036806b0822102c20783eb0f521e543ce878d0a3a167c38a87170c8218dc39486e709ae14b44ff87ad0b7611dc2f285410ad9284e12a85dc942314744b24a0f846a16c2506c3c907c525964b284d690eb15dc43a85a0933701b403385211335281e019802f140d282e2e1844f0bb528261ff831d06a1281e1f5846a940b0d9421c4a038b8a1e12500c5c10c1617624ffc5c10c16175a33fc5c10bad070e0e189c10cfd27f603580670a3e060c3bc469d8e660afc31fc63f0d3927ee190854309e127e62e485fe93ef01ac0338229030527d6288859e82f301ac033815702f127ce4f481de93e306dc00549ef8a5e0bf426a49ed8c3a16c24d1c06d00d6268a4f5c06d00d618742b949e984d21e124f3c1b50f09279614f878493c7170c21749e18b8a092a4efc5410a09) (ReplayFast.packedGroup 6 0x2a32ac7230ca9237e46f81c489e30c8428984f092170b941b244f189e2252426a46c9801e03ec49946bd8aee28ec1ff46a9801e004c1fb45f191261ea43d08795013601cc03680670876113c22a879d0f220f242f887a50d5214743c68a7114721eb42a084770b761794397871b0d7a1b244db46bb94e21eb2354c7a50f2a026c22a87910792224c227879d0f5210ec2cf89a50e2e1c6438a82fd05f61c9c38d872b0d761b7c36283e30d5211dc48587ac8d5301741ff84a709520e3407083250c661aa2485c07314e117c644987a90f4214442f889f50def242c38e46e7808e028432d87030ccd17c63ca809b08aa224c227843b0f521e74543841b0f4214443c883c900da01ac2f8878913ea269438b871d05fa1c9c38286e70dee2a2c4eb87ac95171ea43d089f50e321c6c36f832308ee129c2548129066a0174537c3b50d66267e3918655008d17c644984ed14de1e843d485110be2168438b87270dce135c29689c9140117c630782030be2267c3c04a8987c2239c26d4a878f421e4428883c913ea269438e82f70e0a27c437b84f4950b0a7c1004a358c12163c4f5489391261e943ca87090f422a142c78a67146a1bc2542c89314dd299e2c786110b5d27c60368067063a0c8453347598e721d644f84a2f8e361af2449c893140b164430e85ae912700cc02680730136224c2c38581084e28143c248938b221e5404d87390eb210ec22785c308aa1e7430e89cd0b621eb423b8a2f11261632175c2eb06c9298e28a84da918709fc531469f80d601a4101820d04121e243be862511851a4e34f8692950716ec2f34a8184c6092a017c049005e01ec06a4a778e721d64005466b8366163231ec09d03d5026e039806d00d200bc019809b0c7a21bc235463d8c7a1e5232bc0470cae1c9433580c694e3182c2a5859513d528862de8a768c7b29c43d4845f0f3a1e6423783cd150218f43d0809b00da019c51c89cd0a821eb42de85e50e5e1c6c364871907fe167c18e851d14412a0653887a908be1e7431e87a101361e643d28511147215043ca83cd08de29fc536878c8d9722a43654a7f80da019c3ac804d06aa0d5c183833294fb16fc43a4a7b91ba179253cc1bf0b1929de4af85e494eb150c2f24a718136187453887ad14e7163c2d74a718bc2187404d8a6f14d316442d74a078a861e92374c71b0dd2135a31ec63d1471192638a872b0c912346036806711a127ae2e085fc93cb11bc3ca49a58b3e223e4ac83e090df188c26247098a6627aa31ec5330a82026c3cc806d00d601a4033802f006616fc38484c90a96138c2b987ad0c3a188c3d4879d08d611c41f785e50e5e1c6c38c863c8e1314cc036806b00960134361c5590c1615ca04dc09b0f2912d6264886e86771b0c1f1409b8676026c20b87a8846301ac03482311185026e3cc833b096a01cc04d84810f5a170438487810b2e279430047098f3212043d685f10b461c5c3938709111d243e20a878c911f1e642df83cd0aed1ca61fe84f48be3080c4d285f10ef9196632c80468c0b1c9c38488988c07180c2bc860481370cec3cc83cd00ba10ec39487ad0b7a026c2d187170e321c54393871b0e561aec367872f0d8a10842f285e907fe10041ca810d008e195c392866b111e117c3c8488f941a0ce606e80c681371ca43d6833b096a1e6421d845f0f2210543c682030b7a0f34035806906721c6c368872f084217a4062827f05be1e24109820d0efa1e043c285c501350ce635e86c90e320f841ff83390b3d1ca63cc83cd06761ca4101806900ce10ec22f8791082a1e344b7859f0e2e1c54393872b0d761b1450684010102027405d472986761e641e684b500e6168c38a872b0d8a0ffc2e084150f1a0c84394433b8f3201cc0348067005e00cc3ce846b140e243c05d840f0822080c3ca878d0f520f34237833b0f5a25bc2d385c10e2a1cac36283ff0642182c394c88f0f4a16542fe433b88221ea43ca840f0f1a16f421d83cd08de29a439787290e361cac36487190db60ffc2d3833b094d29be51c804b009a1562536c32107fe1b2c38286f709e1223e2a0806d00d6152c3d2832107fe1b2c38286f709e2144c4474a6b8a662802513c06d00d6289a487c09d121e1eb42de84710f2a0f3420086cd0dc61cc4534c5e50a8228e2487c90f0f0925be28b89cd0f492576307896e921f170404e807300d601a4024875914d2182c300857f0b1e165c2ca87a90f021e943ca80ad079a11bc20780b500ea10043c682df121e1b1428b88650e562572534c09d04fe0a3c14f87890f021e541e6846f082210043d486cd041a1b8c34881e88dc31b8c3704a058012034c5024a67869e1e32532c3e107921e52531c09d03d1298618684e294bf1d6439c889294bb06e414f85c9049529260348067046e10445244a5b813a1012344c57508011906320868903d5296628b859e94af01b40338313081e0d5a52ac4110b5d294e0dc825280e701cc026804908aa117c24d4a5189ea293e31b86f2949b100436386378c6e1c242bb4a4b84aa0b5a524c0970185287e03680670a3a287a4d8c6370a5a26c24cfc06b00d2183c4cf4a4784fe079a520c081148129160da824a9487035c1294a4185ee0fd2267c4cf0b1928e6036806b0ae2173c2b649c180da01ac35f48ff8aee13cc47f87088d1b1c6c34649bd89e6))) (q (q (ReplayFast.packedGroup 6 0x2cee1e4840096730f2432d4b378106071a59ac11705b92cce003800500312ab626484e483ff170c2ed85d703fe10ca4a4c5c308aa176c2eb818f079e1aa455689490a7a010407880fb086e0fdc51cc3a3121525262e184550bb6175c0c783cf0d522ab44a480fb008221fc21b8071147125260c783cf08aa1aa42e183f307ee10341c3831900820b944a44b318316052a222c447088a18ca1eec3dd09b52cbe290889a965b1e8c3254b2b8a462092520c91f1242136c52081c894f729ec2d0443f887e0ecc2534b29842a168a593c4e709c606340a54b258a6615a2591c98b07891a8635386a096430f245834895912a1c5258fc8cb0bc92c7611e85b691ab164c46a4b1b8a8618dc39685e496330ea41984b178a66138a58ac4c909c52c4e1cd83c49623135c43b852f0c652c3e2c481fa8f33164c3cc4b0d8b2610443ccc22b0b651986330864c820b019403084aa81b71e6400380050dc5031e08280db018d2c2e11585b09613199432c4b078c6e1cb2582c12d0c9e19c2581c44505fa0f82580c7d508de1f4a57fcaff042e084c3d74aff8f6a08543e64afd95fa083c10a87c895fb1ebc10487b095f316f43ff4af795ee2be44238afb890220f257cc47108ee20ea57bc857108a11bc4274af5873a0e9c1aa4aeb869a15b2552c85d0a3e1f1a549c4cf00820c542744a39823a03524bac3eb0f411dd63fb894f0fc11dce0088a928edf13d4430449d8022003c0ee4499893a015c24c476d80a6013c24f476b824202b23b4c4cd0a091d9e0a681e0804b019c0124765800206fa3b1c3f501fa0fc23b0c1b70ec1143e00d80190a1d0fee1fd81ea8ec302443afc1dd03b6062c0a6475d8c4a2baa3adc515147117ce31385f28eaf170c4ba400b8e92002a3a5c7470eb91ce63a1875a8e6b1cfc3ab47278e9a1c9a392c7530e491c6e3aa871a8e271d1438947118e7a1c42387c74f0e1d1c3639d870c8e071d0438146e38e961b8a02dc73900b51a6e39b869a802b003400a4025801a0092010c05f0041007e02f801e80b71cd402d4007800e016a002c00500b5002e3b4800a8ebb1d9c005475b8ec6002a3abc75f00151c9e3b6800a8e4b1dcc005471b8eea002a389c76500151c463ae800a8e1f1dbc005470d8eb6002a381c76100151b8e3b5800a8d371d5c005405180a2002a027c04f0015006e00d800a803300640054015802a002a029c0530015005e00b800a805b1a6c016466d8d3619b2023c703008d193e381864e8d4b1c0c35246658e261992330c7130cc1191e38986468cbf1c9432f465b8e36196a367c7270d9d1b4e37186d28d9b1b8c36645778e2215da385c70f0aed196e38585768ca71c342bb40478cb6011a016c6530059193e327802c9333144c4cc488380d2220a03ec01b154901ee03d807c92eb18944ba442984e610a2579c40d14fd2b762ca8adc9547006c5514aef8b322bba557c599155d2a661118a98946316645184af18a2a135a513c60b144d17be00d85ee8343018c0d0412d80c204b2097c061025d22c62e088b0876b01941da42478b0a091a54bc62115c925061168940846318841184a9180da2a424c1c013130525762cb895c8667006c199433180360cc2012c01500490f1603683c4836301ac0d8437d80360df20adc01902b502b600b80ac862f004c18b414180d205020afc01902bd057600c815c8637004c18d431980260c620a8c01102a10536008814c829f00440a7414b8022052a485c37912152a5654b8a94932b004c4ca4aef83722aba576c02301812bae2e2826311060b82574c13905c12b9e1d5839d0ae12b7e2b5839f0ae51ba63748ade95cb171455f4ae392be2a0a38cc72f0e361c644fa4ae180460d5256fc72f15052b762a589f88e0b047412946ff8e0a1bfa56dc47710592b6601180c295af06bc299856a8d031c6c34046fd8e4e1bf256ac58f13f12b4e011818095a30c442754acf823a0932566c3cd10592b2e1e084c29107176444185da959308e416c4ac7824e12b236cc47d0bd1194601686d90ca12b1624083cd07fd0e0e2b583830ae12b0e08b82de958320d42a188388d471ad439286a2957f098c2ec4abd863a101255dc02301752ae618e83548c9b19340164a2188e22882320c6410e292ade18484e29283051c4a049e184c6278255ac32111b313d446c859e956704641294ab1879a20ba395c62f078615c2362c3bb06a11a2638a872b0d8a1c6438d872f0d12179249ec32906120d4a391c31109c519e612e82d6899f14dc49e407d80fa133a32ac0470caa19e2353c7230d4d2abe0ab81f88deb1c6c37a84f2955b0f3c22a85db132607fe217818f01e221fc02041f783fe15fc0fb492f8b3224ba555c5170642167c512840495530a1c553c4890bd12a96198839b075215b2551c29d06f9223644685a2954311a42338040930b118c4c24a9f88ea12ac1c683fe953b00f401f827c9537048c15546f78a221bdc2d04a99852602a40fd4a978b8e172c4044a95909e17243ff4a938026139a548c3830789265e1e58996924700644914a8f8aa60a842ff4a8d85f61fe2545c1a50aa615c2544c00f00260fd244fc3cb113d2a1e17d8a889477061c13e489985f6226426a88a30e19237e17d88df09a928e646f84d693af1dcc02d49b7801229e2178c433086a0bc41b2494981e210da3b8c7710ea2) (ReplayFast.packedGroup 6 0x2f245e74bd197761cea5e7c00100061aa438884b1179e1c54442871d0cea1c5c4908bbd17761c340e2825517a2067c0b24bd18006000416c827f0e0606e40f3873e977700340088bba977b000c00080370e4a162400680110ee61d3c28f8bbc979f000c00080370e4a168c0018001006e1c945e4c00d002208545de44b187b6000c00080370e4a1aa43888743042612c412a870317921d542d185bb000600045e6c7170c6e0f240054bcb8a3e26d25e4c5850bb615fc5478bc900b60a8c300811d049d2f2601a803911622f1424a846a978f016c54782a50ec92f1624888b097670a8c15387648963000400186a90e221d0c5d98755006e1c9410984b1001522e636588b9028112c65e287430006000401b87250b0a15fc01a800f001a168c38a8721110a252c31f84b10176027459d846d0c0209fc0f881e90e7d12c62c2857f024e0afc13f860109621b2a5e2c003000200dc39285850afe003c00680c3017e044c04e8749015a168c0f887150c02252c2368b3a9767000c00080370e4a084c5d98003000200dc392800f001a0a0c2d187150e42221431f81e9057e2f0e04e812701752f062c58013001e000c00083f708aa117c37184710e992ef639d8bbb835e060a5dccb3b0e912ede2a98bb6976b15fc2c48baf8a0a142c2a7815a8b6708fc2d94037806e15fc20b85af0c5200de01b857f13d900de3a480370eaa162c5da8baf0e992ec639a81b30e792ebe3a3822b047a1cfc3a185bb175d00de3a4874d0002000c5d88037087616142bf8589006a003c00680390c122ee43a081b90ed62eec5de874708d6125424b805b047a0a8436585ff017a155c20c87710ee61d145dfc8970e9d2ef62c58bb4977718242bf85b097731d042c2857f0c12180451a819b05462ede2a8805a9763000c000846d08ee11bc3aa86e30c222ec25dac411151116ae2d589ae97672eac39a4bb18b0a15fc2c5800300720d8c30085530aa20d9402d811b0871237e273874e806f16145d580370c4225242ed40378006000435480370e211aa60da8740806f00dc3aa87490e9a162c354874717561cfc3a18585006a003c0068003000208145d886e317662ed405d80bd0b5a175c2ed852d04aa237a5dac5850b161dac056811908652ece2c2858b028204443658432976316f45d7cb2112a12eae0dc874091ab29b43b84243874610da01bc585006e00d430485db048606cc0dc88d504f9090e2c286090bb609542eb852d0b161aa43a3857f006a000c000873f12921d0c3a081b504861c4430082050ed61b2c46fc589001e00340018001017a02ec20c823f0ee61d14386874f12fa237a528c1b50e052526000827304c606fa45cc1150c011b2e08b81408c87025c0ed45ab8d9613d22d4c27904f60102252c5d90bae09e413d88b8803b16444308593108a16a42d585790af6080c3d68755003a0bdc11f87c71292190c42e84a510560c4429989578bb2175c27280ff12ad129641c82f70642146c27a83c90de61be447186b10d9a286419f83ff08760ebc2528baa929321843e382f70f5a1d544a4884f079a190c42e8313105616fc190851b14a12eb637984f49293252422a85db0bae09ac136838700812eae23684bf10ad1dbe1e183548ddb0b8c19946858786131a341c3cd0cb5190e43087f50f561f1c28a8a630dca1bbc45d88850cee1dbc0f5816906420c8c04f8642803b20242bd823f0f8e164443088450b5215e410187ad0f561d5400e85d90bae138c12a826b04da10ec42e81c51122261455080410a2a1a0c3428af710720d9c33a86c1112e2d2c506401d847e1f1c2c8886104061eb43aa852d003a0954136875b099e217200ec23f0b56164442285a90af215fc10187ad0eaa176c00e89911071007621d852d079221843d687550f8e2eac42e851515e21b9437686ef117626a436086770ede22840b4831d00392eae2678ba981e609425d3c5790afe094a00ec01d06a620aa55fc585157d18c631884d4849309244004ba58f3a00143934ba38a3e16825d0c007002d2e7e09f80c2973b003c00983f897370c54271434580ca017c1a2878a8907120c2f24b998a5a135a5cbc481107d2e564d4867d03912e4e1e084c697230f2c2104b8f8e2e1682455c8ab038d05ae46b816a971b0f243dc4b8b88ca176a5c3c2f701020f92039c073170d2e2600780130e8e117c1fc407380d201b403984c6970f01a403684c48c87267c3218020970b160c1f94b83842a084440c4b818876284a5bfc2e506f20c625bec321067d2dee09580e9095119c61e7845507e504be338812e96f316442c987f096ef02fc06080f502812dd61e6863696e70f241ff4b71883216d251fc4c9147d2dae2a38b6a8ce3011c3384b6f89560db42544b6d8c4a1f8a5b5c51f16212da6222887696cf0ec418f834296cb1df400280070e210d061d8831f06812d8e0878b6188ea21da330c66101092d7e050840496bb06b42b9466f8a86217a096c66f10ee04b45adc3b109552d6623b884296af0c4c2754b5586260fc25a9c30d07e119a633489c496a30e541ff4b3f88f62cfa5a7c5c30bb6176429f8890969b11dc59d4b0b8b262c2a5a5c0830c9a191c0108168969310642d74b47879221125a2c8a309ad2d0e0dd871a9683017c031816c961307a458480a2967f0e4425348e991d202ea59ec41914d1)) (q (ReplayFast.packedGroup 6 0x95c0e38b7b166f11bc539cbcf0dc525ee00080030e7e1c9412c87430c83081432085a291171cfc01c82590e8608142d187171242000400187030b9200dc01a800f001a027405d8085028204440e382550499184e00180010c261c92072c1270282045408880e48c271cfc12c8743040a1d9225ec03904b200d4007800d0002163c54485830c1222e405e80ad0ed6047c30044b7806e094a072c2590e861cfc10280370006000407282be895f11c4243cb07129d11fe2aa84ae825f08145de40e584aa093438140398002000c0058039082e03943aa861314e5039612c87430e7e0a0c001800117821d1c1e4820501ca1b8c2de8bbc81cb00e412c87430e7e0a0c10281e7089e2eec445868a80731cfc12c8743040a000c00087250072105409785a50e2a22140728343840a0a0404f81e881cb09643a1873f040a2f043a3800300021c9401c841501ca1d5409785a50e2e248438a894b0e3a1abc3a283c903821cdc007800d090e191443b831f07fe100c23f838f013a1b8c1a185c7003e058412080bb097a12dc0e282550bb5121e12c87430e7e08145e08747000600043928039082a03943aa812f0b4a1c5c490863d090e1d1231ec257166d121e2d2871711c61cdc4e382550c6618342e0863c825f1d1400980110a3a145c4bd40e5807210543a28bc10e8e000c000872507921cfc25182590e86081439b82830b461c5c38a872111c622144a5863f03d2039404f8623090e2f5409782be97ab1cfc1e482590e8608142d187151296121c00080030e2e221447182830e4218fc07281e9013e1cdc12a87030b8a21dc319863d85f2286421d85da890f121c18f83fe87b317142ee40399782000c00087250e7e09643a18205007215f42c183d90c7a1d54521c2830ec918f6246863d04fe1834300463d8c1a1cfc12c8743040a003c00685a30e2a1c84442863f03d2027405e8127057e0954505403980060004392873f04b21d0c102800f001a168c38a8721110a18fc01c863d017900e600180010e06171409a81270e7e09643a18205006e00d40008bd504aa0afc13f82830eaa290c306844f091a10bc25f8603073e00e25eac1350e7e09643a1820503ce09643a1873f006e00d4000827f050609343aa80d70c1a282a48ac73f04b21d0c10280370006000404e80ad023207a408f82830e0624543aa4bc187b62e22484c90903892efe08980ac96b711d45ad4bbb8006000412a87030c3e2e7e2e285da896317642e2870284b309643a98b9f0e8209643a984b10eaa2f043a680010006002c13185c50c4208f420884190e8e2efc3a24bab8af616ba5cfc417173d1a6611e84190c5616da12cc741006e003c00882590e7a09740ef42598e7e12c43aa800300022eec38682590d321d3a4eac547133d1a660098011175608244ea8013002214645d542598a3e08242d08717123e24840e481c51796039c158873704b21a64328837309b52f4e1e48636977708e45dd43dd87ba18da5e7c013001e11545e6c3cf07ed2f2612c86978c9e1a5a5e3c32d06a125a6312896897130004001874b08162e225dfc4770026000c00080110bb610ec2d8857b0b22139c5df87709783003c0068001047a030c05f813301592ef631b868b03cd2e7e11e800f001a2e7a5dcc50d0ea12ece2be85830bf92ec64d787709113027c20044b1896222225d5c9790ea1237e00180010af6165446f87708073000c01c836491bf004c008851111bd2a0628884f2911300dc00180010e060a3c5404887893a1cf2258c5c90e810db604e8bb881d70dac1b68a1881cb03ac15f80e501c22832075c0eb01ce2832257c55700b507b60a9829103ed00de257875503da000400186250e862eac39f8283096200dc39287659112168a354c73503721c0a258c003000200dc3928213041a2ec2257c60b03db12bc3b2857f0b0a12c43aa85ff03da1cfc13f820303ce221c35444b1895e080c25887430d521c544428bab0e7e252614181e68d5312bc10186a88ecb12bc10186a909621d0c00180010eca1d542a0871511b61c0c0dc873f11d30a0c54147658a8212bc1018003000200dc3928589002600442a587710eca13a43a788818a2222023b9c5bf16e91d9600180010a961dc401b87250b1214b43b9874f0a2226d2258c5890026004446f84af045e12bc10184b10eaa000c00080370e4a23a4386851f0b4a1c7445485850afe1d942ff85410a9613cc3b848e9847212ba258c4b10006000401b8725095e161449d85d70bb61c44296853312921d3c110870d0d97147c5e444b18b7612bc10186a90e2a12c43a38203000600045e686a98006000401b85a30e4912c6001800108aa1b8c4d483cd001512be00180010d521c44258874b095e1d543658739177a00dc3928013001e162c1fb843b08aa2f0422f86e30e9a16f42cf87150e3e236c37085e9095209fc09382db04c61d02365c003000200dc3928013001e162c1fb82130b461c0c38a81b911b61cfc22a8bc112c21b8a257c6a90b0a15fc5e78bb3178e1aa45e787650e86004c007858b0002000c258874b07ee2a2401b87250e2216142bf8035001a15442fe846d095e125436587490dc60f344b388e90e292f3e00785850afe00342ff86010aa6154402d8117024202ea3b2c28f052a1d925e4c215136912c60018001006e1c9425886a90e22) (ReplayFast.packedGroup 6 0x4c007800d06a20d4c1e183bb09761d3405d809d01520db45a684bd00b611b43aa8a950aa60a6c30342bd82120c7c37b874e833f000400183b10e4a0c7c3a781130e8e042400f8013001a16642d187490ee21c7428886af033e1d3415e847f0e2610541ab447f863e1d3c084800300020ec4392801f0b3212743b842bd863e1d3c1d783c30e8a0bec5be419f82261d1c084800300020ec439285a30e3e1b8438a894b003e1d241e485990ee2165c3aa85790026003423b847f07fe26bc21d831d0e26176c2ee856106a100460018001003e00442cb85990eaa1dc42a1831f0e9e042400180010762220439240358e3a22a4540401184aa007c01b85c500221d5414f860b03f617fc3008121176d00460008003006a0c7c3a781130e8e04241d887250b461c5c48f801f00260034008819f0a5a26ec5e587130e760f0c0bf815706a21dc418e86f6833f000400180350c46044c3a3810907621c942d187210c7e1c544a585c50e86007c01b864503f609fc14e829b057a016c0cf8ade8c8b188c00180010c8a1b8c22785d68c8b02741e587490c831204200403582261d1c084800300020ec439285a30e2a252c3a68035013a2d343a44035803e00dc01a800f001a07ec14e81410175185618f874f05fa1cdc5a54613863e226c3a745d3923e226a23fc00f001a11dc5a68bc30951044e23f81128a530a7c4fc44b78b7a12042f441138006000408987248767170445b41138002000c1d987110e86007c007800d096e1d442cc811308161d343a489670e2a252c25d80bb013a29cc25ec3cd08de100225dc01f006e00d40598141022a07ea089c3db006a003c0068112896f0f6c01a800f001a12dc089c0c3017e044c5c48140896f0c7c3a78109081e1d1424ec74906421bda23fc01f006a003c0068b0d0822030c05f8b9d022612ec310814087fb18542d8410982121d4c10183b0876700dc24e43b1803e164c4f642598a3e167a084c203006e003c0088109040609645e841098e86084c0ee873c820f041c08485e8871f0e941b2434185121d0218fc013002214cc2754303832e057212cc0370406085444340eb895a0e3c1da401f8002000c00f873d0e0600dc007801101cb09a40ef4039919a192a00fc74900721d3400f875504b21d0c39f8283040a079c346872f0b76254200fc74900720964007800d0006000438185c9003e163c07280eb0d221b3418f874706060f2415082a300b602b405e80bb083208fc2d6874502b62edc2fe846d074e26bc5dc431f803e104425e4303863e096401c800100061c0c00f80e5001e00341a080bd060602ea1a0c31f0002000c38185c9023212da181c58f0b9216b41818600863f03ac34886cd04b200e400080030e06007c072858f0b921d24007800d015a02f405d8411083216b43a3874515aa18041e4847f08da2ec2075c259007200040018703003e0394007800d01d602ec05e8419047e1c344be8745082216b439f87430e92081452387470792163c2e4800300022b54300854108da0c0c23f88d48607172401b870481d7007c2c7800100061c0c2e480ad0ed6047c304860081cb163c2e480350c1222e200fc00100061cfc3a480390e9a09643a18205001e003439285a30e3e1b8400f80eb0e962e7421d80e5017a049c59b84a881cb007c000800301d61d2c5ce87030b9209643a187250e7e08142d18715110a1c8431f80e504fe1dac48a85d30c0215f454440eb8002000c12c87430e4a1cfc10285a30e2a22140f587490792000400187030b9209643a180390e9a1c9439f82050b461c5444287210c7e007c07283430e3e1b844a58737001e003404e80bd063e049c54f8b690951039639f803904b21d0c1028035001e00340f4809d01ca02f200fc73f0e9200e43a6800300021c9412c8743040a168c38f86e10e2a252c0e0801f0e8e0c0c0b08241068209643a1873f040a1d2401c874d0b461c5c490863d0e2a22141a1871f0dc2238c00080030e061cdc43b84450c6603ac0f381eb063e129a1a0c3c9001e003423a8a9f17862cea181c73b04b21d0c39f82050006000439285a30e2a22140f38039003e106c12c87430e7e08143a4874d0006000439285a30e2e1d1c1e487150e3e1b844a5871d11521c0c2e4827f06060c7c1ff831d06821dc431b860b076217fc46f852909e50ec6009800d00221504279851106a21d3c2ae84ea86831d34009800d000600042ca8351075e129c21e86e314e2125c24a847f00b60554286431f84fe168c38e88a90b9200dc001800108da11bc1fe86e3063e1d442ca860708fe0344129431f89ee13d42a088df0c0d0c0e12c87430c821cfa00fc73f04b21d0c3a480390e9a000c0008725040a168c38a88850686103c3a28613063e0f6c2d187210c7e1c7c370871d0d5e1c5c4908737076619145b18877003e0ec45ad8b670682129c445851d06e2198c352830287670f6c39b865f11162d6c32a83b2911704ac15a8085038d0ece39b80030002222c3198bcf07661b8c23784aa9117095c0d082c2863f09643a1873f0002000c309874900721d3439282050b461c5444283430e3e1b844a581c10e6e003c00681610482222c5b18877063e2d6c5e184049117070412c816104820004001861304fe0f6c39f874900721d343928743040a168c38f86e10e2e248432f897b1116)))) (q (q (ReplayFast.packedGroup 6 0x13405e8081012e07245b2490380da01a4236847709821e72468c06900ce080c06080c300de29da201c06d00d2019c468835506ae1e4418e82f70792100c36386cd11c61c7c1f285a30102080c0614403879201b4034806707fe100c2368477013a1e74260843b07c2238c38b8a2b0b4523ce0368067120623cc48a87151296255c3c689330f220f2455c83fe92af0c842a1887c926713b453f49158b3e240e276806d00ce013428b86ed0f1923ce23b879d0092012c026848101b601a4236806d089e1302477c04b00920134019879107920ffc4f882f7063626541f082e7087a278c06d48ed87a60f4453b48df812e0fca376c3550dda0d5a33cc06b00d219e246ac1af0ad508a62c982290b6123361348a44860707f418181fa913707740ec80fb113522e60da81d9116f099413380409137063c020489188ee17941ff83950649195e0de873487270e2407f8040821706d432140dd8d9e16f420f8b910bd20e4c08580dd0cad222e2de84710b3e1c5c38a871f134a1b3c46d86e105fa0bec5c885e9167e129c0858a6e910f22042e284650d5219fc441c26b0bb122062e285db0bae09b433f476d879621d23aec3c3080e12fa3abc1550a0d1d565bc85b08ea70a6430047518c1e17042ab82970bfd1d3e3c08005000e1cd23a6c625035e15ca3a4c3c30c5e131a121c3cf0486264a3a3c20503cd1d16095844709511d0e035806702f912960258049009a0f1c1e783ff08de036a000c001094916a600085a88e8300045d0473f8002255a0ffc00103fd1cf60008b4e8e770004599473780022a4a028c00100a1013e000804e802f000400b40538002014a00cc0010031006e000801a8a1f000428747278002220a382c0010eb91bde0008aa0899f000426746a980022612352c00113211a4600089868cff000449946458002240a2f9c0010be5185600088f28c2700043ab45f5800222422d5c0010be901060008040848f03fc079824e839b00042c2857f0b16162400c801b002a29dc0e6852d048e184c38786150a161dc4322840d0e4a14444fa8717123e16ac1fb83510d9215842ed4645848e161432285db0cfe1874392467f800207343098019003615fc2c4850b0ee21c3c38985130a5a26cc4fa4645848e07343098a770c8919561c383188c8b162c29c86c906320fda320c59f13621c5a30ac001039a29dc4998001039a162c12383f1070e184c18c83f30b0a006c00a80fb0bb60d542b081cc8c2714cc0e646078b7a12042f245ab85ee1352123c001039a161453b85cf0baa26420e9c40f01790746000876c839b00042c2804f00a616ac30385d70bba27fc30e8725039a127c2c2858b0866091c07880d4839b000453b858512061ce438d86130e4e006400d80150dc616f423885e90e5e24644b3859f0e2206cc0e981d1039a05fc5da870f0a221dc2309c2830d51181e303800114ee2a8413587028c0f0004528871108aa1b8c53b858512061ce44c88a010c3a1c6c39285bd0426002c2e9c5a3079a26aa0e9c0010b1214cc0e98aa108d205242fa41d3800216142c585dd0b52074c18a83f68b57161422f84bb8c46175a165c273059603e407a85db096316140ed447f845e11fa24ec51f10e911fe0008a770c4a09cc0278019002e014423f81af035a12c400089330a6605343b381d901fa16142ed447f80021894139875d05b20b8423f88831266161407a81da88ff28042ec85850af207f415744258412271a1eec1db03be08d40a6431f84360532084c477094d037e306867e803f08841448aee802308840fb400d8642144c2d5400392b20f92000c31f0e9e007c39b800300020424008822b043a089c39287110e1a147c2d387170e2a247c36788db129600343aa85bb17960f743a58b89179e1d343718af70e92288425e85e9079a14940868425083e037c5b543dd923e0c7c3a783b187ba23b2006c0010006007c381800d0ea20a7c1b6c60b15b90d3e30585fe8683147c47785a6801b004400f82270019004e190800f879a11bc1ff400d8022007c115800d0e9a0c7c3a7800300021c944fa871d0cea1c5c48f8341171100361b6831f0e9e000c00087490e4a27d438e86750e2e247c006846f0dc60f3c1a08746801b0db41e3831f0e9e000c00087490e4a27d438a894b0e3e1b84009800f001a0ffc4d78401063a1c4c04e83b10e96103c5ce834f017a10ec1d78ac68763000c000831f0e9e1c944fa871d0cea12721b6c00300020c7c3a7870d06da11fc39289f50762127638b891f068111fe008822b003d044e18e811286db004400f822b0002000c3a5836d0e920c7c3a7872513ea1c544a58a73000600043a683cd08de26bc389840f15110db65c4831f0e9e000c000870d0a2a0044084801f07620d04451836c87630c7c3a785150022042400f867506db1c742d3822b0ea50d0618f874f0006000438685150022042400f822b043a1c9438889f50e2e298c309861511d900de1e586368023004400f83410e8200dc4f042bd923e136a0cfc3cd0c81044e1d7835080231d0400180010022002a02dc5d30e2d0046000800307621c9418f874f02261d1c08485a30e2e247c00887450a3a184a008c1130e8e000c00083b10e4a04242d1871512960f24008819f003e00dc1b6831d08060af404e875103f607f40ac832d053a016a1b6c747003e) (q (ReplayFast.packedGroup 6 0x2d3404e822b03f525d63ca80730f3a23b623b89b091d31afc0dc8593006623b42e2858c8dd301cc3ce86e90f4a1e5423b89bd0bd51ba635f86e90ef2285457187a88dd32a0c39789190dea1ba43d446f5842e2e8a35fc7810d7e1de410586f5130a1e944ba87a911d22e8a4c2c20b0a2a13cc37d8693129125d635f877912ea14843c68419140925d637a878105061ba6036806b0c3a15cc29686e88deb1e0435f87790416150437a872f12322e8c4e087a891df297c2c646f58f0216ec039879d12a21e5235fc06d00d61bd42a088ef0d7e1ea24b0c151030523be3c0820d148523a638a888512911df623889608deb1e0437a87a9041a23c447446f58f020a0c541878105061cbc37a898511de1df43ca8a4912ea1e424c2c073139e1e724bac94d00d2019c1e488ef08021df404e88e1046a0fac05d48ef8d1a1d1a37ac94d145e224c2f084d100e61e74024804d0b221e5424f87a508ee1bd4289878d15e6106447746f58b221bd43d248e991d21e02487c3cd090226ba462c5e9021a100233cc2890cf11b0e1e489a48d7726543d4469f8b2e0a5430044f980da01ac46244d9853e07ea260c221155d0e5e1cb8b50884f1cbc2f2402f806610cc2c681b5005d01ce311842700da01a40338073098611b4260852d09f21ea434f8203082a102c3ca878d0f220f2429987a112ea0bec28e80bb09b202744d186e48d3f1a7c27c87a90f42130429680730d761e44203878d0a3a26d235dc4f90f52168c27c87a900e613042968717123e26ec487469f8a66130227dc2e70b1913e620b80728983130421380de8983109c26085c30bad1306213806d00d2130c024804d0941109e227809a85df24bc3bc403389f200cc3118072806726e43c886c30f421aec3c682fb098213ec3d48033132213e450f85f10b0201743ce82ef0b4e1c5c38a871f123e236c37089ef09aa14b42eb89ff0c4a1eb43c485bb0e8a17a42f289c5050a2752177c4f905de1e9421384fb0f521a7c3c080a714591aee27c80330d8626e44c88a28898313e4019804d05de1e9426683650d8617c42c3858100da01a4025804908da1304217879d13ca036a27cc033009a0bbc3d284cd06ca1b0c2f884f90f3a270c23689850d7513e617787a50d861e8401989b913221e4427d87a900da01ac033805b0f1a0d4427c86230ae1016e28e805a938713ec3d486c312ea270c2d18715129600cc4dc89910f2201b4033879508360f2450449c385de1e9421384fb0f5201a403382030d3e02ec053878080b7016c2cf42ef8d861e8427d87a90a2226e43c8859f0e2e247c4e1804d09da0bbc36189b900662644036806706a127365cc85d6938f189449d42ef85de0cca4dcc79509f61ea44e383fb0f5a00cc36189b90632273453f49c780661b0c4dc840f063125ee4bd859e93731b0c2f887a10b0e0fdc1f583f0936701b4033831306a11b0e264806d00d6012c02685330d8615b24d8c5bb0bc9266e0a38182932b0fec3ca499392621e9235ac6b5076925ee15e871689f713ec3a1c7090f4113de47a84f689f713ec4bd86f10f2916b61e48a6c89f713444bd80330b5a10343c683190a2613ec3d245ad89a201b40338033132213ec3d2851313261e3227dc4d112f615ec0358067138213ec27c899b0ef21d0c2d68180932728dc177835093230ba418d498793d217724c2c5870b0226e24bdc61d17550c66174831892af0ba432a47438062283c0a88742926727243c4490386421af2479c3cd160e12da03cc07901592276035806702ae089c0c046718b7618da201cbd30e2d0fee1fd809d08061e3447987a500da01ac0198a2d0b461c5c38a891f11b619c42c384c9099a1e842f883190b76240c1f885e50f22150444e89ba8ce3100c3c688f30f4a0fec04e8a2d0b461c5446d871711c6013433887a10be2240c49987910b7617942a0895706620f4417183f092af240c04e806900ce012c28485050b321e044a7878902b608e40604933813a01a403383c905f624ca344c3d116a519c6299840311e61e941fd809d145a168c38a88db0e2e2484471804b0092013427182f70d122d944ab8791061a0cc4453804b0092013433880db013616f424083f30bca15f44ef495780d2019c4ab468989c60bdc04e806900ce1a243c88957879224ce51983e48d130c3453b83d301220fcc338809a87f7100c3c688f30f4a01ac03480670092255c1fd804b00920134344848108ee24ca1fdc3fb0f22100c3c688f30f4a01a403380490a8225ec2cf85a30a3a148c10187a10ef21324497897d8186030403780ac92f70f240258049009a1c544a58401033e2d34499c90301b6113c3ce43fb87f6234622a809a913b14b42b643fb88061e3447987a5120624cc2008405078e0c744bd87150d1222142a0897d11a20fec3c085990a0a132444e450d8af61432468c06900ce012410188d100121da40608599015925f628e85230f421de4264892f07e21e0418688d103d525ee201878d11e61e94035806900ce01244abc59f0b46148c10188d10ef206040048157015a0302499c4030f1a01b4035894d0d9a1cbc38f859f0a3a1e842dd85e50a8214cc2b6489d8b3e17c438b891f113a0fc248ac5990b19100e20185f1120601b4033803306aa0d5c18e82e3063623442d187170e2a24844a58405013a01a4033804b0092) (ReplayFast.packedGroup 6 0x19e11081ec803b163c00e405d89be255a026c02f000a001c3b8404b805e00140038738809325ac0178005000e143a019c7c502ae217a018c923005f01a4026804b009200bc5b2805d0062084c05e87a8806300c43d080330e121ea2019c7a500ce00c43d080330d2e138c17b85a30e2e238c4908a0300da10ec532406780621e643d0405d80d201340258049005e2d943c082050e861ea42d1871711c6087c3c8879500ce0bdc50c804d009601240178b6500d20814039879d0b461c54442834307921c5c490871f0dc2252c02e81c5088a1d1c15a8a9f10ed01b6026804b009200bc5b280310f4213844674067809a012c024802f16ca1e0403482050e861ea4039879d0b461c5444283e90f1a087c3c8879506860f244a5806d00ce01741a8831d094a0ffc2228b60843f01a4026804b009200bc5b28781040a1d0c3d485a30e2a252c38b892107d21e3401887a1062626cc468831d050e1aea05ec3e90f1a164c474406b84c62e7a034c7850f1100be01780690f5201ac3bc80bd042e1e2205ec0690f5200bc05e806b805e080c01887a100d6019c4cd40bd8ef2083c33c406980d208c43c44069817a1de4017821f04161e02017c02f0f1208c41f4878d00621e8417787ad07d60c4c184806914ed0bbe3d480310f4200cc378802f0f1210a417b875a80d31ea43c88795005e1e24039879d00d2019c2d18715045e02244a582ef0175026e28c89d2805f00bc3a187a8805f23c43ca87590af215fc01787a901361e441e485a30e2e238c1f582f714320f9421d808113e600c43d084e1130d1d663ac87a581361e423acc0310f4200cc37880730f3a00bc3d485a30e2e238c01887a107d21e34019804b0092013417b830914321d6421e88c2805f00bc3c083e90f1a1e5411b8b7100e61e742c785910f5a1e9423b82830a8617aa3a1c0310e8500be017809b80621e841f48a570f1900be3ca821f0f521e44039879d07d21e34036806900ce168c1e487170e2a238c4a5802f0b2e1eb423b8b4d07fe027410e831d114d00be10f81b3043a1e443d485a30e2e238c04d871512960f241f4878d00da01a4033802f07fe2cec18e809d114f0d445c380ba813700cc453809a843f0fa410f878c9187036c453c5c311dd00be039879d08ee00bc3d646c3840a07121fdc41107e50fa634b83eb05ee00c43d087090f520fa43d689ff12de10ec3ca88d10d861e421f4ca0300621e843848697066a0fa44c387a900e61e5446888a687d3012c024804d16ca1e543c2878900621e8438487a90426230c2cf87171242280c039869707d60cd41fd841b07d2233e50981c4918700c43d087090f5201cc3ce87850f121a5c019806d00d6012c024804d0a4615b43bc8541128e2d9410985bb0b461c5446d89d0914f106c1fd489d82522772449c92502111e66019869709c91e1634b806d00d618942b9475b88761e5446885a30f221c5c4718a188de31a5c271402f80e61e740258049009a11b423780db0b8e297c01746e98b2e06e414f81f8880b1014465892c82d305a433a88ce8d7f052c27446bb914e0fda34bc0310a661e822f8c5c111a5129638b88e314320bdc1f5c0310f4200cc58b42ef813a2d3205ec0310f4201ac03380bc825b025c11981dc817b051c4ec407985061d1a018c12d0f5a129430884a5025a1eb43ca82ef0f4a00c42c780330b821634034806700920fac2f887790a2a1bc43cc807901790fae252812d0f5a163c1f585ae8be304b43d684a50b1e173611f85b08063279c2c2812d0f5a129444986090bb624cc2c284a5112604b43d686090bb609542eb852d009a012c0248b6514461e042688031040a05442e687790eb60bbc3d245cd894a01ac033823f030513e613485dc84b71a5c12d44a5825a1eb430587a9025a1eb451387a9025a1eb42e084d10be2167c38b891f139910a62e0860f12750bbe30884f8850f01cc3ce84a50f2905e62ca854b0a0d04b635d812d0f2a1e442dd83c913561ba2096c6e90e3a22a4026804b009210a45b286bf0f52134401885cd081e1e543c6812d0406082410a87810ef205440bc8992825b04b414387810dd21c5c490804d009601242148b6505de1e2403580690f0a07141448a4a850f04b43748715110a1c5c490804d009601242148b650d7e1ea4177878900d601a403384250392095404082d7118602ea096c0730f3a17343ca84770d7e1ea43748715081e1e341ed871f0dc2221438b8921009a012c024842916ca0bbc3c4805d04461e0421281c901ce021432f81e7050e04b2374c6bf0f52167c35dc4290d7e1ea4177878909a200c428f8779047205444fe46798f02086433c878488530bbc3c484d10be2178435d8429138d1aee177878904e613442f886250bbd173635f86ba885317142e684288d7f0bbc3c4862100d601a411e89c905c119061e489a885df0bbc374854113810bbe37482ef140d0ae615c816485df1ea435f86e90a820bbc3d4806d00d619042b642ef8066147c17746e98d7e1ba447087a90a3e14443bc889d0f49238635f86e90b26238450a87790a421e34474c22b16e1087e2c9821f16e1238635f85930dd2134401887a50a2a144c3bc878d13ee054420c88e08dd301cc3ce86e90f52167c38a88db11da1e52374c0730f3a1ba43c286bf037209fc2c988e90f2225d4397894d0f2a))) (q (q (ReplayFast.packedGroup 6 0x2862127c5f5085a10ac135824e92eb2094419883f12ea2162474c59511d12eee5b485e491a7177418588d297731fcc1418818976f20544a787ee976b0f244d7486b90d6083410787b497630e741d5856e9743163c3004b9f879208c25cec5bb14f52e6e40b82830fe12e660da825d14592e2e0da8b8a9727077c05c81d88d2f20d43dc880d0d2e1f9a5c5c69504952e263c188030f6620140b287e0970f2d34420407180ae01c24f1c59913c616325a9c20f06422d4c2d04b7d8816237a5b8c3e90a1e07da5b4c5431009288e5118862968f2d1c41c4b67900211dc3fe4b638fbe084c40d4b618366086c0ec4b5b8eea20225aac853128a208a5a9c71d11521e025a8c3210f012d3e3f289af0fe12d2e41a882d135e207259fc1050f35000e00180e9134922ae45585a0966f089c0fc407580ea005a599c14303b101be037801696370e944854b198fee0a0c3f04b0d84022bce053801695c7005c0fd499d823a01c23b0c8db1339030e0618761177e02fa56ec7ef04121f6248ac1b912292b562fa826b0e7911462288040959f03f407f81de9543015c5504a73843629ca504c26f1411131630d84c4958f08745394ab9823e046c02781bb00fd2a8e13781da937b066c4de4aa180b20aba549c1ad14bd2a3e2d48a78951308342d048a58b96229453b842e950301641544a7f8a8617b253bc90b05ca014a539c1b303b929961e78a65086129be2a187da94db1fd410487de94cb01c41f94a6385c60cc2436c23303b5219643287f3040a2062432c86510d925b60d9896c92eb0c844ba4a5f8c4a15ba06ac5bb101101c603880d494af0f541eb805094a31eec37a880e94971f1c37a881a94932bf42d04a458246046c218c4310b0610d206ac0ef01a9000e001859e948708640ec4a378ffa0f243fd4a338b8e125421a49fb89b620fc42c89fb104928b611786429457236c2dd80bd144e17a2514c54310b1289e42984771081288e421847710a9257e4af85e8925316544944a1f869a28561bf83168d6302f4026433f86420f2419f86b10e15284e0de8252914b0f5c4524a09828e08b40f045f38c4e2e2c2f94a078c5e2e4a45ac29105bd0dde13c88b481cb06d40724243879e090c485843683870fdc04081c285eb0c141a8837705e9280e020826f130d27f60118415018527e62c681b7003527de2c481dc93e7132428249f1828607824f4c4c90a0d279e0cb815a93cb1704305893293c706ec0e6478589921e124efc11d14a5277614f82a513b30a9c3c845f18be2176c13b84ce93af17042a9834e93a30cac43d49cf844e27323cec5550f39273615389c9815207da439c4c910e5270e0ab8221072a13024e0c887101126f60c9856e8e370014003871a93770a4c01881b304320a4428781fc937315342a7850e936b15c42b48189036126ce2a586190c0526c60d9821b155d002e00380050015268e0d9821b12dd266e2668016932b141c0ac804893270e6c1984461881611841f94991804a106c05f497587921af210fc543043d17562ea8974930f024c0ed498584d213e44bac1db012619fa4b7c1570b3207f2137c27104de01024acc0950081255e2df87fe92671a9447789329277103453349338bb2175c23385a89247176c2eb88ef8a7216a2476c5071632142a474c5570bfd238613688d384d60102468c5db0bae09b426748cf86b6192a466c8b90d4a230e13586f69173182c44048878c46221a45bc7bb042e203a453c48114d91f0e105894887270e4c3e0851910b10e4e288851f0f8500be0178392913700bc44d488b805e22e2443c02f110d22060178880800300bc00045a9805e16a239fc02f0e7d07fe01781fe8e7b00bc39e4737805e1cda002c02f0009001e01780068e0b00bc38246f7805e1bda267c02f099d1eb60178aa28d5300bc35446c9805e1b22352c02f0d491a4601786908cff00bc33f4645805e19122f9c02f0be5185601786148c2700bc30945f5805e17d22f7c02f0bdd16ae01785aa86fb00bc1be4041805e01023d4c3c90f4b26ac2d147a18a9a1e7619682868f3300bc1f48005000e006c14347678a9616540bc8505065a00c222bc51109a9114e017845708a60102392c18b02a11bbe01780070e491b960178495092e275a273c02f028e251c273838711351a5601788b68cef063c0c681e089eb024c1178766894b00bc003870c872b00bc2cc81fd0a16129428342b382462b3a0b2c2070a2a136c37286ef1176221433b868709e613d40f381eb02ca07140e48395021a0acc073899f0d291e560cc815a88c300bc22e846100811e460178005000e1c0a3c6c20d03cd1e2601785330e461cfa3c2c02f06262d5427184e70ec60e240c680408f03146c27a4711837a1c423bcc511087a0f2c4454679823219e23b8c4b70fa50bae219837b05d51d6e2dd85e88eb30f343abc7170e8716fc31b44c5827e13123a0c299052e2d9239dc1ad05c116964ac85a48e7314b41d785688e1308fc56c46f182b2141a35dc6370e5a17b234bc543130913c617d84f08cf301d406a450f805e00143a0450d86f60d92284c3c91779137e1a9835506fe0c6a252c11f06f910a6011818287d706641f4c02f0e750bbe01780ef00810a1e2868508846316ec58d421f8a2e29b20f6c535173502f62a18a8280e7153c3ab406d8b922a3a034c5c51199) (ReplayFast.packedGroup 6 0x21625e6c8170f6a1f345e687e298ab06c40c3824a985b06340a8401d803a1f7a314c6291859146e5fa871b00161c4c026851b094923be11e813f11dd2fae5f587e898a714545e64c518f3e192a5adc8db16b52dc61558b70989f0694626c15303011a5e34b8832989715cc2b481950361312622d867e97371874114450d94ea2e6c2f442e988721434219420586a60ba426f41e9840a07a2492c4ab124a29d2623c14509c90ff611e83fc8f871f0c3dd4c2f8b9630ba622c5350e4516b601d81490b55146e2a1851b0b592b461df83509117222c29a8ad0988708dc34ac1b50d2a222c0ed814901260102542c3e9000e143c3a784511509252634689489883163c30885cc985f125c60dc2a30c011cf639e8c1b11c12476190891c984b04a42554c0d85420a8c025459d8b3a01ec5c4c5cb0c3a303444048ef882e25f203dc07b100d18b60a38c268c3f171c30583770bea23bc4ff407b80f630943e5407b80f6201a178c177029501ee402807b171212343fe862d101207042e1844f0c3e175c2ed818f04fa03dc61787f90a5a1fec178880316d213c2617c61f0d0b104c3424a918ae22a442b54bab8c22154c2ff4713800a001c3894b8980f61fec1788c2f1006163c24a84970f22275c1528a4f187e1fe417d8b8885e318741788bab06f530fe30e85cc837f00240df407b80f6201a61ec1a9028a10a261dc18b09d52b8620a83c315c124de1df89369873020c22383e281bb0f2c06e4c378a2e2512479c5bd11e5277e09189de930b17144c244f584e213d261ac5131289262631183770d52248a2f9c6270be6262430a4c3388323062588c54716210a2e0d1828a937708644dd48d38b8a234a4c2c1b5130913d601d84f49803182c6004b8b807e2e2a47ec5bd11f9285e21e8a168ea7124c3a948af8b8e22ba549c53b15250b3628885a085970b341654be98c4a2fa2607c619181d30562468c149837170c60d4865838221924b6c21912d921ce2cc887289f3171427c47518b2a1d420f6c4c903d91c460da8710805f063c0174429847210a2506c083088e2832161c06100c60b0a547c479025212a201cc511160600e2546c47714e928d63058597180227ac1d9855313b1287e29985d68c13006400b81fc886b174456885a880f7184c612861d0b8601ec2278a0b0bae2a7421a867e85e318742e1873d0a660dec2eb84cb0bea062c0c384eb143e15ca03dc61d1616184c30e807b05e2182420c85b7040603543fd87fd0fee20243f0850985061422178c6130c3a170c2eb81ff0bb619fc29c857d07aa03c42d8843105e208fc1c78059073226d2304c5c308b2116c2fa867f0bb2061c0b2c57315be0f1203dca350c12170c5d0819b0b1e22bc4ec8613184a163c30485af0b6228d42e18ba103360aa408d807b0b0e0dec11f84190ff61e0c40288030f961f843d98a8d02c90dee2e18c1b0a661cfa03dc5c3115e07fc21c837b08b2116c03d83650cfe0bcc5478a0096c3051c5b04c31870a138a1fec58f07f91c2620c8708985f201440087fd146e202423b8230985b105c60c4235828e08d4613c18302fe06940af4c19847e16da527c41914cd0dee219843906f60d946138c188c5b18b420b8b1c867f0f24527833e8e731064413433f8792194c45182fb0a26251419f84d50a821ce22dac23f0b69225e3fa87e50fd2225c3f74c2b87120e042b94c298a361f0245ec8bd0d8501ee03d8c2780120f5c1c78438886b03c407b82f1086a0e6426148c7918e0f82543c82b168e2a1a612c5c30c3a0ddc2fa892291df23bc2ed463185f618c2611c19702bd3086037875e98170bec4154b8d800a302a061c097046e10440614a4194821bca571cb8d0f7526ee0d989bb15c5225e23b8896983f150c4224a6f94de1f7a60ec543105528a6514885c8b4b16945064c1b8a7a11642eb4207840e1f7259ccb39108529ce0a38a729833132c53c4a8180ae2a0260bc0f100813056227860d176607fa5efc37117bd1d4e30d87529827045408f80c0954708b45514c1183520b5a607c553052e180a56ac5c70a66182c56a435f86be0102498c7f912621ff2606c5f50a76220a605c0070e1d302645c85f50a7609ac5004c078b2e01b2601cc03104930160048364980322c42cb8c00980721644198bb5107d300602b80590aa20aa43014bff854a17fa5fec13d09852fee11c82de97f315fc0ed4bf78afe024c4364bf5800e00143a54bf3881e0fc25f8c81704261f6a564c14300811b5e13f8068889300b436b84488517098c1458ac897df1b242eb4bed8c4a177c17081390cfd2f6e20788de966b048c59a4bcd8b76081c5ed42438b86115435285d70cfe1b24078824317992e3e1d88b8e97d70f243f34be98a7609d42ef4ba5800e2e925edcbdb0763247c1d84a758b7629d25f3c81f08ee208a5f2c239027e0b82252c00509492f8e2d485dc97c31acc1da4bdf86ea13525eec6230bbd2f6e37989d297b326ec0fd4bd780ae123c1784871879e21c25eac8dd0bcd2f463e782090fc92f3e3e882090fcd097e12f824a979706d41284bb99772218a457c495115d15be2a8856e978713cc0264ad595aa175a501c47700151bbe1178a028caf001437744518372195a226c44d08a12f0604b83f6977f2cc41254bbd8996005a49fc8dd017912e62dd89a8885b12e416e442b927e)) (q (ReplayFast.packedGroup 6 0x8e42bf8aa303ba05bc5fc82d509fe0e0a199c333001202b2384c23900461c2405d8ad903ea10542cd815f0072016424d8c0e915f08e4011801700322aec16881808e7b02940998aba822716142c08aaf02ae0e52007c7170e2a1c7c471894b0dc2286400784a705ee044a0cac75d09c601640ca873d0ad11d762718adf0ae61cf61a68b228e3309cc31085d88b8f16444f6448d80721ffa226c6230eb9106e5a3855710890fae38c8a74874b16ec433435f899208cc273857f07d501de03b872e869320e4605885c831323c44a7407384aa070a01cc5c700e600e42468c6f18da1672068c50f07d20d22039c9cf031201cc20d8657139e03444034189807212342e383bd115e15442b485710afa062422684c3085e10cc076835e83ff165c14f860080e7273c03940d1854603445d38c2e80e727e40ff841b007201cc5e2879080e727644fc8039091a171c0ff860104fe106c039873d074a01346068a85171a03d44fa43a5807212342e381ff0c02113c60a83a51466091450549f9807212342e381ff0c02113c08d8a4510fe2f5a4ecc039091a29c220dc039091a106a0ffc57d0072123422781fe939f185c01c499182662fea120c553048114de29b856c92fb057c569486784121ea230fc5950a9618642fe442590a627d442842a9828e13aa07ac715110a1e3203dc20d0f5100e6309803880e7183c2e3828f0c0215fc12f85f500d500e601c80730b2e22c403984250b2e01ec4ec83b280f7165c14f83b2807303d46378039181201ea01cc03918121ff201cc0f518121f84039897d084a200440288670792168c38b871d0e2a238c49088a91296155c30f87830f960aa43fb863d0072200a154cc010c3e182c1bd857b0b0e0ecc15489ea90cf187c433497d98de30243fd476b86461daa434c1b310d1239e58188e713dd23ae2ca887302ae22244e785ee9113055c4f44869815232123b5c47516e51bae10687e08dcb0204072469b906a20343f388330a222a222fdc0230c5917de2d581450081155e23c8888892f0834434442580e6106e2a9860b08362ecc2124495941a00e2212c1930ad631240ff441b8aa6182c30140f594e201ce24a849700e603d4150cb890f21093e26483ea81eb01cc24a849701ea01343728ba5049e0a821a4cb6511d61292150cc6f092a125c5fa800b0bf6001434d846d0e9e187c5b282090b461c544a58b3b18de2fd43a7861f16ca08242d18715013e0f2438b88e31872252c38e88a90f222b5401c8b8c81eb01cc07a424f83c6065e542879081eb125c24a8c6480ef246445940738c26125463785c70aa601cc2ce858f175618440cb819314d20a1c5488349130101ce03b87fd00e631bc03b807b0aa6171c305861f0482219c07a85a28483165c5ff40f58b8e31bc236855300e601dc03d860b0ff603d419a87170e2a1c7c3708b3f100a20043fb824f12962dcc191891f0e8a0904401424f964a14cc1d786eb0bad090628889ef005a18cc35b8877076a30920e7c8530a2e208a0d2cc7d104e067628e8858831b145c55a40f580ee154c24a860b1522064c4eb857b06f6090203bc2a1049e22e2039cc6f092e125423685c70b2a01dc26483eb063a01cc4fc841b0aad01ce03b85530b2a13242838159092a125c1f58a5700e6171c531818d0b1a25e40e780f4831b125424b80770b2a13241f58a6300e62c9a03bc61f0b2a01dc6318009083606340ce8159054a06ec586419d900e1f2c40187e10f66147c36584250a5a0954500418d834a0554649855302a206740c685f70ad5155e4038a370fee1ff43e58a2507fd106e15089d680ef31bc24b84950b8e295c2ab8077048331bc12087fa81eb0094637841b092e12542e3897d028203b407a803d01f2264421b8c050ed50906403880300b61fe203bc595054201dc0dc8159122a133458640778482009420d897d028203b407a80f71322093403b876a93f313241f58a57065627e264cc2550d8528965128966992f298c5934c9590a620c44118bb510791e760ab879c85d70bac21c4c9382aa008c0be4c91809a152c1434c8f844e008c6274c8d80461bb21d0c86510ce1f72175c3a105d52bb611c8aec86e30dc41b584a6991713340284bf3879e2fca644cc350ff9321e41e8c3510a12a1654285970e9d321610e81fa990709fc3a34c818356050c0c14c7f804a02ea498c5a30e3a22a440287f90a2e24c201ac03513e931f62888517104922b626780410bba062c272445793ea22b422b4c7b8356060c0c6856c98f308cc2734c77899a013a637c60b0485155e2ca855702aa141c637828698eb147428f87b698e705544f44c7182aa0a1a132c1b504c931be266833098db152c1b14a798b6625f2474c2a511d129064ec86008bf7125424b80068b6b10442da45b3828203d407c83f285e729043c042e9882216ca154c5c7055217ec08d843905d200241798a7898d70a5c4744c6986620faa633c7fb146e1fe4318880298cb152c3cc4c638aae0144195876898c31a340f44a139426013a62fc7e917d60ffa62ec3a70756141262dc1950322141a280c5010ad931661f5803106fa141a62bc82d106220344a887e69853006400d850a87d7142c1f5850496a3141c1d4850a89af135c5a84c1d983a209a132c26504a125ce4b98c2910492d4641f882510b22d443e04c299852) (ReplayFast.packedGroup 6 0x1b34349890f0e8e1b8c5b28871062a310a061c61d01850a862be8a788187001400381d50822002c26883fd009608943a7801514d201342898321054215f460c84a50186082c1798b6485430754208800b14d2013419082250e9e0ff402582350e360a0c1748955094a2d943c0868f0e8d08d60ea83fd009608943a7858f18ca1844026800b06421704352893304aa2d9417484a5117a1e020eac61d046a0754620871a83ab08d415080db0b7a001c00281d50e1e1d2c26e804d067e002a26ec5910b9908d60038005046a1b8c5c48702846b001c00281d50e1e1294290874b05f60cd41fe804b044a1d3c1e58235174a22bc21e854107c21ae446d88bb0efa1c6c6328bc2846b001c00289ec83ab001c002833507fa089400d8015049e13745b2823503a9146e2a088fe83ab187429981d5062e0dfc01f8c4a83ab138c275857b0b0216c40ea85d889bb001c1fe81c109ba10ec30e85331102177c2eb8a9d0b020c5c27144dd800e00143a5801b049e167406d83cb044a1d3c1fe804b0c3a14cc2df8577118e1a1c17b84e30b0232642ec43fd87fa0fa40038005002a23e438d8007000a006c3c8862b1712036c2de86990016120426e8b8d049e146a26ec713000e00143a583cb044a005417d88ef174a10f446342258a1e001c002859309ba089448687028827104c3b744dd8b2608ac26e8007000a164c30481b916e126ee22f83f291ef001c002801507d2168c2cf820311ee012c5058217042601343868b650a2205fc0a38b8c91ef167c1018007000a00541f489bb009a146447b49bb8406001c002801507d223dc00380051652083c5b287350b3226ea505c007000a168c459821704261cd42cc80d09413150414349f98a6627fa46ec8dd151927b6443870291ef23dc38649d98366139a457ca91115e26d206ec5bd01ba17924e7c2730a6618942ec49b9870a077c56783ef08d515161ae85450a55263e1e8830d07ee00bc274462b8c56104458e497d8f2e00e43d5495388ee11bc3fa80390fd522be1e2803f036122965c48af68f331e84287473d98ee322c029879883a30f3c53b81d1009e22945324723899a0b8c5d74709929e1fa2362c1b50c3a171444082690bb22ea433f465d907a0f24418450188ee24b44658b7289ff2d1c01c839e896b09fc125849a893f056c143439f873e0294416449b963220221dbc7eb050620421cfc0a515610e1e2c883838c3a254a1becc5b1301093e2c889f30a9a093a1afc0f702220502199c94f0506318439741cd8b8a23840e6824c865b2c642f3431b966601020f5c1eb0fe90c160a4804085eb14cc49c41cd837a073216ac2090a3a1db2102c5c50bb2175c13586a883eb16442d841a9824202c20d1c4c9125e21cc149837c82bf0c241a841558082133c3914019804608e40aa81af11ee10a41f481330032062c056c62505c100660118017035e08e447b8429015a04cc020815102be0064195830906a2068c4c882e1023e03ec05d41a38ac22c520afc239010e1cf2056c03d007e0efc0a88311099e14041a8401784e6005c056840f082a08e40d786130cfe2fb43a6838108d5005e00b8239012604e455d40b3847225f2056c239004602b4059815f0346057c059801715da04cc0118239017e025c1af8155000e137a0d1c6ed06a60dfc640804082bf005c5768023047202fc04480ad016604cc00d832b000e019c3768c2702860efc02040b3802e008c11c80bf011208e401181af077606041aa8329003102c624d8039093d02be1c4846a815b08e4049813915b102961e583c91075005e0588239002e04cc56c80a50152008c08f8c2703ae197200bc0a5016208e401180ad066602bc2878329002e029c0af88f6815f02c419980a50472008c0d1818102a60bd2056c0a5016208e40118089012602bc03780b306a60ca428780ad03463132059c06f060a09bc02081a909fd0296058823900460554052850f065a0ccc1aa8353012e0224037839f0612081449780ac814b08e401180b1014a047c099804f15b20cac049835506a60dfc1378c11008102c601182d50162015c059826f070e0e0a058c02304720b540aa80b103ea103c287832d076e09bc18d81e102de142c2c48aa286370554287832d096a263c056800906361b121dbc2d500460e1c1db415582aa068c0c04383814a013c1958ad0816702c416a81f50472008c05981e10706143c052811f009e266c16b832b02de142a1dbc32d076e0d421c3c0b105aa08e41828387002e1cf40d789b915d512d650483110969003e237800e8a0718644a142d5816608e401181af09fe09bc0588503002e0c1401183bf05aa0d42281c0b10472008c05383bf05aa0d441c381af0ada06040cc815e89ff0e0c0c082d703e6057a1c1c05900aa068c0c0803105ad0cce11c802315b20d541a9813906fe09bc4f8804085ab07d411c8023035e060416a82f51532029c0a9850f0652005a17ac15f00b2015419942d5836e06cc0af8055015907d611c802311ee08e42bf81dd17f22a8c2bd857d004605bc16a8ad903ea055427f850305ea22bc39e83e9076e0d441c38aea83eb008c11c80bb03ea1c2402a815e85ab08e42bf81dd02de2fe45518023027e04cc16382d51866273c1c1805902a606642cd80390936180a1c1c3e9076e27641a883a9070527661c38572939f))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd60dc828913c10b4e2b682d30ad1097e1c4802f04bd1cae31685fe84eb1aa413a873a8e37069c45a4713827e1894117827312860b8427a81ad0cfe1aa43864711882a131a387c45f17b91c3613987038c4e177a057c5db015e176237dc7d3160211dc37cc0390fbd03460dc87ca814f029c5de80d1009d1b8e09180b08d6306140d8419589ba14cc464861d0b5e16b4347875d032a06c2349c1b10ad906de0db804e8d0f024c343468f8c461aa462585df078216a2343c21d03b519a64dc85dc811b0234027466192921cba249c34714290da60ad83688923124424946578b8217ca316c3ab01610c1618281d8846f08dc4c3449389260012315c1bd009d0cc61988993125504861d38121000902ae055804e8b9b17345a182270c43055c557896f072a1846053899a8b9b16640ab84cd0a16141c2e685768c13089c4e445cd901217140dc87ad156608021b4cb51192e142a0bec05702f90cce09180048557015c02c82aa855b21ec4b740c78c3a031a11fc27f15dd08ee128824b02360ab2063cb890c120e7c0638847047e30cc0fa83331929031e3088b8908761b1411d8609073e2e6c11f8c33187e07d42c780c7101e202c408881b102e0ccc48740c7818e1d543fa87e9169e25343978a74818f031c427882b108a21844d783338e861b1a063c0c70462212a063c5bd0efa1cbc3968731129a1b3c3708b91083e2cfc3a284a709520da406385cd0fb5031e2de83330cd2031a308cb89047618241cf8b9b101a20c441787e7047e30cc61f81f50b1e2d2c41c894d0e5e1df2304c46d0b8a22942c789eb0c02066c15188b1000908ee5c4823b04c62a5c310838908d603e447d45cd8f9e2ed43e9425f849a097c0798040811f023c02745b58f7220cc578883487a718bc5fe409b85320a5c04d40918122013a1e8c3d307a2013a146c28d04950f5e139822d035e189433f894301f22fb21eac3d707aa013a0bdcaf90bc9014e26484e680a306bc0bd404f809e014c02880048b6700f42d48bf68aef153c2a6800489f70e7c2f08af715f22c1c3ba44df8c3631aa252c5190f6911464078451094a2042228c3cd08a216e431b445188a226fa26ec533128d12962e587f688ff102c4dd445188a2203c40d87e30b721fdc2e58811079a23cc38581e50d9a067a228c5c90fed104e0e481c501ce19821fec81b00722042153c2a5054e1e7400243dd8466008c0a38c790c5a25e42bf81b7061230a219fc51d0b3d0bce11c891085d30f2c45342058b8a0814267846504da176a133c5d709c608961c2873e83a30a9c0024197950217fc1d5860082fb016415640db879a1082068c4fb09c5030e01d80fd07b9006e13485c50bb2176c267800b81e62f2a003c2790bb100161f4800b0e36001c002801b01363242026c1c9038a039c5e4400b809a002c25280c30cae001400380d1009611fc5b28b290e2a236c2dd85e50e06171406d8b8d0be6280c5d240db801612940618657000a001c23f8b6516521c5c10a851f0c8a0ec43a5404d800a001c04d804d00360fa450440d1800a0fa4003850f0136013406186570016129410b80db0e2a236c00d85bb1412034206dc0c30b46195a068c5e70e0609fc141873508a21664100409b8186195c00584a50a32167c38e88a901a21c6c00584a50186026c32b40d1800e0014068874b0072036c1e5800b094a030c32b85190eae167a097c03f0295034600380050b821c0c00ac60b1199002e06882250e36001c00280c30cae168c0e88715110a005400581d50e8e012a00ac12f171a2d940a38007000a00541f4823302fd0346112871b03aa012c0b080c30cae001c002820d0426034439a412f800e0014097874b044a1c6c2e084d1002a0fa430589330d4a1c940cb86f7030e05f20cbc2250e36001c00288b90e0504be112871b000e001401c80db025e170421e8ba50c1a10ec0cb8b650bb609a438141978186195c0ea804b032e08342d18715110a002c3a3412f844a1c6c003800503a2001c0028703000e04bc3888b6503aa012c0618657041a089438d803901b60f2c383808104d221b2097c2250e3600e406d85bf044a1c6c0ea804b0072036c00583cb025d065e11281968017002c13f82250e3600e42e082e904ce1e42068c59701a10ba6112871b0072036c2df82250e36075402580c30cae084c01c85d301b5099e003800516ca1c4412980d704ce092a112c2250e2a236c17481d50096001c002850f07d209fc1418735044e07da174c6b1044a1c5446d8007000a006c1f482870a822a0a150c5c10c89093e48786cd0e3e27d211ac1af0e55089606188f70cad07560038005002a0fa40d782390301065e0cb871a83a7067c2408b1e83a32a1438140c3800e001400d801501861c4c20983fd03aa103449d8353044a1b8c1e785b303a2001c00280150a1e0fbc0e94225800e00140ea80c30e26005400d840d08262e941fe804b12761c6c1aa83af001608943a7877d0e621b84084843b0c3a22043c841d58016030c3898419000e00143a5801b002a030c3898413174a0ff402582250e9e137c1aa824f075e167453380db0e3610f4449877c81870ff41128007000a00540ea841101861c342da8629047e0a82061c1d508220014003800b0036030c5c6824f009a0c84112874f07fa012c11a871b05061e0438186f90df6) (q (ReplayFast.packedGroup 6 0x11dc202444d836e308220cc0cf1425105e0d986868377117c22640c993a2035a027c0c9009d033e067804e810f021c027408b8116013a044c089009d034e069804e81af06ec02740098012035a168c2d10f91032e065804e88230f2444a85a2881b0f2444785a287af09cc1eb85d88813196c36843fb8a2e23621d1c097158d0e0e1e6890286f719843be4363824631621a6c43d05f614844cb432f90a6150c42b42f1825612aa0a8c18102fe06ac0a842d18f9a0a0c3ef42cf8fda254c3f441738a0e05cc2b8427d81f6062c0eb827c859316ec40d42438b761f7a115c22b0dee14fc441423d8b7616fc427423788e229d2115c5c511a107d62ca890483a30d7446740b5978a074405a41bf88c618520cac72705c1061e13f86ba82ef12043fe40c78d4a117c5f789ba803b187400e85790b5e104430e801d0af216bc2d885c50b8616e40bb8417047a10641158c3f073e1fec0c387e1018e1fda0c3c5c1152a215c21e8236818f200425787fe803b18740fa85af0832090c30e81f50b5e16c40ca81870cfe00742ed8277110214b40638417045620240bb861d0072065c4ab81bf01f2152c4b98c6685472f1405a824103a1031e151861d03ea16c400e85db124606540c38177048616ec2d7867f01e209dc44085390a5a105c1158803018e0b243fc40c7878e031c1cf42c98c6e1cb41148c570a4218c2151c5e10c3a061c33f801d0bb609dc4408b0b0935090e30e81f514a908a63df892d0f7507d60ca81870cfe187400e85db01ee1b2413b88810a5a05dc2be83fb0b2616442c7849b01aa16741cf865b0c6e194c39786f311462024121868512e6135a0cac1870c3a00744408c3f0b1e035411485db0d9207d42c8859d073e196c397867f04ee126c314819483eb15f41fd407f80fe013a063c59d086e10cc1d18365099a26da061c57712c6001205ac9d709220eca00ec1870a76187434886f7003a157c05a858f0bfe27ac07c85b10592064c05881b1018e08a40cb40b5803a061c29d86f70bea1a4430e80c3018e06bc11480b4832b090c40440c382ee061c29d86910bea1bdc33f80f3005e14b430e81f501862bdc1cf843b059e16bc1518957032a194c4b98b4512e90b3e57b839f05a2213c2df82ce85a30e7c2dd82cf8c6e1b1c167841918050b3e32988a30b6a194c45188c705f60b3c5788738859f10643db42a38afe09420fac1870a7600742af867f01e618742c881f5140a08f40d88c5b0b0e16242668a3d0e7902d627d8808803b02d400e8c3e81f317fc09189ea816b03e452780b4837f0014058855306c506f614c82dc816b187400e80f9037e02d40c3853b0d2219fc2968a910aa600140bb86f70bea18741678ba1054606f2167c123048e06f20dfcae7116106f64b9895718cd03e60c38177016a00741c1861d0b6214ec37b85f50d2210ec06180f912e608f41cf8af7046e1a5c2dd81bf12ea06f41418bcc837f1fc444b87ec837b1aec4ba88c705f6307207cc61d1691030e30e8b0a816b1874585801d070618740c3867f01f203cc29d86f70bea05dc348843b0b5e16c459e80b5073e06fc2c480c3037a2ebc027832f152215042a5857715ee1264092827f046e16ec35d42378f8e217441c897f150d06fe0df84cd0b1a0bb45d741bf86622ebc2c38a3d009d030e2c481bf066223b43ca8504803b061c33f8177005e15fc061861d046e15c40c3853b0dee17d4348867f01f203cc017839f0b22164c2c7857f003a15640cd825105ba12d406a82d1101108de0c3853b0dee17d4348857f0cfe03e4079802f0a72187416783c5046e00761cf85930b1e0074170817d174e03541788808803b0e7c2c78593003a08f40be8ba701aa0bc624d82d1960e090a167c1870a761bdc2fa86910cfe03cc017839f0b1e2bdc2c985910afe09440ca42438b1e2bdc2c885ed0a86205c5bc88530efa212a0cac0d50cb61cbc34c849b100a29fc4044187832a163c30e85d70bb2061c01f8c2b08c6116423383810ad2090c36288090b26163c362861d0bae116457c846315ee1c6424d85410bda1cbc233839f0cb5090e30e839f0b1e2bdc2c8843b02ee090c54b82cf035e0b441a68af905e10d363e3885d1072218428a8699150d0bc638586c10d9a1fec1f180810ffa100404e869918fd090e07f8c4b018e09f20c3c1950b2616442c7861d0bae176407f825502ee01042d4861511c2061c24d85730ad61504121845f089e12cc1e1839f0b6e007457c865b0e5e17b4178834d0c6e1bcc64487f8869b2104240884a85e32e5c42442438c3a15ac2a085930b1e126c0b2824308d62bdc20685b70406007457c85ed0e5e1a0434681e7038a1f22121c5910c3a090c2ce41958c3a175c2ec80ff0b5e065402081870ae612cc20c8164832b18742d880ff007e30ac231846707020b3c62580c7141e09f20bbc61d0a660d340ca857b0b0216c42eb85d901fe061c1678041070a0e04275817718950656299861d09c60654112c2250bad06561a6853309ca061430e8579032a0bc42d8434d8a6618742b9834d06f6262c39f85b90af217140ca85b10b5e080c3ae840909660e7c2ef825512121f2a1a6c5330c3a15cc2bd85810b5e175c2ec84b3185603fc0b28041069a30ea0c8c199032215aa3a7c13f0c5e0b820d3c1a7052e0b7a3a5c5c113111cee3d98aff15fa) (ReplayFast.packedGroup 6 0x9c3d580290f46055c4d1861102f100a63c9802712fa005c3c382130ef608343bf80bf0f36080c02f877700c2019423784ab0dbe24644fa879f13b21b645394027802e1e1c109877b041a1dfc05f879b008a010c0148061004e01943c9847709561b6c46d81a702c62cb20d3c05f0eee26c40b3c27f0eb5058e05f879b00c201940b18792802f02fc3cd80170ef608243bf862502ce017c3bb81af04060114021802900c2009c03284ab0dbe24642cf81a70f16008c647898d165a27d43cf85330ae615641df861507a5069e312805f0eee06bc19a833f0a2e1e7c3d185330e9a13244c5816482cf11b44ae86af0f55050e30c82730b821c9c28140178f06017c3bb80170f1601140218029004e25045cc8c5102861e3a05fc05f0eee02fc3bf8209041a1dec3c381af04e61d5a096c3c10c5e069c14c8491000a130c1c4856e817f080c05f877b04261e1c02f87770a420a243c140bf80be1ddc05f858707a2078409684150046022417382ed06a504b602f877702ce27643cf40bf80be1ddc0d9812d03c202fc0b3879f0db2276205fc05f017e1dda0f0c05f0eee01140218029004e29cc62880bf02cf1e3c3c581438a3a167c17d8344825b025c096814308c1058e23b8924829f06cc1398a4280c714642d0405f803a1e9c0218045004e00a402f8b2d0a32059a02fc2c304ba1dec0f0825d02c2017c0a5818b029e162459384e100c616141128a010c461eac3cd81630f25053e12e877b02c2053c0f0425d80be06d43c1422f861a1a820b5c30707e1018e02f816b00c61e9a0b5c215041e1dec0d9877e80bf017c0b58161029e017c00e87a70052010c022802718a2147c3b7820f042e1dfc3c3896d0c261c4c04080970f2e1e6c3c7808d8b3e10f41e589a080c7080c2e3405f8586017c3c5852300c615e43b7816b0992080c10a820f042e1dec3bf878702922a643778577131614d428282d309c6076c171808880c7017c3c585230ede085410b877b139e1e1a02fc06300be00743d3808d0b321dfc107822e82c70184032847704ba12aa046c271011a058400e84c90a1614142a0854f0a961eac0ad85bb0f2615343d3878f02c612043cb83d50b1a172c3c1416380c6017c2f2872f0ce6253448c816316762ca41018217013a1dec2da878682cf167c38e867500c6017c0b3408d811a0b0e00e87a684e3103c35d425d8c72168a046c4c902d63114195806300be09743bd814900820234138822f845e168a138c203042e076c138878684bb018c02f8215165208be38e867502c505ae0b5877b003a1e9c0f0c215008a00a40138043147e314428f876e82d705ac1c387a682d709740f080450052009c021806300be08bc628851f02d6096212ec203042e07641398786845f132404985aa83c307843c382170b461c8431f82c304aa077a0f0c22f03c209743c1476f8b42235c5a0475d860e0fd2075c0eb09511d5e117874e8eab070410a873b04121fb429087e28b6331cc2d8473f8bfe17f414b849086c731741b146af88ee1e4a1a2c71d0d5e0d1239ec43b081a211239cc7170e3313fc31b46d989960222350c3d107de2f0217fc3250d420bfa364c08b07e91b16470824a8d7f092c14e829b00091aee1e887848d4713244a344838a3229f2234c485133e275424141dd83ba11a40f043fd88de11dc1fe46998072206a34bc09107e51a26190880a88d316244c781b687df1bdc13c84690dee133c0a483ef03be16240db8669861a13a21f7c6f7029211a426783ef0d2d173e2e2822b036a1a2437b84550b9e052433481df0d2f12d427446898a6613e2343c03f0a7a1afa342c49118360012330c3bb15e60ca41aa4357850a1b6205fc02307861054570835705c6022457980be8c87087432146318c5e06bc1e185728c53185c2e4806d092217f230ec3cd10e917d60ab8286806315dc018828686972f542d1411f82ae1e840648aaf12de047c00285770326313c638834b0ad9067663e819c8adf18642b745598ad62b7c2ac43c587020f122f6c5770ad916de20a874889131224462429185220a4c00245b583662f622d8c4910c0506462ca854b0c3227a40c8815a8b5f15ec58741bd826e06f22cec4a709520dbc44e4593872a07e22c8cb750ff9121624282850bd1163e28889ac8a4304fc31782f28a2b08343d244fb821a17a225ac4cb0121037e06f860d003a12d440340df803a037c3fe80390ffe0f34403860d0b8203544c482a307861f2c43284fb0922154c5928803151612743d944fb8b8226243e5860d05461f8406a81bb10ce1fea06fc7f9003a201c01c87ff01aa1ff41e684fb08be037c29988030a3a26b227dc01d100e17044c487fb0ffa1fdc30685c101aa1f2c10984fb0a2a219c3f045158b2a23a42488929148113ee3fd87f900721ffc06a88050a2e1db2272c1570b320324100448d891a202226bc1b703bd0c0618086a307690f4e14a822105b107560d783c3046a15cc29d867f0d220f4c09e83ab166a0b740cd81d4828b24d42998615155a177c0a286a8896b17044c482a30fc21f2c01c87ff0542195c3fd880312ae04fc1e58209093a2e5416a87b301021fe411c89fc854717042cb82a289670a14553410788fa041c25443e781ce0f9a06ac95700720352037c4cd00dd013e055804f00fd12be110811288c70fcc344808a880b))) (q (q (ReplayFast.packedGroup 6 0x2be265866880d70044408801d109a1ffc109801d109a20ec00a87a2803f06bc5734011802202bc42587a709321704307801f04fe07d200fc01d109a13ac3ea87a7015e212c00884990f5a1fac104876480230acc057884b003a213427587d50f4e211c123884f107601ac1d982150f7a007c0ab8af902f61cbc48c855f0022068c14888490f420cfc410401182ae1304008887b013a10122afc17b0e5e2534057884b02ae166413f88770982027455e887a82f702bc425801f15f21e9c423817b125a150413f84c10b1224ba1d9c3b3110620ba1d9c01d109a02bc425883b048e08f43d4406b803a213427587d50fd608242d18715110a291c03542b3815e212c3d3846d15ee091e2e0861e815f007442684eb0faa1ffc035827f051e0a2442787eb041224fc2d1406b91061ffc3d3862504c61714057824700d5009e31282630b8a0a3c01383b30bfe18b41598b350abe2afa441c7ff0b8a191229fc5c10c1e14fc2f8c5c10c1e17c2047c40f011d13ae3d387ff0c4a1714035864509d521de13f820103721ffa438c5bb0c9a17923d6c7ad06da1ffa3d6c29f0ffd0436086810f1675137628e897a814b029431b416b87a22452047c3d102d6023a232c26903c10626106818881230f44048407b8fd601ec41d42dd9312160426e413d8aba157c31785390cfe1854232813d05ba130c0cd8123075600123d5c62f15961c0a3a9c3c30ad11cfe0d7822d05b1137e2ca861b09be1d4c39f855500091e9e44387fe8d2f0f44483869687bb06bc3a7425d828e09744ec83dc85030a0431845fb846617ea3d1c7a9105d0d3e2e4829f069e0a7c2cb84a308a60eca1a7c597069d114e2e489df0c590e5657b845317e507ce0f98394811f0f441f883f3061e023c020469787a21a5a0bcc5950a9613240bc472b8b2a27a211ac40f04691a8618a86a08d3f165c395869e8f3b1e74403479f976230023cec8c311711e6e48983388f0729c42a581f50bea0e9c4ee468f924600e4275c1b509d516ae2998a3f02921a3a2b7c605106d0b165738004805f0a5c14c8005058a00bc2b7444381261b642d5435b86b6110c20f423984722ba2083c71f0dc21c5446d81068e930f0c3a48a930d51158e0d78be480db04fc22f840b00da2fa44ac878285b70b5c2b182da8f2f232c5624089899a02243af4795826a02a406041378d7a18dc4d488c706461b1c35c82fd0aae30e409b4793825604da3c8c7e50efa202a3c7c231102d1e2e1e5865a81bb1b1c4a688e30e5e03741f146e7890a18c229ac64d0a9d0e461c8861717c112c6373815a86d31b9c1b4430394e60c0a172c4cb05ca138a137c535186103f6020826f01fa12c2300c6170d6517f62e481fe813718042fe8551013505e60d781790a091e1e14c89908f0b208c6438852846b0c4c49c858704690d0610a83408f072e14322478181da01fa3bfc22715e607f2183c3f1060e022a0c0c3d117b5046633286288223044408c80c082ff05fc0c281808ef72bd40d480b1022e03023bcc43b08190e7e2a58193136903be077839f0e2903be00e859f109900260da81db1796069c077800901111dde1ab8616880b0c74202476f80b2015405842f581fa09ec0ed42d389920bd4169475d862a1a1a381c6150e050b4e299862503da185405f82d28d571aac314472796aa20f2349c0590aa21a4a383c1b30c851bbe11989f08dcf016402a8c6883bb025c119814703b900ee01d8537030a16aa36dc5990a0d13a618e89f288e711cc09b427d84fa13a2080c09502011b2620783f88d7f166444446bb828e086c44546af8a5e0132342c619052a180a339c8551086288c23780391099081e57e87c5040e1fca013c60f051e009a048c09107e519661e68a4c8ca31f4c1e687d48a7f119c37b86150a7e176200bc0171609167600b859c88d3005c23441d1802e0742209c0170825037600b80dc809b005c026464f802e1b9a24ac0170929112600b84488c9b005c4ea425b802e096a325c0170ef1111600b84448c73005c5884635802e2c22319c01716d518c600b88768c53005c32c4617802e267a309c0170c69011e00b80468c23005c32745c7802e1942016c017005916de00b864c8b6b005c319454f802e27121fec81307fa203a048c3f1060e0242285c9a71869140e63a8b2b0f8113ae1348ba9015d135e40387fd08221fea230c3cb093911762e2880087a70eac2b4439f873e26a21c3cbeb0c6d0d4e1e5843d0e0d0d160db858b081e025c3ae432b887613e2176c13f0b6d0b4e0b285df035a1bda153c2a7019207e20a2c1af02890b0e0d686a884bf166454c857713290976265808913ed00060a3800109d508d626586c8832716541be89810b02064c0fa40cb87aa032c03f41e18366055c4d8821b13460e5403781da83ab1bec3eb41bd8d9e2e420d3c05500ae1afc11d417995220e6c2b84163859e317a09bc64b002f005c16141058b2a017a05fc5330c2a1c3a036c45d140d01961f783f7062a0c342d484d680c30f0c5458491046a18c40d78551000a04dc0de802f0985017e2e486170c5201b42a88684808b12d41fb4029835e00a2021c63103aa14e430a402984722b4a013c2630af215fc035825f0bb1005e00b88870f05005e3cd80170e3e1b843c9810508de11dc4be40178b46005c3c382130ef608343bf805f0eee) (ReplayFast.packedGroup 6 0x35c2fb81fb0222021c2be87808263080c02b8b77081e100c406401181962bfc1d0815307d2003c1098011101d032e007821315fe0e841018c8f026207dc06583b70009032e10183a115fe003c109813103ee008c0bf83fd101e015c1dd8b77081e0544025859f101a0f2438b871511c6252c1ff831d06a20bdc184831114320f9406b804106860204065800882a3080c57f802302a104c664780d189da0274054850f07760344366871f026227d440a413180462bcc194815e81a30ff44078b3b03fe103c406400f95fe0e8410187cd0fa604c409280d10f9e008c00780c9819225bc627879881a31f4c09887d70f9a2bfc1d0820303aa04940c687db01a21c5419f87d90aee1afa068caff0742080c46d894b0462100404e80d084632bfc1d082030aea194401c8b630f9608fc2f4418d94b22aac38a809d11b6252c0fb89af04fe15d4328892d0df104c657f83a102ae2fc4098818d0f9d04c61d08aff02ae003a092c3a10152080c0fb821307420a743e540d181a225ba08cc4390011004657f83a10406084c0548011102e055c08982ad12de27340fb831d0b162d8c13f811b0246013e18282eb001100461d0804f007217042cb8011054e182c1e680f90b7e146a027c4ed0742084c1fe881302062bfc0f1820316c6046440580b5081e2034027881511ba27d208cc51714b20c8438a894b10fa2d7c2a48118809f02a41fe83c9024a1cbc4a689af009e202a092ca8d1025044618480871575029e30585c1014d02d66478023016a204c098880f0ef60ff440a89f50e2a1c7c4a586e103fe0ebc1dd84ab000a049c0548c13022204920ffc023191a0d5402b831d14b62dda05acc8f00461e541e18ae10c4607fc002400f87422bfc647802317e2080c00780b50f2a0f0c570862316ca07fe1d483a70ad231ec34884be816b1f3410183a115fe2fc400780b516c61f5c37d87d303fe237427241ff86262e7c3e840b5991e008c2e085970c1602d43bd80a783fe28d2007c7cd15fe008c1d08203082a103c3eb87d30fa208c43ef80390022029c21e800f09c908c63e9840f0fa20f2420a81d5046119be49785890c410c4e11a8313081e0f443b184ce803b00743374793803a1e722b7c01d0add0e8600e83a0840f00741034673803a19ca26bc01d09ad1e2600e8b388ecb00745dc4747803a2192019c01d00651bb600e8b828db300745ac46b5803a1f12334c01d10a9198600e88188c7300743f9461f803a20a22cdc01d1085164e00e88788abf007441b4529803a1f72280c01d0b3513be00e885e89d7007442d44e58b4627d410987d889b30cfc3f244b591661fbc4fa87f0892b147417d89a48707007442183831051112e2cb8528882f154c002404b803a206428c87b5191e008c13f8415081e012c3fb829f10360eec40983fd101e20342258533082d112e40d82c90a01105e2e2831d09de0d442f582f706221cbc4708a2f0bba10ec50c404f809e0ede14e87f6809f089c2d783ad06120c4406b81fb0afa17dc043804e875b16bc58b413180460e3464783ad076e2ddc06085af00ae04c437683bf0bed0ede054804b127a2bca1d6cc8f0046304c025866116ed0e360ab8599019213242c942a7803a084c101886515fe0a9c5f885171016144440a80a78b2e00e429985c10c1608d44ff8a010f1203fc2c4846b014e136454e42a78b2e23ac0ab88150a3a0a9c405436d8b4602921b4c039002102262c48088869f13241b44343901a10f4409431b875a0012182c797096d0c0e4298b8710690bc60948285057d08f600e8806839b12d403240a5803a218a004c009047a00460088811003a21343d38847014a1f543ff80090b7220ec00a882f039a212418187151296221438e88a90e2e238c2ba834f0fd60d0c24a884b19060db2074cb6f0952153c0748257038d0aee25382f117be153a0e6c0a50faa0c0c38b89210022204400e884d0426286c53540a5801208f405280090b720aea052c00913ca08f2032c3f700ca0c542708be280eb16d435a401b894e0ffc1c6859c80131e9c00d85e115ee01d442580090faa0c0c38a88db14ea006a03ac0090faa0c0c38a88db0ffe171400d85e10f4e0044182827f076e06e457b85e50a8201d442486bf177e28fa03ac0090faa0c0c38b80a50036007442687a7108e004440880090faa0c0c38a88db0bc22bdc2f287ff060a0edc13f83570e3e1b8438b8921123e171441783d1122a133443885470d661b5418d882107660d9c0158633039a1ef403a84e487670ed425382f108950c6e109851d03922dec31c43058f4e211c00d80090faa0c0c38a88db125a20ea181c01d109a00444b388108013006c00880090fd60edc00e884d00222044106801b0f4e211c459871511b622141ab8951122e18d2004c21d0ffe006c2f080110b8a09a400440ef836616a420b831a80f708740d985a9082e0c1200dc01b0ffd01162c383ef062a0112035c4c90af61b64579821d0605006e03587d500f62124427860b003501ee1d9882f109e00744268011102203bc288884b0f5a01ea260c1290f250436094810d057d0aee3d3860b0d1e1ffa077c3b301dd05b659780eb00420aec0b64405812e21b21d9c84f00d627943ea436384d22972159c2b50e8d01ce03985dc83470f1c31b417b89921654538836306d901ae54a806b109d)) (q (ReplayFast.packedGroup 6 0x184412a85290cc602140e5412986ba11c42dd85e50e5a1b3c09b841e820705e411e86690112029423886610a5e14b408184ef14ea1cc439986e10c7e16742e28661087611042ee84f90b8e16d412a85290cf618c4142812905e20b0437681a0820708f43348089014a11c433085bb0a5e14b408189270b3904de1e6859a820717142388661087611042ee84f90b6a09543188103050a04a42bb85eb026e1a720bcc23d0b8a19a404480a508e219842dd852f0a5a15042a3801d0a4a05e40c981a9084610ec22085e90bba13e42da873304aa04dc318863f05e106a6367872d096e166a0c9c525014a151c33484710cc216ec142864d0a9e110421186cf0dba16720bcc089014a00742a0823d0b8a16ec29780c502f209fc529876482f303142e28669014a11c42af852d0bd21cbc340817909f2099437b41798a52104c09bc52904061d1c376866f0d6902262e0860b0112157c3c986a4811304dc044859a826f19cc2cd866906d210f41e585bf0c16170429681a90bfe05e4294819309de04dc31c829f047906a63348369087a0f2c2df85950b2e13bc31c8179026e14a2044c0890cd20da421e83cd0b7e06a426988c68353152c27786f31395064e30585c114e201842a5876f024600141ce856882f3182c2e0852d0bb2045e134823c81370e042b485510c5a277443440898ee60da2003c5c1000d017e2aa89f3074e0e6c4d9805e800f14b40078061052a2774152829f03e6182c1aa80070361018630581f480bf1a8c2d68692805f13340d9821d15e625bc044400f801e165401787d700be1f2a017c02f0a52128c00881a9137d003e1b4800f07961f4400a87ca801f14a43ed80610fb2144400785a10e2e1d0c1b4400f8f9600bc2948887001d01863e587db09a200bc294888713f2005400887d708761f443e981d50b4610441918321081a1c7c3708301094d00be0f785290b4600bc0bc861900c2080c10381af004625c421489610e82062c16c402f83de00bc29481930af6160426487db0136045c2d1419382f207bc03085290326168c10381f9035e154c05941f98c32018456b8206832705e430c81ef005e14a42ca854b04a21d042d181170c0505e630c81ef00c200bc29487cf067e29642d187d90fb605e41034061805e14a40f785a3022e2572017c02f0c3601842488c070f950186017861b0bfa1f2a017c61b0a5200bc0fe81f903261ebc03087cf0a3a145c3ec87db0b2a152c2d841938a5200bc0fe81f90c36148c28c87cf0fb60f0c0c98491136507f62908206805f0a5c24887410c3614a409f81fd0f9e0ef4261802f0ac6081c3d7852303f107f61dc8415098907e60f785a10a5107be38b81a986d21dcc3e941178a5200443b782030c32045c10381af0f0e0b1208bc6190ede0a542cb81ef016206a408b81f703f60b7c2c281af03ea05720f7c597052a186429483690aa207bc2ff839d074e1f4c2c087590b3e168c2b881af0a0a013c28c87da83df1544342411f892e18e410586b481131324044406f836616640fe81f903de1324266806f089a047c29c821b023e19dc020827b03c102d61f28988807300441d08aff0072205c10183091016105405a4309802200e440b8aff06120fea063c3e508160f3c0634309863a2b84344880e81bb120406e406587a201920f9c60b061107c62df81f283df07bc0f8406b899601aa115c5c50455107620e84a0889f107423540d9883a036221bc41d0931002621b8008885f10bc004443388660022069c0d3001110e622d8008819b0334004443188aa00221b0c3610011100e22c80088803123c00443ff891600221f4c44f00110f561ea8008879f0f3c00443e58b8600221dbc5cb001103761e680dc875b057c39343a98b7a1b9a1b5c5bb08d10d6e06a8bba86ab182c3cf4329852a1a7a063c623018d0c4634d855e80cb0fbc032430186d60c02184c5c10f0507ce1e5835a83e307c40f9409b8c32026a175c0d70efd0a361098754834f0a340d342ad8b7a1212153c2690b9d09d6313827483a716f40e942a394a2166a0dbca4b014903be10e80ee80d706dc0354027910e009a030c61900c1010e313804284bb166437842518a9a25aa11fc21b13b103e62e080f8846316fc2a241ff887a227a053c95d014d00562e48014839f08cc12e419d8a961caa0c6c335033905fe30582a282bf073c334415397e213ba0a8cbd10c3d050656e84ea82632f3c2af411194da0292076cb630149034655280a481970b8c24940a988a21982027c73b0d6900e610183a115fe00e45b1880f02ae032c05486090246046c4b7827f0b161614156831d009d032e10183a115fe03262bb866e8073055c01c408782ae008c06440398dd21fda008c3a115fe003c1098011102e055c101866f0aee0edc3044011801e084c407800f0426204c008880b0a2e167c38a894b0e3a22a40098945007200242a486988073021c00782131026004440585170b3e1c544a588db0742078c5558013135e00242ba803916c613ec3274087801e084c1fe404b88620022008caff0742003c10982030196054c0688011001e2bfc1d083bb0426203c011820300ae2ddc207880d07920ff402587170e2a04c4471894b0b722dcc3fb831d03720d4417b83e5010202ec0a080ed01ee0942025c02316ee27d42cf881500960eb418483110b5e) (ReplayFast.packedGroup 6 0x63e0c186a1021606cc04b82030ebd060e08585a90e0d054622f89890273160c5be413384f21bba085c203021604cc101810b047904ce37587f6826319cc1fe820d059d042e134810a825b083426c87ee8247198440a833f1015047e08f886b0cc1046e289889882230f942eb85db031e10bc219887f182d00a610383a1026200a4025c625016500a609c8541005204b4339810906d2044410383a1026202242dd815109de15dc2f2872d0dfa14ac1ac8625026606bc2b9816505e60e04091811b009505460848369022216ec01481390a82187c096867302a2166a09cc1310272081a0a8c32109ee109a096c3a10406081c1ee813f02120da40a04109840e0e840d78131040618940598109027e0f742908615025a06fa084c0290b7e054408484ee82a300a41d0820702620a9411e4141837e148202cc625058e2a8415785df078a26f202bc46d085d006600c805700b104e614b83a0801310cc51c8008816702cc46a4029840e00a410483a1040606bc38287ca82630e8410380ad835e19fc3128277047100a61d08207015a06bc01487f50c321e1c2998619035e235456f84168053178410380ad074206bc01481510c721f24158820316da14cc1b7856b15be0a7c2a081310fda0a3409f81bf0e9d04c631c84a314422c8c28b84c90fe102b60c182070742080c0d780ad0fea186416c828f0fc104060668100815b080c0c183a1040e06bc5f681410c7200a40a8820303060e8410381af0e9e1fb419f871f0dc21c5446d871711c610ec0568127095212b423883af12d20e8409c843b040e06bc014815104fe19fc2188a5f0262150445085e6815b080c0c183a1040e06bc05641bf8c5e185413b82630cfe06fc1e08aa1137a0ccc3d5418383060e820ccc5c109bd060e13187e08053081c01183a1040606bc014818303320b5c26784e10272098416d8239184615845e3801884c3081c0cc820307420b5c13084ce85af30f40598029035e15b41dd83bf00320104611813905ae098613087e083330e841038203004606bc0c18725185a0b82059c029035e0664059854d003101660d78059077617b405942e1805206bc1588b6d12d20b8446a8c23026615da1b7c625035e1d3429c867f0c2a08e21b2c0cd00110c5e1e685bd0c0e122444883970d5508560e08215009d02be26489e314622cc4057412f8b8a24541738983062e13e4097434789f208f216fc415097d06c62c184ba80ab13241a3805500ae24bc0d8856d07860b7a1a3c577125e097400283bd0d6215b2065c4c90b3224bc4f98c55019615b2191c21d0d290b96102823c85bf166458a8a6313e50b0e2f985810c5e0f0c622857305861c0a137c3bd07a509061de83ff098508ae17b8b1480f301e4294408981120676443823c82bb12b4255844108e5042633983828157165c30c85810b12132c194824102ba02aa044c109014a0224275800702b71e4c5354007800e042405283690b7e02240a5c6690abe10f41e584ef0b3619cc3c488c70dbe1af450b832106460c02003c08909d6132408480a50b2a14b40038aad033a152c27189f300760e6c115403b807615b40b7814a81af13242ca86bf02ae21cc271855505c617bc4ee80d7015702ac100405f8c2a0e143434007811213ac08480a50a5a070400386a3099216540ce854b09c6279c0ad89f300be316c2b6822b868e2c8a084c109047906ae264872309c5042608485290456157c296828b06560224275836f099214b427182f70456157c1f084b90d7103ce2e2826909f22f2c13780f3089d0426044822b0abe19a42cd83c9021212e435c8c3905bd04661db8119019a034c26582e509c617dc1c2842e823310cc08c843908060b941b2838f00820e640d58536861b0c34277436f89de08ac2af830d8b3619cc5cf423b89962982115c23b011213ac11e86250455092e2648c468477022411d84ef0cd20dbc39788f509d614b411a861f123a166a11dc08909d6178429684c904e208f42e2816b147e07b447084e307b20c3437b862b030a08ec0d3824b00fa0164018422f84e213240ee80970d4208bc032807b0af212c447643738b8a0d9c36242a7854e08f21b7c6d914e90b0621c82c082d713242e2816a86ab2a3446589ae86130e842fd811e82130dbc1ba837308560422178c60b014e114c22542df805a1c0429842c5876a129a07ec581029e052410c8c3101f90b06201804085170f242cd41038c4a06bc14585588113040c04482c10cd210f41e580a508e216ec32d86d10a4e107a160c103011202942dd852f0cd214b42cd86730792196c36f872f0582198425987450a6a1792160c625053d0a963128263052e1d342ef854d07890a7e1f285d90bae100c30a42978c4a2352142c625117d040e2af810304a71914105c5c50479040e2af80890a5a040c0d4823c83fb10bc4ce800880e328e44858071086507e61f28a3906f22dfc58d843317c62bac0788a3a83530f9421885dd04aa0f3c05284d10cd213e4470859b0ce6064c30f81a103520fdc5bf830b03df034c00441a9814a02040e589150eca06a4480875a8397133404541a98a520e840e341a189de00742858a8c8327103c48d4179922a133409bc0d304a504a60dc82690c85040e0bc823d0b8a19a404480a508e216ec297852d020617943978681025210ec22085dd09f2)))) (q (q (ReplayFast.packedGroup 6 0x23c00b843101aa0f9400680110b461c5c38a891f11b601141fb82f716fe0024217811d08da02c4316835b0eea0e9c2fa88030a06136a022c00d011e0044218807107ca0fb404a867f00e61f2a00bc0450862003400b80a501da21744158845011716fc08b4017808a10c421d85c5011e16f400b86610c3e166c27586690ce60f340d084870c7206e448a84cd01222bcc03f80c50812108200bc045086216f437b826b08761714047800d07b600442d188f10e2e1c7c0ef805712421b3c37085e304fe005c0dc824d018a10841e687d3107a207c032c43f0825005e00888f100ae16f40ef85e30b461c7c37080b700ba005c2a38107087e12a431880e10b69005e00888f100ae16f40ef85e30b461c7c37080b700ca0174083843f09520ad4071801680bb204c4a787ec808b171404780450cc2187c052859b09d619a433981a10b76022c21b83cd090e18e40dc8915099a02441fb8b7f06320174579837f07b201fc12280cf0aee03c2048c5c50175022e022808f09d61714048867f03510116047800d0022022c42e882b108a1474022808b001a1f7c04780110b461c5c49085c507b6024409988e106ce104a045c00d011e00442d187151296236c38e88a90e2e247c2e2808b086e16f40ef80570a8209fc04c83f705ee2dfc06380d307b22384185837f017203c60dc89150b321064579820102b213f418d40d385ee14b402e8915031e054460e818d09a9031e047800d0022168c38a88db00ae16f40ef85e30e2e247c5db80b70a3a136a05bc79110450266047800d0022022c2e28081012a04cc12a809905ee019405d80b880cb168c38a88db0e2e24840e380648133020400885a30e2a236c02b85bd03be178c05b80bb013102de2d1871511b6070c032408b8b8a024433f808b07ee002446980d28117171404780910266238413582550cfe220400680b711a6022a05cc1a50022168c38e88a90e2e247c4fd40b7810200442d1871d11521c5405b80bb145602e404cc1a5013229ec0e18a6e81732f9c51385e3031a13ca05bc3f1017202dc0408011018e03c428189610ace0e2c1b0808a81e3168c38b89210132257c0e382d0818f070c0ea4091819a002404a83f6811f023c0bf845f0816031c04880f0818f031c205862308be06ec1e184c7027604d433f841d07561d4a078c887047a0f4422f840b01e20fc2094c17706b503c617b80f0822f147430e40f1910e04a206cc4c9122902ee0e5891481330b2412182131155025e1098038811f023c44380de811f0f44047840b08be0c1c23f408f910e126c404840b08be023c048c5330362118a047c00d018e102c22f808f01220fcc1fc80990361024644380d5001a188c0148081012a19fc38782551476071c33e856b11b61504196408f91e61f4a032c2d10ee101162df861c807f0f3c07d80f100120fda012c5b5050100364f280d900ca00fc2d48467008a023c08b81810b461c544a588db043a06cc1348025012209fc40087fd037e0f3425e809d03f6166409c815110c2003441540918e2a236c0eb4025830208741d18117007e16a4233808f012e011413d826907ca0f3c04883f70a7207e4004842f06be19e43b78a9b017607dc0b88024830300fc134849b00ca045c06c8181041620220c0c03f0b52119c0328097008a09a406c83e5079e02441fb853903f210bc23685a301aa2d6c38a4117807e16a4233840b0d2d044e10d81128123119c038c3cf00e20fca01fc9e5007e019406c80970e0e103c1a28091080a045c0c0843107a20fd417b820903fa082e4788056841309fc034849a8303060401f41fd90ba03444bd41df8c0e1794238883c83bb04e440041338cfe177206dcb6706b5024622f809080e30f941e781fd00e20fc201fc9e5007e0fbc37b843108be10ec03280d9012e1c1c09985030b4e1c5c38a86cf11b6036c24d81d780ae202206dc5c504ca2e2c062827f00ae215c42281bf0b7e036a0dfc46f08e221120c7c32f0f09060e28e882a82a3209441f801310b100fe4f2803e827311c41ad4129900613743fc403f8e0e00fc09c8989007f019406c803f0b8a075c1f2405791fa12dc41e403f807e01942ee852d00ae2174508882a80af0f4401f85dd0bb619fc2ad853b0a5a019406c8bc102520bdc5bf81830b4606fc38a80d511b6073402b835a807f019406c822f03ba00fc1f281510fea20ac43088450f8e145c5a94151831e2bec0a841d79012200424d88f111f9073624d88fd065e0cb20dfc365031f11c40a8418390a2115c42941518b7a23c4286408f812e06fa032c08f00ca1bdc13c8706808b16a413483d10a7a0c54022827d07ed02462038090811f067404741178a6600fc2c08938811f045c047409985ce1952047c2a700ca06cc1a3853b0cfe02640ef831f03b5019603289e5014901960ce86390cc20a0c032843111e6166a032c20b0cd2019449183470a7619fc2e8855b011e166c275861f03420f44094c09711be0fdc32a82e30ed215fc2d9814d1725019631c866101b22794052819d0cd200fc1bd83e4807f14cc1f783d117c601940e685dd007a00fc0eb8736821711c44af40d98306119c0a8803d021606cc10183a3012e04a4383818f07a20fdc1bc830b15e601fc1af80bb02e20bac0fb85790b2e2ae415580d9016210ba103c81b042e1f1a0dfc30f0d91) (q (ReplayFast.packedGroup 6 0x3041e585bd135602ea061c3cb0b7a21d2060c833106a1f44560882d0a22025c2408b9c817320cc41a882d049e207205ac8870fee221c05a807b017202ee2d184e502a502e631183e90e2a236c1ad846d07aa0442047ca750f52210203dc08f110e01cc06a807b0f521ff2047c003110e1fdc4438803011e0024443898902261fec1e580d50f66085c24e408f910e023c03980b515fe0fa41f286230bae14b43e5880301aa1b2c05c408f82ae0fa41f286230bae023c1e1855d0aca24bc14384cd066102e63d487ba8153080c3108afe80cb166449781570a82080404e81d28007000c11e8003014a18e4004855f0cc217144c480290b3616ec2844003800602a44438065101102a601482dd023d0196032888701aa168c38a88db16d20cb2032c003110e14cc311800909922c54112858507ca02a403240af85ba16aa032c0d50936019440440a9840600a4273811e80cb168c38b871511b612dc01b882c8007270400183c30c46002403280290152168c38a80af11b60fa4443835b08da0b7a05bc5bb0a1902be2de871511b61434240882d079626aa054c003110e035424d80af016e02a447982a3107d02de1f483e50786188c2ed85d70cfe03dc38840af910e0354001806500520f0c2d1808f01531c5446d81770ee9023e31183e507d2176c2eb867f01ee090426184010185019600188870936023c4c485b9016a002403285e70e5e24643c5831080cb26242dc8887016a28a4402851100ca307a047c9890af216041e1862304a20df4002808f0406047c20a8023026a2b84060812110dd023e4c485810af20f0c311837d0b72023c05489b4811f26242c085790786188c2c285b9011e02a62a0834a811f05cc28385690ae214e40b7889a8007023c01480090946168c38b891f015220e4415885d069213fc42287f50fbe125428e89ef0006219c2df84488153023c01485a30e2a236c2dd88870eea11b40bb83e90e2e188c0d18110812b203c3f188670f99023e4c480b5110e16e42c085790152126c404808f100a31f42cf895f0e2a120446d89db0fd1023e404808f0a82179c3978919025a168a047c505063a0c143fe407b812e1f2a000ca73028e2d8411f80fb086a16042678000807b080c264838d15fe16b403d803d02a901f61348b6080e700243fd40658902257a01fc3e507aa19aa00ac0150c6100ee2e2803187aa036200ec1490dc9005631e85b480270f5448a400d8e2e200c166880480130024006815b00120c4c006823d001a029430f808f001214cc01884ef003a17142dd80890cd2166c3398a8d06aa1cb41e383cd0dfa10c42958359047607ba006c009007600344fc8a6b0a661bdc0c58b56801b003401d808f002200542d18715129600fc40083690ff21ff40098804807f0f4401f8009007600542e0808f016e035c0578a6a807f14cc0044015802a00ee01d87f700760024299803f046a202a01fc03b0062205c52c871d1152145c4e9881a807700242998235001a023c01d803f002224c201fc0090a6608d4006808f002200ec01f80730b461c544a588db00ca08dc4158013108901962d1871f0dc21c5446d81bf10c2209c42085bd06ae077c2a3843f00ca2cb2039c03b001a023c008815f0b421c74454832f075900fe2e2803f001214cc006808f002210c41e783d911c20c54039403f811e0024006853300761f6c0088a6f007e08d43e7403f8a2e169c38e88a9186e1f4a01dc00d011e0024138853303da28fc018803f0992004440488010b7a11c42d1871511b617943ba85410b321b6c2828b13007500c60048533047628fc0f68271001a17140b588e10c56177437b824b030a2efc0d3807d02fa00c201fc53303da13241f284310bba00fc4564009812a08f40068009011e004404a83690b461c5c06a8590816f16542e0860b03ea29c40cb86e281431af42cd40998982057204ac015001101c600783690406042410880330dd10196095844112b50026032880900ca08f4006808f002201942d18717001216f42c8400980ca0024218840f00e101961e8800d00ca03b41b68717001221143b9809480cb01942cd80090b7602643978683012b10c404a40998b76023c339859b0cd219842f485e506ae253c13f87650a8e18a40dc8665016e0f3431b86c7010b02840cf406580ca16f4006808f0022002419a85a30e2e1c5446d805703be02142f185a30e3e1b8438a894b11b61c5c49080990172203c1b580e9056a071205cc5bd16e902663e98a8d062d0246384880e810b16f45ba883c80cb023c004800d002201942d1871511b6024404c80850372059c05b40958b8a103c0c983f311c2025409940b7886202dc0c988e0816f10c42e28133019a0932042c5bb011e003400885a30e3e1b8438a88db0e2e2484004833507b617942a380b7101e1f8c55486310cbe072404280e7038902de21885c507b61ddc35986d507660d9c5b788e1024e04040994091811e019404c800d016e090c3e985c5125a179413f809114dd02de00687d305a2090c49640998b8a023c124805d0bd2179413f832f012306e40bc4065886217142368433019a04cc13588e1061e0e52004c3d10011005e428851d1045002600b88090012005c047800d07b608f400887cb0b461c5c38f89210dc205dc3fc806510010116113866e8013005c4048017047a) (ReplayFast.packedGroup 6 0x20e442e871709fe1c7c3708921108a1c544a581c912f625941ef801a804700b400480171072000c42b881b004600ac2ba8025108a2174430871711c62c0c0e0871f0dc21d14390863f0e2a252c3b5854f04b6043430b40258012005c0018857005a008c015857501aa206c38f86e10e2a252c38e8675108a00bc3fa841b006a009406887c7153e0ae407a40238e2a252c38b80091072217440d8207041a1fd42e680ef10c2144442282bd16e60bdc1a4831d00462b42016c017005a000c42b881b001220e442e805b0e2e247c430851113de211438f86e10e2a252c23c876b0c2618c426086b7088a03aa01ac1b504d208cc436898503b2024c2018ac8805b005c42e800310ae002441c881b0056035401a85cd01a2081c3e3802d005e1f7a016c71711c615d4581871f0dc21c7433a8921123e18f41a0802d0b6e25ec44686b70c8e011a017c59910722174034805b053a0a6c4158577005e0122023c3df02d900d600b87f50012000c42b802b0aea1c544a58845083611d4012c01710361fd400488390006215c42e871711c62c0c38f86e100b60094223812b0c0203aa012c02501e900ae0048739002f000c0048035005616f40238017101a204c40a83cb0c96096440b85a30f6a004403b8b0711f901de2d1827f13621f8c0f28659101d005e023802b0b7a00d40018009002e2144419843d0b46167c037c3cb00ba1cbc3968731145e1b3c37083e1008b107c253835d067a0c0200bc047001200d401585bd008a0f2c00b85a3160e017621e83cb0b7a17942f482ad0a8e0adc1d484a912261b7c36e8a2f0d9e0f8c19c8b90802f011c0018009006a00ac2de8045079610945838003002d011637a80450f720cfc0c4881d0fce089c0ab80870b4601bc0924047805616f401a800300121c5c38a871f11c61b3c46d86e1008e20344098815068607c40ff84a7020e0e42023c02b0b7a000c01a871511b6179438b86cf11c60024156804710a220cc21e83cb0a8e02bc1f14047805600d42de80030e2a236c2f287170d9e29d41b585470d66011c0f8807700ba214a03bc71f0dc21c5c471843d03fe0b1202ec5bd00061c5446d8017929e005c3f640478e2a236c15685bd0bca151c0238667129e252c0048085105900ae01a802b00ba20541f5881680bb00ac01a8009008a017403b859f01760e4c05185110b7629d4590883e814703bc29c840309f2201203bc009006a00ac02287150e2e236c2dd8a7517a6210202ec4b50e2a236c05b404590660fac41a402b800600ac40a804500ba048c12c85a301521ed202ec02b05920024406871717a6203a022c02b102a000c01a8045024609642d187b5040600440118c81018e1fda022c2c90012203438a88db0c820242015c3e5006a000c02285bb00ee1664051803500ba00ac02285bb00ee1c5446d85e506ae151c38a894b03c620fc05ac64f169901de5db80770fdd01161f28035000602d42cc80450147168c00881b307aa00bc2c64045806a017401580b5006a1c5c47180030e3e1b843a2871511b6247c00485bb0eb617941ab827f0a82193406680110b761ea4051851f008a1eea066c069146e2c0c2a740b58006002405a833f0dea168c45987e50f62080c008802319021f84063c3e5130a09a40da8bcb08060bbc0ed40b58e2e1c5446d85bb129e0e1a015c05d006a002400188330b7606243f3802b067e1bd42d1881d0f7202a610180cd002100ae004882d106616ec0c487e70e2e1c5438f891f11b6252c37085e5096624b43fd8547008e09fc333802b0372166428f87b902ae2cda015c64d0a8e15043f384ed05762d7c18e85f50f7218cc4bd802b066e0bfa02ec003006a017400bc00310a2002432e80a90dea164c2cf87bf0406004406680168153000c12489aa80bb09243f6805d041a1cbc48c8592814727bc2a74035816a11dc001883f0146289c2a18034814716ec23b8009105a20fc00183fd08fa11ec063801103aa168c38b87151242236c31e80a30bce2d9c13f82830c2e0b3c0dc83730a9d028e1fe80110b461c8431f871f0dc21c5444288db0e2e238c48f81d50b7611dc23e847b0a82178c32680470c62199c054851f0452028c0f48045059d031e00180c716cd03360ab806e818f11dc41f80cd0b46031c38a88db0dae2a0a066c0030262119445b40c788f611f430986ad0c9a18c42f184ed0b7611dc004882d00060ff42d187170e2a1c7c390891f11c6236c442894b0dc218fc054851d0a3e0c9c114863508ca058a054c6b313de11142a780a909820ed415f82fb07cd02d600188510492002432e80b50b1e214a05ac003016a2002061c3e512460ddc16040b5800620f400482491062030400180090cba21441248269135602d440940c180221ea205ac6f50b461efc0f08130815f2e443cd83a88153130422284ac80f7130425540738e2e09241d840558b8a09a42ec4003833a000c4e040398b7e1182001c623007214cc03d800300aa221c060807280f70f941f485d680e7221c0394063842e018a02ac6230a66132458a822507ca002444380af147e161405487fb07960bdc2d187170e2a238c46d83e10876177c0c580550a82181c3fe4039807202d403d80090ff603061e585bd160e04a201cc0b500f600242e289890182205440b80390a22030c40640c1801201ec05a85c51312))) (q (q (ReplayFast.packedGroup 6 0x1b3c0ff83e107c62e4430f82f7010203143b385870b12133403f876f01620484579839d0f422b9c1a8817513cd004e04182570675004600083690b7e003400480010bc213fc00180110f4900360ce80130006000400780970bc2002427f888701aa18dc00640138002041406f40038026000c00a823c800700041b480130b7e166c00186690012157c21e83cb0c72198433986370e16196436e86d3013e1d140e8841e802f16fc38c4013800600042e083690012004c2cb81b3002a28d43058923043a175417a809b089d00561b18000802700042e0860b0016000c00987f700020da41e585bf0a2a1f82005c92304d20154005867e802700243fd80090002182c2e0868e80071d2c000c001000600242af80a50cd2004c23883cb0045004e000823d0026000405280030012157c00b803b0619004e000823d000218e405280150e5e1a3433080790026005a00ac0010c7202942dd80030cd219844a8859a8003006c404801b01aa005400080170a66000c00487fb07960074238843d0042167c2d18011004a1e3c0d98203007a014c40585230f690096268843d08e201ba010c3cb0e2e1c5447188db07c208ac0ee401d8006200400dc015002e000c00d801d0b46004403e8206803b006c00080090bf220e200dc001002e134400e801b004210f423883cb0b7a0094397872d0e6228bc48c86cf0dc20f84022859e804b10f423885bd046e179440b8547055a017431885a306a6244c38b83390379008600d80150002005c0018813065e214c010872f1232168c031801100fa1efa010c0030b7a077a00dc001003a0f2c00a81b90b8a005c2998003001228fc2648b15003603cc17b80110b461c5c38a88e311b60f8421d85dd04d609b40aa805704fe20f4032812e803b00042de8015002e000c004883108e2006c56088351442179428c85170e5e1ee440e89190d7600442d1401b800211c42de80150372171400b8533000600242648b1501e600442d1871511b623f42f2827f0a82097406540158002005c299800300120054404849b01aa13443fd801d039a1cb439886cf0dc20f2c0158471087a006c022895e803b2c5417b880100370f2c47e843d11c9005600b80150e2e000400485bf003600dc41c401b800216fc00b80150e2a236c38b892111c6000c004801b003a00ac238850c803b0f2c2e280170a66000c00484c9162a03cc17b83e1087610f41a185dd0fda32643eb401b906220343be87e6802b14cc00185a30406004408f89850d2a0e1415440138a6613e421c84030082052422180e48003000440480010026006c00a8861108a000c42b881b07ca005c299801d00221f7c2d187170e2a1c7c390892112961b8431f863d0ed600840128631088a16d41b8840c804b2a3c5c0810c8043168c38a894b0ed61c5c490863d08da11e401687c70a3218c43148647088a16d420682f9004205a200ec53300fa13e410387c7087610e420185190b4a00740204015908a0f9400b80030b321324018803f01aa0302000c01b0026005c0018025000200442d1871511b600bc06d81b9002900be409880f151a205a00ac5a30e2a236c2dd808f0b461c5c38a88db1242075451380bd04fe043c1b9802f107a11ec00a402f8b761ea2000c0170026006c0128003005e00d41fe880f102e0d6c1e4821f0e5e202c48c8001094a167a01ac01b002e009401785bb0a66000c00480db0e5e24642d182170cb62b8c0358946805f005c29984f908060c8a012c5bb07ca000c0048599099200fc00885a30e2a236c0188b670bca135c2a084e88037004c00b801b1036009443087f511661c54442820d12961c7445483e50a6621142808809005e2ed4415878d04fe0f5401a858d099604da01ac589156e18aa017c86108da00b43e385190e5207aa016c53307aa0462012c81b0fea22cc38b892111c6083400b853300122c5417b80250fbe1b0c12a88090e7a0f62012c4ff07c20cac404401b8026005c0018009003616ec01283fd101e2c8428640258b760094286872f129a24642d188b306121fa45f58b4e804b0b3c0128a268057204c3f68853004b083447889da8037004c00b80030036009400885a30e2a236c442894b0b76025400885bb06ae00ac4a785e50122151c05a402b86ae11dc23d82cf050618d2012c01b0a662c5417b86a30006047c2d18715110a236c2dd802b004a0ff2015c77501221de427c402588ee1f0c167401b8b76000c00488130fda08342d187170cba18da009c01b0012203441c80031062005c0098ac1106a009400885a30e2a236c546882c804b16ec01285e50e5e24640318a590f72073c40e402595b620c2009c00907ca132400987fa8037002441c85bb101a000c41887e7041a168c38a88db12a220b200bc0170012157c145801b002e0294011c5bb0012157c00186690cc2166c24386710d8e1cb42448b4d0bca151c327401b802e000c3394017802e206c42e801b036e22cc4fa80228037002400b88390e2e181400d40238fea1734430401b8012005c001885710ba206c016801b10c220e438b891f0e3e1b843a2851113de1c544a58845176a1dac03a807a803713b400b80230fbe000c00880091072206c42b871f0dc200b43a287151296221438b88e310ba13fc4228b030822153c353801b01a214742e687f5064a22341598a9e8037) (ReplayFast.packedGroup 6 0x16ec21e83cb08e20d3438586c10d9a1b4c1f1841f08420d742cd80a10aae0c9419c866d0d59001e00c800700021894299801b002a14fc16988010042005a00ac00700021894299801b001a005c0148019002a0644001801d8f66120c4024015802a001c00086250a66006c40440158002189400385330036005c0068029002300443fd4007801a000400386450b8a200c3e580010c8a171400a801705422024014801900020ac423885a30f661c5c38f851f12f62484370801c802b000422e8644800f00541b4800d0052006400082b1005e001c42e87df01a213fc41c85a111ce1c5c490804c800f0064006802900020ac42d187171242007c0068031000e1f62018c0190062147c3d887af074a1eea018c0290b461c542dd8b8f0c821f4a017c02910a21efc3eb88311746147c0394015801a00a400c8001000600542e0802701aa00943a8824700c2152c14c80b1074e127a012c39310e9005600680290032005400680290b461c5c490801900020ac4008801f8fa220cc3dc86af0d9500462de8010803b0dc4026401590ba1f1c01c8838801b000400681b3043200542e2823d001a06cc0008219002a09cc312801d0a6603f42ef401d8002189400680c3036608640098003002a17142e085810b7225b40408019003a007c2818025005e09fc085885d10722874415402f800208640a782730c4a006416c81ad029900964288831143a208a00fc0010366097a00ec39310022024510808d1581005600980010c4a030c4e3828505ea0e242274013800209cc516400d8002189400a8533003608f400a80010c4a14cc00d87cb002a007400086250a66006c00b8019042a003429f82d3003e21143e38861079a120a006c019002a007400086250a66006c06a80130b3213240068809042a1ff401a87fa8027007400086250a66006c00b801900260a542f88a6b0156017a00ec0010c4a0072010c01f1011004e10a801f0f8e20e40098860803f1ecc5b488050a32288200ec5331002006e5728000802b00243e580150032085400082b110061ecc5d187170d96248435740198002006400e86570035007600e8001003214cc3a681af0076008200ec001003214cc3a68625035e2b7c1108291005e0b642c0898b0c2900660008019003a010c00f802d005200942cd8845004e0a840cc80d509fe00fa016c7130001009600f8001003a010c00c8029004a0f3401680270542066406a803f09d6022430f855f023613ba016c029014a2174045882a804b007400c83691381007e000801d00860064018817f10c2029442e882b0a22005c42283cd0062218419087431759007600c80010c4a0074012801f0b36211441f87e90fa60da401382a101aa20b416a8037103d009600081430049007e00e8017079a00043128029005a00cc2e0802701aa00f401f824700c2007c371403f834a21d201ec01d007700043128037815a02ca019c02d003a00a400c8017079a0004312885d0b7e18dc38b85a1015a02cc0c1402d80320004052802b804e08f200ec019000206bc110802b108a006400081af044200ac00e8857037e00b406a8031000206bc31280330cb100ae00086250b82029c14a8ac306510076016848d003300642f0801d000218940154019803a00642f08001004a00a400b85bd006e171432280030f4900de3fe85e1003a00940148019002e16f42e9403588ee10442d1831d0e2a1d842824025800206bc3128273045a250c39f82cb0e0a045433f80590096000200ec02d006220142a1802d0ffa009400c80310002007402180170172069401682e90ff100760188025000217840d78625002e00744298835108210f406e83030067027403380ad0ab100c60008221035e12bc017401d802e00b400c84ed003900be0008625005e185429c8c2b0bad00be00086250329005e1f280010c4a005a016c0010442098c1448968804b000403680010c8a16042c289c307ca08840d787050032201400ecb691006144400e40198bc200043128025003200ae09f81410ac5006601584ef000208f40568019054900ae00085e109da08f40568102804b008c2af800109d606bc312816104420094277803300a212bc1eb80c905261c9416c4025800208842cd83c90b7602240d786250a8613c40ce861f0ce624dc30a818712d1008e129800080430004312853315be059459183810b02287a00dc0010c4a14cc46a8145003500765108800803700040d78625027a15643a6819b078218542168702802f0a7c29d867f058225da00ac0090479004e1e58482801b000430785c104cd002639a8000800f20cc3f783a5107d000e1e58acc8003001c268800100060da4004800d14d627e407f85bf0026113c54e817b0295004e000800d0c1a0b94003401187961e92006c0010006003c00480970b461c5c1b485e1002d001e00680110cd213ac004855f0cc20004001800f06d20054003801b0dba00740148012803b0034008800105e208f2009c5bf09de10f41e589990ca6004c46386ff05fa08c403a8098803700440008369001215ba00ac0010022198400184ed002a01c411e4015800216541b4800d002219a4004855f087a13ac2e0860b00c2152c53880f908da005434586dd094e0ebc00d81f3073d006e00080110b82018413f81e70c7100561b485bf08da19a421e83cb11c6)) (q (ReplayFast.packedGroup 4 0xc00280010be6160400c875c800b001c0ce8003000e000429982c30be60f942bc8627040a006400280290ff60f2c00e81ab069d00160018007000214cc2f985790b0a189c09f822315321c6c13a800504de1eaa001c003005a001a001c003000201b40034003800606740034003802e001c00c80010006002410a800f00161f1c00687b8801f00640018009042a001c000883310ba00362df83cb03320092005c0030012006410a8007000200e441c802701bd002600787de8007001c00c85bd0012000c3e087af0f720b5400587b68007000c4018887000d002e20a800a800700240f180290b7a147c00680030a3e0004158863b135214bc33e804c801b078c00c87d107961924524400b800204fc31382ed07861d24354813d16b900262de80070032000409f80090f62013c3dc822304ea0bb4281876c8013002c3f780091005002e00388870032002c10a87ca801700e43fd40078016000400386450b0a004a005c00d000e002c11e400d8032001c000800d04e629ac46084f50cfd0036003800b00321ecc003800b10120034003800b002e00541078010802b1f84005c0010c4a17140054007800e008c003823d002a000431285330035005600a80070056000200ac007014a001c00684eb011219a400b86390abe14a400c86b518a6) (ReplayFast.packedGroup 1 0x200141398007000614cc38686a9035a1d5a002c001000e000c00280bf000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2175849 : (runProg 6 (evenMask 217) (s2175849,get4 s2175849 0) p2175849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h17 h21 h44 h53 h58 h59 h64 h76 h107 h116 h120 h122 h126
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2175849 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1374,(R (R Z2193 u44 44) u59 59),Z3260⟩,⟨Z421,Z1540,Z2394,Z3566⟩,⟨Z682,(R (R Z1716 u2 2) u33 33),Z2639,Z3817⟩,⟨(R Z1002 u116 116),(R u70 Z1946 70),(R u121 Z2939 121),Z3986⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z4104,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,Z1406,Z2299,(R u126 Z3303 126)⟩,⟨(R (R (R Z495 u3 3) u9 9) u12 12),Z1575,(R Z2434 u107 107),Z3632⟩,⟨(R u71 Z730 71),Z1754,Z2663,Z3864⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R u71 Z1997 71),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4002⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4126 u107 107),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1423,Z2333,Z3341⟩,⟨(R u76 Z578 76),(R Z1611 u64 64),Z2483,Z3713⟩,⟨Z789,(R Z1821 u44 44),Z2806,(R Z3912 u29 29)⟩,⟨Z1269,(R u120 Z2051 120),(R u126 (R u121 Z3132 121) 126),Z4041⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4157,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1510,Z2368,Z3415⟩,⟨(R u6 Z644 6),Z1639,Z2586,Z3762⟩,⟨Z951,Z1883,(R u120 Z2899 120),(R Z3952 u29 29)⟩,⟨(R Z1321 u122 122),(R (R Z2138 u44 44) u58 58),Z3211,(R Z4063 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4089 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1379,Z2261,(R u126 Z3291 126)⟩,⟨(R u76 Z450 76),Z1561,Z2401,Z3572⟩,⟨(R u7 Z695 7),Z1722,(R Z2643 u116 116),Z3835⟩,⟨(R u70 Z1099 70),(R u70 Z1951 70),(R u121 Z2943 121),Z3990⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4110,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1410,Z2304,(R u120 Z3307 120)⟩,⟨(R u76 Z506 76),Z1581,(R (R Z2458 u44 44) u64 64),Z3644⟩,⟨Z749,Z1773,(R u53 (R u21 Z2715 21) 53),Z3880⟩,⟨Z1200,(R u71 Z2003 71),Z3085,Z4010⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4133,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1466,(R Z2353 u62 62),Z3372⟩,⟨Z607,Z1618,(R u121 Z2516 121),Z3719⟩,⟨Z889,Z1830,Z2823,(R Z3920 u107 107)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R u57 Z2067 57),(R u121 Z3144 121),Z4048⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u126 Z1514 126),(R u126 Z2374 126),Z3441⟩,⟨(R u6 Z651 6),(R u65 Z1676 65),(R Z2592 u122 122),Z3778⟩,⟨(R (R Z975 u18 18) u19 19),(R u6 Z1909 6),(R u120 (R Z2906 u116 116) 120),(R Z3960 u107 107)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2154,(R (R Z3234 u59 59) u64 64),(R Z4067 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4093,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1386,(R u76 Z2265 76),(R u120 Z3295 120)⟩,⟨Z457,Z1565,Z2416,Z3578⟩,⟨(R u71 Z714 71),Z1731,Z2649,Z3841⟩,⟨(R u71 Z1142 71),(R u7 Z1968 7),(R u121 Z3027 121),Z3994⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4115,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1414,Z2324,Z3318⟩,⟨(R u76 Z557 76),Z1587,Z2468,Z3658⟩,⟨(R u76 Z766 76),(R Z1794 u107 107),(R (R (R Z2779 u22 22) u56 56) u62 62),Z3885⟩,⟨Z1210,Z2016,(R (R Z3100 u116 116) u122 122),Z4033⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4140,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1479 u85 85),Z2359,Z3378⟩,⟨Z622,Z1627,Z2541,Z3737⟩,⟨(R Z896 u81 81),(R Z1848 u116 116),(R u120 Z2840 120),Z3928⟩,⟨Z1300,(R u121 Z2098 121),(R u126 Z3199 126),Z4052⟩⟩,⟨⟨(R u65 Z399 65),Z1519,Z2385,Z3472⟩,⟨(R u70 Z667 70),(R u65 Z1684 65),(R (R Z2615 u49 49) u59 59),Z3784⟩,⟨Z980,(R u6 Z1923 6),(R u120 (R Z2910 u116 116) 120),Z3968⟩,⟨Z1360,(R Z2164 u122 122),Z3243,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4099,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1402,(R u76 Z2269 76),(R u120 Z3299 120)⟩,⟨Z466,Z1570,(R Z2429 u107 107),Z3603⟩,⟨(R u71 Z723 71),Z1742,Z2656,Z3860⟩,⟨(R u71 Z1155 71),(R u71 Z1988 71),(R u121 Z3040 121),Z3998⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4122,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u76 Z1418 76),Z2328,Z3333⟩,⟨(R u76 Z569 76),Z1595,Z2476,Z3707⟩,⟨(R u76 Z777 76),Z1802,(R u126 (R u120 Z2793 120) 126),Z3902⟩,⟨(R u121 Z1255 121),Z2042,Z3105,Z4037⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4147,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1505 u22 22) u29 29) u62 62),(R u126 Z2363 126),Z3385⟩,⟨(R Z630 u69 69),Z1635,(R (R Z2564 u18 18) u49 49),Z3756⟩,⟨Z942,Z1852,(R Z2858 u117 117),Z3942⟩,⟨(R Z1317 u122 122),(R Z2112 u107 107),(R u126 (R Z3206 u122 122) 126),Z4056⟩⟩,⟨⟨(R u65 Z409 65),(R u126 Z1525 126),Z2389,Z3545⟩,⟨(R u70 Z674 70),Z1704,Z2632,Z3791⟩,⟨Z998,(R u70 Z1938 70),(R u121 Z2935 121),Z3982⟩,⟨Z1370,(R Z2169 u122 122),Z3256,(R Z4078 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4083 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1375,(R (R Z2194 u44 44) u59 59),Z3261⟩,⟨Z440,Z1541,Z2396,Z3568⟩,⟨Z686,(R (R Z1718 u2 2) u33 33),Z2640,Z3823⟩,⟨(R Z1003 u116 116),(R u70 Z1947 70),(R u121 Z2940 121),(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4105,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u76 Z1407 76),Z2300,(R u126 (R u120 Z3304 120) 126)⟩,⟨(R (R (R Z496 u3 3) u9 9) u12 12),Z1576,Z2435,Z3633⟩,⟨(R u71 Z732 71),Z1763,Z2667,Z3866⟩,⟨Z1194,(R u71 Z1999 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4129 u107 107),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1455,Z2334,Z3351⟩,⟨(R u76 Z579 76),(R Z1613 u64 64),Z2485,Z3715⟩,⟨Z882,(R Z1824 u44 44),(R u53 Z2817 53),Z3914⟩,⟨(R (R Z1290 u18 18) u25 25),(R u120 Z2054 120),(R u126 (R u121 Z3137 121) 126),Z4042⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4166,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u126 Z1511 126),(R u126 Z2369 126),Z3417⟩,⟨(R u6 Z647 6),(R u65 Z1670 65),(R (R Z2588 u116 116) u122 122),Z3763⟩,⟨(R (R Z972 u18 18) u19 19),Z1889,(R u120 Z2900 120),Z3954⟩,⟨Z1322,(R (R Z2140 u44 44) u58 58),Z3231,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4090,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1380,(R u76 Z2262 76),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u76 Z451 76),Z1562,Z2410,Z3574⟩,⟨(R u7 Z700 7),Z1724,(R Z2644 u116 116),Z3837⟩,⟨(R u70 Z1100 70),Z1952,(R u121 Z2944 121),Z3991⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4112,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u76 Z1411 76),Z2305,(R u120 Z3308 120)⟩,⟨Z512,Z1584,(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨Z755,Z1775,(R u53 (R Z2721 u49 49) 53),Z3881⟩,⟨(R u120 Z1202 120),(R u71 Z2004 71),Z3088,Z4013⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4134,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1476 u85 85),(R Z2354 u62 62),Z3373⟩,⟨Z613,Z1619,(R u121 Z2522 121),Z3721⟩,⟨(R Z892 u81 81),Z1832,(R u120 Z2837 120),Z3922⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),(R u57 Z2070 57),(R u121 Z3150 121),(R Z4049 u29 29)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u126 Z1516 126),Z2377,Z3443⟩,⟨(R u6 Z653 6),(R u65 Z1679 65),(R (R Z2593 u116 116) u122 122),Z3780⟩,⟨(R Z976 u19 19),(R u6 Z1918 6),(R u120 (R Z2907 u116 116) 120),Z3962⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z2156,(R (R Z3236 u59 59) u64 64),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4094,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1388,Z2266,Z3296⟩,⟨(R u76 Z459 76),Z1566,Z2418,Z3579⟩,⟨(R u71 Z717 71),Z1733,Z2650,Z3854⟩,⟨(R u71 Z1144 71),(R u7 Z1974 7),(R u121 Z3029 121),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4116,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u76 Z1415 76),Z2325,Z3320⟩,⟨(R u76 Z560 76),Z1589,Z2472,Z3689⟩,⟨(R u76 Z771 76),(R Z1798 u107 107),(R u126 (R u120 Z2790 120) 126),Z3886⟩,⟨(R u121 Z1246 121),Z2022,(R Z3101 u122 122),(R Z4034 u29 29)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4141,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1480 u85 85),Z2360,Z3380⟩,⟨Z625,Z1628,Z2553,Z3739⟩,⟨Z929,(R Z1849 u116 116),(R u120 Z2841 120),Z3934⟩,⟨Z1301,(R u121 Z2100 121),(R u126 Z3200 126),(R Z4053 u107 107)⟩⟩,⟨⟨(R u65 Z403 65),(R u126 Z1520 126),Z2386,Z3510⟩,⟨(R u70 Z668 70),(R u65 Z1685 65),(R (R (R Z2616 u19 19) u49 49) u59 59),Z3786⟩,⟨Z982,(R u6 Z1924 6),(R u120 (R Z2911 u116 116) 120),Z3974⟩,⟨Z1365,(R Z2166 u122 122),Z3244,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4101,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1403,(R Z2270 u107 107),Z3300⟩,⟨Z472,Z1571,(R Z2430 u107 107),Z3613⟩,⟨(R u71 Z726 71),Z1744,Z2657,Z3861⟩,⟨(R u71 Z1156 71),(R u71 Z1991 71),(R Z3050 u107 107),Z3999⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4123 u107 107),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1419,Z2329,Z3335⟩,⟨(R u76 Z574 76),Z1601,Z2477,Z3708⟩,⟨(R u76 Z778 76),Z1805,(R u126 (R u120 Z2794 120) 126),Z3906⟩,⟨(R u121 Z1258 121),(R u120 Z2043 120),(R u57 (R u53 Z3116 53) 57),(R Z4038 u107 107)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4150,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1506 u22 22) u29 29) u62 62),(R u126 Z2365 126),Z3386⟩,⟨(R u6 Z635 6),Z1636,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3758⟩,⟨(R Z945 u81 81),(R u53 Z1860 53),(R u120 Z2887 120),Z3946⟩,⟨(R Z1318 u122 122),Z2117,(R u126 (R Z3207 u122 122) 126),Z4057⟩⟩,⟨⟨(R u65 Z411 65),(R u126 Z1526 126),Z2390,Z3550⟩,⟨(R u70 Z676 70),Z1707,Z2633,Z3792⟩,⟨(R Z999 u116 116),(R u70 Z1940 70),(R u121 Z2936 121),Z3983⟩,⟨Z1371,Z2185,Z3257,(R Z4079 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4084 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1376,(R (R Z2195 u44 44) u59 59),Z3262⟩,⟨(R (R (R Z443 u2 2) u9 9) u12 12),Z1544,Z2398,Z3569⟩,⟨(R u7 Z691 7),Z1720,(R Z2641 u116 116),Z3830⟩,⟨(R u70 Z1095 70),(R u70 Z1949 70),(R u121 Z2941 121),(R Z3988 u29 29)⟩⟩,⟨⟨⟨Z190,Z4106,Z190,Z190⟩,Z1408,Z2302,(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u76 Z501 76),Z1578,Z2437,Z3637⟩,⟨Z735,(R (R Z1769 u3 3) u33 33),(R u53 Z2703 53),Z3868⟩,⟨(R u120 Z1196 120),(R u71 Z2000 71),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4004⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4131 u107 107),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1457,Z2340,Z3352⟩,⟨Z580,Z1615,Z2486,Z3716⟩,⟨Z884,(R Z1825 u44 44),(R u53 Z2818 53),Z3916⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2059,(R u126 (R u121 Z3138 121) 126),Z4045⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1512,(R u126 Z2371 126),Z3425⟩,⟨(R u6 Z648 6),(R u65 Z1673 65),(R (R Z2589 u116 116) u122 122),Z3775⟩,⟨(R (R Z973 u18 18) u19 19),(R (R Z1901 u69 69) u117 117),(R u120 Z2901 120),Z3956⟩,⟨Z1328,(R (R Z2141 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4091,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1382,Z2263,(R u126 Z3293 126)⟩,⟨Z453,Z1563,Z2411,Z3575⟩,⟨(R u7 Z703 7),Z1727,(R Z2645 u116 116),Z3839⟩,⟨(R u70 Z1102 70),(R u7 Z1965 7),(R (R u121 Z2945 121) u122 122),Z3992⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R Z4113 u107 107),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1412,Z2306,Z3309⟩,⟨(R Z526 u107 107),Z1585,(R (R Z2461 u44 44) u64 64),Z3651⟩,⟨(R Z760 u12 12),Z1778,Z2753,Z3882⟩,⟨(R u120 Z1204 120),Z2005,Z3097,Z4014⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4137,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1477,Z2357,Z3375⟩,⟨Z616,Z1623,(R u121 Z2528 121),Z3722⟩,⟨(R Z894 u81 81),Z1836,(R u120 Z2838 120),Z3924⟩,⟨Z1296,(R u57 Z2076 57),(R u126 Z3186 126),Z4050⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u126 Z1517 126),Z2382,Z3449⟩,⟨(R u70 Z661 70),(R u65 Z1681 65),Z2594,Z3782⟩,⟨(R Z977 u18 18),(R u6 Z1920 6),(R u120 (R Z2908 u116 116) 120),Z3964⟩,⟨Z1349,Z2158,(R Z3237 u59 59),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1390,(R u76 Z2267 76),Z3297⟩,⟨(R u76 Z460 76),Z1567,Z2422,Z3598⟩,⟨(R u71 Z720 71),Z1736,Z2651,Z3858⟩,⟨(R u71 Z1146 71),(R u7 Z1977 7),(R u121 Z3036 121),(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4117,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1416,Z2326,Z3328⟩,⟨(R u76 Z563 76),Z1590,Z2473,Z3690⟩,⟨(R u76 Z772 76),Z1799,(R u120 Z2791 120),Z3898⟩,⟨(R u121 Z1249 121),(R Z2034 u56 56),(R (R Z3102 u116 116) u122 122),Z4035⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4144,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1481,(R u126 Z2361 126),Z3382⟩,⟨(R Z627 u69 69),Z1629,(R (R Z2562 u49 49) u58 58),Z3742⟩,⟨Z931,(R Z1850 u116 116),Z2849,Z3938⟩,⟨Z1306,(R u121 Z2107 121),(R u126 Z3204 126),Z4054⟩⟩,⟨⟨(R u65 Z405 65),(R u126 Z1522 126),Z2387,Z3512⟩,⟨(R u70 Z670 70),Z1687,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3787⟩,⟨Z983,(R u6 Z1925 6),(R u57 Z2924 57),Z3978⟩,⟨Z1368,(R Z2167 u122 122),Z3246,Z4076⟩⟩⟩,⟨⟨⟨⟨Z141,Z4102,Z141,Z141⟩,(R u76 Z1404 76),Z2276,(R u126 (R u120 Z3301 120) 126)⟩,⟨Z474,Z1572,(R Z2431 u107 107),Z3619⟩,⟨(R u71 Z727 71),Z1746,Z2661,Z3862⟩,⟨(R Z1158 u85 85),(R u71 Z1993 71),Z3052,Z4000⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4124 u107 107),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u76 Z1420 76),Z2330,Z3337⟩,⟨(R u76 Z575 76),(R Z1609 u64 64),Z2480,Z3710⟩,⟨Z781,Z1811,(R u126 Z2796 126),Z3908⟩,⟨(R u121 Z1261 121),(R u120 Z2045 120),(R u57 Z3117 57),Z4039⟩⟩,⟨⟨⟨Z315,Z4152,Z315,Z315⟩,Z1508,Z2366,Z3390⟩,⟨(R u6 Z638 6),Z1637,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3759⟩,⟨(R Z947 u81 81),(R u53 Z1866 53),(R u120 Z2888 120),Z3948⟩,⟨(R Z1319 u122 122),Z2126,(R u126 (R Z3209 u122 122) 126),Z4060⟩⟩,⟨⟨(R u65 Z412 65),Z1528,Z2392,Z3563⟩,⟨(R u70 Z677 70),Z1710,Z2636,Z3803⟩,⟨(R Z1000 u116 116),(R u70 Z1941 70),(R u121 Z2937 121),Z3984⟩,⟨Z1372,Z2188,Z3258,(R (R Z4080 u29 29) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z4087 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1377,Z2260,Z3263⟩,⟨(R u76 Z448 76),Z1553,Z2399,Z3570⟩,⟨(R u7 Z694 7),Z1721,(R Z2642 u116 116),Z3833⟩,⟨(R u70 Z1097 70),(R u70 Z1950 70),(R u121 Z2942 121),Z3989⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4107,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u76 Z1409 76),Z2303,(R u126 Z3306 126)⟩,⟨(R u76 Z503 76),Z1579,(R (R Z2456 u44 44) u64 64),Z3642⟩,⟨Z739,(R Z1771 u3 3),(R u53 (R u21 Z2710 21) 53),Z3875⟩,⟨(R u120 Z1198 120),(R u71 Z2002 71),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4009⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z4132,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1460,Z2342,Z3353⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1616,Z2487,Z3718⟩,⟨Z886,Z1826,(R u53 Z2820 53),Z3918⟩,⟨(R (R Z1292 u25 25) u58 58),Z2064,(R u121 Z3143 121),Z4047⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1513,(R u126 Z2372 126),Z3427⟩,⟨(R u6 Z650 6),(R u65 Z1675 65),(R (R Z2591 u116 116) u122 122),Z3776⟩,⟨(R (R Z974 u18 18) u19 19),Z1905,(R u120 Z2905 120),Z3958⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),(R (R Z2143 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4092 u107 107),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1384,(R u76 Z2264 76),(R u126 Z3294 126)⟩,⟨Z454,Z1564,Z2412,Z3577⟩,⟨(R u7 Z706 7),Z1730,Z2646,Z3840⟩,⟨(R u70 Z1103 70),(R u7 Z1967 7),(R u121 Z3026 121),Z3993⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4114,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u76 Z1413 76),Z2323,(R u120 Z3310 120)⟩,⟨(R u76 Z554 76),Z1586,Z2462,Z3656⟩,⟨(R Z761 u12 12),Z1784,(R u53 Z2759 53),Z3883⟩,⟨(R u120 Z1207 120),Z2011,(R (R Z3099 u116 116) u122 122),Z4032⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4139,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1478 u85 85),(R u126 Z2358 126),Z3376⟩,⟨Z618,Z1624,(R (R Z2537 u81 81) u117 117),Z3735⟩,⟨(R Z895 u81 81),Z1847,(R u120 Z2839 120),Z3926⟩,⟨Z1297,(R u121 Z2096 121),(R u126 Z3198 126),Z4051⟩⟩,⟨⟨(R u65 Z396 65),Z1518,Z2383,Z3470⟩,⟨(R u70 Z664 70),(R u65 Z1682 65),Z2600,Z3783⟩,⟨Z978,(R u6 Z1921 6),(R u120 Z2909 120),Z3966⟩,⟨Z1354,Z2161,Z3242,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1393,(R u76 Z2268 76),(R u120 Z3298 120)⟩,⟨(R u76 Z463 76),Z1569,Z2424,Z3602⟩,⟨(R u71 Z721 71),Z1741,Z2655,Z3859⟩,⟨(R u71 Z1153 71),(R u7 Z1978 7),(R u121 Z3038 121),Z3997⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4120,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u76 Z1417 76),Z2327,Z3331⟩,⟨(R u76 Z568 76),Z1593,Z2474,Z3696⟩,⟨Z775,Z1800,(R u120 Z2792 120),Z3901⟩,⟨(R u121 Z1252 121),Z2038,(R (R Z3104 u116 116) u122 122),Z4036⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4146,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1493,Z2362,Z3384⟩,⟨(R Z628 u69 69),Z1634,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3749⟩,⟨Z933,(R Z1851 u116 116),Z2850,Z3941⟩,⟨Z1312,(R u121 Z2109 121),(R u126 (R Z3205 u122 122) 126),Z4055⟩⟩,⟨⟨(R u65 Z408 65),(R u126 Z1523 126),Z2388,Z3515⟩,⟨(R u70 Z673 70),Z1693,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3789⟩,⟨Z988,(R u70 Z1935 70),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z3981⟩,⟨Z1369,(R Z2168 u122 122),Z3247,(R Z4077 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),(R Z4103 u107 107),(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,Z1405,Z2297,(R u126 Z3302 126)⟩,⟨Z493,Z1573,(R Z2433 u107 107),Z3620⟩,⟨(R u71 Z729 71),Z1751,Z2662,Z3863⟩,⟨Z1163,(R u71 Z1994 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4001⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4125 u107 107),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u76 Z1421 76),Z2331,Z3339⟩,⟨(R u76 Z577 76),(R Z1610 u64 64),Z2482,Z3712⟩,⟨(R u76 Z784 76),(R Z1820 u44 44),(R u126 Z2797 126),Z3910⟩,⟨(R Z1263 u81 81),(R u120 Z2049 120),(R u57 (R u53 Z3122 53) 57),Z4040⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4155,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1509,(R u126 Z2367 126),Z3413⟩,⟨(R u6 Z642 6),Z1638,Z2573,Z3760⟩,⟨(R Z950 u81 81),Z1880,(R u120 Z2889 120),Z3950⟩,⟨(R Z1320 u122 122),Z2135,(R u126 (R Z3210 u122 122) 126),Z4062⟩⟩,⟨⟨Z417,Z1534,Z2393,Z3564⟩,⟨(R u70 Z679 70),(R (R Z1715 u2 2) u33 33),Z2638,Z3806⟩,⟨(R Z1001 u116 116),(R u70 Z1944 70),(R u121 Z2938 121),Z3985⟩,⟨Z1373,(R (R Z2191 u44 44) u59 59),Z3259,(R Z4081 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2175849 ok2175849)
