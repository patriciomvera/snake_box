import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2465707 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1187894) (lf 155655) (lf 155655)) (lf 92370185240710) (lf 8412670172895966150788) (lf 132507057823949)) (node (node (lf 1433735) (lf 138550545711156) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 123709085556937) (lf 3227907)) (node (node (lf 88520954929301) (lf 15033417824) (lf 88520954929301) (lf 88520954929301)) (lf 31339638497305) (lf 68725718605853) (lf 3522869)) (node (lf 12819095707) (lf 9298023808193998979228) (lf 6913024035) (lf 3506557))) (node (node (node (lf 73733) (lf 16107044881) (lf 73733) (lf 73733)) (lf 1400875) (lf 1486230763086635074) (lf 131957436039342)) (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 5704933397) (lf 3326221)) (node (lf 102815008792731) (lf 1531963) (lf 123709890928845) (lf 3440961)) (node (lf 123705863954585) (lf 105565935583406) (lf 6913024039) (lf 13422362629))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234859) (lf 15906480331) (lf 1153054011597390000)) (node (node (lf 46732801155093) (lf 12885884992) (lf 46732801155093) (lf 46732801155093)) (lf 33538930286613) (lf 8120967253) (lf 3424537)) (node (lf 6241361947) (lf 68723570860085) (lf 69825498701855) (lf 3440987)) (node (lf 87650737709102135901454371) (lf 141300197744817) (lf 7584129065) (lf 16912449541))) (node (node (node (lf 1417373) (lf 11275124776) (lf 1417373) (lf 1417373)) (lf 15906349229) (lf 14027448519) (lf 1153060608667254972)) (node (node (lf 1237015) (lf 131955623329876) (lf 1237015) (lf 1237015)) (lf 11437260579666835849238) (lf 12765570287955625000986) (lf 3227943)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 12986944728738600452128) (lf 3285391)) (node (lf 125906229436579) (lf 1613893) (lf 68727060930661) (lf 15301927012)))) (node (node (node (node (lf 548899) (lf 13422362641) (lf 548899) (lf 548899)) (lf 26940786663461) (lf 13893165251) (lf 139104127590605)) (node (node (lf 1695919) (lf 13422362678) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 8265082710607389065360) (lf 3350935)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023593) (lf 68725718556749) (lf 3522871)) (node (lf 8191210140627843104918) (lf 69823350956091) (lf 6778806309) (lf 3408255))) (node (node (node (lf 1122437) (lf 16912449553) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 120410416439491) (lf 141303419363565)) (node (node (lf 3422773267) (lf 12483084346) (lf 3422773267) (lf 3422773267)) (lf 3691421747) (lf 12544200348022960848916) (lf 3260687)) (node (lf 120409073885339) (lf 11584825526706189451290) (lf 139103322218653) (lf 3162439)) (node (lf 123708011454621) (lf 1581121) (lf 7584145509) (lf 14630469637))) (node (node (node (lf 7379382255801213173892) (lf 10201530392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4094009381) (lf 14832738501) (lf 991289)) (node (node (lf 99516071190675) (lf 119860189937736) (lf 99516071190675) (lf 99516071190675)) (lf 11363446580124630417428) (lf 8120868889) (lf 3277083)) (node (lf 6241361941) (lf 35738221977629) (lf 15101321435) (lf 3375457)) (node (lf 93469629776035) (lf 7121298999747529801888) (lf 8121098281) (lf 12080021511))) (node (node (node (lf 253969) (lf 11275321384) (lf 253969) (lf 253969)) (lf 4228259887) (lf 16040714443) (lf 1720444884026638398)) (node (node (lf 10268893331) (lf 123159932829786) (lf 10268893331) (lf 10268893331)) (lf 31339772813353) (lf 122060556427466) (lf 3195179)) (node (lf 4228128799) (lf 106115557138605) (lf 141302345490593) (lf 3359091)) (node (lf 125906229502117) (lf 112713432342723) (lf 68726792429613) (lf 16107233392)))) (node (node (node (node (lf 1597573) (lf 14630469649) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 110514274869385) (lf 69826572574823)) (node (node (lf 401425) (lf 15301640246) (lf 401425) (lf 401425)) (lf 62126769446953) (lf 5704933443) (lf 3383707)) (node (node (lf 828750302635278472) (lf 16912449638) (lf 828750302635278472) (lf 828750302635278472)) (lf 94300641436780481642561560) (lf 123709890977997) (lf 3391803)) (node (lf 35736342732825) (lf 69823216705591) (lf 6778560549) (lf 3539327))) (node (node (node (lf 73735) (lf 92369177608216) (lf 73735) (lf 73735)) (lf 11745452195) (lf 981897982156300482) (lf 132507191877809)) (node (node (lf 10403094675) (lf 12483280954) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 14295793812) (lf 3178773)) (node (lf 837756402579759250) (lf 103366643761306) (lf 8265136760400524181660) (lf 3227987)) (node (lf 8265006124671624773776) (lf 11806208975238779502624) (lf 8121098343) (lf 15301640197))) (node (node (node (lf 630801) (lf 11274731560) (lf 630801) (lf 630801)) (lf 11611234469) (lf 1695823) (lf 208915598639164)) (node (node (lf 117110136283283) (lf 131954818023496) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 8120770585) (lf 3293473)) (node (lf 12684861595) (lf 68723570810925) (lf 15101321375) (lf 3514795)) (node (lf 29140078370853) (lf 9445602264933327044768) (lf 15906463915) (lf 13422878792))) (node (node (node (lf 385055) (lf 109963242962996) (lf 385055) (lf 385055)) (lf 4228243495) (lf 1712209) (lf 141303419248833)) (node (node (lf 1253401) (lf 14630715482) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 122060489179290) (lf 3178801)) (node (lf 6375596059) (lf 139101174472861) (lf 1153045214564941984) (lf 3252619)) (node (lf 1368103) (lf 125907840311491) (lf 16175177933) (lf 1032199)))) (node (node (node (node (lf 1335443) (lf 15301640209) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 110514207752328) (lf 69826438291503)) (node (node (lf 1450129) (lf 16912449590) (lf 1450129) (lf 1450129)) (lf 132503030849705) (lf 12470404363979179180050) (lf 3195149)) (node (node (lf 50031738740763) (lf 16107159664) (lf 50031738740763) (lf 50031738740763)) (lf 106115288604825) (lf 139103053766869) (lf 3277119)) (node (lf 87046200935750735069642768) (lf 69823216672799) (lf 15369535652) (lf 12080685108))) (node (node (node (lf 1122439) (lf 105563317338136) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 7315628109) (lf 1153054011731837104)) (node (node (lf 29138736029715) (lf 123158187999296) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 14966907031) (lf 3293461)) (node (lf 1286173) (lf 35738222026781) (lf 9298167940976408625308) (lf 3227993)) (node (lf 6644080675) (lf 106115691389105) (lf 8121016361) (lf 16107044869))) (node (node (node (lf 9887797121271134814212) (lf 116559507521576) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 7449731147) (lf 140754468831452)) (node (node (lf 117110136348821) (lf 119860995244116) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 52233044189267) (lf 3195173)) (node (lf 14832378013) (lf 106115557187757) (lf 1843297) (lf 3424613)) (node (lf 99517145063587) (lf 13356277955) (lf 130857723052202) (lf 14630838362))) (node (node (node (lf 1302673) (lf 125356405981236) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 132505178595533) (lf 3162371)) (node (node (lf 3825410071) (lf 15033221216) (lf 3825410071) (lf 3825410071)) (lf 66524279136281) (lf 53332555816989) (lf 3375413)) (node (lf 10805829783) (lf 9298023808194401697964) (lf 6913040483) (lf 3375485)) (node (lf 88859811084653856798556166) (lf 125908377215173) (lf 15906676909) (lf 11275477032))))) (node (node (node (node (node (lf 286727) (lf 12482723857) (lf 286727) (lf 286727)) (lf 95668787273862) (lf 12027628456416746422278) (lf 132507057823917)) (node (node (lf 1695879) (lf 12080627764) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 132505178579145) (lf 3260675)) (node (node (lf 84122774184073) (lf 15301656676) (lf 84122774184073) (lf 84122774184073)) (lf 66524279119913) (lf 68725987057749) (lf 3359031)) (node (lf 14966579355) (lf 1564735) (lf 13060754226330580041762) (lf 3539325))) (node (node (node (lf 172037) (lf 16107315312) (lf 172037) (lf 172037)) (lf 1342097980676988962) (lf 13893214411) (lf 1974385)) (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 51132995624981) (lf 3162383)) (node (lf 120407194837147) (lf 11584834534455804051498) (lf 139103322218709) (lf 3522881)) (node (lf 123708011454623) (lf 105565935583390) (lf 7449927719) (lf 13422862408))) (node (node (node (lf 79791760605864921497911300) (lf 125354526933016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703013) (lf 14027432133) (lf 811091)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 31339638464533) (lf 6510256153) (lf 3162395)) (node (lf 2214830101) (lf 68723570860077) (lf 69825364451407) (lf 3277149)) (node (lf 11208532131) (lf 106115557171377) (lf 8121000009) (lf 1089662))) (node (node (node (lf 1679517) (lf 131952670539816) (lf 1679517) (lf 1679517)) (lf 8707709976289488486564) (lf 14966989007) (lf 210015244632158)) (node (node (lf 30238247673875) (lf 14228062292) (lf 30238247673875) (lf 30238247673875)) (lf 11437260579116744491030) (lf 12765570287955624935450) (lf 3326247)) (node (lf 1302559) (lf 139100906021045) (lf 141302345490653) (lf 3309935)) (node (lf 99517413531813) (lf 55531042021443) (lf 68727060930637) (lf 835591)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422960712) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2751782949) (lf 927851487757353094) (lf 139104127590573)) (node (node (lf 927837191354318982) (lf 14227767350) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 8855378520966094717072) (lf 3449251)) (node (node (lf 720660063086346376) (lf 15301853284) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524816023577) (lf 68725718556701) (lf 3211577)) (node (lf 1318945) (lf 35738356211759) (lf 59930162520101) (lf 3441023))) (node (node (node (lf 1220741) (lf 16912621692) (lf 1220741) (lf 1220741)) (lf 11611234467) (lf 13893198019) (lf 132507192107217)) (node (node (lf 5570256915) (lf 131953878499386) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 121510330671253) (lf 3293455)) (node (lf 102815008776339) (lf 104466222637226) (lf 139103053717709) (lf 3342667)) (node (lf 123708011454617) (lf 35738221944865) (lf 8121016421) (lf 14630821978))) (node (node (node (lf 7379454313395251101828) (lf 138548666662936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 15906480325) (lf 2072701)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 8120967241) (lf 3522845)) (node (lf 85837127663781805736280084) (lf 68723839311925) (lf 123710025195727) (lf 3408225)) (node (lf 1351717) (lf 9445602264933595545776) (lf 8120770601) (lf 442375))) (node (node (node (lf 385041) (lf 12080037940) (lf 385041) (lf 385041)) (lf 7449485359) (lf 14966972615) (lf 141304224686305)) (node (node (lf 10671562903) (lf 125358956118106) (lf 10671562903) (lf 10671562903)) (lf 31339772813337) (lf 122060556427418) (lf 3244331)) (node (lf 6375612447) (lf 106115557138589) (lf 123709890896033) (lf 3391859)) (node (lf 6641602578041397330052) (lf 117111478853827) (lf 13429734148748914294828) (lf 983047)))) (node (node (node (node (lf 1204359) (lf 14630920282) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 114362699792580) (lf 69826572574799)) (node (node (lf 663569) (lf 835638) (lf 663569) (lf 663569)) (lf 91882494582086001678942224) (lf 5704933395) (lf 3227913)) (node (node (lf 828750302635262088) (lf 1032294) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288703145) (lf 139103322218715) (lf 3440955)) (node (lf 53330676293661) (lf 69823216705583) (lf 13134568224772871192612) (lf 10200743941))) (node (node (node (lf 188423) (lf 98966247473176) (lf 188423) (lf 188423)) (lf 12550791339) (lf 1679437) (lf 141303419347153)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 3691405347) (lf 120960574849172) (lf 3195157)) (node (lf 981871590655615122) (lf 104466155389082) (lf 9298167940976811344028) (lf 3277139)) (node (lf 1335331) (lf 11806208975238511067168) (lf 7584145481) (lf 15301910628))) (node (node (node (lf 368669) (lf 102265856147496) (lf 368669) (lf 368669)) (lf 12684992683) (lf 5436465227) (lf 1711436585126035516)) (node (node (lf 99516339658901) (lf 13422755912) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 1549291054011318296) (lf 3391779)) (node (lf 14832345243) (lf 68723570810909) (lf 14967070927) (lf 3309923)) (node (lf 55528894308389) (lf 9445602263833815416992) (lf 16040681643) (lf 14227767303))) (node (node (node (lf 647199) (lf 116560312827956) (lf 647199) (lf 647199)) (lf 7449468967) (lf 53331750412365) (lf 141304157569248)) (node (node (lf 18143619768341) (lf 138553095848026) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023607) (lf 1810525) (lf 3211569)) (node (lf 6375596055) (lf 139100905971885) (lf 9445746397716005126304) (lf 3449251)) (node (lf 56628540153895) (lf 125908377182403) (lf 16175177901) (lf 10200743953)))) (node (node (node (node (lf 1597587) (lf 15302008932) (lf 1597587) (lf 1597587)) (lf 828755251310133384) (lf 114362699792520) (lf 13503521126143398363182)) (node (node (lf 1712273) (lf 1032246) (lf 1712273) (lf 1712273)) (lf 132504104607919) (lf 1744981) (lf 3244301)) (node (node (lf 50031738707987) (lf 16912449656) (lf 50031738707987) (lf 50031738707987)) (lf 105565532881064) (lf 121510733455517) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 96111964126363120197550110) (lf 129757741613220) (lf 442373))) (node (node (node (lf 1237127) (lf 109961363914776) (lf 1237127) (lf 1237127)) (lf 3288703019) (lf 14027432139) (lf 1085498367919390896)) (node (node (lf 46732801122323) (lf 125357211287616) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1630359) (lf 3211543)) (node (lf 2214830107) (lf 68723839311931) (lf 1826911) (lf 3277145)) (node (lf 3422871587) (lf 106115691389089) (lf 6912811049) (lf 16107217008))) (node (node (node (lf 1286289) (lf 119858042454056) (lf 1286289) (lf 1286289)) (lf 15906250925) (lf 6375989319) (lf 140754468831420)) (node (node (lf 6641530511650192507012) (lf 123159530176596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579666835947558) (lf 52233044189211) (lf 3227941)) (node (lf 12684861589) (lf 106115557187741) (lf 6510338141) (lf 3457381)) (node (lf 125905424130211) (lf 13624713411) (lf 15839346858) (lf 15033171975))) (node (node (node (lf 1433745) (lf 12080431156) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 123709085573321) (lf 3187075)) (node (node (lf 2214797333) (lf 131956428636256) (lf 2214797333) (lf 2214797333)) (lf 35737953542185) (lf 68725718605909) (lf 3391797)) (node (lf 12819112095) (lf 9298023808194401697948) (lf 6778806339) (lf 3391869)) (node (lf 88859811120685952352403462) (lf 125908377247941) (lf 16980484301) (lf 12080021521))))) (node (node (node (node (node (lf 286739) (lf 12885426193) (lf 286739) (lf 286739)) (lf 95668720124038) (lf 13490512067) (lf 139104396091597)) (node (node (lf 1433759) (lf 12482723894) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 132506252353741) (lf 3285391)) (node (node (lf 88520954929289) (lf 131956697071716) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119897) (lf 68725987057741) (lf 3408183)) (node (lf 12819095703) (lf 35738356244535) (lf 1876069) (lf 3359103))) (node (node (node (lf 303109) (lf 983057) (lf 303109) (lf 303109)) (lf 1342104577880981547) (lf 13758980291) (lf 7584194641)) (node (node (lf 5570207763) (lf 123157785346106) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 6241820693) (lf 3211535)) (node (lf 102814874558611) (lf 11584834534455804051482) (lf 123709890928797) (lf 3547567)) (node (lf 106113677893785) (lf 105565935485086) (lf 61029808365607) (lf 14227767301))) (node (node (node (lf 110512261243017) (lf 10201382936) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 14832771277) (lf 679987)) (node (node (lf 83418980732527781374738436) (lf 12885934144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608782372) (lf 8120868937) (lf 3195163)) (node (lf 6241394717) (lf 68723570860061) (lf 69825364451359) (lf 3318163)) (node (lf 11476967587) (lf 106115557105825) (lf 8120999977) (lf 10200743943))) (node (node (node (lf 1679533) (lf 11275272232) (lf 1679533) (lf 1679533)) (lf 3288719403) (lf 16040730831) (lf 210015244632126)) (node (node (lf 30238650343447) (lf 138552693194836) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 12765561280206010400794) (lf 3457321)) (node (lf 2214846491) (lf 139100906021037) (lf 141302345490641) (lf 3457393)) (node (lf 125905692598437) (lf 55531042086981) (lf 68727060930605) (lf 1106022)))) (node (node (node (node (lf 1204357) (lf 14227767313) (lf 1204357) (lf 1204357)) (lf 3288670245) (lf 1646665) (lf 9298240007367613317292)) (node (node (lf 139273) (lf 14630469686) (lf 139273) (lf 139273)) (lf 35737416622121) (lf 8855446076609906966672) (lf 3482023)) (node (node (lf 828750302635278484) (lf 16107044966) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279021593) (lf 105180088500219139439820828) (lf 3277113)) (node (lf 53328528793625) (lf 69823350956087) (lf 7315693637) (lf 3473791))) (node (node (node (lf 1351813) (lf 1032209) (lf 1351813) (lf 1351813)) (lf 12550774955) (lf 14698537163) (lf 132507192107185)) (node (node (lf 82814444134824463330082835) (lf 12483231802) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187619) (lf 14765695172) (lf 3326223)) (node (lf 120409073901723) (lf 104466222637210) (lf 139103053717661) (lf 3178833)) (node (lf 7084274890716363292816) (lf 11806208975238779568176) (lf 6913040457) (lf 15033171973))) (node (node (node (lf 237585) (lf 10201579544) (lf 237585) (lf 237585)) (lf 7315365933) (lf 15906611405) (lf 208915598770268)) (node (node (lf 99516339626131) (lf 125357748158536) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608667668) (lf 6510157849) (lf 3211553)) (node (lf 10805813403) (lf 68723839311917) (lf 123710025195679) (lf 3440993)) (node (lf 29139809902627) (lf 9445602264933595545760) (lf 16040960203) (lf 12885426183))) (node (node (node (lf 647185) (lf 102266661453876) (lf 647185) (lf 647185)) (lf 4228243499) (lf 16040714439) (lf 141304224686273)) (node (node (lf 10671546515) (lf 14630568026) (lf 10671546515) (lf 10671546515)) (lf 66524279136309) (lf 999920078253801626) (lf 3260715)) (node (lf 2080595991) (lf 139101174472885) (lf 1153045214564942032) (lf 3424627)) (node (lf 8412490009117514285188) (lf 125907571876035) (lf 16175177957) (lf 1106040)))) (node (node (node (node (lf 1335431) (lf 15033171985) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 936859236700815496) (lf 69826572574767)) (node (node (lf 1187977) (lf 16107044918) (lf 1187977) (lf 1187977)) (lf 106114751783085) (lf 6107586627) (lf 3293449)) (node (node (lf 1269787) (lf 16107110512) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 123709890977949) (lf 3522875)) (node (lf 53330676293657) (lf 69823216705567) (lf 15839568068) (lf 11274616837))) (node (node (node (lf 319495) (lf 10200989720) (lf 319495) (lf 319495)) (lf 12550758563) (lf 5436448843) (lf 132507057660081)) (node (node (lf 84672462880915) (lf 116561118134336) (lf 84672462880915) (lf 84672462880915)) (lf 3691405331) (lf 120960574849172) (lf 3227925)) (node (lf 981886983952629915) (lf 1548349) (lf 9298167940976811278492) (lf 3375445)) (node (lf 2617548835) (lf 11806208974138999439392) (lf 7584145449) (lf 835589))) (node (node (node (lf 630813) (lf 105564391079976) (lf 630813) (lf 630813)) (lf 15906218155) (lf 6376005711) (lf 141304224653533)) (node (node (lf 117108525703317) (lf 138551887888456) (lf 117108525703317) (lf 117108525703317)) (lf 101167217803412) (lf 1549304248956157976) (lf 3424547)) (node (lf 10805813397) (lf 95507501207548606221221916) (lf 14967070879) (lf 3342691)) (node (lf 88253503491431971867082756) (lf 5570617411) (lf 15973843146) (lf 14228185172))) (node (node (node (lf 647215) (lf 119858847760436) (lf 647215) (lf 647215)) (lf 7449600047) (lf 62128917192777) (lf 141304157438144)) (node (node (lf 1677910037) (lf 14630764634) (lf 1677910037) (lf 1677910037)) (lf 31339772715033) (lf 53332555817045) (lf 3244337)) (node (lf 6375858207) (lf 139100905971869) (lf 1153045214564843680) (lf 3187075)) (node (lf 56628540137507) (lf 117111747322053) (lf 16980484325) (lf 10201735192)))) (node (node (node (node (lf 1597603) (lf 835601) (lf 1597603) (lf 1597603)) (lf 828759099802173576) (lf 114362699776136) (lf 16175194319)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 6241820755) (lf 3260685)) (node (node (lf 10404224882845128286226) (lf 1032312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105565532881048) (lf 139103053766861) (lf 3375425)) (node (lf 106113677910173) (lf 106115691405487) (lf 129757741613220) (lf 1089590))) (node (node (node (lf 1368199) (lf 116558433779736) (lf 1368199) (lf 1368199)) (lf 3020251173) (lf 13758980293) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 12885737536) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 14899789974) (lf 3227927)) (node (lf 1946378261) (lf 33539064504365) (lf 69825498701915) (lf 3359067)) (node (lf 6644097059) (lf 141300197744825) (lf 8121098341) (lf 983045))) (node (node (node (lf 1417361) (lf 123156577386536) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 7449862223) (lf 140754468700348)) (node (node (lf 7822122132367603810436) (lf 125358553464916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579666835947542) (lf 51133398278171) (lf 3309861)) (node (lf 14832345237) (lf 139101174472891) (lf 6510338081) (lf 3424615)) (node (lf 99517413499043) (lf 13624729795) (lf 15973564586) (lf 15033491552))) (node (node (node (lf 1695889) (lf 131953475846196) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 132505178595529) (lf 3195139)) (node (node (lf 3825410069) (lf 15033368672) (lf 3825410069) (lf 3825410069)) (lf 35737953542169) (lf 51133398294557) (lf 3424565)) (node (lf 14966595743) (lf 9298023808194401632412) (lf 6778806307) (lf 3416479)) (node (lf 96218610196643) (lf 7822338331541218279556) (lf 16980484269) (lf 12080783412))))) (node (node (node (node (node (lf 548883) (lf 12886089792) (lf 548883) (lf 548883)) (lf 1384489) (lf 13893181639) (lf 139104396091565)) (node (node (lf 1695903) (lf 12885426230) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 132506252353737) (lf 3326211)) (node (node (lf 88520954912905) (lf 15301804132) (lf 88520954912905) (lf 88520954912905)) (lf 35737953443865) (lf 68725987057693) (lf 3424567)) (node (lf 14966841503) (lf 35738356244511) (lf 7315693667) (lf 3383707))) (node (node (node (lf 565253) (lf 1187960) (lf 565253) (lf 565253)) (lf 11745468587) (lf 14698520779) (lf 13577312605488510795824)) (node (node (lf 1812127763) (lf 125356808634426) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 5704818709) (lf 3244303)) (node (lf 120407060603027) (lf 11584834534455803985946) (lf 139103322218701) (lf 3227973)) (node (lf 123705863938201) (lf 105015844126878) (lf 13208364209366475784230) (lf 14228168788))) (node (node (node (lf 6198790635083801870468) (lf 131951596797976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 15906513101) (lf 203416228479026)) (node (node (lf 86321931657363) (lf 116561655005256) (lf 86321931657363) (lf 86321931657363)) (lf 11363464596172608782356) (lf 5704851481) (lf 3244315)) (node (lf 4093878293) (lf 35738221977645) (lf 12913153249393756454942) (lf 3342687)) (node (lf 11476983971) (lf 141300197728417) (lf 8121098313) (lf 11274616839))) (node (node (node (lf 918828892453732484) (lf 138549740404776) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 13893198023) (lf 210015244501054)) (node (node (lf 10256524826167014998022) (lf 14228111444) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737953558581) (lf 121510733373595) (lf 3162411)) (node (lf 2214846487) (lf 139100906021021) (lf 123710025113761) (lf 3482023)) (node (lf 125906229469349) (lf 97926681079912863791333380) (lf 68726792429645) (lf 16107044871)))) (node (node (node (node (lf 1335429) (lf 14228267092) (lf 1335429) (lf 1335429)) (lf 89462576903014139050622984) (lf 598025) (lf 1957999)) (node (node (lf 270353) (lf 15033172022) (lf 270353) (lf 270353)) (lf 35737416605737) (lf 6107603027) (lf 3547567)) (node (node (lf 828746454143238280) (lf 983142) (lf 828746454143238280) (lf 828746454143238280)) (lf 94300641436780481776779288) (lf 123709890978005) (lf 3359035)) (node (lf 53330676293663) (lf 69823350956063) (lf 7315693605) (lf 3506559))) (node (node (node (lf 1613957) (lf 1187966) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 14698504387) (lf 141303419363537)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 14765695124) (lf 3490067)) (node (lf 120409073868947) (lf 855787295844155546) (lf 9298167940976811344076) (lf 3211601)) (node (lf 8264866511433774596240) (lf 11806208975238779568160) (lf 6913040425) (lf 15033475168))) (node (node (node (lf 368657) (lf 98967321215016) (lf 368657) (lf 368657)) (lf 11879686315) (lf 8707854109071898132676) (lf 208915598770236)) (node (node (lf 117108525670547) (lf 13422608456) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 8120967193) (lf 3277089)) (node (lf 10537361557) (lf 68723839311901) (lf 15101321423) (lf 3490145)) (node (lf 55528894275619) (lf 9445602264933595480224) (lf 16040960171) (lf 13422362631))) (node (node (node (lf 253959) (lf 105565196386356) (lf 253959) (lf 253959)) (lf 7449468971) (lf 16040845519) (lf 141304224555201)) (node (node (lf 711652314142883974) (lf 131956025983066) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737953558569) (lf 120960977551514) (lf 3309867)) (node (lf 4228112411) (lf 139101174472877) (lf 1013431976714698912) (lf 3539315)) (node (lf 8412526040113556504708) (lf 117111747289283) (lf 16980517101) (lf 16912449543)))) (node (node (node (node (lf 1597575) (lf 15033573472) (lf 1597575) (lf 1597575)) (lf 828759099802173604) (lf 936859236700815496) (lf 69826438291535)) (node (node (lf 1319057) (lf 983094) (lf 1319057) (lf 1319057)) (lf 106114751783081) (lf 6107586579) (lf 3178765)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 101716973658265) (lf 121510733455565) (lf 3277117)) (node (lf 87045020344130017658339344) (lf 69823216672815) (lf 15839568036) (lf 11275378728))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 7315497035) (lf 1153054011731837136)) (node (node (lf 1220629) (lf 119859653066816) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 1827015) (lf 3277077)) (node (lf 981886983818403986) (lf 35738222026805) (lf 9298154428528259072156) (lf 3424597)) (node (lf 2885984291) (lf 106115691421857) (lf 8121016393) (lf 1089638))) (node (node (node (lf 630829) (lf 109962437656616) (lf 630829) (lf 630829)) (lf 11879686309) (lf 7449747535) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 13422805064) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 1794139) (lf 3178789)) (node (lf 12684894365) (lf 106115557187765) (lf 1008928926708908190) (lf 3375461)) (node (lf 88255274378863047984037892) (lf 6644392003) (lf 15973843114) (lf 14630469639))) (node (node (node (lf 9961593105864873607174) (lf 123157382692916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 101553901283135817486237712) (lf 141303352131776)) (node (node (lf 2214797335) (lf 125359358771296) (lf 2214797335) (lf 2214797335)) (lf 66524279136297) (lf 68725987057755) (lf 3309873)) (node (lf 10805829787) (lf 7084401006900703232156) (lf 1153045214430625952) (lf 3219847)) (node (lf 56628540203047) (lf 125907840344261) (lf 15906676941) (lf 11274616849)))) (node (node (node (node (lf 873787397950718084) (lf 1187942) (lf 873787397950718084) (lf 873787397950718084)) (lf 828759099802157192) (lf 1663051) (lf 16175194287)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 5704933445) (lf 3293453)) (node (node (lf 10404368998033204142098) (lf 16912466044) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565532782744) (lf 139103053766813) (lf 3408193)) (node (lf 106113677910169) (lf 106115691405471) (lf 7449927779) (lf 12482723845))) (node (node (node (lf 1630343) (lf 119856968712216) (lf 1630343) (lf 1630343)) (lf 4094009387) (lf 14832738507) (lf 1153054011731607728)) (node (node (lf 46731190542357) (lf 131954281152576) (lf 46731190542357) (lf 46731190542357)) (lf 33538930286629) (lf 6510256201) (lf 3277079)) (node (lf 4093878299) (lf 33539064504349) (lf 69825498701903) (lf 3391835)) (node (lf 6644129827) (lf 106115691323553) (lf 7584129097) (lf 1089656))) (node (node (node (lf 1679505) (lf 125355600674856) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 14027448523) (lf 139104060407996)) (node (node (lf 7822230220957683957892) (lf 14227914836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437233557518980268054) (lf 12765570287955625001034) (lf 3162407)) (node (lf 14832607389) (lf 103916399665325) (lf 6510321697) (lf 3309933)) (node (lf 125905692565667) (lf 111063963566275) (lf 1941613) (lf 15301640199))) (node (node (node (lf 1302663) (lf 12080578612) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 132506252353743) (lf 3219847)) (node (node (lf 84626873552489231146975240) (lf 138553498501216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524816023605) (lf 68725718605901) (lf 3473717)) (node (lf 10671579287) (lf 9298010295745849426076) (lf 6913024067) (lf 3441021)) (node (lf 783718705347707014) (lf 8412634141899923931268) (lf 139104396091621) (lf 442385))))))
set_option maxRecDepth 524288 in
private def p2465707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da51ec33503960b1251dc3ed0b2928e60f389ba946f121c0d48a30835f05dc0a681ae946b01144e84a338ce2121c31f4a3193621902517c125065928b61fb859494570ccc195815112a526c630189b094530bb444547298eea1ca2513c2b107220c92512c9470cca288e1c488869443146432e83a389d613a413081510882019a1d0c3a3010a0e8250fc52d0a56019a50ec5270a52019a50dc06300ca0dda50cc02f0b31285617789f785620e1416d476b8ed6191a4d7c1db0b2d267e01e899e8feb00ac01784b08f0b0aac15488848d471dd43514767805600bc259475985560b1239bc7730e6d1b063b9875880b7016c413405f8ee61b0202dc9f70ac6026c04b805b00be1d9c40f87f50aea14e23b3c801105e1d9c411805b00be207c3c2838d142a201a3c2c81f105e20ac3b388230136026402d805f142e14e4338880714321de43c387850cca16ac30789af10352866279864d13ca177c3fe85ab0b72206c4c387f8942f1fd440f4a158ce21fd429c47098e4a1c223fac5ab0fea206a4fbc9f70a26146440b8a138982203a508c767104527de41389f71036283e2d5881e93ef27dc02d805f0a6e209c40f87f58b6e1fd24fbca0f142227dc4114a11904e1d9e2d8881e8ecb1d9c3b24a0f941e01ec03e8620941f158c04d809700b6017c2ff8827141e205c29884cb1352202a507c66b0ae928363fc83170ff9282e1c48664940b0cdc15582c68d4f1a9c03b49ff8c1e18f23a7c7510e9d27f611a833293db0d0432847f590161a4604d809512c9158e413856313fe20ac41789ed0a7613cc4fe88230b7a206c3fa86910f0a207c308866293fb026c04c8a048feb026c04c80950ef219342ef86411046171c4b2880a8ac7209c2b1881713fe27b433a89fd099e132c3fa880b06321fe4504c09b012a171420e83f9103527f626784cb0fea27f44054a0793861942502c6410c7e177c3078a038c9a270c3314a018ef61d2a4ffc9ed00fa01e428c85230aad27f64f6809b012e02540888113097212ac20a49fb85520b124fcc31b01ae0c7a4fbc09b013218fc32a863a93db27b440b880f0982209a4f6c9ed104d27d616d89f38f161c1e3b987068ebb1dcc3ae49ed901e20bc4f6880709921fd4262880b0136025420d84b9103e27442dc87f893db1524409880f091e14ec27989ed0d221e144f8c719100127be2f7865a93db27ac39a809b012e0254262880b0836107425c83e1021602dc25449eb89921fd2391c60f0c751a3e347872293d30ac416e493d927a1d6233ec7770cf925464a8807693cf0aa416e469785fe0aac19b82c48cf71a5c02c46798cf619e24f2c34b0ca11d8e06082c68c3701dc30d86ab0e8a1d8a1bdc3db087a10021bcc37b00c20de24bec66d13ca25bc302897c93cb197432d852d1335278e2bc890e93c319443bc86910f0a251a4d2c485134925be1b8896e93bf277c29386090cb1277e4bf86590cb614a44b749dd888210c24ecc4490801275e4eb86090c1627624edc9d70c0e18144ecc95700ce0dc432e49d78cb2196c1b7895693ab14f447849d382f206141e749578a3e255a4e8c319035604424e7c36d05a527362a7856c939707f410d49c987f212d24e3c25d00cd271632689c392da1de238cc38d0ccd0e6e03b839b0d521d8438c49c18bde19624dfc1e708af17b42cb445588aa115a4dec313131525de189897693770d5c16846ad86260a8c1e4468980ee1a2435649b986820c924dbc3d9081526d615482c893670d8c32f49b18c02019a4d7c5ed0c7526b630b86629357268c32849a987f216524d3c6050c8126963008640933718144cd49a3927a1bf24d0c66312da1d22229c4530841267e141808a933b1bec38f445788ae198a37dc77d0df5266e3038066933314844cbc3f5095926562d1866493271bc4361c7750d8526460c383a4931f199c22e86648d4b01dc08f86a50d8b1ddc362498d8df21a443c2866693170a8c1e8498986c60cb24c3c1e70b2d1b9619d86508d1b1a3437249858c8e1be43c387689307154c21684f093030fbc256497f8c16019a4bec52b0cb11dee3be877a92f71c0c37c49798a7a199a4bbc2a307a525d621784f092e71a3c38049718d221e14332496f86de019a3adc75b0dfd25b63c387848d0b1a1408f496b89ee1942370c7710dc125a6191870f8d221c3a4b3c02500460b224b2c3f90839258e2fa865a8ddb15442ba467f80ee1a9433f86e904451a1636486850dda088a4b0c36d0cb5257e3b086ec8d170aac1a082c4888310fc22040f385521e143c586910d161be438e8707058e0ebc07982dc92bb16642cb844b0c06019a220c4410cb1256e09784ea8eb71a343ad495983e60b6a4abc51d00cd25561b3894a92a7175c2ee82610882019a4a8c6a50d33016433f86988cf319e4005494f885e176a4a6c00b00b219e43ba86968e071e1c381472d8d461dd4396494b8bfa17ec033494986ae0cb24a3c3910cc925161a5864e928707d40fb8941801601dc33e87770d4924fe3528076927b1a2c3bf493b87b6175249cc3f9119524de06b84b0926b21ec2d8887c92670bfc4434931910e24be1848850925b237c2d888e0925724a444382ff10d524a617682f310dd248e4918927920e243c2d489149247248c48189258b622412491c5ab0b7a2432490c02b0162053c098807900cd) (q (ReplayFast.packedGroup 6 0x250c428830d1069250e17c82f710611fb642e84cb10ad1fa64448773113d1f9648585c510d11f86140828503911f7644b88ad0ee624723ecc23514da175a3eaca6d0ba91f460ca85608eef1e1c3bb47a387120e4444347878cce1dcc511477d830604c23bbc89d0e3222123bac02d14311dce1c886668ee31dc43b984cb09a221023b9c8cb099e20ea3b8c8fd1092133446945c18b8217244834049812a01223b5c865115a21fc3b589068edf23dc26788428edb12c40ae84ac849f093c2eb476b868217843b489a30c9d18362ea87530c191d460e287508ed3074c345476185aa0b4c12e81ec8eab0aac17d81d305891d4e2ea82550bb91d4612881ea8e8b19bc4ef401f8f76007a39fc7a70ea11cf63d787448e731efc39f47338f461cf238dc7b70e7102363d9873281171eac38d4039805200e2025c02d14710126014804a808f00a4023404380520122010c08d004100c60468042804300c401040438062010a00bc0170115005600a808a8027004c045401f8fd2007a3a8c7d5003d1d163ee801e8e7f1fb400f473d8fa2007a39cc7e5003d1cce3f0801e8e371f6400f40818102007a03fc07f003d00fe01f801e807b00f400f40398072007a041c083003d00ee01d801e80b31c6c02c400b8e36002a371c71b0dc501de3a280768da31d1436846958e8a1a5235cc7450d711a763b0869c8d0f1d8434346838ec21a0a354c7710d511a063b886808e631dc439c46db8ee21b6a35ec7710d791ad63b886b48d271dc434946e98eee1ba236cc7770db11ace3bb86b28dcf1dd437346df8eea1b7a365c7730d951a863b986a08e4b1df43b541c18efa070238ac77d0e7d1c463be87108d5f1e1c35746d58f0e1cf20a5c72502951b4e3928714815b1d4405646478ede191a365c76d0c8d1abe3b486468b071d542c146ab8ea6160a24cc73309311aa6398849883831b4c0e046a18daa07020a5c6cb029502b635780ac80ef1aac03b469d8d5201da02cc6a100b11a6e34d80588d0f1a7402c400b8d0e002a341c68300151a06340800a88ef16c42dc886303ce16dc46883f90b3103ce17580f2880700d44a143e78cda276a073c03301cd0a4e0488292832f023c0cb419b811e066a0ccc08f0331031601180c483ab00940ea41d7804a075a0fcc03503f107ee01a81fa806f00dc2014041804e0f9a010c0210081024e0498476808700840214a3984a229124ecc313147126de01f89b6891b00bc4ec440b807e102a025c0390095122604d84888917026c24642a78136122a06dc02b01b5037601580dc81bf00ac06f409981320a9a152c099054906b604b81ac808f00e4023404980720122077c03b01dd080e01e820287fb00bc1fe41b1812e06c2100c03d0401081601e820483ff00f40ff4401805e10021ffc02f07fd07be01681ee83db00b40f641eb805a07aa523c02b148d0dee017837a945f065417e83ae833b06744718a2f063220f41dd83bd14ea1f54407839d073e022c26788db08fe294a517c8df033a238c53a87d5101e0e741cf808b14e6293c5174a73833a29d43ea880f073a0e7c0458671145f28bc46d4a65835615da529c54f0ae9293e3ea880f033a0e741cf808b0546293c40787a70b5628c44d888dc949f0d6c0d483d2947f06941e94a2f91c615645174a3788de118c31f4a318c7211943204a2f94ca236c471847d099e101c41e8701808a106a0cec19d14a506be0228112833b203c3d388df033a06bc1ad835900ce238c49685ab0546120c51888dc835f067446f880f0f4e238c49685ab054623741e78a3707960c640d7419d9116237c0ce8a3f101e1e9c471892d0b5619b4338862911ba239c47288db149e28bc19a835706b60d64439806705520fdc2ce81cb058a1c0439287830f2219442ad8662945f238c49688df0b5623740ce86290faa203c3d385950b2e28bc1fb81e500cd294e46388df0b6e238a525c5f70b39067653c819d1496238a0ceca79033928be2ca859707da076c517801e833b238c0ce88c70b8e294a527c2e505da293a0cec8e3101e1e9c0ce835b06b229cc0334a7b858a1bf63b986fc94e7203c3d388df125a16ac24188dd136218ea0cec8e3125a19c446d8a7311be16ac46e83c9125a1f5440787a70bda0cac2ea863b046608b422f8483011606740334a3f947e29e61518a7494ef05341e64a75925a238a51fca3f11c6183c525c8df125a16ac31c85ed11b928fe40787a7147e2384151867111c6236c525835b06b2019c532860f101e1e9c2418a6d0c75292e4718a4b0b6e237a525c8c71496237a539c319099e20f2525ca3f11c2238c15185ab14962372538c183065929be242857294db17c42f9806694d7252c32d4a69845a0caa51fca3f11cd1a8e351807694cf108c2ea4a658996231a529c8e10ce2294a531c50706a61942139c27504e60b6a530c39914bf15043334a5d817a0d4c1634a5b83ca08b41314a5982920b1a34fc0590e8a1a7a52bc15d0add29564638a538996236a528c4f711b1111e31c84470c7d293e51c8872949b06a41e7467d8cfa002a0d7c1af079d0a2611982889497183c3ea880f0f4e17b42eb822d0c7608cc241847d00ce022c090832c8e4f1dc43934a4984d2099c16d4a478162053c06f4a45838a07ba521c0450221290627b864c947f184446f41af835e0cb2396c4770e5a) (ReplayFast.packedGroup 6 0x840de81fa881f1a6434f893f0ebe184c2c385ea841f0aac19e82c70d0e0284364811e80131e2c38989ed0a0a0d043278a6307260aac2ad820f0652090434f86870dde088c00280090931083e1c98391072a02ac08f86c70d921a4c37086a90d3a1a1c00489ad03a20cf412381fb0dfe1a34010c20f081e0082348c6911512240254dc30312391a46005869115362aea55cc6ef04451d1e1558341158e263c3c587890dfa1dec3888ab9067a27b419285090e8e1b0c33d4ac785560d0434e86a30d922b1c4f6864f0a12142c33d8969867a09044b486f8958f0aac3bf87790dfa1c3c3a3832495370aac1a087ab8a0627b43bc870f12da0c9419186650cce09bc29f85410f56140c4f6877f0dfa135c1a084c10fd6209449f86c50e8e1ff617488968e8f0aac55c82c70176047a348c391051a223a344c303112d0a361c88ac480170c84005828d0ffa220454d869110e50a361468aba8a8f1a243a3854695772a9447e43a394e605cc16e428d87460a3455d467d8922124c33e4abb8982246a146c3a300160a345444a7d8bea165a4cec8c5070a226a146c28d133a219455d8308933b0a3418182fb1182209c3df8a7c851b0a3455d84c1133a275e1c88896933b26744eb82ab158e1994564c8270f7e0f9c487861112292b1e3c587890dfa0b2425089e30e492b0616e8896956b08842eb49d783a613044cec7bf104e275c483428d956a135c3d58ac10a8214fc1c4828d0cca2b141558337133a1304561c2ab0fd6209456186f90e061c3c16e8a73014e0c92561c2ab15720b1c05d87eb104a29cc561870494e70b741398a7301cd2b16260889695871c4419286a506452b0626b828d0cce0e2455a428d851a2ad626088c0851b1e2c37e833d15720aac3c8868f0f121c441c48337031e0eb419283230eb20b1c1468ab4957f15741d74abd8bea19624cec0c1145e26741634abb8f2e1fe453e418f866e063c1d74ab985560cfc55bc0c3058d2ad605d81b70d090e8e00583a30f6d2ace0be83ce807b005c009803c95630b1c09e83248f331e644334aaf8d8a1ba411183291517028408f4a878bf2166a1d1c3a310d2239c48e85190cb217142fa890a87470e8c4718a83886a21621d1c3a30a3219641908a83150e17142fa85190ece2a2a541c5190cba1964130837702b612ba3becaad0f150e8e28c865d066a19643b382ab06421fe443283a315061e2c556830906e225bc220844b09de1df42594a838a321d9c3fc83a30a762a0a556c6fd15570b1c554c0b7095d1ad63c8868f0f121c443c586fd05560e2419b86b48d4b09bc35243a38cba0e8c32c4a7d94f2147428f8a7c94432a7c19246918a32197432c82610ece2884348815b00ce1104277877d81621df2348c519095d002e348800b10e62a6e43b84c110fd002e348800b11fe2a6c47e4aa78afe16044a04aa590ba2a8e2dc88f8953721742e28a9b11ed2a7e3698790953323e430888fa80171a4400588e71513130448e498d8bea166a005c6910f86204c005497b86060cf6155833c902713043e184358b72237a005c91b0016275421a445392f61d5221ac3210fb9002e3c7874f0f121c543c582ab0642238c3de87eb11e2123c27a853d0d96130c27084df022e046c08c841f0016241c54c85f50cb619642ed815f04a60a042988237089207142cd400b87ae26342be867d00161b3439581970ac210d422947e58922124c33c47c390b21eae26088648d231a443d5885d11ee171447e47ab8d221eac42788790b8a21fa3ddc4970d011eae3d5869105561f0c3f283030b8a242440d87b311d614f453f88bb07120cdc333878b0f221bf434787bb05891f9648389d51236263454447c38d22217c43285ab10c11ebe40e87e312a11eae34887e512391a463d786910f8614f43d58813153a23ca3fac4950e491a4634887c38f8620bc54e891e8d231a443d7c8ff0f5e2a7a348c6910f6f219c48d87998b722442348c6910f321ff454e46918f6e2a8c3fa8aa507f21a442568a1f0c161652552c5b90fd92a8e3df882715391ede3db83890cce1e2c3c886fd0d1e2a8619b890f10c20bfc34b87bb841a0eb23dbc7f50556243c430881f0f6e132c181878b119e1bf41fc84ad0962287c05b860b0592072c2ce47b78f6e207c45e897d0f750a46432829112290cf619e81d105892a7e40b8a9d8bea2a7450f8658953b182c32d825d04a6166c2eb85db07e611a44ee47bb8cce198c1c487ba953317d42ea86590cb6110454c4a9b8bea196432d859508922a660af8530952f1a3c3c84a938ee60e4417481f315252a563838a22952727cc5114a9187222562148c29105f60eb235ac2c7064a28bc1d7813b0142059408f80c50d6a1b1a547c39105b92a0639287890cc5208e30786368f772a0430888bf10461eec53f4a8d87f2235a545c81b14fd2a264608a878f7e209c53f4a8582362532541c667071229fc42a4a818f6e207c45e8a7f94f214b42958a7d929625bc32d408b9026005c0098015011529e632c865d06e2252a539c6bd0d4d294e3b98a4f8e4a1e22522c1970d0e1b3a51cc6cd032d26361c4898d0ea90c2651c830905fe213a51cc855060621ba515ca2b05ee0c0c4354a2b909e0bb44284755866e1d52511c2b105b5286647e84f711e1277e231846b0835276e11a8a2a928703641b582d2861b))) (q (ReplayFast.packedGroup 6 0xc843b98667000e1df427b89ed0efe1bf416380b70f35002655d8009102621943fe805c8ecf166c3a885da80bb01743c580091026219438382ab112e0e44565400985560c840048acd0f3201743c580090a7a14ec37e82ab06422a4c5158ac910b50026004876689f313e456246b987121ad619b8a2e80131e6402e86b5099e126c0048a9310b61ae42d888608d731e4434787890e221e2c37e82ab10c619b442a830907120cdc34b832506460eb41638243022e046c1328293018a1ae437b4a9380ba1e2c3c8868f0dfa00242dc85c9112624341c8866d154222f235ac7b700ba002435a876790ca225c549890e8d6b146426b849b0ece28ac35a88550fda19b4504c1d112451d9e3c584cf0a321d9c26b849b05560c0c35a8aad09960cd42e285c9095e12b4561865f156203541fc8a091336241202ec05d15752b1608b84e080bb01743b98ac51131065e0cb8ad18d3a1b3a562c05d0cce002456286630c221f0e3b9889281b7053c05880da80bb1f0c155832100ba2b36432891b13ae2b32567c611121d2b3629e88f10a76225c1748ac90df21c0c565c2db03e6243a561c8b30cda234202ec7c30f3214f429d82ab00120c8402e885b14562b2437c885110c21c0c1c889471243168c16d405d8a760c0c2dc85c9158a23b415583210a322b243b384eb09d212b425786f9022a10f40a787030e1e0c94490833500ba197c4cd8ac2959314643b384af09d602dc0a780b102620b1c03c83351296197a562c391112a19b43d1433f85560cfa561c895144607cc48647c395761f0c5618ac50ee6222a562c77315892b0e29e88d9157313044784a598bea197a19fc33f14b12a8e21c86988fbb0e443e58aa28f870c843e187730fba130444547c38f862ae4239853f0a82135c260891b112e0e44174894715860cdc56488c09573130c26788e29563212c41c866d108d2abe1a1864f04820c8a551c395072624fa547c2b1151d2a361c4896880130024544432786460c9c15c811e951321fc528c84f0b7221ea51cc43b091125a619d8743832a0eba004c009001721a448e85b912250026004800b12d21a243a149d58a0629423a1c00900161d0c4b4c85d10b6103c3964459891e02ec36584df037211623a1c743154623f23a1c00900161d0c396896791e224f62dc88ec8e870e443a182ab06820c843be84f70a7a27b43bf87790dfa25b41638769016e1e6c44b493987f212c23f4c15902251e6e265889109620fe43f4477d872222323a1c2ab06821a4439687a90fae204446c850313da1de4387896d06461994333898f04de1504563472d89ee14f44f689c30ccd1bfe28189ed0ef225b426089d50ccd1b8e46f861111c11a462398393072a0aac1a0850313da13043bf877911e21ef43f588250dfa1b544b6853d091e1d64163866309be1b2c0e680bb08b311641eb8940801300244348a9b0d211b360b680a7023d1aa64f686a589e612ba348c691001221a4480800b123a239c15583410b8a242c352877f0dfa0b1c05b84cb151a12c2352c5c51216239c4f684f30996074446b468d84da088a004c6910016002442e868d05d2223a346c68d11f91266155834113da193c21c84990a1a05040a48325058e1a5637e87128a1b143434387428d1b236c15583410b8a23dc346877f0dfa0b1c05b85cb127212c2346c8db0b8a23dc4f684f30b96074446540098d22135c00580090d9a1a3451588648d1b1e543fb82ab06821a3434a86670f161e2437e877b0e221d6416389ed064a0c8c11e81b70142141434f86870dde1b24354811e8d2b1a343e387f705560d042a0853f0d2a1dfc3bc86fd0e1e25b416383250646199405086a48d9b1b34344c2e90d111b8600a87388d9b11cc355c4d705560d0434686ab05560d044f684f30d2a1df4333468d85560d0434646ab8efe1de437e870f12da1d6419e82c7064a0c8c3328667039a028413785410d091aa603882228d2b156c4f6468d94c61dfc3bc86fd0e1e2ac224cc2ab12d111ce21a88e280130e44004885088ab06dc11e8222881f0e444284055927a193a004c00b0d22001c18189d6800f0e443ff83410556001c3bf86fd058e1d640e6833d0f021d3c3bc896d0e1e0e4c1c8839509ae225c00485c900aa141c0a1813d06521f2c265840f0ac21154396440f8a7e19fa0fdc3f90b3900261c887cb06821dfc37e8759039a0aac163833d12ce1e043a7877912da1c3c1c98395001214140fd4009899e0e241c9839500121a64366893f032e14fc22a85608013133c1c48393072a0aac1a0840f001211cc2b08aaf1471103e1c9839505560d0429f8009955e24fa003c2ab068227b453184f30a0a103c00486fd12ce1d6419e82c70ed2073434f8687016e1adc2c184cf018a001c05284990d95160e25788e2893316e4355440f904a20342e288190996074440441fb841e07ea004c0090722133c44b41fb8d3e2ae419441d187f212b2004c3910f361f2c004402187e612b2004c78b0e2627b428283410c9e298c1c9839509ae0aac004855b0cc6008419482410d321a7c49f86ef0ebe184c11185eb037e26143b440218cc60e4c1c8839505560d0410786ff0df21a34357840f03a217a41238499023e001400386a9135a1aac2c186950dc607ec01046a980ee1a9c35586930b4a008224cc6c70d921a4c370869d135a) (q (ReplayFast.packedGroup 6 0x1aae2a189ac886b0c84015864b05220de41c8843509a2222221ac1bf001619c42b180f1008e103c21a4689868206fc00589ed0c9e13cc2ef874485230e443df86890722225c1c8829108b3131444442918f460c0c015834107260e441ca8383037e0aac00589650efe1de437e86d512da1aac34582c70ed6072c3388563090e165c3ba82911362056428a85750a76198c3e587ff08b222324b2c00b037e19c42b18487068227b432784f30bbe15dc0d580470e891fe626388d28d131e8c1c886890f7f22443d3c5c5112d1e762dc89028d1306fc00583910706222c34488890b96225a344c4870ce2158c2078029008e1a240d586410aee0a84292852100cd1e5e23f89cc8e8f16e446747458ce2158c243841b0aee190431b859708da068c14d82a1002a07aa369c1cb08ad1a26338856313621494148463589a2231a015c389037e002c01586351236230433588270f7e2b8231ac3910c6a226426485c507120e44344866b0ac622ec3d9884306de1b4c0d58a1d0db312142bb46898cd6158c1c883210bfe1a24293851302be1b4c1bb825304ba2a1c2ed85d708d20f6c4ee46d38f3a25ba344c5ff0cff19ac32c4635872218d444c42918ce20a444d846358b8a18d2148c1a9052118d63358563071218d43a288ba8c6b19ac4b14499891e1382015c391112e06fc005802b11ca19ac1c488b50f4e203c570402b87121714564866b0a4600ac2b1865912fa17fc45d440f890e2592148c3cf0c6a15da0dfc00b0522082c431840f10ca06fc3e387f706820aac33f86890efe1de437e870f12da0c8c1928ad1131e05c449f86d909311a263e387950fee0d0415589ed0686142428586990d121bf4515876a8d131c4c3c5832515a2263c0b8893e8cff06fc3ca87f706820aac333878b0f121bf43bd871113da0d0c19185090a161a7c36e8499945612620dfc8650f2a1fdc2ac81bf0ff112662de82c5036e08f40eb41bf86820aac3c587890dfa1dec38889ed0c9e0d0c19183250bc617840a086870d3e143435b86dd09ba1b2c0df81d7058a0b2c1828aac874716f442f41b98372075a19ec9710ef1083e2bf86ca84170a440058689041617243fe83a30416172441287eb0f7a0d04155820f0a86151424c877f0ef21bf4387896d0d160cf41918ad1039a19fa24cc5450a860d0415589ed0686136c27f8501064a1a64369893f0f222b42107c20b0b9220943f587bd06820aac478820f0efe1de437e8ac7058e238c05b8796841f082c2e488250fd61ef41a082ab0ab227b432784990bc6142c56386f9041e05c40b983250e261c1c560420f86820aac3a3820f14422b42563c34105561c3c4b6832515a2263c0b88ac687472b7c105c915060620843dc87e706820aac2ac8add04161be44b9870f12da1e0c19183250cca27b4137817109b61d1c24c420b922a2b7418183410b8a241441087e705560b1c05b8ad311c22254181834105560b14105834106060aac16380bb060219944c78ae913da1dfc38383a295d30c0c15583410ed7129416346ff8872017634f805c8d130a441a086ff15be199c3c587890dfa1dec32785df0d120c8434585c90396165c3b54ae78da61e0a556c11b022e031237fc9150fce208457386f912da199c3b986630b721bfc5564ae786061a2c44a83910ee6082e3c587070416288a569c4b107f22b4a572c1ab0ae11e5e28784ae8e8b1ecc57046d18e8a17d402d86588523002c2ac829110ca218c3cb885506120e2436887f98cca184443046d1866e0aac3c587890f221bf4388868f0d2e0b1c2de8323064a0ebc0db823d027a059407d81d703321b4436e47978522219c005866f0f2e1fe4570ca790a522b82568c3930c2a19924bfc60912fd1f7634c87dc95971314466474595a21d122b1c563159500ae015802f0f4e148c25a4563812e026c2b1857695c713144704ac58a4612ba148cac505212b8653c8a6b06de2872568c02d005e2632056c48f055602ec08d80ac9597025c04d8574958b2b2c5688ac5001617243df88270b821d164b183710e892b7e2e489d695bb0e4444a4adb8992238256cc4c511692b5e4b6877695ab13444594ad38b962342565c00b15960a4656887a30522184456942918cca1e4434785c905212b4e2e4890e95a32454566c5b912192b2e3378ac495930e4444c429191820cdc1484ac59236172448b455f8abe0eba183c30715192b0e2838abb868a19421a1c3430bcb1794327400b80162a22558c3430c9d2ab61c983950c352a8625683ff87b610f41ff4a95899621c23a1c3890e8528065008560952706540624a2f8982239a005c00700151eae26588d68f37027c073479995a20662111c1bf04451df637e82c68ec7268c4f6430186021d8a396c9a3058d1bfe30988948d57008c01282ca8d2302dc35244738d3e074c02ec75f0bd500261c48666800f002402e88650ffa001a146c5ed0b29001e47e886506820aac146800711c61eac37f428d91fa219435588f113ae1cb202ecabb145600241a084c100ba1e2c3c486fd0ef61a2c32781cb0b1e177c14688590fda07ec42f428d898211cc004805d0f121dec4f684f70ef90176004805d081e1994333855b13da2144430877f0b462a5202ec4c100ba11ca003c691051a001a02ec00900ba14f43bec93d0d57126c00386aa80bb126c1a085c50556) (ReplayFast.packedGroup 6 0x17625a9c05b0a36145c03346e180b6005c3704b0380b6079c4c3859908962c0a583c05b160d2d4612e815f06f92d3e5468267163d2d36069831505a52d2e02d894b0bad052e314814a9693016c00685ff145929c60c38a709573016c290852500cd08de2ed85d5050208da35dcab911d11ace35986ba968f09fc11b4af980b62be432c4b4580b617fc51687be9687016c1fc81d10b2a16643b6844d04be019a413c17f104d2d062b886330add2cfe143827f0bad2cf627d864c967704a41984b39845a175a59bc5ab10f51b7e17c886a8daf1b7c36b4b35835615d2599c2a107a52cc611d82929473117c51c4b2f8f12251a596c39105620b8a595c64d13861c62594c5a910f9159e02d8567035229b431e4b279416270c58f466987221c943c4866888d711ac03c4a13938600224eac86d056221aa4cfc9c70c9925a60308538904f02cc098481b85e20e144b4402b80b6004c015481793aa236c27d88e8901703a406f81128f5f106420d844308011d8e022821e8e37011410e403d850a016c01e4029857600a2105c2070415001e15d80068a67016c0a780668a5f14bc03185328053081c01441bf857606fa0cbc08f032d158e3da87ae8447090411143dd88ce0f720e2c1c50ec510d6059843488c31064230841c83d7016c00a8013002e1c6a03cc05b133d00f600a803c80b701e440b882700b6284a04dc1eb0b35016e02d809b1016158c0e8881a964b0e445114b1b869627ee17389fa962f030417582c6935b14fc4d64a1781ae0c5c16a4a118682193a507c1c503d9283605b810a93e308d42eb49eb81ae0b5a4f4c01901bd0ed61c289e884d30ebc1da8269052520be00e840090570aa416f481f940e1992407c5030c9909161228292900f13dc4e2880083df087c10e81c303dd200629e871887bb0f742054563941e209a25cc0f7075d01e64138079142e203a04dc8270b6e207a04bc34b012b0aa4163408b803204c203cc079100e158c3388a1080fb0d3c03dc50b0ca101e6417809b012e016c2b7853b13e22c6c41589eb105e209c04b809b00b615bc03c807b00fa2c5c04584fb091e02543c4877b13ca207c2dc8a0c812b14ec04d8097012a044c08880b709722004262871910161e2c20a873707c212a2591c615072e1992590c6190cc927ae4f58826963f0cec3274b1d869a0eb258dc5630cd628465088826963310bc2744b178136025c2a4856e962b1cbc0494b1384ce0eba588c0d7095d2c3e1518638961b0d8c1954b0b80360372584c2350bb52c0e16a82d102b62c0a583c35f06c2019a582c2d505a2165c2cc815b08962c0e1308066868b193432885e3068a19ea580c32d0666057c12980668bd7162c2f54aff889a057c03347bb892a1eea57dcafb0a5228744cd8afd86ca196a57dc65d0cb20d9c4cd4af992960dd432e4af7890e15b257ac66d0546190255fcabf0ab6194255fc7830d1e2afa579c665131e05ac135893e95e3121c338857690470aa417382da801b0034411402b801a00aa4bfc00d12fd25c6006897094d700345354a7f801a29fa3a2c00d0e891efe00687be807b003401e4a79801a29e254ec00d15391f6600687d893b700344ed4081801a02023eac00d0fa901fe006807e8077003401d4083801a020a01fc00d007d287e0068a1e936300344d84a1d801a2872536c00d14d9266e006899a92fb00344be496f801a25ba1f3c00d07cd255e006895692bb00344ae4067801a019a4a9c00d12a5252e006894a92ab00344aa4aef887a10c2570c2530bb519fe291867e8ec7094411b473d8e7e130439e468b801a19bc57045738ec61a2a0a5c62b0ae502fe0c880bf02952bb61a980bd059909c6145863a82d705a40b5866684cf1dec38f41bb84e2099a0dac1bb036a0b12133c26707592bae15a84930e49253604f894c868f13ec3284243868e0b14016c2430759004628189ec801f1b6c0eb400d801a00440078739005a1c6a574c2330bb92b7e14383a495bb0824569c34b07592ade1a48ab695a3199c4c7854693df0e6416e81730ccd17961a885e48f6719b44f747178a7a199c2708383022a0cb21aac5090c9900be343871706a900b6017802d0b5616643d9438786ae0caa0c7c387031d2b261ca8a5e84e70e5c1398664958f08cc2eb457d871a0b6a2bdc57b0afa19e24eec18b0add05e6089810f02f206c24e6c5ef0ba90f961f283e31299271e357877892e317e42fb806692cb035c169482386e60dd403347bf8cb619642cb815f138d1c2638486468f4f054c1984775865a0ccc12983808ed70cb4129833282fb05f40d6474583ce17e42fb82d105aa056c0334689902e0054009873c896b0d442f4864e855b15f4156872481cb1c0c35782dd05b615fc07180e5080510d60bf80ee881f0b7413882de860302e415782c68523011420c402b802a005c01d402987221e9c0148391112100a61c88897060200ac1488391005211640df800b0642192c1bc8671090e25943bc896d0b7221140d585770aea057c29d837f0cc6180c4114029860600ac148839100520e442e58888805306fc00583210c960de4338856306820aac4b2877f0dfa1a2c16381cb016e222c20783f9005212d42ce852513610c060df800b064200ac325829106f219c42b18341055603c4023843509920c044b987830d121fe221ac43513ad)))) (q (q (ReplayFast.packedGroup 6 0x314e047809107653146006865e9577142c55d4c4f898222e2626c61f05360e742b383ce98972c1c196832b0252310a624cc4911bd2ed65da88589893130447c4c47911613044474c458992212a621c22d00cd2c762648832851f0a3c58e407b86a601ea507c4c111ed116e1288a0e87ab116c1ea8036971719c40d58b8a829b05dc0a681ac9883101401f463596fa18d441e4237846e07a44ab8a58846f09742fa81e1001a109c11b4c3f83d2255c32f45098a16142433d474583ce1d142cd4c3d8c22224a61dc89f098a228261cc87105da2222514ca2910e51bfe0a486fe986f0d041558322986b13444224c3386822782618c33d128930be1ac82550655303e607891c985b1c1c4114c2b936607a44ab4c2987be17542368c06938b27143324bb3880a0f7a4adc12f12b61dac19684f116a62ecc0af843f0a712e3e18a8b8e8dc3004c3704c278c3e2b1a5d9c51117653096216861d0ba9304e1ce8c12981707a45d544298852005a4b4c06512d129566058a549847005c09684f0984323041a5887e8f471e8c4ce431b80920c6a60fc91d115a30044604c1d90b207cc4454c1b96c20cba60cc8cf098a237a60bc7ed05ee2ef260ac5530aaa005a609c29b079d304617b888a96b7197c1f78b5a981f225c1c688c0981b22ec38c88909817130426288ca926324c417982f710a9072611481c8981322f41c688928e7b0d5c4b247398e7a1ce2603c5d505021882602c39113ea251a601ca15112d284e50986e498031b944e18a0a975f19445d7886d13ca227250ac1f314292fae5d78beb10d92ffe29d857097fb284443d4bfb915606fc43e40b3816600ea4cec99d11612fe6454838911792f865f0866297ef0e3455f4bf581aa12ba5f9c0d513412fc644182ff1189096612c837e97df0c8c5f6c16f023d1a36194868d06492fae1a5889c94ef054453b431b863604225f4c2b1112d2e4632c8b910ced02be057803a97cf0c7c3b042818baa0a042ed4be585da0c1441a4be3914e251c4484be18f86184444a877311551f0e3e188a897bf284443f4bdd83fa07225ecc89117b221e25edc89510fa2f6617682c697af02143104bd583c60b425e9c8910b5222525e8c89d071a2212076c07f01da02d25e7ca9f06452f361a08328979708c42eb4bc989d22f1427749d58f0a27525e3c39111152f160c18130978723f442484c311c52f0644f84cb11492efe457838911852ef64448bbb8996223a5dcc89105da21e25dbc22d0bb52ed6260885c886b10d425e402b830a00aa5d9c51500cd2ec60ae815f05ad0eee1dd83bd0ae92ebe1a0833b10dd06ee0dd83a6975b08241694b79850e2de25d5cb0705ad2c6658c895b175300ec01f84bc83770a1c2ea41b5836a06ea5c0c2ab17012e5e456891d172e21925d3c43d07b60ff25d2c20905ad2e8e456887f05560c925d0c2ab066e0c925cfc89b05da220a183c307001124ce18b82d2803f004c00f49299252225c17388c0925324a44994131816204c25cec0b3086a04c40894b9b91760d2c43c4b9983ba098a183ca97060d2e5e105887e972b19c431e44ed830e06042764131829e04c24dcc2ab13712e4e0438089074d2e464b7865e92cb0c544b24aa78cbe19641ae867681cb03943578397154d2cee22685d4966b175c2f88a6d160e2cea55ec67116691b6633886d88c0f0dcc303865a8877146455e441787d2105c21d83de971f019c1048368971b11241044b8b890e15d25c4c93701ae12bc2248a1f001a2e1e0f182d8970b03ac0154a85822e2a125c1c85d0b9223ea5c0c34114222b9c1924b7f852e08525bec4c9098a20ea5bdc34b075d2de613d863c96ef1b6c34d4b758b9221825b9c06707f612b2569c06302aa0a9c2b74aa38ef6290204cc2570131268655c84ae929b101c25e42998c3e0a6431d46d7863206ac08645a5934215821b4c0d305a508261b5836900cd07e627584e90252109c03341bb869606ec1d682c5048608240fc86d703ad091e1c685a50afe25320a2c34b0e421dfc3c58ad3075e25144f2824715e605145514b7186ca29a2185c30b10720bcc41a430b86160be4443417d8aee05f42b64b6f8cb61964295800c929b0d2c17382a90cca1e2c3c487910dfa1c1c3bd868f05b60b744f2894504860b1c0da8149087225325b6c1db0b312dae2928a6c956b2ad41914b69887a176a5b3c1d905a12d9632e86590c0a00323aac7550af22612118c23100292d8e198818102652d861ad835900cd2d7e32f8b5d86ce2d6e1b2806696b3197432c836712fd27e616889f905ad2bee3358afa8c3708d40e442498cca263c30d402d849200b25abc711144d2bfe099806703020d94114832a90bf252c32f479d95fe1e7442f4aff8b561714430405b80b62bfa580c05b16012bee02d8afa960b016c582468b80b61a2a006c05b001925fe02d897e92e3016c4b84a6b80b629aa53fc05b14fd1d1602d87448f7f016c3df4a7980b629e254ec05b15391f6602d87d893b7016c4ed47d580b61f5200ac05b0029004e02d8012802f016c00b4a1f80b6287a4d8c05b1361287602d8a1c94db016c536499b80b6266a4bec05b12f925be02d896e87cf016c1f3495780b6255a4aec05b12b9011e02d80468087016c021406780b6019a4a9c05b12a5252e02d894a92ab016c4aa44038922124c2014b558bde) (q (ReplayFast.packedGroup 6 0x53a5a6c05b16dd1ce65b28b4c882f019c4bf8a2c87d30a8c38d42798632011466a821c815f02bc18c8045021e290c064819f04f20fa439c84bd080a2ea21f4c279015e253213cc04513be02bc521819f008a0c6408780c90e7231040228319015e290c0cf873907d209e420b473983b22dfc00a4417808a0c64057810f0192035c4e8873884f3007413c8417191d1ebe2268530897710945d943e98632034c108c1a5035d02be07582110632011406b80d30202111c05783e9080a1062223c01d03b22c144e58015080e1eba1f4c0af07d20824033829d0886081410e44438112021414b821d00f20f221e2c209170e019a108c319008a0b4c108821d078a06ba108c319035e0c6416a821103b20b4c653804503560f1c0878045040a022414284470976110a67ac46508de15d256ec34b071a27940a287830dfa1c1c34782c515ba15f2671c707028924b66758169898224b20b3c16902ce0b72178c2f11091093e2f9824f0c7132860f48596803f005c00f4799823e1a3222cc4591115142626288d48277059409d879886ab178c1aa4345833e32821a1c11f036e0ca20ffc3430a120d120e3c1c703fd33563b181c30409170e08f83288b83079c18b82d087470e8c48a8ce312090e8e2e083a310c916fe2df8915120a170c46845bf99aa16fc4694cf399da33c62608cef91f216ac47b4ced91be16ac46e4cd58b7a3352675c8f90b6223ea674c95d03ca019a497c2f3125d232e47c85b71195339e66e88cf0b86240a672ccdf119e171c4864ccd808a08625eccccd17b1338e2e28862863b0c7410b492b925224ac43f46df97ca1b7c4194a438632290a5a9cccf16a52fb65f683288c8b19141924ce199ba16dc2dc85ed130e215a66fc5b10b6e23420efc1df0b2d33762d585b71199335e2d88cd699b725fc033865f04ba165a66cc317160509661e6825907a1335e2e388ce99ab171c46645bf8b7e241a14ac359052a0f225ecc90917362f620c9c193075d334e5d5835f04a20cc20d8c1b102aa05642574cd18e0e279a503ca070cc51b0622d8330857b1b042c982bd0d95333e11685f30bad08a6114833088530224043842909d1333643c82a91121332e1fb8b5c9993183c40f4a4f8552293a526ca4d1361331e11689710bb52c5e1548b16998b211442385a91085330e0b583ae8b33166412f859498472f4c449495b982a04b44ad89fd00fd3056042808718452ca643d8b2910f125463d887df10322542574c42f182a187c574444388361064221848a9983128416349e785ce279a4fac9f50cc91cb6396865098d30d6c4b842b5856a1a0259ac23519822cd430e8015025a0cc46348b069983187c1198b349907320c46f4b3b9676019a65fc601145932f60f0861a985701840f4895c971317d461585968efb0aa41738b890ef9308e2178c229977199c33183830c1e276a3bec2a9071a0b9c3be4a538562294a65cc1e7160a09e610f821b04f2081265bc2d103d22e3a5cec671053617b430f86389713091c2be47338026005c00a873296cb0a740f28762969b0fdc0334701890e1c024d3c483134d0d161a18344826f006409b4aff86d62d3254ec317171110ee21d8a9c8c0f19ac3038a1d16c9091e01a824695e70244579413795fe04da569c17f173915a60ae8ad284170aec10545678ad2159a5e6c2ab17991e8e19087a292530aec49446d18cde1b42577c3db15dd016e130805a8ec70c643b14cb581421a32659c5f50b2a2a7e6598596951b0e245058a9f174112263208a310911099e372826715192c160f08b0485fb0e2417e4cb3974e32c61408cb085fb0cec15582fc991b23dc64688f89907320c46e477d8d96051217ec2fd0182053e3be81448127024c03a829281bb02c40a780dc996307142ed4a97889a111432046b9952e1ae2657c25f05a11a160e7868496af04545ab4bfb97f624625ebc08717ad2a1e0f48a8697c72f8c485401f802a007a046c01301192f1e5e388a0995b095c12e83ce85d30ba443f4cab8e260c92654c6e708a91a161d683af04ca05943424c4f989e22d2020c57f0081254e0f28a868c1b10b4306437d92a6094c1be4ca786262eb259dc4271675329614e83c89807300c4874ca391423074511888a8ed30c0c3b4408d802a005c0464ca186320f424c9c11f13260a4a01dc0e90075327e26488e6993b326c41e84c11081326e26784c911b5326613e81c70409325e1198330992b13044704c93914a13044504c9181a606940894c8f83c6019a62acc5511f132362d488fa971b24dc5888b8d12c9322e264884483f3016c0fc4b7f83fa2dfa025c04b042932261768894990f13244234c8589822372641c5a911c1320605280c498d317c46344c7f845a0cc2517ca2f12012ace0c38ab28acf0a6c30f85668d13005c3444c7d866e0bfc1d64c7b85460c4c33882090795141628285e70c99209e4138c7987ba12f262fc5f318bd31de0d08130956317a45584ad995b222ca63ac4b50cf5309661280150c3e2f2a639c67112ed31c64388c6f898a21ca636c31903560f4a3a9c42f0ea531ae45486e5117931a62138b0898cf109c632c15d00cd318e1c1833298c3183c3324c5f86be0a7c11681e304c531760b48560894f129c1644c5b8552225a62cc16b0ac12d4e5a981f8973308ac5cc4c5781b212ba62ac4cf1089) (ReplayFast.packedGroup 6 0xd0427d86fb0d8e02ec6acc58b058d1b1e15587250ef628440358069009a1c446ac86c70dd6047c1118bcc9ab30aac392804f0df60d0436d81b90eb2162e17687fe8373162c0dc4d578ef613ec4168a1100d601a402687110df60d04155830300520b1c61b89b90176128c08f87250d92257c1114d558cde29fa6a9c29b0ce206ac58083d100b62de254dca9b10d1354644d82f710d110a64b484289a9f00ec05a4d4d923a17262e489189a9700743f049c393862cf207ac2e101ea12a26a4c48107ee1072577c4110215071653e85f51962165457783f707da02240e287e096b712bc25680d512962d6a6a3c1a319f91f862eb85db08d210c2310c7e10c41351606480b48d731ae43aa40cd819a02d204cc36d01320b4265ac0c5000a32d26a0ca1f06e6287c0f48d4105ad350e1f9859a9a83287c0f4852d12fe12ac2cd409b80ca182404d4d3f90e2132c43b4d3d8a021a6a015c28700552b9e0d1801294bf131443849cb95ce27b20bcc31702f10e3e1c78a5e81d31014203804501d2043c08880c9034207644e580129a0b10146824cc3871e330a589cb130ca134ee20283eb052134e633882a3162f121c32049858552261458b4631834619c4318848519f934de2aa8553002534d61508ab882ff34d40bf80189a6b02cc0bf81329a670a7c3204d3185da0aa44f746e1871a1b82697c545071e199a5d4c1ab0ce2262a5a6c34b068d0bee30882fa95f32ea45a68af885f70bec154838d03e627d2696c5ab115128f653e8a3d14b12e4628c8b909a57117413586a29a53079450e4d27844a0702692c2af01760b22691c17102ea2e8a670ca1115cf2b9c61b4955895e0084065412f85ce2552068cce119bd01fe068807e824b049403f412b825601fa063c0c700fd032e065807e8193032403f40df825e01fa058c0b100fd027604e807e8037006c06f4133803604ca00cc019026503be00c80ee9a3f322c46f4d1b8b6216e443149c981aa14944e4409987a602641e64bfb8b66234a093c12700fd294658280cd05a506fe5fd81bf0b9316c448941bf837e172442941bf837e2942671c1ab0add1d9e0ae8a1f0a320344128876684b711341e683cb02b2096c033409984f60262617c4f7185d2556671882286cb2ea41b28955143e19624d5c9ab05892d660a2834b14f505e606b817895fb056c12e82cf06ed182e5ac8a1f0c162bf2141c28304052b7615482fb15b9345e143801297fb04841994be38a4e25ba1c2c3851a412f1e5e388e697bf22dc1c488a2816b02d403f4b3391620aac44147bf8f7e1962580c1ab0ce20f4a3f4c44d16010dbe50e836f16651ebe33786608e6719743d7865a8c53034c3f445cf8b2a0fc403345cd854a18ea276c60f16950336066807e8883182c650433d8882112439941818c3a187c0094081810e02020bdc5ed0bde345c2f785ed0c3e18740098d1b02f618a430785df067a242c4898181074213b44bb85af10d113b6458838311062f8c50841818bde17b430f85cf0c3a004c0c08d1b06610cf62f78a6d0bda173430f861d0026346c0c085cf17fa347c3078383073e13b4691833d0bbe2f7c508887897bf177c2d58bde9a47229c2d588ac89db183c2ef838309da2712690c2b10e12288a276c17b030e0604279816109da052c06c881697fb05ec0c086290c1e0e0c4818d1f073e0cf45fe897710c217144874bfd9152177c5fe4d1f86620e8268dc60f0bbe347a5f1c77912da199468d8be29a3f0cd41c18d170c9e1de44b686651a3b242c68dc91d1a3316ac4894d179236242468ac5ab1221344e2eb84690bb5293e52787189a23061c00948cd91a223342d488ce9a1f0cc41958181074930be29e8a0296032c04617815300cd033e067807e9a1b12b425783f501b6342e5b0832c9a130d741954d07846a0cc23fac619072619922bfc57f0fe92db61fc8b6c9a0b0fac2094c1f983e246a5b9cab916e532764b885970b2a07a41fd80669787036429284ae95b72b6c42347f9993a2f0a31ac63510921fe44714b47873e0caa13fcb4704fe340e1cf80129a0306140864cff909a0be444d49438626250c1048bb28f571eac4804cfd96c20e7c1e74cfb91c613ec4784cf99236281c48e431d999a0c7267bc8bd19ab16e442a4b6f891e267a074c40501d12d8e019803510561f2a13ac66304ea199a4c5c319131514a65b7897f0a520d9c32e4b0d8bea19642ca87bf88921efa519c65d0a5229aa041c44b0959020604483a480ff020c040807f00251d9e1b18b6316191c5e4b686d50e2d1d5629e80088e7f0bdc0f98b248e6717d43b344e589ca10dc32646e185fe0512344c2a314651056155875483d714ec3b9408d8d5e1de44f2403f891e1aba01cc66b0a46270200fc38d05ce0aa40a74017890e105200ac60f0fa9004e00a8017002600fc01c81eb0dc216ac2db85b1003e0234399841908360fe4243873f09821a22668c3f905192ce6030822d1695111e2fc8b3881d3011418b80eb01d2111c01f4ae1866a0d1a1edc05b02be166c22483db15c2019a653c96d10012f463c58707151d1b060a986c0933b0cc4195818115bd1e8e4ce87a317a1323e3d18a2298831c641c68cd10f152f565128bd10cc92ece5ea80669753196c32e85fd143d205e40b88f311fe13d44724b7f8a9e25325b7c65b0cb20d9450e414f8696))) (q (ReplayFast.packedGroup 6 0x28441a086510872092c35481ff00020044343870d0d6e03c41d486fb05560e440148b77061e0b1c39284a31901004600789150e221bec1a0864b05560aec19081390a0e050419f88fd064a0b9433881ab07060962000c3a90e221bec3bd83410556194400880010a0e050419f8325070606e2000c77b14220d043288439014a092c01286a90e220aac343869f0d921bbc1058007040e2ddc39280010482000c00281b706460ca41ca811e800702943bd8a1104960d0432884390d52009434f86ef0d0e1b2438882ab0d1a02ac08f807102de3582000c00100de000c3ed896b0f31082e05280250ef628441a086510872092c35486870d9219ec00881ff0e220aac15d85590ce206ac1368b77055a1c94515898b070630dc4dc81b701561374286811f00de1f92008c77b0682029400786fb05560aec3f3820b0482004447d821900f60ab41618bda8433003c15d877b14220d043288439014a092c01286a90df60aac286814917b5004600782bb0ef628441a086510872029412581ff01e2009435487110df60aac0088a630d0e1a7c35b86ef196a2f6a0ffc00f03fe24543f3884704160904264823c83ff1dec1a081ff0432001c10383010af625ac3ed82408af71dec1a0864b0ca2205c24d823d107d0c0626b82190ef60d040ff8651060215ec28184c9108115ee11e883c86031dec50884d704320d043288439014a092c01286a90e221bec155849b17ca0b1c19f86870d3e1adc3778cb5047b1dec50883410ca210e4052824b004a1aa437d82ab060a2974267850c84331dec0ff8a110682194421c80a5004a1aa41558849143223f426b8a6304322ddc3928897014a00943bd8a110682194421c824b0d521a1c364871105760c8451380ab023e1b346918bd084330aec103800a83ff02942bd81ff0396074c22b890683ff15ec424889705d61dec1a082ab0d5202940ff857b0df6212452e8301058e03044718711112e289c1c88c37036e08f410c86910ca5086643282a30fd619c40e585df161e34e40218219007a058c2c185e70b2e241a2c1c0250d0e1a6c5bb86c90d021c9424a811e8af71bec3bd83410ca209b45f28303867e0ab615586a9014a00943bd83410ca2284421c8b770e4a092c34f86ef0ab21c4437d82c70946143412084dd00061a32136c0a50ef6284412583410ca210e4012800f0d521bec3b48303067e0172120c0a50ef6284412583410ca210e401286a91aba34f20ffc47f0ce21dec50885df0c3a18da0a5c1ab160202e623f8a310c7e28dc02d814a814b1bec15583410596008c00786a90ef628443288439029202942c2805d0df60aac1a082cb0ef6194425280b883730aec51582ed03fd02e637d82ab06820b2c388877b1422090419480a1155e05bc1c18651029206e43ac82bb01721a5c17683051456031435886c3023e25ac0ffc88f110e2ea45f240b98ef60aac3888aaf13ae2472052c6fb05560d04165877b0ca2052401187590172128c05281ff01fa03120ffc77b0682194450884390d521c4415586b10d6e1b0c34384b504822abc4858329072a137408f40b98df60aac1a082cb0ef619440a48a110872008c3ac86a90e4a07fc18280b90fd6241c2bd8c7483ff0aac37d834105961d6415d81ff04472ee448341ff8ef60d043288149142210e401186a90e220aac25a82ad0d0e1a7c36486b70dde32d434684fb0d8d06e600783410df61d646448914801f1aa438886fb0ef60d041558a110ca2179421c81ff0936003c28081b90eb20b2c01186870d3e1adc37780fd196906e600787110ef60d0431185e50ca2284421c86a90a02009434f86ef04da137436e81ff09e61bec15587250372081c1058a9b1555003e0ff849b0ef60d043288a110872179435486fb0576088c2e18025001e081c181800b067e1564286400f8446170c3bd8a110bc20d0432885e50e22003a111c77b1422177c2f083410ca213cc0ff849b0df60aac4838d5b0b0507fe3bd86a90dd61ef431188e303fe1b9c361807b123a33ec1a0865114221c4437d82ab04162fbc16584a301761b1c392822306491bae67d877b0c4628442f085e50682194438885c31abe239c105800f97de05045e6826d036e003c3754bef804a1dec50885e10682194421c85e50d521c4415586870d3e2ddc36486dd0dde1c940eb826d01562fba6afc5c3004a1dec50885e10682194421c85e50d521c4437d82ab00f607fc34f86c30dce1b7413686c7058e0c0c0eb800517df06dc5f746c78ef601ec1a0865114221c4415584a301761c9408f816f0d8d170e3bd83410ca2284421c85e50d521c4437d82ab05761d64165830500460524343869f0d921adc3778cb5094602ec39286c7173e088e1c983950446170a363cc3713721b1c1114cfb8ef60d043118651142210e42f286a90e221bec15584d7068e140467d88e70f4a1f4c343869f0d361adc377820b1aba1d641658305196935763bd83410ca2140450884390d521c441558d5d1abd358622a8c3684db0d041558325179a09b422a4d5f96ee1c924a0c7eb0f7a25026aec4dd0f7606dc5e64b7784962ddc0dc4d5987f612225e8c2eb17a21dca363c071023d1aa641286fb06820aac35480b71ab11aa63bd86c70d5220326adc0b70596355e0e585968d8f1dec4f688250df60d0415586c709463562363cd570556) (q (ReplayFast.packedGroup 6 0x2d0c26487d2806700cc3ed85ab0fbe130426587d319a21f3a019c7cb043200d401982590b6e16e42d587cf0f8e1f7c02282b506020b84383878b0bda318431b430187060e345d487cc856b1f2c17282ed19721f2212cc4870b6e1f3a126c313061e079c1b5895c84331fac2d587df049a1f4c3f582190f9216e43e384c919b21f12126c7eb0b561f7c3f585b704b108663f882190f9a09343f386710fb61fac2d587df0982132c3e9825996861f3a126c5b10fd5086610c87db0fd60bfc2d587df0f962d8c38286fb0b621f9c2f6866b0b2e1fbc0e58b1a84331fac17f85ab0fbe0ea42ac86750f962d8c15487050e0e1bec3c5880109821f5c3e985191479074e0fd81e5143d04fe02684f71482194426f84e1049a10dc09f805c811f0acc15a406d846a08b40958121084a019a035c0851a1d013e2f7866d12c221fc0358051009e196a035c66d161a241a028c05111a501a62d7886480a316b4487404f92de19b42f78483168a241c0278af510c9013e0e989e30cda29fc47183e711e2123c1ae88ad05560cd435786f90ffa0b12026c825009e0144034806b00da013404789510b562072047c06d00d601a4028804d009e0c242f6882d0432201412c87f7011e261c3fd4219905a0cfc1ca880d0432180c4d88ab903522bc44048395101a0cfc26880050fe5086633882590fee0a8c18081f10ffe08645878a310c82183c01e863110060ac46024395867e09643fb8301098a132440487f3072a201466c87fb105a023e18081f10ffe023c1c68c2d0e410e56151868906870a1413c433f902a130440684cb16862022194c3f90ed9024629086d8811f1ffc10c8091011e0e341d9430385460c0a187c1e705a10c064168301100601a4035804f00da013402885630ffe08641c8830f100a314c390871d0e0e25b44fb85a3128d0c3e034806b009e01b402680510ac60c3c404833f101a16c441082590fee0a8c264832886030c041c187ff043209643fb806d00d601a4028804d009e0d0c40684c1098a132440a88090fe6158c41685b11042121c38084b7157a201462987210e3a16ac383896d1032199466c85a310461fea1a1c06d00d601a4028804d009e158c19f85b710110cfe036806b00d20144026804f168616ac4a843298fe60c0e18c871a8603086412c87f7012201b4035806900a2023c026804f06020ca42b1882d0b6220841a187210f160ecc4028303101a1994333860f0a761a245a9833f10290c0e047809104320d0c39083b3100a1304264881506061fca1a1c32904b21fdc2d888210ffe086404786fd0b5620645a1880d0982132440a87f315f6336418188290ff620141a58097094a2c4a19fc97910210ca6404830f80da01ac0348051009a013c2db8562860709643fb8ba906050c063ff82590fee01b4035806900a20134027882d071a201418783011012132c26888150fe62ea466f8562861f1ffc416838d100a09643fb806d00d601a4028804d009e203426084c9102a1fcc5d483098ac60c0e2d888208603013c028806900d601b402682590fee2d0c4a887ff105a0e344028301102a133c3f983190ac616a41f488208603013c028806900d601b402682590fee2d0c4a887ff105a0e3440289991286158c2d48821175234e43f48d0c84db04940334237934203545b9421984da08642c587fa8433086411b42c389e611344ff881e855b035c50b81e31341086610c826d900a0bcc3ff421985ca09643fb826d1012134426287f3101a1ffc17687fb04322c445e18521078909b612c87f70ffe0bb417c87fb015e1fca12cc06900d6013c036804d00a2158c2dc882484830fac2564219898a134410c4237902a1304267880d171a1fca0e2ca7d046e11042fa85951962071421e8ba7143e314211bcb89046d08f61298a1c8433203406b87f28417213464f891c836f01fc25740a5834615ac0c08b9480df08cc1ce832a80530c4c4dd40118022140427f869e80231944326834f0bce1a7a007c0671572265a002c9b10c062fca001c001123a000c37d834105562a6c16380a510d225ec3b48025001e1aa43bd8a110dfe1942001c001123a0aec1038011000601bc5f882ac800700441038001014a009435487110ef60d04155890112d62844328824b08721a1c5bb86c90e4a00a40018005036e2fb2037c001123a0aec5cf806e83ff12bc0a0c52512b901be0008341014a072c00789190df60aac16380b70ce20a8c037884d03560c645d4814b042e340403c406f85560294000800f12321bec1a082c70396247403780b705461d8c42680c111ce24e4055cd19121501be26888d68023000448e86fb0ef60d0415d8651173e0cfa000c06f00221dec1a080010ca21bec15d8309000e09b4181406f8ef60d0400086510df6081c0378929067d01be3bd800114220d043288439014a092c01286a90e220aac3438b770d921c94014839507121f341208003000a0d0a014c77b068219440528711186e26e40db802880231dec0008a110682194421c80a50496009400786a90e220aac4608389186e26e40db81410d3e1d7c0088725005313740014011849617aa000c00f000207fc05280250d521c443bd8341142219441258439002200a461b81b708e61dec50883410ca210e4052824b004a1aa434d87eb05562ddc6ae80030e4900a605280250ef6) (ReplayFast.packedGroup 6 0x1bf4388868f0d2e0b1c1918ba1075e090c1d6820d028609940b280a113251c362ae870c8e671bc4149470d91e2228c19b82ff0982132c46c88c90e661c3437c4733855623c416380b712721c6e47585ab11d91c364b6800911e9092e125805c8dff160418746eb89761bf4383809709421102370c8f112ce216c022831711da32e42d588ea8d9b23c426284c91192007441f41098632031c08446c786262c0a354c4ad095e0fd4067806689cb13fc27246a7895e12b406a83fb19b5114e2298c0289cb1d043bf84e4871707dc1c582da8d470bcc1c6855f0ab61c622afc7910d1e157a207c2a9081d1a7e1fc84870d3a10740f280468d3b2ae40e8469b966a2c6234ccb5d14b234a453e4691863228fa343c2a318d91a0e33882a3149a2c3a340c1e503f519f6554801e8cf7222c60e8679871a04ba32dcd2f0d560b6216ec09f05b90a160ae85768507004c23f854f157909fe00d803a8407341c1968331045a09fa100c20104060a0c14289da8cab0da435b439b8a7a25b436a866704ea26b4270816f0735047e08f86c50601192e095832c8333066416886ce84fb26c44d441c784fa071a128c97d0451043e065803b021d084606a82108453248c6aa85f514fa16541fd83f312de2e443f08a5904a2287a09bc52b143e14645ae8137045119062958a1f0a3208ac6a5463389061072108c319042118a61028c990c3e175a0bcc045062e02bc0bc8b108c1b011418b81798c5205e2300cb9508fe12146a380128bd725bc3d745e18c0a1982235c18708d5074e0e8832912fe074a2eec0d7143e195c2d445c383e615f22d4c317170d166632a8bf51295162e06b831703ce0b522abc3fb0aad15f640089f30af9160e01d810a8af7250c18983fb0e8915ae57e859a8ac716e442b45578c021672014c1d90051116e5838c9685d328ac43282e9112d0d2622d85d683270d240c9454785ce05143838440811f0b64083404d9572020c03340338066023a008c04d002114e602689408a5f01345bb405d809a0172286c04d148912ee019804d0dc112de019804d15a1122e02680331a550e6e019804d073504be019804d025d11ce026803316b1118e019804d15b90f96019804d07c9007e019804d003d053e019804d029d04ee019804d02751106019804d0ef90bf6019804d05f900be026802e886f01340198546848f01341234249809a00cc1244429806601345424145809a00cc0a240e5806601340724403809a100a20cc0330f75104e0198af287d300cc33e43e780661f921cac04d0fb9065e019819686d700cc0268a7286d300cc341430f80661a02184c0330cf10c06019804d127d0b86019804d0d4d0b6602680330d450b46019804d0d3901de019804d00ed095e02686868377013434f4059809a01620bfc04d0d3505ee0268698820f013433d41018bb61774536817b17fa0602069c357168d02ce5f488ac81171f0c489406f923a22b44878907112e15e4529401d803a01bc10481ab015e0c543ce8b05045e0fb42cc836880df00740d580af062a12043ce83f70f3a2c142098405045d007600e808b0411007618a82d1003a0194057831500de07b41fb84bb067d02660cf80eb021901be0f080af0f39007600e8315020201bc0cf855713be041c169406f8202007418a806f021a034c168806704ae09440ee83c9045e061c09981bb0aad01be08082e1003a02645c6852f015e0c54075855713be118c081841305b205fc033806f02c22c141f680b282ff0c5416c801d00c2095c128817f079206ee1988b9282030b8400e8b8d062a040425e80eb05a60b445c780d30206094412f81e904ae05fc20c83c906620dec0dd42e1815e0c5420282e1034a019c169830105a10b8618a830880df20bc0f6401d862a01bc045820901320c3c1f3801d045e0dac00982e105360f24143875306d30da4033436b971a154c2148b8e803b0264037808b04120c3c1f38b8d062a0074582840108260e541b543e781d6155425e439588fa1194306436b8916004c612829b0c660f4a187c0af062a0c3a045c08b05c10c3e20283098f3a2c14117c0c9020b00ec086408b815e32fc3ce406f81320c540d2819f05c20414202806f020e03240458483083a112c612408b8412019c0ee82d080df0c545d6819f00de06940578315080e004c14d82d3096e32fc3b083c701162a5c275410580de067c18a8105053608bc241841b0826041c2258641078e0b4a117c1a5171a0c54104853900ce0b4c083841918560dec5e44101897a0404169406f833e08bc03781059a6e004c23e8104845f0d5c202840700260e7464b832b045e037a082c4bd020a106a170cb8d12590266057831506da0c2404c81a505a20b843ce4099862a273c187836d062a0b4405780d305c2116c1f3809912ae19540ee894f01910c261b68b8d06120dac18a89cf020e04041ca89df12990e561b58315139e04041b682d1033e02bc2ab84bd080a03240f0879c86d70dac18a80af01321954187436b971a0db418a865f139e034c2988445089210fc603840708250cfe06482d2861f0db457f885e861319b457f873280df0d5c037430183ba0322170c97f187d09660d5825915e10ad61048cb684b3121c55e8d530433153c2a88012806b06ac57840338fc61fac3f880330b621f9a019c0330f8a16ac3ef85b70f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc44b892b012913e638a871109f2045c322427d8c06272413e46038d3e1a7430181fa876321dc43f84c109960ec23afc6df17520ba23a9c48f138e0d1a177c92f112e0bbc432474586320f4c0ad810c8e37069c28a856e8e1310b4274453797b2241a036c9f100d914d60308cc689af135c29a453189ae14da277c4d70a61006626b80188267135c099443189ae10c209ac4d70269047e277811e89d313a408f44eb89d6047a06fc0df023d049e093811e8a2f145c08f451b8a36047a28fc51f023d139e273811e8247048c08f41298252047a096c12d023d146628c811e8a3b147408f45558aaa047a2a6c54d023d152e2a5811e8a93152408f45158a2a047a289c513023d1446288811e8a1f143c08f442d885a047a2a9c553023d10be217811e884f109c08f44458c46248a161c4450585151e1c6854681d30c5c07445c383f222b2297c2ef0b85052e338814a87cb098465742ff99da238a123c2470cf106e617f81b880d72d1c035436f8cde0dba013c02707c90b9e0328cd2812f0b9c04b4025804a14ba12dc05b04b50f1618983c4852b0e7414a46f58a56265a375c5f919411b8656d89148d9b232c47e46c599d623f2361cc9311591aee61c88d28d6728a447146a9987622b234dcb9f12391a0e5e088ac8c7f2e0c47e462d8ede241a315c7ed10c90a461f682908acb22cc2afc4cb117113c6278811e876321cc4d48870869b00ec2b2431b866e2f3a000c77300021e220fcc8a90b56229a0afc1d917b902a61d4862311fa246c471891d0a06243c05488ad183e284c1c4833b0dca117430c855d0a821dfc3bc878305b21c1c387868f0de202cc60183b116620c8a054c8e311fa243c3fc891b0752188c0af811f123a02a440088968153247429e848f0642140c3de83a90f161e243bd87150ca201f409f84e1066a0d342828579022a0cb408386cb192e1b0c054811d02c60e920afc8fd1236238c281891d03f23084328877912da0c6c0af8c0f19910c6e29d8d3715d232ec333823301be318a0fccb3503f22ba406f80c91a9d07e659a815f0d3606044b4862a82bf18b40fc8b190abe0c6c4b4815f065907e64f887d9046a333c09481f906610c6e58c855f12d2057c18d462d8d362cd44b4855f09e2109c6258b070635157e094855f01bd0c6e4c18c9712ea0c6c009462b92b604b460a831a8bd716ac62a430b883e138a09dc13b16210bc6185889705e223022e3c293061e1bd2036c5d700da17522b2c0c70169157e3a98b3a8637061c0c284f118ce02d209dc937089204ec50b8a9d160e2d420d8c8bd117e16c4460412b8bfe26a44be8afb095e12c4295852d07e604dc01d80b5025606c4674831a876b0ac438483b488df1acc073446588de11942b74083889a020a1c0c5d5127610943b6806682bf057c1c0455b94ce019a08cc2ab02321b2c65543b7876e12ba209c17b16290eae332855f103d0b762ea8a390c6d028e05182dc864f0e2420983ab0d8a05ec11d83268a4f0e242af855b001110ae19d8abf0cce157c509413b81ae24ca08fc8ed023e04ec46c411f823e1aea0f6c35705ae0b4c18981ec82d70db43d941378a5a04da09dc11f11d223c426585ab0276232209ec5f50c82078462883fb131904ee5a188ea823f04f4446811f10ea05ac47884c511921324370883e823f04ec45b88ef023e228c2158afb11e510ae09d88b711e20bcc0b587a911ea1bac47643c1845a08364ce85d682d705ac10688c882d72364476816b11de23c42d5896711d6216c0e8832913621a0455c424184821aa20dbc241036d0ede5ad80ca836b18e42b2863a825f0d2c09782a9036904ee09d813d11dd04ee09d83b70c5618b433883c10aee33d42ba805b1566345c1e743c1876e23c40d4871a876f23c410688c91a721d7a13dc67114de17aa136c2a31349083647885b711d904ee478813b027a23bc106826d0d061d7a136c26d11d5083609e88ef041a121c464813b11e2172c42d8ba90ed1083609e88ef0ce2083402d826d11d626c40d4857684db04f4477813b11e209b442d8ba90d121d1441f426d8b8a23c2106c13d11de19c431b406d846608b40368013084610ac136413b91e21b3443a820d07061b3443a855911e223d41db88f3027604f4477847f0efa2234451878500061c143c48d3104e612da09dc3c111e209ec09d43c191e219c409d427b84f618fa1dbc5c7078219bc4b783b70a4e15da2e3c8f1078225bc242848111de171c464477d873a340a1e0c66f146509ee478827b078204ee09d88ee811f178c04743c191e20a8c243885b0b96232213dc3c104f608621e0c3bf078215d2366c13d11de23c436688d912ce216c386883f09a223245e18d390e3726c438d43cb85460c4c1e5476989a220fa3b0c5e702f51d7e49e885a809b1484032804d16d212b23a2c4d111911d064c081b6859f0b3c257470d8356024410489648c1b1834588420d85da22320b8c2a3160105ae2d888f0823f047c09ec8f1027716c4476411f91e223d419083a917be0594505833705fe00244c780a102760eba050c33705561c8438f86fd0e220b1c1918ba104de05c4050813d023d04ee47888f506420ea45ef8165131e282c19b82ff02d61c3409d871f075a09ac25b413b866e0aac37d8711058e0c8c5d080fb04de04ea0b2c33705560bfc3c587890f22) (q (ReplayFast.packedGroup 6 0x98612f82e91256084409c808505ca0a8c0f7829084bf0844172892b05d202141118139054607bc028421f8356024413d806683df01140f7825f043d084605c86df0f8621fa09cc0850272249a0bac5790c222a020b0c1291a0e0584063842f023d04e605c82ed1652021609c86b30172021417686df05d224ac4b882110d76132c13d88768273021417486df02ea24ac172849b12e2069426286bb0227011452183930226004c13f815b088502162f680b910fe0bac424892b010a06944b840858bea0214339891b10fe05d42ef892b05ca04e43c4877b0006193c45683350f8d04e62fa80850ce623f448d89150d3602e443f82a902ea0ba449582e514c2098414b80130272096c1e682cb072231a445642cb91fa199c29d853d12e2048c27541398bbe0e0c3be86670cca263c456853d0c2a0b44180834114222e0467089710d921ba43bf845502721bf454582ca84c323f41e983d100b609841c1877d0cce0dfc29d853d02a213aa042c5f51236245434d80b910fe0bac42481750bbe0ba449582e503560214009829708a21e2422f83c907060e6222fc2e51256177c43f85f5123602e41758849035605d4042801305d20a5c2288789122a1a6c22f88ad07220e6222fcc69125511463bd80030c9e22b419a839d07910e665678664810b25c449582e5017221fc175884903560ba40ba808504320e4c2b48098872703ac521421b808a10720cbc29d04c231b20bac5ed01720ba449582e50d3605d410d887f05d621240cb88d316861acc2fa85590bbe246c339880f0ef225b44b881a50726199c3b98383115a0d6c1e643938a7614f421681af02ba13a20cbc0b9043621fc17585ed122a05d42ac869b0bbe24ac17289710bea246c33981970a7614f421684f102a613a20cbc475027211441d483930c2a0e6432687790f0225b43a78a61032e15821ccc4f309ee10b43e7811f172629da1c9cc2f1406198c21684f30f12000c3e788ac843705d414889710dbe1a440bac0b902ea1b7c1768877043625c413dc06117e5086e172892b05d202e40ba82ed10ee1b7c0d586b312e206e426286ba8373011423d81af13be295a0bac5ed122a177c0ba828b125623f4368891b017221fc175884903561a6c228854f121e18440dc839707320b8439885b309a906e633289c50f1a13cc3b2856f08e2189a0bac5ed122a24ac05c887f05d62124174808904f204365fd890e8173226c10d86bb112e132c44b817511320ba405c810d112a24ac151886b0dbe0b9444781b90ce22c04136838316c2221400187890cca183c2f68b0e82eb0ba4086889512560a8c10d86bb112e21ac36f82e50ebe223c0dc81ab04f62c02086c89704361aec5dd889b021a05d461e8664860b019c09484ea82eb05d444c88970dbe24ac0d5821b0d7602e443582e905ca1e2400184c5110a222c2358237194a1df429a8469088d05d649586d10171043605c892b021a1b443e9410d84361aec44b8bbb11320e0c311810d02e9075e3e481b3885a152c2744175912e1b7c49581ab0172086c35d886b05d20b94262888b046e1a6c0328ca516c22214001878917c1043644b86df125606ac44c838304361aec31180b90b0a21ac18282e9040e0b9429d8175098a222c34d8237047201940f28ca5066a2d84130825313aa22146a1839312a6117c279850f095627b42a1810d0efe1de403b82d100761bf438786dd0dde1adc0d981d70d1a2ab4165445f8ade0a9c22f84650bb111ae1ac835b16e502e6611821b0d76225c36f82e5017224ac17482a316022eea1b8c42709d109ee338896f06e20d744cd8be3090a2e4c5bc8d1104f50dbe26286b28173308c10d86bb112e1b7c49582e9017218144b78485177502e6174892b0546225c43586df05ca2264235888f037206ac33880b907061df434d888506de000c3c48bff0ccd1f4e235888e8ebf132c44b436f866a13cc1b7805b1132332431c446b912e086c148c4cb0d75086e44b846b0dbe086c447875f04462d0c148475f8b0a308a13fc9e904fd1a46174892b04220a42235c92b05d2225c36f82e504360c0c02282a3043e070c235434386060a8c1a1446b911e011444b84c1111634ec087429189821aca10dc897043611ec174804512562744172829101d61a44009429185d224ac44b846b043611ec02289d105222e1210dc6df08d60ba4022892b13a20b9410d875f052307f4449803b17a61014148475f843201140d5811319c605741028c2316da27a210dc893008a06ac089821d053a2f4c6a4841b0436107403381db07b2031a348c297043911ae36f82e912561d7c5c5870108d60c0a302c66d05462bd4302899b12de1a423e7c129023d042602283ed02121ce22dac5b50b6221923e6c50f03a11f2e03280610a611f26288851500cd09b6338826c8f8f1df41e644c7898e21223e2c209090a2af23e1c2eb10911efe15481cb035612b42588ab9016e32b416483830df21c0c4ac47bb898623f23d7c9a9054635642ca47a9926e0fcc49b8b110892135c5d8815303c20d323d3c2d305ae079c18f44ef8b2e16543a887bf0892195c3d384ee8f330fb420b8109834a04223c2c3f30b291da619a834b0cbe246a34fc51f0a3a019a34ec38f131e0c02322c5550aa6004a18dc89707220c84460831b0eed060e0c181348c0713a45e2811e812b) (ReplayFast.packedGroup 6 0x41629d877681ab014428c84ad07d612bc03586f5010200e42758115026202c429981230456088c4ea87a316960cd430785c31442289205ac5ab11f101ae01c80510dea2d741b286770bde037c1168b3900d6060204fc53d118222b41c4887f066e1ddc44b80b50d721e2c3c4879118821c1c27c868f013e04140c7846e80a3339c0288906816b230404a8897194e1be2026c427023e006e00d812d030100e629180b50072013433584870aee069c4cd867e809b00e405a8523095e12b41f580cb01aa1bd4033804d129608ac2ed85d71a2610c42a484eb17ae04c2026c365132e16645af4039807202d42918081095e12b406a885f1296013450d837704a604d401085db1a2610c415385490ade31dc275413587fe176a099c549154213a2026c52310be2d741db8235009902d629180b5026619ac243817d0aee05542574133816a148c50440b58072148c05a8ac5095a16fc52c85f500420fec0ad806704a6176c6898430816b02042918ac50a92036c2754081810200342958b110102003437a87710102003437a8081007200342fd852b050a0dd41b181ad15890206108813301ae0b5c57c82bf0a46146450f852d0a5619dc0ee84b101020fac01d80b5030604d425e817715dd0afe5888211857e3504291821104bf17ac31642238cba088c32f4133857e287c2fe8af91a8214ac29685190a4619dc16080d7010224dc1ff8cb113d502065b8822d05ce01ac04081330862097a160c2bf0a461dc215fcc5710bd0a1600683630c120fec2b584b284c31d04033421184c2148c58882610a4608440db828506e60dd4007428590be036416b82d303b20c7a108c2610a46084409e8ac501b2217c4a58363001a06b657e84ad0e820ffc2ea862117ae06b42324261842219dc57c421195f2225c460803911fa247410880d7162213cc28c8a1f0cae1774400853d10ca1e2c3c487070e2a098460188ac84c308b4173899d022a0c2c5aa4211981e247401c88fd0bde188c09e889711821ef41088849032a098428c8a1f100214f411c878b0f121e44383868f0766243c14280b300de15f42bf8a490a5e125c0fa85c6850b17bc3208af90cae287c62f89f90ece2f9a130c8971366314432f80b3115a0cd43a1871f0e3a1c444b6832510020454213811e827b350452c813d0e82003212fc18116a9088e4cd867684230bc454e814a835f0dcc2d4419f85e62ef20bac5651181052e1778931118104e60d58090820b028c06240df80ce287c257815b0cbd02e644b88ad016619a2052c067050a0b4a04cc5110f92082415085f3014a0f4a042cb6700fd01b627d8b6e806f01b44a4401b825205843ec80de802b04e4174892b006e1924042821105ca243c00a801b0446018e2d688d280372ea433881ab05462c3c0828b9d029606040158219013212f43a2801b0815005632482e512560ba41088085006e04e434d82a310fe02e4031801482c310bc2ea40158546005431d4063809e23f448d860f03021874089819f01d622b43be83c9066a018c0c4812d09ee14f467c406391fa246c29d855509ee33e200ac04f12360a8c43f8a3902c2018c23c8175115a0054089417585461df43ea81810c5e0d120b0ca39091218bc2ea413985d224ac01b808504220d0c1818c990bad044e0018b2e80832d946688067034a044a01bc649123a19240ba891b04220ba41308045010a24ac17280370a76010427981af13521acc28184fb11fa05840d58a3515a613aa020c649124e00dc0ba82610c92021410880b905d224ac4d486b313522d942c2891b122a0114206887f0f7a0b944878611186622b40208665070604e447e86730a7a07040d2873900ce11842138c0683830f341ad825e827326a45b280450356352409c806680830aa43c587890eba1dec2f2807b06aa1944083817f05821ca4393804107aa190c1f381f50b4d00de324817512362454130840d017221fc15487bd0422249c48785851686184435986630f161e243ae877b0006179403d8355020e095c0bf86e70e521cec393837f11fa140c67c82c1057e0104321849107ce07d40e085a7044a01d401b40418e6e1b2c02084a886ff03c42ac84d482eb05d40d7c649124d05d6495817512de0ba4108826105ca2d9403381a514b205740d7417582ea24ac1bf821105d2098404282e500c61bd412f83c70cbd012e64c804a84bf01144058a4282eb24ac34d864905d20844042826104be23f448a80b910fe0aa4295851d08921acc247853d121e05d42ca890686ff0dfc29586b30a3a123c22480630726192449582e904220214130825f11fa1a6c29e859500dd0e4e495835d14d50dfe53c892a84bf19bc12f8be314ca12044b7436f845a2edc3be84e718350c3e5ab811e85db10b43be42eb91fa0b2e25f88d2841f1064107830e84c31924469826112290a5e652823685230a741ac8a5a82c306ac0eb877d02c20d64652416183561f2413d842716c20584033427b8502004c2a684e883af10b429a81d6811f09ec2b085a50e961d2430a86130ef625b42f2864d14c2023a13dca630a0e2802082c785135e032c08242618b66243a12fc66f18da198414e8a1c843f1754667842700cd06e60d58197946a06bc13f81398372044a042c21101720ba449582e5010a04e415181ef04be1aec176826110ee19c40cb821f06dd))) (q (ReplayFast.packedGroup 6 0x1b0c5a489b3041a1bac2ca8417046a0fb40a9834c8193001c00c80390256032467988fd123a238c48388970a7a123c4f18a52835b311c1798c4e825733cc46088fd123a238c483889710fe14f424789e3149d032600380190072074c46088fd123a238c44b88ad0a7a13d4247880106c61e2438a84bf09c21eec4698115109226246838c9713220e940c2800d897a10146a24007801a04642f78019007203240e2812b10fe0054460891d112e22b419b8007135e32cc53e8595197e072c0f283ed19d21d6409386f9042225b40f5412b807200646278039023217bc00680c9038a0064095800b14fa26bc0f28cb30b2a0fb465f8ce9024e084429d87a3145e188c3c38165076104ae00c80390d8500360e989070072238c48e88c1181e225c006887f002a0aa409580c9115a0cdc333831b0f161e243c886fd0e221a3c4f189fb156e090c5138aeb0d09032608c85ef044604642f7801b019206b459f8990835b2d74197822d03ba197a095c1d3112e003443f82a9002a303c483803911c6247400c88fd11821ef408c86230a7614fc2a0812b121e15e406488ad08a60cdc11587130e421e2c19183ad141609bc11d848b0e6503262f7801b16ba31fc108400d83a6225c607891d023217bc0d688ad01920b940a5800d0a3a109c32f83350256199c1878788825714ec095400d8bde0034628851f176503260e9891d023206b44568907121e15e40598897181e00e4471801911fa23043de86230ff212fc46980c90cce294c3c587910e0e1a3c6478a8f142a0e2c0fa80e110ca0fa418b80450de604440c581048193074c00c88fd0072238c3fc891d023206b44568907121e15e40598897181e23043de85ef0a76157429f8541025608ac0068c510e421e2c28f83b31416019c145860f1732058406481af06920b5a115c7070d96100c64742238a3a0132108c12b09d6077628f806683a70064678803905fd06b62f7801b06c626cc198851f0a3a310a09bc8db116a2004445412b8a3a0dc208cc0190cee2c3449140b197f222a443d82490cca09ac63e403f8df633043924019803219ac01f8c0f0bde02c432c812b0a2502c644b860710fe0aa400a803911c62304483890f0af22bec45683370162123c3658647070a0ed44c281190e2625cc0fb8ba306461d6408d80e708aa257c35f403f803200e430380b1025600fc46288e71226220c485848f15f622c420a813710d104ae30385ef0cd62bec4b18659035a286c0958a1c807f00640588607002a17bc3358039007e22d445d8887117a21bc24785790552131439288b30e0a121c57d87a312b221546998299143a086457b403f803202c430380150bde19ac311803915f61e8c4ea81d3037e224444588930af200fa0e9c71d05fe13140be81f918fa0a2c58b8cdd119d06fe4b68703034e24845ea41ad8cd6270411e8a32834f25b43818d2f02a309cc12441378072239c00c866b098a235c2648487109a1c04022840501d21074200848d14361782095c25d1a26176c1ed8430816319ac28989c080a304b42a684ea8033006448a891d1182248c6078897121e1844028887f002a0aa417d88650bea199453e81510f16072c19a8a7a8033006402880b1037d035648985b910d102c602880190162248c2fa8039135e054453e8b0d0b2a286c32b8afd07da336c0ab809b15b616c468f409b808a160a028c923038a006649180b10bea03540958bd715be04dc028801914b22dc450e401996ba0d9c1fb809b003227f20c1cacd10c5054632f8d290b2d04de2fa8a2d0d31037e24083f701bd04ae2fa8b39143a16546658a58820b0ecc12283ae81bf109c22740b1816216fc01c8cb28163339401c88c1123a16fc48a890f0c2217d406a887f01be02c43c58c0f0cc9037e29485f5143a195c1e040b18dfa17d452c876916ba037c058863481bf26340e589fb112d03561b189b307822872058cba707e217541408c07161200ec10c846d0979027e09384ea81032b8c468406b846a192a028c5f503ae144c028827b084e2d72028c5130cbd00e602880390bea26a201cc06b123a00e447e808110fe230402885f5013e22b41558337071202c43aa87890e220c8c11085db1a261e142ca83fb08610256382860f0e222ad2035c08100720144035886f118a035444e8007012a074c45940d5807201ac028860b0cee17fc04a89a91165025603580390abd01ae028806b0bfe26a404f809500d600e405887ab00a217fc01c80d50df21a0c6ab869681ab00e4366853d15ad02c6040809f0a32014403585ff0cbe286c05885550c8a06042eb822701bd02c627584e902a2209a04fc05100d617fc4d480810072014403585ff0ee21a9c3c28137019604aa04ac05100d617fc0408039076101ae01c80510cee10ea028cd1d00d600e4040849b01aa23f40288015013d0146028808101aa21fc460806b115a0cdc1c48519095e02dc058853b0cce1e2c37e80948163146425683eb095e1bd42758115026202c42998123151a08ac27640d5831e020401c806b01aa05f4495849b19de04143c587890f221bf4388868f099e07e41558389066e1a5c5d08c7d058e0c8c1328aad19521ac2082c03900d603543bb853d19dd035606a8519095e01ac082878b0dfa060c0c7c8bb0b5622f20c1c081125602dc035817d140a07e20becb3710f1) (q (ReplayFast.packedGroup 6 0xc04530816f02d20e6a0a8c66708263174180414982ca006c3be855302a104f62f48760817b0d041558507017a1cb2097c12f12062494003812f121204f445d890b120621e43d881490f1222441c689950cf105b60a780fb16f50526003812f027a22ec311887912121ec43bd86fb13ca251421c88910a6e2c6c0a4824a827b04f40978903006a1e740508cdc818719c4061413d800e04bc484813d173621e445d88f7121605b400388bb11ee24243c4889117ee30320b6c00712121dec4f286a3112104f60978903006a1e7466e862d021f0a8c0874019855215e40bf81bb08321bbc0e78018825f248c003812f027a16ac48888f910f6244c45e834b02da1e244498c09157e1c620b6c00712220d2c3bd89e50d46224a0b5c007113105a624a84f70842138a0b2c01b1a16056e28b85f10099055e00d832d192e1df43228151885a13c209ec035025e1e7467382a30bd6043e18c83031a76011413c81fd021d04be49185ab025e04f44898157117a1c7c43d834b0f12330c382862311263024154815082af21ec45e877b128a1bec2c78b1b112504be3ce80350142339a077ca6d0a4a06a41ad804f1681030e287854915ca2bdc04e40a18ce2031c5b58d38809719c40c086370c7211fc025405792da0e3438c8665131e05cc1b54053800e230c3e088af177e0aac19b8165141600244c780a118fa330c1d7826b09161bc4149805300ae090c34a8326816b0e34097408d8bae093c31c8277054901563258012809f19c46268218805706a4015404b8536004a006c48f001900d64918007009e00d402580a91181012e01a804f11fa238c165804f006a1fe4483890f0b5e2194151834302ae011418c804b0bad013e6768035141e00d426080b4806b005401a403f800e246c02a8592806b00d4483890f0af2238c43f804f007e316c046403f91c6243c31a857910fe19c462d85af10ca2ea43438383066a00fc382805b016e291c0ad82c704fe1be4357848f0a9231e4278405b8dae0384560404f806a241c487857911c621fc0b485af10ca023469c805b0bbe127c2c8804e811b001c43f891b1182308404682c70e5a1be424e86ae811b1294250808c80b7001c01a890f120e16bc43284870af2238c43f891b0ce234e4151816b0bbe2124060816d0396030c247849d0a9215b42ba805b0f92068c12a817d068222b419583bb0efa0e7410b8b7f01de08120bec2c71346194a061c5af10ca15e4061416d85921d6c2c9416b82ae34e20b4c03518b621fa0abc2a3063207ba061c00711c621fc48d86af0ef21be40618c210c9e163c16240c38ce234e42ef806d133e15242798af6812f0d4c28580c30e5900d66768097006a2b2a094c4f309d6006e0948a6d003500d600380971212242c48187b102fa121c3ce84c910860114380841d080a12342008035089622ec0ab8705112211040acc4a1003d055e00388bb12121dec0018b4d114e0a64062414d8a92121c57b856f09d619c40a64097812e339a095c0070a11025e0be8487025604f43ce85ab0b8a011438089130f6a055c20e840511261bf41f0848d006a22f458d80970b1e162425082bc82af121c43080450e0210742028893091a12ec01a88bc827b001c68a412b8b56322a08ac0071889031e2438af70aee159c10c404f8d5e1d5c37c84a70b2500ae1ad8114800f001c345802a80731df400981a3079900ae01c802b000e25f409e89228057031c01c802b000e013c1b68a590bea29f40f081e90ff20c545c7833f087e1124614402b818e00ac003804f0745031e003803902d6031a01dc7f9003a295201cc03b000e013c01c403b818e00ec015879c8077001c336802b12c6270419e896e805700ec003866d14fe00ac01d8007009e295400382a30cda269c4b787b2822b1df41e7403b800e0944003803b0056045405787f8822b031c471802b05d500ee0158039825617d4063803b022a2e5c01c84ef154d04ae063803b0213241c43285af121d00ee063812b11c623f400389230bea12fc4698595135e130c1f688490076042208cc315192100e62fa800700721a7c28e8136818f04540b4802b0c7e04642fa8007018e055c5b28045135e16543cc83ed0075055e015811514a9031e09580c6826f0dbc2168534825709440034119823200ac47d80070452325208cc5bd005623dc08a8c84818b191406241158452001a064c48f09ea1c5a063c02b0ff1031638484eb025a004a04ec4e909d60f7421a4039800e0d7432f885f0f9e10b42e8877d1a1100ae3458006803307d4693400d8afe1bfc3924007800e006401c800d002a00ac3de88c111fa2474471889710fe14f427a8801091e0aa42618c41149e1e242be81bd0e2a137c24c83d7014e05b41b486bf01cd00ae00c8039145e006401c8c4f001a00540648007023217bc00c80390ff2295464d8c47076232fc53e859503960fb401584c111f216e442e89af19d2031c04d815702b22962015c2a9071a1e9446d813711be15f43c587890f2215fc60e81f50dfa1a3c4d789b50326027432a80c4801b032400381190bde006401c89bf0256230447e891d11c6225c29e84f51002123c3c4871509c2137c3dd8115083e21242ed89cd038e060430e81c5197a0d8c4c48a71005612fc00688d2825704ac0648321038904ae06481190bde006401c87f914aa) (ReplayFast.packedGroup 6 0x8b4307820d06660cd41c1881f19d208aa053c053000200d402ac5ed03ae1df402a818100a2144409b87c880a70104000803500a6244c4738193123a220c45880030e0a131446b8487014e082c46285b910d21524022871b1136352403389f703ca0a7c0f88ccc814f239c48e84c5014e235a029c04100021564029887f121e238c45680e7006a17b443f80a70ce20784001878913ae19943078b0f0bae17543a88ba70b35039e0f080030f121c7c1a082ab0f7a230404b82fd0712282c66183af131e18640cc40538c46010409f805303f6039c01a405383a6014c103822a83f701040fd8873043621ea11fc4f313b9086e000821b044b16e4427421b806a121c2a484c91066086c38d83f719d107ee09f8beb0c4607ec0e780030e3e1e2411288bd198602c2112c059040716e442841fb827e010401a8beb000215242ac862303f6000c382871f0f121e8c1018893117a34c4058420380061e2438f80590fea221c66184b683f7121c45084c9197e20dc38d8ce8814f19c42a48af7014e14544d841df90f6070e2db8870827f010409f41558256071209fc035000217b405380e78bda2a7c14640a78ce2152457b8b1705421f22020c001008200d2026c5b90b6e215a020c50f04fa12bc2a4809d008201340ef8236813b143c2a4809c811300144d78954809b26c40aa8b408083143c2a489550139002e2f6804a800300d400080410016070c43f891d011222b447188fd0f7a07842618c5b009a04fc3c4404d912e0784432890f0f7a29844d681f3012e140c09f870512b220ac1cb82d905a21afc073879b0926029c396833506a20134083853d09ca198c2cf86ca827f140c2c286230ef61c543288335009a123c29e813e809b01340fd829b0c89070e0208aa50002010440940ed8b722162020c00101da0104044c0a9118101060208034809b17b4044833516c226ac02681cb08921672044c01b03f6341c2a986450c521df430f828880830a8c47188fd097e1fe4469831906061d8c02281c3040a022402083f70c6503b60008a2f000203b410188f910ee22e43d681af11b6223c0acc1590a8d080e00080ed0982313c43981c50f4a237c1a5888b071a19e42d183aa81db03b400080350bda080a02ac01b13fa175c2ea821f02c208cc216835b00a9080e1518a550ff209e41a18ac683f7006c278842d040503b607688f910ee06bc4528059111d03b601a80010bda0ec436180ed03a313040e240ed8982237c02c888a817b07cc33c4001817a00d443f8001121e219401a80a199a201d62dd88d2800323f448e8001118201d445681eb01d901d60f080030f1201d2000c91d00022d0c050400191fa22b42f6828d135e1e141fd800119d214ec29e851b013d073e45485b910a5054628d8066817b02f401a8cd10d9a132c3a3862a817b02f40f5803502a234fc01a80bd03d605440e7818d831a06ba0e7c035017a07ac0a881490d0603b6146815107f60fcc2f682dd19d226bc0c08125019e03b20a8c3f903a20ca44d8868103f6019c3198213152d02f605e887702a22a5205ec0bd006a06bc14683f9031b132c0be40bd82a200d405e80a1854617b414680a1135e1e141fd862916c233a4092834d065a010c1de821c82a3334401a41498d9a132c46b88cf01ef016444440bd99a217b41468597135e1e141fd81cb19d2033c34186a50ae502862f687ae806b04bc487891d10fe241c0f087bd112e0aa401a88c1181e19e423985a30b1e30c201ac12f121e006401a89070b5a234c2d780a110c9028e667855a80e7022430e8600803304bc4938035025e241c48e801903d6188c0f08c21118223f443f87bd0936243c2d780a30f161e243c886fd0ef61a3c25a850514c6193c03982570b1e1bcc35b82c5059a09a41578a928147243c2d7887f11fa230403a88ad10ca028c29d853d02b6006c275851b14da019c3b5829f0706318431c40a391821c6444b4075871e07843de82ab0006282c1c480090e0a1c7c22e86b5029e225c051836a80e712d42828a6302f500660978927025e00d4483890f123a23f42d685af11a6219408788490af221fc0f087bd003201cc1908149148230bc551877f0c2e18642d187050f121bf444b82a913de0b7c170830101c6083c37481cf0d420b1411f822480e721fc0f088ad112e016600187050226168c592400183c2000444b40198b5a188c1d481e10f7a163c05e88ad029200643bf87790dfa25b45768058803314f40f084f70f7a02f42f385e90af2188c1d48a63027a054438380590f121e3c3a7807300ea225c15480190d9501ce3de862303c213dc29e807308260c042b080f7081e225a039c073031a104c2b04059827a14f427b85e70bd226b413a841300b20c043a48c5882a31d343c589ad04ea054205ec5e70bd2000c05e8789027a26b4564839516420c02003c0070f95092e00387a88493001c26b4245800e14c2054c0070151090e0038c1e847b001c67c423b800e0df2115c0070f6d08a60038bbe8447001c3ba4211800e1f020f7c0070ce507ae003867483c3001c48d41dd800e230a0e9c0071101071e003884a838b001c47241bd800e245a0ddc007122106be00388fe8327001c48f417d800e23520b9c00706f105be003890882d3001c4334165800e22ba02cc53d12da199c36a85e70bd213dc02c813d0e56)))) (q (q (ReplayFast.packedGroup 6 0x75c00080350b7201544344003800600ac056887118de00040588034815b00ac05680ed0253233c08dc5cb10c103b6056802b0006000401a80ed0c6a02c62f68181016227c44d08b730702033a076c11b01da13142b1411b846e02c60c08cce815b00ac00080ad119e30d401a8089183102b60158005008200040cc809b0c6a026c053c0a7015a13443d08889071a0d2c33e867909e6168c40f40ad8b6e20ea053cad51071026e01a80890136123c26287a11166151c444409b8b6e231a044c089010f14842928ce8805700ac43d82250002015401a402b800200d413e80050056347c02a822b000200d413e805980b213242dc883080b322d43d2867a80ab121c2f6845703020a642ea863b0026119c109841a8057000401a827d000a010401580550f6a06ec46f88bd10c213ec231889280ab00d4000802b045600d40008041000a00ac13e80ed091e16e442a87950a8e2142015c4870e02101c00985ed0531001600280030082000409b839f004600ac31a4053838e13440be402b8aa2068c33880eb157a15c40c4848502a60912011c551034619c404885711a6a33f2002c0010006010401a80e70009002e073800a800b19c402a80050046011c12c800916c20f0c54b402380aa09f4243867108363524203824500260a6c01540098ce22e2c0d58c130431001602a827d0ce209b41518689048a06a467a802a80070104311800503c21ef443f891d121e22b4155800306821c1438f878900122304505838908e618641d6802d0cb61bc4601829280130014456887f00120104000803501ce068c33881e100061c14155890f123a15440118635157a03ac02c8571090a0a8c3a28244804715440d18671121e24740488571112e14945488ce910c900160048041000200d400280231226064c4418b3317d616e42db886911ae09f4473820b09f606840758045141a1cb2011c02303760664011800503760024000803504fa071426481c70aa2068407585b902d201141d0810b148e0622011c053000a01040008beb004621ec43781c3071200d4243827d10e613ec1a38c010f06183c34785ed04e20eb2011c053000a00240b18041000200d42c2802300061c7c3d180f70f6a22f444981450dfa02d2011cbeb0ab200d4311840d04fa04b401180030f121c7c05888bc8047000c3c482ab0fea1aac168873b09a613ec1a3872d0efe1e0401180ac80a7001402080010136029c43640058012021c00080350ce2014c489888301ce235c26284d111ce213409c855101d608dc00284bd1136018420589b719d2350c3df886880a700240008053023621cc0738a5e823721ec01a827d0385014e0048001008200d4029811b02520714073812a825305b4073c1a30ce2039a08dc1a30ce2021c24d827d025206ec2a880910ae2149455c89b1054233a408d833513a612f41ee840b1962350a08dc17d02d2046c26881c68253068c33885510ae213cc2b981cb0281014e0d1867100a61aa4073c4870dd9014e01a827d0135002602080010ab200d402981e10f7a21fc48e890f115a0aac00183410e3e1e2409b81731182039c1c480091a5e282c471814f08e62dec1d6802d016e072c0a1828b0916041c2f689a104c613fc11089ca80b32194548889680a7016402981b482370aac10880f102d61cfc38286fb0e2215fc3ac82c7144e073408d86551559014e02c81df00b207ec02c805309e6000401a809b0ae6072c0a0816c813722a42db889e80b300d402984f300b2064c441820f11610166000803504fa014c020805903a606ec0b281c50556123c00581dd04520cdc09483af075a13240c5828b038e16e40b48701008a101c2028d49002609140ae809b03fa076c6664059800200d413e805309e6010409f887b10da21cc247805910de2ebc600877f0b3e2754365413f806a04fc107c6d30ae502b600187890fea02b4170412d81e2132409640ad8e621af41a082ab0f36134c05687530b02083a09fc0350016029a029c05303be014c09f81fb9226075e2db88d6827f014c09f81b5837606662db817c827f04dc029813f0d5205b660c80f78b6e03da09fcbeb008212bc05b89d50f460b1c39686f912e625b4387877709b613644dc864711521e7c44e8247110904de0008059801600d2029c001006a09f4243804100aa016444181d310da21cc4378beb09f60e245098053162504b6001871f055622d43d2883d071205b202cc0350002015413e804100b2244c0c988b11666239c5f580030ea61c142d08c8f1135016601a800100aa01040538059055609f424381bb03ba08a40e28337091e04a463e83af0516062c2b785ed030206d2094c7210e3a1b2c4b6859f141501660008041006a015405382ab04fa2fac001878900b214ec0048663117a22d42cf875280b30154243856f0316000c38f87a3075e22f402c8886814f00d413e816511521e7c450889d091e151c4424055890e19c4578856d035208644d8829b162d014e29d89dc808301040538137123901060298041000200d409f891311ce01544628883000200d42a481290e0a131426485b911ae213443484870e361c04022889b1362101c6a48067053e079431d831d03e200f4411812d0706088a094c5490326220c462877b0252279209fc0a7026f014c00080350bda006c2a484eb09e6144428a87c9043e) (q (ReplayFast.packedGroup 6 0x2053c57b0001026e00088a5099e2e3441b409985720c2204bc43900b9023e04c8000811306dc000405f8002145c213860319620b52012c0010626152457b8d3907ca1f22010c021004a015e48188dd0b6224143ce8ce7098223dc00088dd0992022c42140259a32000401280890f46008469685ab112622f4491879d19ce3124243805f00ae022e074870080bf156445e833b0a92017c3bc871d18d608fc1d740898042022446e80010992339c00e884280bf0e44158896d0e06017c3b94089804216ac03dc00111be3064264801d10890196454889307220ac44b687030116017e139898f00bd018600085490ce206ac18a80990ae1017e4f7843680b3177c0c0863c80431e740108024808300040f181d91572098201ec00105460c4c63d83cb137a12142908083059e068c3cb8b95007a085a010c001004207e40208bc319ce003c11c806512860ab43d180ab088a063c02b8903112201643bf87790e0e25b459285a317a901663d886e5163e140427f805c80af0cec2d58893108a0ac402b87050e3e12e4547405786761dec38886e5163e0c942c384dd0e49010600080210a1e2c44491814d19cd008601280210f3900960dd85ab02dd008601081f90002339c0bc876f0b56244c19d88f9108a149c1334021831e248c673810f04bd007e28b8996800b0aec000400389fe14040838429004100060008003000a07843de887f1182308448a890f123a249c308892b112e303c1548547003e19e40898665103e11cc25181f1115a03cc27981cb11c6212430d8954800b00042e4805900be0164012800312560104002812f0b0a16c43da88df1126302415484bb003e132437e8707017602d44f380570e39017e00185b111790166012800300820014000890d0f7222fc4708159112900c602a8182804b000c495812f16860004672401583a206ba001c01500050086373868c801b14442fb80de8007000c0008915121e00342da401980b6006417685348033016c1ac8a68801b02240018021000224544878927003221fc01288e3109201ec02d8635091e0304103891d0c2215643de81e10752103444b82a9012e00342a1854500c20b4417083010d9e1a4c02c819b00621dfc3bc805f01ca038c07f406183ee0e5c4fa405b8a921f241b88304804b000c0108001122a243c00c806117f500360f084fb091e025c48e86110f7a198c11e802b0f161e241a885e30dfa1b2c0bf80251a4a0032010c0030002249c4878019123a0224235805b10ca026c00089150c2221fc010889715720aa4047409b8002000c48a890f00b6219400c8927011211ac48e861110fe316c11b8897011f07cc4fa838314d1016e00c808900060004493891d122a243c308887f112e0aa402d846b00422ae403dc5f905210086257802101b6341c19880cf045a2dca02dc89708d606ac18c823700f60a740f2829507061df410c866513ea1e2c0f88707042a016c08184bd0392102406540898006000448e8915121e184443f808903c10066000800300322454043c5b5121d006604387f9000623f404388e305960c6400188fd03c2021c4718503123a000448a890f0c2207bc00c887f16ca225c08988ad011e10cc2f18067138a06941c181c0811f000c0f087bd10fe000448a891d11fa0064487808711c6316c44b8611022622b45b28097063203c428181ef0752023c3bc896d0cca026c1c1817b03820d440d289ab00ce1ce40e58a4a811f025c28186110bca016440781070c4a026c3c58707011e14342d2853f05b207dc1cb82da811f15040b3808e8137298459189ad060102264568113112d021e0018001122a243c00c8b4317f5010600080408007000402080150005020611687c880f706ac18c829680b317941aa807b02f5000e02c8055025e016400185b119ae2d0c0308d1e80a301440d9801280c30c640dc40598002243468d8015000224640008003025e014c43e890d00b22d0c11b80f700c222ac4b8829080b3000402983190356065c0404053908e1b842688b4311a1000e001805300ab16d45ba40538002060a001c0010d8a000c00a812f000213040ce8b4319c9000e0008005000601060dd80358b6206f2002c0011269000e0008d4d00062a644528113111d000e0008d4d002a04bc26084cb00062d0c0a4889e8007311c36186e30225000600a8041000200d4001887f123a0014460890f0f7a078402988e3091e151c44b40538f7a078444b80bd0cfa021c432402b9386198a001c041000200d4001802b1226075c243827d11ce13242dc884d015a21a2015c02b00a631c4029802b1832014c0158005008200040aa804d013618d2029c02b03be000401a800500a61ed40dd88bd1812224c154801f08e602dc0e581fe80a700ac02680010056001401a8089014e014a015c0030082000401a827d00aa00ac68f4055800200d413e84870006010402a822b038a02b408a4055800200d413e84870006010402a8a8910e602b458e4055800200d413e848700060014020805501620164015c27d090e15440d080eb0ade12f4003802b08220a32058c27d090e02b4058848f09921e4c2a3883481630d2c41e87a5111619e41c685a301e61992056c551034203ac022856f000e00aa02ac551116a132441c81a101d615bc003802b008a3352015cd4918ca042a001c0031226) (ReplayFast.packedGroup 6 0x1ae0ad801b01aa325c19880c5045a0542011c0ef0045012e04880d3073e01aa011c02300950226085808900ce08b409a4073819a0a8c01c81a914da01ca042c39d046603fa021c0e30be2003406f801501220084151802901c6040c0428c2707de10941ef8205080a010c10e4015814a00540458030814b00544914001814a000201bc03700010216042800082271e9c000411184960002087c15f0001042e3a08000820707b400040298052000207fc387000103de528800081e7093400040d381a60002078c949000103b6375800081d33274000407f80fe0002072cbc30001038e4a18000815f02bc000402f997a0002002c005005d037e62f800081bb2eac00040db93f2000206cc2090001035e49b800081ab2c1c00040d193b20002067c6ad000103364bb80008197036400040c181ae000205fc005062102ee00281d4816f0b4c00040b586be0002058c361000102461ab8000810307a4000403583ce0002010c3130001007618a8000802b02040068021002a02440aa800d0042005400e84870bda029a00ac0810042005401a818c811b07ac00d8c27011a083432285d309e10206040802101160132048c00101ae24dc11b83fb1815022e66c8000810300040108cd901aa00040458081090e008466c801d001a00d454180910f121dec59e85df014f000466c86eb0402029c65f8a3b197a0604033812106990246000802119b2003400e80910102121c332860f014f00042f68c270dd61732048ccf7071a080c604408b8102022c01040518f920142045c001090e152438d8cbf1856019a040c0010042336401a8a830002008466c84c1154900ee00d803b00a3000400d80508077020419840218f3a339c000803b0042295400e802a804333c40104051823e0144213845a80770ab403c4021800200743068cec803b000400680210076007400083570b82012418a80b08043022c01083a280770004006873d0075022e000800d0e7a067405780a70043022c01080490002003439e835714aa06ac33880ab182603ac141408b8002003439e831506ae02bc0b88a54803f00041ab8156801b00340458931011600341788001001a022c00f81b105e63364611408b801a0244045830c81230004048808b001a007405a84c510ae0bdc44440b598222162058c00103561bac5828119045e25c42e74091811600341868b8d0001022e04c80010116007c0068091190602bc053c4c51199022e045801f001a0164053408b803e003404580990121029e053809081331b1c000409198460be4662408b8002022c2c5803a8117000400f80af191a132c4664041819a000200fc01f001a010449882f100b20bc4498807915b20bcc22c40798116000202cc2ad0001010602081ad00190106000800d05e224c4306819f02e900ae09d8000803f007c006802b038e0be40b5402b803e00840be8099003e00840c640258002082463d8c7317260a1c573401f8002007c338800d05ca00941868d51003a06ac024811101d60a0c14d83d307a20cd4104838305861b62012c01f001a0b94012809f19fe00f40208b7d09f60a8c33884870d12039c69c80590c1e00ac4e2853b0706096c57b404191160be441e403d80020a8c3388bc3008200f410b8b9300f2068c0488942813f00040d58ba902e2027c0c383a7041212146a986d8804b007c00682e50a92027c06186350ce2009204fc0010f8a05c204dc2b50001020e23e861d0c75007e000809b001a007c186801d182d007e000803b001a007c5c68770803f000415182e5003a33fc4a1801f09060fd40418d050c7612b4258860f09e6021419a89e1016a281a04dc09b0d85026600084c509a2071438681c68007140427f81070132000a04ec16102462f2c0934097800213ac27480dd0246109c1e2407b822e13f419c80be80cb2c440004055930e000201ac00101ae24e2010c01d0001003600681bb006a00040068021137e08aa006c001001a008402a8001012e0036000802100ca188c006807b00421e8c04e88a9117a224c05b833b0562027c46f8347034e1de204fc27d119e00044df811a813b01ec3d1800d004202c404f8001013a0cec31189bf0b72214442c82b1068e06fc3bc409d813a0002058c021000217b44df89a90099027e0008021137e073a04ec5b9137e2152006c001001a008404e8055921a01546728b4319b2347a04ec001001a025e01085b108ee16e453a886319b2321a006c00100420034032c9130b7226fc434400d8002003404e88df00f61e8c05d85590c4600842c289bf10c2019445e88a90f6a1de438e8c6b15762c7c1478096801b000405d854900f61e8c04e80210bda26fc04f878b0e0e02c42dc80d109921bac243800d10621c6c033409f8a9215645ea8777131e183c30c81610bae175421b8427085a058c0098231044e1f2404f806681770274517807b013a02dc2dc80bb176902f64df8000817700044df8020813b0004010809d0002008405d89131202133c2dc884d0b1621a205dc02119a2000403d80d1016f22a445e8bf9085623e204ec7cd0a1e2c4404e40ab800206ac18a811080f7000401080ab19ca2d0c00e807a81570004010824d009a2d0c00580aa80f701ec2d886e0809b013409440b58a7a223a058c8df178e328a056c0010016019c0f48a8707fa2c2c5d240ab8076))) (q (ReplayFast.packedGroup 6 0x3448a4001801a000c48780bd10ca01d400180050bda02f40038001090e32fc51d80ed014e012a003c00d0002230400380a88003001404880070006002433880010302068c3188a710ae9000633880850bda02442ea8ccf006e18043be83bf077211fc2118000800f00344878005000600d40508864800b003400a8007000622b400288e309f6002c46086e5017a1dfc43287071805002600680088017003400180f310ca001c00288e3115a2474487800f0016225c4698049001a07cc26380150ce200740d580ab01c203ac59682830e0a0a6c3bd8ae107a5003e0068003000a002647188fd059632fc0044005801a22b448e800f000a2304505878b0e0e00344608003017a300c432400f801a247400288c1000602f4432860f115a001c007805101ca020411d80da801f005400688fd022214f41838848800f000c003801b002a003448e8007118222b41c4833b0006243c2f680bd10ca225c0a580b3180607cc04a89f4800f007c0068015005e22b400288e3000603cc4328585123a243c3118897016607cc1c8800f128e27d43c482f50ef61c444248abb155e018447e880f00ba10cc003400f800617b4002860f0baa10b421380090a9201840568515013a13aa004c7f9000f007404d4005801a000c07988650142243a001c00d121e241c034800d0026001c0048003000a243c311800f01be005a007c00d002a081c42483211182241c2bc891d11c6123c27d889705e2303c00885450a86003c30c81f7138a19942c6878b0e6e1c1c07a400f802a00bc27d800f091e0b8403b83010dee04f40368b3d00661dfc3c183e30e6e1a3c25480fb0209003e00a834f001d004600a802f09f6123c38c8b2b0f161e243c885e90bce1cdc365877b0e2a2bac34782b3002201f424c86f7004e095c25486c901f604740388104802f2ae407284ad14da019c21e8b090111004e0098007801a241c4878069001a005401780051182002442488fd032a241c48e8623040e001c27b853d112e0bc46078801100e2c4c3c787910bd2179c1a7874f0d1e05ec3e883b30de61cbc2668092801300344878907001201a2009c03b000500260068009121e241c02c800d00f2018a004c00d0006001446080070152030403280d70056112406a82490d820372003c00d00060014460806b0151000e0068109001a0014004890f120e081c00188490026001c031800d090e053427987c9048617cc14f872280270054017800d11c6247446088ad07120cec2bc875309f6123c1a382b9056e090c509877f0f06185c30c85450e6e1a3c03d82e1060214e436d813d07c600fc25480bb01fa00b2004c00d002a000c4718007000a2304456833b121e241c2bc80b30ea6152403184870e02011420e83d906f612342744003801a0024002800700b2243c48380e514da0bc40018062801f06445894003801a00bc00a80b3112e247446088ad07120cec243800f04720a7c31d860f04862f544fa878903ea1c442bf80028013001c02c850f0149001e00680051182243c48380a900d2003448e88fd120e00ac0068015005e212446088ad0712225c05982f110362d3c13387210e3a10e42f485070e0e25b40bd838b0d3900160188023000a008403980070c6a024402780850ce2007455e847f0071001e0488009008e039c24380910ce2021402780c7002615d400384070352019c2248016804700140118021801a008443280310052238c24788ad000a243c4838579123a225c059839103e61c94690870505ca0bd4596884901c2096402480aa804300340188029000a243c006802111c619c448e809f007a14ec31a86891a722bdc2268024807b003424789070af202e4307868900c500a60068005121e241c03480210079001600a802f001a00c41d48907123a243c47e84f700820c84048802911c6123c06487350ef2203c28283470bd200140a3858d095100a6006890700d2024401480a303020e7c0788177019d0106006890f00820054017800d115a241c01888fd123a14f41d4890f040e225c059806f07221dcc24b84950f161e24383877b154614145618ab1027a041c385830903ea288c17180f9017d00c6018803b001a042402180310ce20084047809f0a9213ac1b880970262036405b4043818600c600f800d11fa243c4838031009a010c034404d801a0b2c4714043815e1fe2018c00d121e00c4020c865001a16bc48340318042038c2f8805e805f00343de401583c20036021800d0082005404585b100a5003601780410062013400a800d01da17b465f8a3b00970354033831f01ed00c605e8040805f010400680d1009a00c4048808501da08042f68cbf005e28ec03380f70096049400980f10772020a021c0430082005400680e90162032c0894043808200340688b430099010602080570b56022a020c04319ce1e74491800d01be010411a810f0202343c06a83f5087e12b2020c00d0482016c06a806702a61db464b832d07d60e940c2804080b70fd424184b11a0a01fa021c79d0086248a00cc01900b602d4116899d088d006e2f68c27017a006c01d808d018a1914278843f01a901460728b72806b00d402a85571362032c06e403b80a202d401d40738ce20214048802100e5028e66780a30206032c53640a3999e00dc4f8877d0206032c05140a5829a04ca045c0151a3d) (q (ReplayFast.packedGroup 1 0x2714593850309f622b400c88fc800f00045a180068013000c0068086800f0034086800280030004491400580060004006890f124e02642da40038002) (ReplayFast.packedGroup 0 0x2400080550bbe000c00a800d0002001c47180051182243c48e8c0f0c22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465707 : (runProg 6 (evenMask 217) (s2465707,get4 s2465707 0) p2465707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h64 h107 h117 h122 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u116 := (R u52 Z2647 52)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465707 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3986 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z948 u91 91) u115 115),Z1744,Z2791⟩,⟨⟨(R u71 Z309 71),Z4061,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),Z2048,Z3321⟩,⟨⟨Z554,(R Z4146 u127 127),Z554,Z554⟩,Z1389,Z2339,Z3570⟩,⟨(R u71 Z726 71),Z1533,(R u57 Z2503 57),Z3878⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4007,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,(R (R Z1875 u5 5) u53 53),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u1 Z373 1),Z4079,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1204,(R u44 Z2121 44),Z3380⟩,⟨Z609,Z1428,Z2366,Z3616⟩,⟨Z772,(R (R Z1582 u91 91) u127 127),(R u52 Z2598 52),Z3915⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,(R u6 Z1067 6),(R u70 Z1941 70),(R Z2911 u116 116)⟩,⟨⟨Z437,(R Z4099 u124 124),Z437,Z437⟩,Z1281,(R u44 Z2235 44),Z3434⟩,⟨(R u6 Z642 6),Z1488,Z2392,Z3737⟩,⟨Z814,Z1622,(R u52 Z2660 52),Z3935⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4042 u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1103 70),(R u71 Z1991 71),(R Z3210 u122 122)⟩,⟨⟨Z474,Z4119,Z474,Z474⟩,(R Z1347 u59 59),(R Z2299 u61 61),Z3501⟩,⟨Z682,Z1513,(R Z2459 u64 64),Z3823⟩,⟨Z880,Z1693,Z2764,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3991,(R u1 Z17 1),(R u1 Z17 1)⟩,Z952,(R u107 Z1783 107),Z2796⟩,⟨⟨(R u71 Z313 71),(R Z4065 u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z2059,Z3328⟩,⟨⟨Z574,Z4151,Z574,Z574⟩,Z1393,Z2346,Z3579⟩,⟨Z735,Z1538,(R u52 Z2545 52),Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4011,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,Z1889,Z2887⟩,⟨⟨(R u1 Z385 1),(R Z4084 u115 115),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1220 57),(R Z2142 u58 58),Z3386⟩,⟨Z616,(R Z1453 u61 61),Z2371,Z3642⟩,⟨Z781,Z1587,(R u52 Z2648 52),Z3921⟩⟩,⟨⟨⟨Z189,(R Z4029 u124 124),Z189,Z189⟩,(R u6 Z1074 6),(R u70 Z1949 70),(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨Z450,Z4104,Z450,Z450⟩,(R Z1293 u58 58),(R u44 Z2239 44),Z3446⟩,⟨(R u6 Z651 6),Z1493,(R u107 Z2409 107),Z3758⟩,⟨(R (R Z840 u89 89) u113 113),Z1634,(R u52 Z2665 52),Z3947⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4047 u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1118 7),(R u71 Z2000 71),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u107 Z504 107),Z4132,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1377,(R (R Z2323 u105 105) u125 125),Z3519⟩,⟨(R u7 Z694 7),Z1518,Z2471,Z3833⟩,⟨Z889,Z1720,Z2771,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,Z978,Z1829,Z2811⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4070 u91 91),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1181,(R u57 Z2072 57),Z3341⟩,⟨⟨(R Z578 u108 108),(R Z4156 u115 115),(R Z578 u108 108),(R Z578 u108 108)⟩,Z1401,Z2357,Z3591⟩,⟨Z751,Z1547,(R u52 Z2557 52),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u117 Z1043 117),(R Z1900 u69 69),Z2895⟩,⟨⟨(R u65 Z399 65),(R Z4089 u127 127),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3412⟩,⟨(R Z627 u69 69),(R (R Z1479 u89 89) u125 125),Z2377,Z3701⟩,⟨Z789,(R Z1611 u64 64),(R u52 Z2652 52),Z3925⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4033 u91 91),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),Z1958,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z457,Z4109,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),(R u44 Z2243 44),Z3473⟩,⟨(R u70 Z667 70),Z1499,(R u107 Z2415 107),Z3763⟩,⟨Z856,Z1638,(R u117 Z2736 117),Z3956⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4051,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),Z2011,Z3310⟩,⟨⟨Z527,(R Z4137 u124 124),Z527,Z527⟩,Z1381,(R (R Z2328 u105 105) u125 125),Z3545⟩,⟨(R u7 Z701 7),Z1523,(R Z2484 u108 108),Z3854⟩,⟨Z898,Z1725,(R u117 Z2782 117),(R Z3977 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4001,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1000 u116 116),(R (R Z1849 u108 108) u116 116),Z2824⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4075 u91 91),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1196,(R Z2086 u43 43),Z3373⟩,⟨⟨Z596,(R Z4164 u127 127),Z596,Z596⟩,Z1418,Z2361,Z3610⟩,⟨Z761,Z1553,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4019,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,(R u6 Z1925 6),(R Z2907 u116 116)⟩,⟨⟨Z424,Z4094,Z424,Z424⟩,(R u57 Z1235 57),(R u107 Z2214 107),Z3418⟩,⟨Z633,Z1484,Z2381,Z3727⟩,⟨(R u1 Z802 1),Z1618,(R u52 Z2656 52),Z3931⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4037,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),(R u7 Z1974 7),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z466,Z4114,Z466,Z466⟩,(R Z1321 u122 122),Z2277,Z3489⟩,⟨(R u70 Z674 70),Z1509,Z2435,Z3778⟩,⟨Z873,(R u65 Z1670 65),(R (R u117 Z2750 117) u125 125),Z3962⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4056,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),Z2040,Z3317⟩,⟨⟨(R u44 Z537 44),(R Z4141 u115 115),(R u44 Z537 44),(R u44 Z537 44)⟩,Z1385,Z2333,Z3563⟩,⟨(R u71 Z717 71),Z1529,(R u57 Z2490 57),Z3873⟩,⟨Z921,Z1733,(R u117 Z2786 117),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3987,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z949 u91 91) u115 115),(R Z1768 u43 43),Z2792⟩,⟨⟨(R u71 Z310 71),(R Z4062 u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),Z2049,Z3323⟩,⟨⟨Z555,(R Z4147 u115 115),Z555,Z555⟩,Z1390,Z2341,Z3572⟩,⟨(R u71 Z727 71),Z1534,(R Z2511 u53 53),Z3879⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4008,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1027 u5 5) u53 53),(R u117 Z1881 117),Z2859⟩,⟨⟨(R u1 Z376 1),Z4081,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1207,Z2124,Z3382⟩,⟨Z610,(R Z1450 u61 61),Z2367,Z3619⟩,⟨Z775,(R (R Z1583 u91 91) u127 127),(R u52 Z2601 52),Z3916⟩⟩,⟨⟨⟨Z164,Z4025,Z164,Z164⟩,(R u6 Z1069 6),(R u70 Z1944 70),(R u57 Z2926 57)⟩,⟨⟨Z440,Z4100,Z440,Z440⟩,Z1283,(R u44 Z2236 44),Z3441⟩,⟨(R u6 Z644 6),Z1490,Z2396,Z3746⟩,⟨(R u65 Z821 65),Z1624,(R u52 Z2661 52),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4044,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1105,(R u71 Z1993 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z477,(R Z4120 u124 124),Z477,Z477⟩,(R Z1348 u59 59),(R Z2300 u61 61),Z3506⟩,⟨Z686,Z1514,Z2464,Z3824⟩,⟨Z882,Z1701,Z2767,(R Z3967 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u52 Z955 52),(R Z1795 u115 115),Z2797⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4066 u91 91),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,Z2060,Z3333⟩,⟨⟨(R Z575 u108 108),(R Z4152 u127 127),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1394,Z2348,Z3582⟩,⟨Z739,Z1539,Z2548,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4012,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u117 Z1037 117),(R u117 Z1890 117),Z2888⟩,⟨⟨(R u1 Z386 1),Z4086,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),Z2161,Z3388⟩,⟨Z618,(R (R Z1476 u89 89) u125 125),Z2372,Z3670⟩,⟨Z784,Z1601,(R u52 Z2649 52),Z3922⟩⟩,⟨⟨⟨Z190,Z4030,Z190,Z190⟩,(R u6 Z1076 6),(R u70 Z1950 70),Z3158⟩,⟨⟨Z451,Z4105,Z451,Z451⟩,(R Z1294 u58 58),(R u44 Z2240 44),Z3458⟩,⟨Z656,Z1494,Z2410,Z3759⟩,⟨Z845,Z1635,(R u52 Z2667 52),(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4048 u91 91),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1120 7),(R u71 Z2002 71),Z3304⟩,⟨⟨(R u107 Z507 107),Z4133,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1378,(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨(R u7 Z695 7),Z1519,Z2476,Z3835⟩,⟨Z892,Z1721,(R Z2776 u53 53),(R Z3973 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R (R Z1846 u108 108) u116 116),Z2814⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z4071 u91 91) u115 115),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1186,(R u57 Z2074 57),Z3353⟩,⟨⟨(R Z579 u108 108),(R (R Z4157 u115 115) u127 127),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1412,Z2358,Z3593⟩,⟨Z755,Z1549,(R Z2566 u58 58),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4016,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u117 Z1045 117),Z1905,Z2899⟩,⟨⟨(R u65 Z405 65),Z4090,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1231 57),(R (R Z2168 u105 105) u122 122),Z3413⟩,⟨(R Z628 u69 69),(R (R Z1480 u89 89) u125 125),Z2378,Z3703⟩,⟨Z792,(R Z1612 u64 64),(R u52 Z2653 52),Z3926⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4034,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),(R u7 Z1962 7),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z459,(R Z4110 u124 124),Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),(R u44 (R Z2245 u43 43) 44),Z3479⟩,⟨(R u70 Z668 70),Z1500,(R u107 Z2419 107),Z3773⟩,⟨Z860,Z1639,(R u117 Z2742 117),Z3957⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4052,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),Z2013,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,Z1382,Z2329,Z3546⟩,⟨(R u7 Z704 7),Z1525,Z2485,Z3861⟩,⟨Z907,Z1727,(R u117 Z2783 117),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1001 u116 116),(R (R Z1850 u108 108) u116 116),(R Z2829 u53 53)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z4076 u91 91) u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1198,Z2117,Z3375⟩,⟨⟨Z599,(R Z4165 u124 124),Z599,Z599⟩,(R (R Z1423 u91 91) u124 124),Z2362,Z3613⟩,⟨Z763,Z1555,(R (R Z2592 u113 113) u122 122),(R Z3909 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4020,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1060 6),(R u70 Z1935 70),(R Z2908 u116 116)⟩,⟨⟨Z431,Z4095,Z431,Z431⟩,Z1269,(R u123 (R u107 Z2216 107) 123),Z3424⟩,⟨(R u6 Z635 6),Z1485,Z2382,Z3729⟩,⟨(R u1 Z806 1),Z1619,(R u52 Z2657 52),Z3932⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4039,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1099 70),(R u7 Z1976 7),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z468,Z4115,Z468,Z468⟩,(R Z1344 u59 59),Z2280,Z3491⟩,⟨(R u70 Z676 70),Z1510,(R u44 Z2436 44),Z3780⟩,⟨Z875,(R u65 Z1673 65),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z3963⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4057 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),Z2042,Z3318⟩,⟨⟨(R u44 Z540 44),Z4143,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1386,Z2335,Z3564⟩,⟨(R u71 Z720 71),Z1530,(R u57 Z2496 57),Z3874⟩,⟨Z924,Z1736,(R u117 Z2787 117),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3989,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z950 u91 91) u115 115),(R u107 Z1774 107),Z2793⟩,⟨⟨(R u71 Z311 71),(R Z4063 u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z2051,Z3324⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,Z1391,Z2343,Z3574⟩,⟨(R u71 Z729 71),Z1535,Z2541,Z3880⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4009 u124 124),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1028 u5 5) u53 53),(R u117 Z1884 117),(R u52 Z2871 52)⟩,⟨⟨(R u1 Z377 1),Z4082,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1210,(R u44 Z2130 44),Z3384⟩,⟨Z612,(R Z1451 u61 61),Z2368,Z3620⟩,⟨Z777,(R (R Z1585 u91 91) u127 127),Z2607,Z3917⟩⟩,⟨⟨⟨Z187,(R Z4026 u115 115),Z187,Z187⟩,(R u6 Z1071 6),(R u70 Z1946 70),(R u57 Z2928 57)⟩,⟨⟨Z443,(R Z4101 u127 127),Z443,Z443⟩,(R Z1291 u58 58),(R u44 Z2237 44),Z3443⟩,⟨(R u6 Z648 6),Z1491,Z2398,Z3756⟩,⟨(R u65 Z824 65),Z1627,(R u52 Z2662 52),Z3943⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4045 u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1113 7),(R u71 Z1994 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z480,Z4121,Z480,Z480⟩,Z1375,(R Z2301 u61 61),Z3512⟩,⟨(R u7 Z688 7),Z1516,Z2469,Z3829⟩,⟨Z884,Z1710,Z2768,(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u52 Z964 52),Z1799,Z2805⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4068 u91 91),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1168,Z2061,Z3335⟩,⟨⟨(R Z576 u108 108),(R Z4154 u115 115),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1395,Z2351,Z3585⟩,⟨Z746,Z1541,(R u52 Z2553 52),Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4013 u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u117 Z1039 117),(R u117 Z1892 117),Z2889⟩,⟨⟨Z391,(R Z4087 u124 124),Z391,Z391⟩,(R u57 Z1225 57),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3390⟩,⟨Z622,(R (R Z1477 u89 89) u125 125),Z2374,Z3689⟩,⟨Z786,(R Z1609 u64 64),(R u52 Z2650 52),Z3923⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4031 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1077 6),(R u70 Z1951 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z453,Z4106,Z453,Z453⟩,(R Z1295 u58 58),(R u44 Z2241 44),Z3470⟩,⟨(R u70 Z661 70),Z1496,Z2412,Z3760⟩,⟨Z847,Z1636,(R u117 Z2729 117),Z3953⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4049,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),(R u71 Z2003 71),Z3305⟩,⟨⟨(R u107 Z513 107),(R Z4134 u115 115),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1379,(R Z2326 u125 125),Z3522⟩,⟨(R u7 Z697 7),Z1520,(R Z2482 u108 108),Z3837⟩,⟨Z894,Z1722,(R u117 Z2780 117),(R Z3974 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,(R Z1847 u108 108),Z2815⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4073 u91 91),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1191,(R u57 Z2081 57),Z3357⟩,⟨⟨Z580,(R Z4162 u124 124),Z580,Z580⟩,Z1413,Z2359,Z3596⟩,⟨Z758,Z1550,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4017 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u117 Z1048 117),(R u6 Z1909 6),Z2901⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4091,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1232 57),(R (R Z2169 u108 108) u122 122),Z3415⟩,⟨(R Z630 u69 69),Z1481,Z2379,Z3707⟩,⟨(R u1 Z795 1),(R Z1613 u64 64),(R u52 Z2654 52),(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4035,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),(R u7 Z1967 7),Z3198⟩,⟨⟨Z460,Z4111,Z460,Z460⟩,(R (R Z1319 u89 89) u122 122),(R u44 (R Z2248 u43 43) 44),Z3481⟩,⟨(R u70 Z670 70),Z1502,(R u107 Z2421 107),Z3774⟩,⟨Z866,(R u1 Z1655 1),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z3958⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4054,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),Z2028,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u44 Z531 44),(R Z4139 u127 127),(R u44 Z531 44),(R u44 Z531 44)⟩,Z1383,Z2330,Z3547⟩,⟨(R u7 Z706 7),Z1526,(R Z2486 u108 108),Z3866⟩,⟨Z913,Z1730,(R u117 Z2784 117),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4003 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1002 u116 116),(R (R Z1851 u108 108) u116 116),(R u117 Z2835 117)⟩,⟨⟨Z368,Z4077,Z368,Z368⟩,Z1200,(R u44 Z2118 44),Z3376⟩,⟨⟨(R Z601 u5 5),(R (R Z4166 u124 124) u127 127),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1424 u91 91) u124 124),Z2363,Z3614⟩,⟨Z768,Z1562,(R (R Z2593 u116 116) u122 122),(R Z3910 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4021,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1063 6),(R u70 Z1938 70),Z2909⟩,⟨⟨Z433,(R Z4096 u115 115),Z433,Z433⟩,Z1277,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3425⟩,⟨(R u6 Z638 6),Z1486,Z2385,Z3733⟩,⟨(R u1 Z808 1),Z1620,(R u52 Z2658 52),(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4040,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),(R u7 Z1978 7),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,(R Z1345 u59 59),Z2283,Z3495⟩,⟨(R u70 Z677 70),Z1511,(R u44 Z2442 44),Z3787⟩,⟨Z876,(R u65 Z1679 65),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3964⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4059,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),Z2043,Z3319⟩,⟨⟨(R u44 Z543 44),(R Z4144 u124 124),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1387,Z2336,Z3566⟩,⟨(R u71 Z721 71),Z1531,(R u57 Z2497 57),Z3875⟩,⟨Z925,Z1741,(R u117 Z2788 117),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3990,(R u1 Z16 1),(R u1 Z16 1)⟩,Z951,(R u107 Z1777 107),Z2794⟩,⟨⟨(R u71 Z312 71),(R Z4064 u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z2054,Z3327⟩,⟨⟨Z564,(R Z4150 u124 124),Z564,Z564⟩,Z1392,Z2345,Z3575⟩,⟨(R u71 Z732 71),Z1537,(R u52 Z2542 52),Z3881⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4010 u124 124),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u117 Z1034 117),(R u117 Z1886 117),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z379 1),Z4083,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1212,(R u44 Z2132 44),Z3385⟩,⟨Z613,(R Z1452 u61 61),Z2369,Z3635⟩,⟨Z778,(R (R Z1586 u91 91) u127 127),(R Z2620 u59 59),Z3918⟩⟩,⟨⟨⟨Z188,Z4028,Z188,Z188⟩,(R u6 Z1073 6),(R u70 Z1947 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z448,Z4102,Z448,Z448⟩,(R Z1292 u58 58),(R u44 Z2238 44),Z3445⟩,⟨(R u6 Z650 6),Z1492,(R Z2404 u43 43),Z3757⟩,⟨(R u65 Z830 65),Z1629,(R u52 Z2664 52),Z3945⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4046,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u71 Z1997 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z496 u43 43),(R Z4122 u127 127),(R Z496 u43 43),(R Z496 u43 43)⟩,Z1376,Z2311,Z3517⟩,⟨(R u7 Z691 7),Z1517,Z2470,Z3830⟩,⟨Z886,Z1716,Z2770,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,(R u52 (R u44 Z1819 44) 52),Z2806⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4069 u91 91),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1174,(R u57 Z2070 57),Z3339⟩,⟨⟨(R Z577 u108 108),(R (R Z4155 u115 115) u124 124),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1400,Z2356,Z3589⟩,⟨Z749,Z1544,(R u52 Z2554 52),Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4014 u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,(R u117 Z1895 117),Z2893⟩,⟨⟨(R u65 Z396 65),Z4088,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1226 57),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3408⟩,⟨Z625,(R Z1478 u125 125),Z2376,Z3690⟩,⟨Z787,(R Z1610 u64 64),(R u52 Z2651 52),Z3924⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4032,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),Z1952,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z454,(R Z4107 u115 115),Z454,Z454⟩,Z1312,(R u44 Z2242 44),Z3472⟩,⟨(R u70 Z664 70),Z1497,(R u107 Z2413 107),Z3762⟩,⟨Z854,Z1637,(R u117 Z2730 117),Z3955⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4050,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1126 7),(R u71 Z2004 71),Z3306⟩,⟨⟨(R Z521 u91 91),Z4136,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1380,(R (R Z2327 u105 105) u125 125),Z3524⟩,⟨(R u7 Z700 7),Z1522,(R Z2483 u108 108),Z3841⟩,⟨Z896,Z1724,(R u117 Z2781 117),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z999 u116 116),(R Z1848 u116 116),Z2823⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z4074 u91 91) u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1194,(R u57 Z2083 57),Z3372⟩,⟨⟨Z590,Z4163,Z590,Z590⟩,Z1415,Z2360,Z3602⟩,⟨Z760,Z1552,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4018,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R u6 Z1915 6),(R Z2906 u116 116)⟩,⟨⟨Z421,Z4093,Z421,Z421⟩,(R u57 Z1234 57),(R u123 (R u107 Z2213 107) 123),Z3417⟩,⟨(R Z631 u69 69),Z1482,Z2380,Z3710⟩,⟨(R u1 Z798 1),Z1616,(R u52 Z2655 52),(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4036,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u7 Z1968 7),Z3200⟩,⟨⟨Z463,(R Z4112 u127 127),Z463,Z463⟩,(R (R Z1320 u89 89) u122 122),Z2276,Z3488⟩,⟨(R u70 Z673 70),Z1508,(R Z2432 u127 127),Z3775⟩,⟨Z868,(R u1 Z1659 1),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z3961⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4055,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),Z2034,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u44 Z534 44),Z4140,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1384,Z2332,Z3550⟩,⟨(R u71 Z714 71),Z1528,(R Z2487 u108 108),Z3868⟩,⟨Z916,Z1731,(R u117 Z2785 117),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4004 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1003 u116 116),Z1852,(R u117 Z2836 117)⟩,⟨⟨(R u1 Z370 1),Z4078,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1202,(R u44 Z2119 44),Z3378⟩,⟨⟨(R Z602 u5 5),(R Z4167 u127 127),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1426 u91 91) u124 124),Z2365,Z3615⟩,⟨Z771,Z1563,(R u52 Z2595 52),Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4023,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1065 6),(R u70 Z1940 70),(R Z2910 u116 116)⟩,⟨⟨Z434,Z4098,Z434,Z434⟩,Z1280,(R u44 Z2234 44),Z3427⟩,⟨(R u6 Z641 6),Z1487,Z2390,Z3735⟩,⟨(R u1 Z811 1),Z1621,(R u52 Z2659 52),(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4041,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R u71 Z1988 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z472,(R Z4117 u115 115),Z472,Z472⟩,(R Z1346 u59 59),(R Z2297 u61 61),Z3498⟩,⟨(R u70 Z679 70),Z1512,(R u44 Z2448 44),Z3816⟩,⟨Z878,(R (R Z1687 u105 105) u113 113),Z2753,Z3965⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4060 u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),Z2045,Z3320⟩,⟨⟨Z548,Z4145,Z548,Z548⟩,Z1388,Z2337,Z3568⟩,⟨(R u71 Z723 71),Z1532,(R u57 Z2502 57),Z3876⟩,⟨(R Z947 u115 115),Z1742,Z2790,(R Z3985 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465707 ok2465707)
